"""What the static files can tell us, without using the builder as the reference (U17)."""

import json
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Iterator
from html.parser import HTMLParser
from pathlib import Path
from typing import Any
from urllib.parse import unquote, urlsplit

from tests.statements import reference
from tests.statements.contracts import normalized, sentences
from tests.statements.measure import measurement
from tests.statements.series import Step, receipts, steps
from tests.statements.support import (
    LIBRARY, NEW, OPS, RECORDS, ROOT, STEPS, Context, case, current, document, must, read, run,
)

PAGE = STEPS / "page"
PROGRAM = "The program changed after the measurement"
HARNESS = "The measuring program changed"
TOOLCHAIN = "The Lean version changed"


def data(root: Path = ROOT) -> Any:
    contents = read(root / "steps/page/data.js")
    match = re.fullmatch(r"\s*window\.STEPS\s*=\s*(.*);\s*", contents, re.S)
    assert match, "expected window.STEPS = <JSON>;"
    return json.loads(match[1])


def strings(obj: Any) -> Iterator[str]:
    if isinstance(obj, str):
        yield obj
    elif isinstance(obj, list):
        for value in obj:
            yield from strings(value)
    elif isinstance(obj, dict):
        for key, value in obj.items():
            yield key
            yield from strings(value)


def objects(obj: Any) -> Iterator[dict]:
    if isinstance(obj, dict):
        for value in obj.values():
            yield from objects(value)
        yield obj
    elif isinstance(obj, list):
        for item in obj:
            yield from objects(item)


def scope(tree: Any, *anchors: str) -> dict:
    # U17 names the contents but not the spelling of the container fields.
    for obj in objects(tree):
        if set(anchors) <= set(strings(obj)):
            return obj
    raise AssertionError(f"no data for {anchors}")


def sheet(tree: Any, item: Step) -> dict:
    return scope(tree, item.series["title"], item.series["short"], item.slug, item.info["title"])


def row(tree: Any, item: Step) -> dict:
    return scope(sheet(tree, item), item.slug, item.info["title"], item.info["idea"])


def file_present(path: Path, values: list[str]) -> bool:
    # A string or the ordered lines; both must give the reader the complete file.
    src = read(path)
    return src in values or ("\n" + src.rstrip("\n") + "\n") in ("\n" + "\n".join(values) + "\n")


@case("page.statements")
def statements(ctx: Context) -> None:
    tree = data()
    values = {normalized(s) for s in strings(tree)}
    for key, table in sentences():
        for piece in table["sentence"]:
            for field in ("lean", "says"):
                assert normalized(piece[field]) in values, f"{key}: page lacks {field}: {piece[field]}"
    for ref, items in steps().items():
        first = items[0]
        words = list(strings(sheet(tree, first)))
        for key in ("title", "short", "standard", "link"):
            assert first.series[key] in words, f"{ref}: missing {key}"
        assert any(first.mod in s or first.mod.replace(".", "/") in s for s in words), ref
        for term in ("Correct", "oneResult"):
            assert any(term in s for s in words), f"{ref}: no {term}"
        if first.op.startswith("base64."):
            assert any("CorrectBytes" in s for s in words), f"{ref}: no byte statement"
        for example in first.series["examples"]:
            assert example["note"] in words, f"{ref}: example absent: {example}"
            if first.op in OPS:
                args = reference.example_args(example)
                expected = reference.answer(first.op, args)
                if expected is None:
                    assert "refused" in words, f"{ref}: refusal missing"


@case("page.programs")
def programs(ctx: Context) -> None:
    tree = data()
    proven = receipts()
    for items in steps().values():
        for step in items:
            values = list(strings(row(tree, step)))
            for field in ("title", "idea", "why", "learn"):
                assert step.info[field] in values, f"{step.key}: no {field}"
            record = proven[step.key]
            for field in ("request", "digests"):
                for key, value in record[field].items():
                    assert value in values, f"{step.key}: receipt lacks {key}"
            assert record["verification_profile"] in values, f"{step.key}: missing verification profile"
            assert file_present(step.program, values), f"{step.key}: incomplete program"
            if step.slug != "contract":
                assert file_present(step.proof, values), f"{step.key}: incomplete proof"


@case("page.link-targets")
def targets(ctx: Context) -> None:
    tree = data()
    groups = steps()
    assert groups.keys() == current().keys(), "version links and registry differ"
    for ref, items in groups.items():
        first = items[0]
        obj = sheet(tree, first)
        values = list(strings(obj))
        assert ref in values or (first.op in values and first.version in values), f"#{ref} has no target"
        assert len(items) == len({s.slug for s in items}), f"#{ref}: duplicate slug"
        targets = [row(obj, step) for step in items]
        # Compare row identities, not loose mentions of slugs in another row's text.
        positions = {id(o): pos for pos, o in enumerate(objects(obj))}
        order = [positions[id(o)] for o in targets]
        assert order == sorted(set(order)), f"#{ref}: missing, shared or reordered step targets"


@case("page.numbers")
def numbers(ctx: Context) -> None:
    tree, m = data(), measurement()
    values = set(strings(tree))
    assert m["run"]["url"] in values and m["machine"]["processor"] in values, "missing run + machine"
    for reason in set(m["left_out"].values()):
        assert reason in values, f"missing reason: {reason}"
    assert not any(PROGRAM in s or HARNESS in s for s in values), "release includes stale measurements"
    assert document(RECORDS / "examples.json"), "empty oracle record"


class PageCopy:
    """Mutations never touch the working checkout, its builds or its records."""

    def __init__(self, ctx: Context):
        must(STEPS / "page.py")
        self.root = ctx.tmp
        self.steps = self.root / "steps"
        self.script = self.steps / "page.py"
        self.output = self.steps / "page/data.js"
        self.env = {"PATH": os.devnull, "LC_ALL": "C.UTF-8"}
        # P1: no build caches or binaries, only the public files of the input tree.
        tracked = run("git", "ls-files", "-z", "--", *LIBRARY, "steps", "docs/verification-profile.json").decode().split("\0")
        for rel in filter(None, tracked):
            dst = self.root / rel
            dst.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / rel, dst)

    def check(self) -> None:
        run(sys.executable, "-I", self.script, "--check", cwd=self.root, env=self.env)

    def write(self) -> Any:
        run(sys.executable, "-I", self.script, "--write", cwd=self.root, env=self.env)
        return data(self.root)

    def refuses(self, subject: str) -> str:
        proc = subprocess.run([sys.executable, "-I", self.script, "--check"], cwd=self.root, env=self.env,
                              capture_output=True)
        assert proc.returncode > 0 and b"Traceback" not in proc.stderr, f"{subject}: expected finding, got {proc}"
        return proc.stdout.decode()


@case("page.rebuild")
def rebuild(ctx: Context) -> None:
    page = PageCopy(ctx)
    committed = must(page.output).read_bytes()
    page.check()
    page.output.unlink()
    page.write()
    assert page.output.read_bytes() == committed, "data.js is not the byte rendering of committed files"
    page.check()
    page.output.write_bytes(committed + b"\n")
    page.refuses("data.js drift")


@case("page.piece-drift")
def piece_drift(ctx: Context) -> None:
    page = PageCopy(ctx)
    page.check()
    # Keep the TOML valid + the sentence in place; change only one piece of Lean.
    for path in sorted((page.steps / "sentences").rglob("*.toml")):
        edited, count = re.subn(r'''(\blean\s*=\s*(?:"""|'{3}|"|'))''', r"\1False ∧ ", read(path), count=1)
        if count:
            path.write_text(edited)
            assert "the pieces are not the definition" in page.refuses("changed Lean piece")
            return
    raise AssertionError("no sentence piece to change")


@case("page.missing-proof")
def missing_proof(ctx: Context) -> None:
    page = PageCopy(ctx)
    page.check()
    path = page.steps / "records/proven.json"
    rows = document(path)
    target = ctx.rng.choice(steps()[f"semver.parse@{NEW}"][1:])
    receipt = rows["steps"].pop(target.key)
    assert receipt["digests"]["solution_export"] in set(strings(row(data(), target))), target.key
    path.write_text(json.dumps(rows))
    assert target.key in page.refuses(target.key), f"{target.key}: the finding does not name it"
    updated = page.write()
    assert receipt["digests"]["solution_export"] not in set(strings(row(updated, target))), target.key


def double(raw: Any) -> Any:
    return [double(v) for v in raw] if isinstance(raw, list) else 2 * raw


@case("page.stale-program")
@case("page.stale-harness")
@case("page.stale-entry")
@case("page.stale-constant")
@case("page.stale-toolchain")
@case("page.stale-protocol")
def stale(ctx: Context) -> None:
    page = PageCopy(ctx)
    page.check()
    # Counterfactual record: double the observed batch times, not the sweeps. This changes
    # a fresh row but must make NO difference to a stale one, whatever units the page uses.
    target = ctx.rng.choice(steps()[f"semver.compare@{NEW}"][1:])
    path = page.steps / "records/measured.json"
    saved = must(path).read_bytes()
    record = json.loads(saved)
    for batches in record["times"].values():
        for sample in batches:
            sample[1:] = double(sample[1:])
    scaled = json.dumps(record).encode()
    original_page = data(page.root)
    before = row(original_page, target)
    path.write_bytes(scaled)
    after = row(page.write(), target)
    assert before != after, f"{target.key}: fresh numbers do not depend on batch times"
    if ctx.tmp.name == "page.stale-program":
        reasons = (PROGRAM,)
        source = page.root / target.program.relative_to(ROOT)
        source.write_bytes(source.read_bytes() + b"\n-- revision\n")
    elif ctx.tmp.name == "page.stale-entry":
        reasons = (PROGRAM,)
        source = page.root / "index.json"
        old = current()[target.ref]["digest"]
        new = ("1" if old[0] == "0" else "0") + old[1:]
        source.write_text(read(source).replace(old, new))
    elif ctx.tmp.name == "page.stale-harness":
        reasons = (HARNESS,)
        source = page.steps / "measure.py"
        source.write_bytes(source.read_bytes() + b"\n# revision\n")
    else:
        field = ctx.tmp.name.removeprefix("page.stale-")
        reasons = ({"constant": PROGRAM, "protocol": HARNESS, "toolchain": TOOLCHAIN}[field],)
        original = json.loads(saved)
        if field == "constant":
            for rec in (original, record):
                rec["programs"][target.key]["constant"] += "Other"
        else:
            replacement = "steps-bench/2" if field == "protocol" else "leanprover/lean4:v4.36.0"
            original[field] = record[field] = replacement
        saved = json.dumps(original).encode()
        path.write_text(json.dumps(record))
    altered = row(page.write(), target)
    path.write_bytes(saved)
    stale_page = page.write()
    stale_row = row(stale_page, target)
    assert any(r in s for s in strings(stale_row) for r in reasons), f"{target.key}: missing stale reason"
    assert altered == stale_row, f"{target.key}: changed timings still affect stale row"
    if ctx.tmp.name in {"page.stale-program", "page.stale-entry", "page.stale-constant"}:
        unaffected = steps()[f"base64.encode@{NEW}"][1]
        assert row(stale_page, unaffected) == row(original_page, unaffected), "unrelated numbers changed"
    if ctx.tmp.name == "page.stale-program":
        # U15 R1b + U17 G1: the proven row is for the old bytes too, and a row of another tree is a finding.
        assert target.key in page.refuses(target.key), f"{target.key}: the finding does not name it"
    else:
        page.check()  # U16 G1: a hidden number with its reason is not drift.


def local(path: Path, address: str) -> Path:
    target = urlsplit(address)
    assert not target.scheme and not target.netloc and not target.path.startswith("/"), (path.name, address)
    asset = (path.parent / unquote(target.path)).resolve() if target.path else path
    assert asset.is_relative_to(PAGE) and asset.is_file(), (path.name, address)
    return asset


class Markup(HTMLParser):
    def __init__(self, path: Path):
        super().__init__()
        self.path = path
        self.in_script = False
        self.scripts: set[Path] = set()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        fields = {k: v or "" for k, v in attrs}
        assert "style" not in fields and not any(k.startswith("on") for k in fields), (tag, attrs)
        assert tag not in {"base", "style"}, (tag, attrs)
        assert not (tag == "input" and fields.get("type") == "range"), "drag slider"
        if tag == "script":
            kind = fields.get("type", "").lower()
            assert kind in {"", "text/javascript", "application/javascript"} and fields.get("src"), attrs
            self.in_script = True
            self.scripts.add(local(self.path, fields["src"]))
        # A reader may follow the standard's link. A resource must come from the clone.
        for key in ("src", "href", "poster", "data"):
            if key in fields and tag != "a":
                local(self.path, fields[key])
        for entry in fields.get("srcset", "").split(","):
            if entry.strip():
                local(self.path, entry.split()[0])

    def handle_endtag(self, tag: str) -> None:
        if tag == "script":
            self.in_script = False

    def handle_data(self, data: str) -> None:
        assert not self.in_script or not data.strip(), "inline script"


@case("page.offline-csp")
def offline(ctx: Context) -> None:
    page = must(PAGE / "index.html")
    html = Markup(page)
    html.feed(read(page))
    html.close()
    assert PAGE / "data.js" in html.scripts, "data.js not loaded by relative classic script"
    for script in PAGE.rglob("*.js"):
        if script == PAGE / "data.js":
            data()
            continue
        js = read(script)
        finding = re.search(r"\b(?:eval|Function|fetch|import|WebSocket|XMLHttpRequest)\s*\(|"
                            r"\.setAttribute\(\s*['\"](?:style|on\w+)['\"]|\.style\.cssText\s*=", js)
        assert not finding, f"{script.name}: {finding[0] if finding else ''}"
    for css in PAGE.rglob("*.css"):
        text = re.sub(r"/\*.*?\*/", "", read(css), flags=re.S)
        for address in re.findall(r'''(?:url\(\s*|@import\s+)["']?([^\s)'";]+)''', text, re.I):
            local(css, address)
    for path in PAGE.rglob("*"):
        if path.suffix.lower() in {".woff", ".woff2", ".ttf", ".otf"}:
            assert any(re.search(r"licen[cs]e|OFL|copyright", f.name, re.I) and f.is_file()
                       for f in path.parent.iterdir()), f"{path.name}: no font licence beside it"


@case("page.words")
def words(ctx: Context) -> None:
    invisible = re.compile(r"<!--.*?-->", re.S)
    banned = re.compile(r"\b(?:the fastest|equally fast|zero memory|constant time|faster for larger inputs|"
                        r"difficulty)\b", re.I)
    tree = data()
    texts = [*strings(tree), invisible.sub("", read(PAGE / "index.html"))]
    for path in PAGE.rglob("*.js"):
        if path != PAGE / "data.js":
            texts.append(read(path))
    for s in texts:
        match = banned.search(normalized(s))
        assert not match, f"unsupported page claim: {match[0] if match else ''}"
