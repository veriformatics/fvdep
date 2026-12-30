"""The series files (series/<operation>/<version>.toml): for each contract version its steps in order, from the
contract's own program to the last one, with their texts. A series with `steps_of` has the steps and the texts of
another one, and its own constant (the URL-safe alphabet of base64).

The form (docs/contracts/U15-steps.md S, P2) is checked at each load; `history` compares the addresses of the steps
with those of the last commits. As a program (python3 -I steps/series.py) = these checks alone, no Lean: every finding
on a line of its own, exit 1."""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tomllib
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

SERIES = {"schema", "title", "short", "standard", "link", "constant", "examples"}
STEP = {"slug", "module", "shape", "title", "idea", "why", "learn"}
RETIRED = {"slug", "reason", "commit"}
FORMS = {"text": str, "utf8": str, "utf16": str, "bytes": str, "versions": list, "args": list}


class Bad(Exception):
    """A series file, or a program, that does not have the form: a finding on each line."""


@dataclass(frozen=True)
class Step:
    slug: str
    module: str | None  # None: the contract's own program
    shape: str  # "fn" | "abi"
    title: str
    idea: str
    why: str
    learn: str


@dataclass(frozen=True)
class Series:
    id: str
    version: str
    title: str
    short: str
    standard: str
    link: str
    constant: str
    steps_of: str | None
    steps: tuple[Step, ...]
    retired: tuple[dict[str, str], ...]
    examples: tuple[dict[str, Any], ...]

    @property
    def key(self) -> str:
        return f"{self.id}@{self.version}"


def camel(name: str) -> str:
    return "".join(part.capitalize() for part in name.split("_"))


def entry(op: str, version: str) -> str:
    """The registry module of a contract version."""
    return "Fvdep.Registry." + ".".join(map(camel, op.split("."))) + ".V" + version.replace(".", "_")


def number(version: str) -> tuple[int, ...]:
    return tuple(int(part) for part in version.split("."))


def fields(where: str, table: dict[str, Any], wanted: set[str], more: Iterable[str] = ()) -> None:
    if not wanted <= table.keys() or not table.keys() <= wanted | set(more):
        raise Bad(f"{where}: missing {sorted(wanted - table.keys())}, unknown {sorted(table.keys() - wanted - set(more))}")


def texts(where: str, table: dict[str, Any], names: Iterable[str]) -> None:
    for name in names:
        if not isinstance(table[name], str) or not table[name].strip():
            raise Bad(f"{where}: `{name}` is no text")


def steps(where: str, op: str, rows: list[dict[str, Any]]) -> tuple[Step, ...]:
    out: list[Step] = []
    home = "Steps." + ".".join(map(camel, op.split(".")))
    for n, row in enumerate(rows):
        at = f"{where} step {n + 1}"
        fields(at, row, STEP - {"module", "shape"} if n == 0 else STEP)
        texts(at, row, row.keys())
        step = Step(module=row.get("module"), shape=row.get("shape", "fn"),
                    **{k: row[k] for k in ("slug", "title", "idea", "why", "learn")})
        if n == 0 and step.slug != "contract":
            raise Bad(f"{at}: the first step is the contract's own program, `contract`")
        if step.module is not None:
            name = re.fullmatch(re.escape(home) + r"\.(?:V\d+_\d+_\d+\.)?([A-Z][A-Za-z0-9]*)", step.module)
            if name is None or step.slug != name[1].lower():
                raise Bad(f"{at}: {step.slug} names a program {home}.<Name> by its last name in small letters, "
                          f"not {step.module}")
        if step.shape not in ("fn", "abi"):
            raise Bad(f"{at}: a shape is fn or abi")
        out.append(step)
    if not out or len({s.slug for s in out}) != len(out):
        raise Bad(f"{where}: at least one step, each with a slug of its own")
    return tuple(out)


def examples(where: str, rows: list[dict[str, Any]]) -> tuple[dict[str, Any], ...]:
    for n, row in enumerate(rows):
        form = [k for k in row if k != "note"]
        if len(form) != 1 or form[0] not in FORMS or not isinstance(row[form[0]], FORMS[form[0]]) or \
                not isinstance(row.get("note"), str) or not row["note"].strip():
            raise Bad(f"{where} example {n + 1}: one input ({', '.join(FORMS)}) and a note")
    if not rows:
        raise Bad(f"{where}: no example")
    return tuple(rows)


def series(where: str, key: str, tables: dict[str, dict[str, Any]]) -> Series:
    """One series, its steps taken from the series that `steps_of` names."""
    table, (op, version) = tables[key], key.split("@")
    shared = table.get("steps_of")
    fields(where + key, table, SERIES | ({"steps"} if shared is None else {"steps_of"}),
           {"retired"} if shared is None else ())
    texts(where + key, table, SERIES - {"schema", "examples"})
    if table["schema"] != 1:
        raise Bad(f"{where}{key}: schema 1 is the only one")
    if shared is not None and ("steps" not in tables.get(shared, {}) or shared.split("@")[1] != version or
                               shared.split(".")[0] != op.split(".")[0]):
        raise Bad(f"{where}{key}: `steps_of` names a series of the same dependency and version that has steps, "
                  f"not {shared}")
    at = where + (shared or key)
    source = tables[shared or key]
    mine, retired = steps(at, (shared or key).split("@")[0], source["steps"]), source.get("retired", [])
    for row in retired:
        fields(f"{at} retired", row, RETIRED)
        texts(f"{at} retired", row, RETIRED)
    if {s.slug for s in mine} & {r["slug"] for r in retired}:
        raise Bad(f"{at}: a retired slug names a step again")
    return Series(id=op, version=version, steps_of=shared, steps=mine, retired=tuple(retired),
                  examples=examples(where + key, table["examples"]),
                  **{k: table[k] for k in ("title", "short", "standard", "link", "constant")})


def read(files: dict[str, str], where: str = "") -> tuple[list[Series], list[str]]:
    """The series of these files (<operation>@<version> -> text) in their order, and what is wrong with the others."""
    tables: dict[str, dict[str, Any]] = {}
    out: list[Series] = []
    wrong: list[str] = []
    for key, text in files.items():
        try:
            tables[key] = tomllib.loads(text)
        except tomllib.TOMLDecodeError as bad:
            wrong.append(f"{where}{key}: {bad}")
    for key in tables:
        try:
            out.append(series(where, key, tables))
        except Bad as bad:
            wrong.append(str(bad))
    return out, list(dict.fromkeys(wrong))


def load(past: bool = False) -> list[Series]:
    """The series of this tree: one per contract version with a statement, over the programs that are there. With
    `past`, also against the last commits."""
    found = {p: p.relative_to(HERE / "series").as_posix() for p in (HERE / "series").rglob("*") if p.is_file()}
    strange = sorted(at for at in found.values() if not re.fullmatch(r"[^/]+/\d+\.\d+\.\d+\.toml", at))
    paths = sorted((p for p, at in found.items() if at not in strange), key=lambda p: (p.parent.name, number(p.stem)))
    files = {f"{p.parent.name}@{p.stem}": p.read_text(encoding="utf-8") for p in paths}
    out, wrong = read(files)
    wrong += [f"series/{at}: no <operation>/<version>.toml" for at in strange]
    record = json.loads((HERE / "records/statements.json").read_text(encoding="utf-8"))
    wanted = {f"{o['id']}@{o['version']}" for o in record["operations"]}
    wrong += [f"{key}: a contract version without a series" for key in sorted(wanted - files.keys())]
    wrong += [f"{key}: a series without a contract version" for key in sorted(files.keys() - wanted)]
    named = "\n".join(files.values())
    programs = {".".join(p.relative_to(HERE).with_suffix("").parts) for p in (HERE / "Steps").rglob("*.lean")}
    wrong += [f"{module}: a program that no series names" for module in sorted(programs) if f'"{module}"' not in named]
    wrong += [f"{module}: a series names it, no file has it" for module in
              sorted({s.module for one in out for s in one.steps if s.module} - programs)]
    for one in out:
        if one.key not in wanted:
            continue
        rests = {p.removesuffix(".lean").replace("/", ".") for p in closure(entry(one.id, one.version))}
        for step in one.steps:
            if step.module in programs and (more := imported(HERE, step.module) - rests):
                wrong.append(f"{one.key}/{step.slug} imports {', '.join(sorted(more))}: a program rests on its "
                             "contract's own modules alone")
    if past and not wrong:
        wrong = history(out)
    if wrong:
        raise Bad("\n".join(wrong))
    return out


def addresses(all_: list[Series]) -> dict[str, tuple[str, str]]:
    return {f"{one.key}/{s.slug}": (one.constant, s.shape) for one in all_ for s in one.steps}


def history(now: list[Series]) -> list[str]:
    """What the last commits (HEAD + its parents) have and this tree lost: a step's address stays, or is retired."""
    def git(*args: str) -> str:
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, timeout=60, check=True).stdout

    if git("rev-parse", "--is-shallow-repository").strip() != "false":
        raise Bad("shallow repository: the parents' series are not there")
    here, out = addresses(now), []
    retired = {f"{one.key}/{r['slug']}" for one in now for r in one.retired}
    for rev in git("rev-parse", "HEAD", "HEAD^@").split():
        names = [n for n in git("ls-tree", "-r", "--name-only", rev, "--", "steps/series").splitlines() if n.endswith(".toml")]
        files = {"@".join(n.removesuffix(".toml").split("/")[-2:]): git("show", f"{rev}:{n}") for n in names}
        before, broken = read(files, f"{rev[:12]} ")
        out += broken
        for key, bound in addresses(before).items():
            if key not in retired and here.get(key) != bound:
                out.append(f"{key}: {rev[:12]} has it as {bound}, this tree as {here.get(key)}: keep it or retire it")
        out += [f"{one.key}/{r['slug']}: no longer retired" for one in before for r in one.retired
                if f"{one.key}/{r['slug']}" not in retired]
    return out


def imported(root: Path, module: str) -> set[str]:
    text = (root / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
    return set(re.findall(r"^import (\S+)$", text, re.MULTILINE))


def walk(root: Path, module: str, ours: Callable[[str], bool]) -> list[str]:
    """`module` and what it imports among `ours`, each one before those that need it."""
    out: list[str] = []

    def visit(name: str) -> None:
        for found in sorted(imported(root, name)):
            if ours(found) and found not in out:
                visit(found)
        if name not in out:
            out.append(name)

    visit(module)
    return out


def mine(module: str) -> list[str]:
    """The modules of this package that `module` needs, itself included."""
    return walk(HERE, module, lambda m: m.split(".")[0] in ("Steps", "StepsProof"))


def closure(module: str) -> list[str]:
    """The library files behind a registry entry: what its digests cover."""
    return [m.replace(".", "/") + ".lean" for m in walk(ROOT, module, lambda m: m.split(".")[0] == "Fvdep")]


def digest(domain: str, files: dict[str, bytes]) -> str:
    """The digest of a receipt over a set of files (docs/contracts/U3-codecs.md H3): domain, number, then path and
    bytes of each file in the order of the paths, each with its length before it."""
    def sized(data: bytes) -> bytes:
        return len(data).to_bytes(8, "big") + data

    body = b"".join(sized(p.encode()) + sized(files[p]) for p in sorted(files, key=str.encode))
    return hashlib.sha256(sized(domain.encode()) + len(files).to_bytes(8, "big") + body).hexdigest()


if __name__ == "__main__":
    try:
        every = load(past=True)
    except Bad as found:
        raise SystemExit("\n".join(f"FAIL series: {line}" for line in str(found).splitlines())) from None
    print(f"series: {len(every)} series, {len(addresses(every))} steps")
