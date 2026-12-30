"""What a reader or a consumer can see at the contract boundary (U14)."""

import json
import re
import tomllib
from collections.abc import Iterator
from pathlib import Path

from tests.statements import reference
from tests.statements.support import (
    NEW, OLD, OPS, RECORDS, ROOT, STEPS, Context, case, current, index, lean, module, must, name, read, run,
)

# Frozen public 1.0.0 identities (index.json before the addition of 1.1.0; U14 V2).
PUBLISHED = {
    "base64.decode": "0d09b4bdc7a592157494660231ca8df282946157620df28cecec3054ffd6404b",
    "base64.decode_url": "e821cf008179a3696a42180210dc8d73f1af6ab7063041cffddb4d12db17a4f8",
    "base64.encode": "75144cbdf806370c3cf25e7d6d9e3bd0f293613ba10f7483580c7c4ac0d597e4",
    "base64.encode_url": "ff8f521560e63e2793b717c3adbb81404d020183c28a0b75bd00c738c3518d05",
    "regexp.escape": "7f7c1841775ba6d355728b8c1cad606f245a6120e00a3cff4fc4134cf21cb189",
    "semver.compare": "80a5286c83d4437a6f1095867ab795ecbccc7ea532cfe8aeaa298691935eaf4b",
    "semver.parse": "34c944f85fe69cadfa1c94826a62e1265f879715d24f1d51de9b369c07560f4e",
}


def obligations(op: str) -> set[str]:
    return {"oneResult", "oneResultBytes"} if op.startswith("base64.") else {"oneResult"}


@case("form.versions")
def versions(ctx: Context) -> None:
    rows = index()
    for op in OPS:
        old = rows[f"{op}@{OLD}"]
        assert old["digest"] == PUBLISHED[op], f"{op}: published identity changed"
        assert old["obligations"] and all(o["status"] == "proven" for o in old["obligations"]), old
    for ref, row in current().items():
        laws = row["obligations"]
        assert "oneResult" in {o["name"] for o in laws}, ref
        assert all(o["status"] == "proven" for o in laws), ref
        if row["id"] in OPS and row["version"] == NEW:
            assert row["compat"]["version"] == OLD and row["compat"]["status"] == "proven", ref
            assert sorted(o["name"] for o in laws) == sorted(obligations(row["id"])), ref


# Only declarations + their order here. U14 F6 compares compiled terms; comments cannot stand in for code.
COMMENTS = re.compile(r'"(?:[^"\\]|\\.)*"|--[^\n]*|/-[\s\S]*?-/')
DECL = re.compile(r"(?m)^[ \t]*(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                  r"(?:def|abbrev)\s+([\w.'.!?]+)\b")
HEAD = re.compile(r"/-!\s*##\s+The simplest program\b")


def clean(text: str) -> str:
    return COMMENTS.sub(lambda m: m[0] if m[0].startswith('"') else re.sub(r"[^\n]", " ", m[0]), text)


def imports(path: Path) -> list[str]:
    return re.findall(r"(?m)^[ \t]*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)", clean(read(path)))


def docs(text: str, ref: str) -> str:
    intro = re.match(r"\s*(?:(?:module|prelude|(?:public )?import [^\n]+)\s+)*(/-.*?-/)", text, re.S)
    assert intro and ref in intro[1] and "Correct" in intro[1], f"{ref}: opening doc lacks identity or statement"
    return intro[1]


@case("form.statement-first")
def statement_first(ctx: Context) -> None:
    rows = {(op, NEW) for op in OPS} | {(e["id"], e["version"]) for e in index().values()
                                       if e["id"] not in OPS or e["version"] != OLD}
    for op, version in sorted(rows):
        ref = f"{op}@{version}"
        text = read(lean(module(op, version)))
        doc = docs(text, ref)
        if op in OPS:
            standard = {"base64": r"RFC\s*4648", "semver": r"2\.0\.0", "regexp": r"ECMA-?262"}
            assert re.search(standard[op.split(".")[0]], doc, re.I), f"{ref}: missing standard"
        headings = list(HEAD.finditer(text))
        assert len(headings) == 1, f"{ref}: expected one simplest-program heading"
        heading = headings[0].start()
        positions = {m[1].split(".")[-1]: m.start() for m in DECL.finditer(clean(text))}
        assert "Correct" in positions and "oneResult" in positions, f"{ref}: statement or obligation absent"
        with_bytes = "oneResultBytes" in positions
        if op in OPS and version == NEW:
            assert with_bytes == op.startswith("base64."), f"{ref}: byte form"
        assert ("CorrectBytes" in positions) == with_bytes, f"{ref}: byte statement/obligation disagree"
        assert positions["Correct"] < heading < positions[name(op)] < positions["oneResult"], ref
        if with_bytes:
            assert positions["CorrectBytes"] < heading < positions[name(op)] < positions["oneResultBytes"], ref


@case("form.only-result")
def only_result(ctx: Context) -> None:
    # Check the type of each public obligation independently of the form checker.
    headers = ["import Fvdep.Abi.V1_0_0"]
    claims = []
    for op in OPS:
        mod = module(op, NEW)
        must(lean(mod))
        headers.append(f"import {mod}")
        spec = f"{mod}.{name(op)}"
        for law in sorted(obligations(op)):
            relation, expected = f"{mod}.Correct", spec
            if law.endswith("Bytes"):
                shape = "encoder" if op.startswith("base64.encode") else "decoder"
                relation += "Bytes"
                expected = f"Fvdep.Abi.V1_0_0.{shape} {spec}"
            claims.append(f"example : {mod}.{law} = (∀ f, {relation} f ↔ f = {expected}) := rfl")
    run("lake", "env", "lean", "--stdin", data=("\n".join(headers + claims) + "\n").encode())


@case("form.needs")
def needs(ctx: Context) -> None:
    files = sorted((STEPS / "Statements").rglob("*.lean"))
    assert files, "no statement-change proofs in steps/Statements"
    assert any("changed%" in clean(read(p)) for p in files), "no changed forms with witnesses"
    tool = must(STEPS / ".lake/build/bin/statements")
    expected = f"statements: {len(current())} contract versions"
    assert run(tool, "check", cwd=STEPS).decode().strip() == expected, expected


@case("form.export")
def export(ctx: Context) -> None:
    path = must(RECORDS / "statements.json")
    exported = run(must(STEPS / ".lake/build/bin/statements"), "export", cwd=STEPS)
    assert exported == path.read_bytes(), "statements.json differs from statements export"
    assert json.loads(exported), "empty statement export"


def sentences() -> Iterator[tuple[str, dict]]:
    def collect(table: dict, path: str) -> Iterator[tuple[str, dict]]:
        if "sentence" in table or "lead" in table:
            assert set(table) == {"lead", "sentence"} and table["sentence"], f"{path}: lead + sentences"
            for piece in table["sentence"]:
                assert set(piece) == {"lean", "says"} and all(v.strip() for v in piece.values()), path
            yield path, table
        else:
            for key, value in table.items():
                yield from collect(value, f"{path}.{key}")

    paths = sorted((STEPS / "sentences").rglob("*.toml"))
    assert paths, "no steps/sentences/*.toml"
    for path in paths:
        table = tomllib.loads(read(path))
        assert table.pop("schema") == 1 and table, f"schema or content of {path.name}"
        yield from collect(table, path.stem)


def normalized(text: str) -> str:
    return " ".join(text.split())


def definitions(path: Path) -> Iterator[tuple[str, str]]:
    text = clean(read(path))
    # F4's written declarations, not references, docs or proof terms.
    stop = re.compile(r"(?m)^(?:@\[|end\b|namespace\b|section\b|open\b|variable\b|instance\b|"
                      r"structure\b|inductive\b|theorem\b|set_option\b)")
    declarations = list(DECL.finditer(text))
    for i, decl in enumerate(declarations):
        end = declarations[i + 1].start() if i + 1 < len(declarations) else len(text)
        whole = stop.split(text[decl.end():end], maxsplit=1)[0]
        body = re.search(r":=|\n\s*(?=\|)", whole)  # a definition by cases has no `:=`: its body = the cases
        if body:
            yield decl[1].split(".")[-1], normalized(whole[body.end():])


@case("form.sentences")
def pieces(ctx: Context) -> None:
    tables = list(sentences())
    todo = [lean(module(e["id"], e["version"])) for e in current().values()]
    visited: set[Path] = set()
    bodies: set[tuple[str, str]] = set()
    required: set[tuple[str, str]] = set()
    while todo:
        path = todo.pop()
        if path in visited:
            continue
        visited.add(path)
        for ident, body in definitions(path):
            bodies.add((ident, body))
            if ident in {"Correct", "CorrectBytes"}:
                required.add((ident, body))
        todo.extend(lean(m) for m in imports(path) if m.startswith("Fvdep."))
    assert required, "no statements to explain"
    for key, table in tables:
        pieces = [p["lean"] for p in table["sentence"]]
        choices = {(key.split(".")[-1], normalized(sep.join(pieces))) for sep in ("", " ")}
        assert choices & bodies, f"{key}: pieces do not reconstruct a definition"
        required -= choices
    assert not required, f"missing statement sentences: {min(required)}"


@case("consumer.show")
def show(ctx: Context) -> None:
    client = ctx.client
    rows = index()
    for op in OPS:
        for version in (NEW, OLD):
            ref = f"{op}@{version}"
            text = client.cli("show", ref).decode().splitlines()
            assert text[0] == ref, text[:1]
            expected = (obligations(op) if version == NEW else
                        {o["name"] for o in rows[ref]["obligations"]})
            assert expected and sorted(s for s in text if s.startswith("obligation ")) == sorted(
                f"obligation {n}: proven" for n in expected), text
            if version == NEW:
                assert f"compat: equals {OLD} (proven)" in text, text
        latest = max((r["version"] for r in rows.values() if r["id"] == op),
                     key=lambda v: tuple(map(int, v.split("."))))
        assert client.result("show", op)["operation"] == rows[f"{op}@{latest}"], op
        assert f"{op}@{latest}" in client.cli("brief", op).decode().splitlines(), op


def proven(row: dict, op: str, version: str) -> dict:
    assert (row["module"], row["version"], row["evidence"], row["verdict"], row["policy_met"]) == (
        op, version, "proof", "proven", True), row
    receipt = row["receipt"]
    assert receipt["evidence"] == "proof" and receipt["policy"] == "required", row
    assert (receipt["request"]["module"], receipt["request"]["version"]) == (op, version), row
    return receipt


@case("consumer.upgrade")
def upgrade(ctx: Context) -> None:
    client = ctx.client
    ops = {"semver.compare": "fn", "base64.encode": "abi"}
    entries = {op: {"version": OLD, "shape": shape, "impl_modules": ["Impl"], "proof_modules": ["Proof"],
                    "impl": f"Impl.{name(op)}", "proof": f"Proof.{name(op)}"} for op, shape in ops.items()}
    root = client.project("carry", entries)
    headers = ["import Fvdep.Abi.V1_0_0"]
    impl, proof = [], ["import Impl"]
    for op, shape in ops.items():
        mod = module(op, OLD)
        headers.append(f"import {mod}")
        term = f"{mod}.{name(op)}"
        if shape == "abi":
            term = f"Fvdep.Abi.V1_0_0.encoder {term}"
        impl.append(f"def Impl.{name(op)} := {term}")
        proof.append(f"theorem Proof.{name(op)} : Impl.{name(op)} = {term} := rfl")
    (root / "Impl.lean").write_text("\n".join(headers + impl) + "\n")
    (root / "Proof.lean").write_text("\n".join(proof) + "\n")
    sources = {p: p.read_bytes() for p in root.glob("*.lean")}
    before = client.result("lock", cwd=root)
    assert {r["module"] for r in before["modules"]} == ops.keys(), before
    for r in before["modules"]:
        proven(r, r["module"], OLD)
    files = {p: p.read_bytes() for p in root.glob("fvdep.*")}
    ahead = client.cli("outdated", cwd=root).decode().splitlines()
    for op in ops:
        assert f"{op}  {OLD} → {NEW}  same behaviour (proven)" in ahead, ahead
    status = client.result("status", cwd=root)
    assert {r["module"] for r in status["modules"] if r["delivered"] and r["version"] == OLD} == ops.keys(), status
    assert all(p.read_bytes() == b for p, b in files.items()), "reading a 1.0.0 project changed it"
    upgraded = client.result("upgrade", *ops, cwd=root)
    assert {r["module"] for r in upgraded["modules"]} == ops.keys(), upgraded
    for r in upgraded["modules"]:
        op = r["module"]
        receipt = proven(r, op, NEW)
        assert receipt["request"]["shape"] == ops[op], receipt
    assert all(p.read_bytes() == b for p, b in sources.items()), "upgrade changed consumer sources"
    manifest = tomllib.loads(read(root / "fvdep.toml"))
    for op in ops:
        item = manifest["modules"][op]
        assert (item["proof_for"], item["version"]) == (OLD, NEW), item
    status = client.result("status", cwd=root)
    assert {r["module"] for r in status["modules"] if r["delivered"] and r["version"] == NEW} == ops.keys(), status


def differential(ctx: Context, op: str, version: str, args: list[list]) -> None:
    batch = b"".join((json.dumps({"op": name(op), "args": a}, ensure_ascii=False) + "\n").encode() for a in args)
    replies = ctx.client.cli("oracle", f"{op}@{version}", data=batch).split(b"\n")
    assert replies.pop() == b"" and len(args) == len(replies), f"{op}@{version}: batch size"
    for a, line in zip(args, replies, strict=True):
        endpoint = f"{op}@{version} {str(a)[:250]}"
        expected, got = reference.answer(op, a), json.loads(line)
        if expected is None:
            assert set(got) == {"err"} and isinstance(got["err"], str), f"{endpoint}: expected refusal, got {got}"
        else:
            assert got == {"ok": expected}, f"{endpoint}: expected {expected!r}, got {got}"


def oracle_case(op: str) -> None:
    @case(f"consumer.oracle.{op}")
    def oracle(ctx: Context) -> None:
        vectors = reference.generated(op, ctx.rng)
        for version in (NEW, OLD):
            differential(ctx, op, version, vectors)


for operation in OPS:
    oracle_case(operation)


@case("consumer.oracle.regexp.escape-units")
def escape_units(ctx: Context) -> None:
    """2.0.0 is about strings of code units: every arrangement of halves, and every text of the cases above."""
    differential(ctx, "regexp.escape", "2.0.0", reference.generated("regexp.escape units", ctx.rng))


@case("growth.instructions")
def growth(ctx: Context) -> None:
    text = read(ROOT / "docs/growth.md")
    for phrase in ("statements check", "page.py", "--check", "series", "sentence"):
        assert phrase in text, f"docs/growth.md: new-contract instructions lack {phrase!r}"
