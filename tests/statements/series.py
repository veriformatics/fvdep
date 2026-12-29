"""A version's programs, a reader's copy and the receipts (U15)."""

import re
import shutil
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

from tests.statements import reference
from tests.statements.contracts import clean, differential, imports, proven
from tests.statements.support import (
    NEW, OPS, RECORDS, ROOT, STEPS, Context, case, current, document, lean, module, must, name, read, run,
)

LADDERS = {
    "base64.encode": "contract groups arrays reserve words inplace table tasks",
    "base64.decode": "contract groups table arrays reserve unchecked words inplace tasks",
    "semver.compare": "contract fields", "semver.parse": "contract rules onepass fused",
    "regexp.escape": "contract common table onepass",
}
DIGESTS = {"spec_closure", "impl_sources", "proof_sources", "phase1_export", "solution_export"}
REQUEST = {"module", "version", "shape", "impl", "proof"}


def all_series() -> dict[str, dict]:
    files = sorted((STEPS / "series").glob("*/*.toml"))
    assert files, "no steps/series/<id>/<version>.toml"
    tables = {f"{p.parent.name}@{p.stem}": tomllib.loads(read(p)) for p in files}
    assert all(t.pop("schema") == 1 for t in tables.values()), "a series of another schema"
    return tables


def receipts() -> dict[str, dict]:
    """R1's rows, the record's one verification profile beside each."""
    record = document(RECORDS / "proven.json")
    assert record.keys() == {"schema", "profile", "steps"} and record["schema"] == 1, record.keys()
    return {key: {**row, "verification_profile": record["profile"]} for key, row in record["steps"].items()}


@dataclass(frozen=True)
class Step:
    ref: str
    series: dict
    info: dict

    @property
    def op(self) -> str:
        return self.ref.partition("@")[0]

    @property
    def version(self) -> str:
        return self.ref.partition("@")[2]

    @property
    def slug(self) -> str:
        return self.info["slug"]

    @property
    def key(self) -> str:
        return f"{self.ref}/{self.slug}"

    @property
    def mod(self) -> str:
        if self.slug == "contract":
            return module(self.op, self.version)
        path = self.info["module"].removesuffix(".lean").replace("/", ".")
        return "Steps." + path.removeprefix("Steps.")

    @property
    def program(self) -> Path:
        return lean(self.mod, ROOT if self.slug == "contract" else STEPS)

    @property
    def proof_module(self) -> str:
        return "StepsProof." + self.mod.removeprefix("Steps.")

    @property
    def proof(self) -> Path:
        return lean(self.proof_module, STEPS)


def steps() -> dict[str, list[Step]]:
    series = all_series()
    result = {}
    for ref, spec in series.items():
        op, version = ref.split("@")
        owner = spec
        if "steps_of" in spec:
            # S2: the URL-safe operations use the other alphabet's programs, not its constant.
            base = op.removesuffix("_url")
            assert op != base and base in spec["steps_of"], f"{ref}: steps_of {spec['steps_of']}"
            owner = series[f"{base}@{version}"]
        result[ref] = [Step(ref, spec, item) for item in owner["steps"]]
    return result


@case("series.path")
def path(ctx: Context) -> None:
    data, registry = steps(), current()
    assert data.keys() == registry.keys(), f"series vs contracts: {data.keys() ^ registry.keys()}"
    for ref, items in data.items():
        assert items, f"{ref}: no simplest program"
        first, *others = items
        meta = first.series
        common = {"title", "short", "standard", "link", "constant", "examples"}
        assert set(meta) - common - {"retired"} in ({"steps"}, {"steps_of"}) and common <= meta.keys(), ref
        assert all(meta[k].strip() for k in common - {"examples"}), f"{ref}: empty text"
        assert first.slug == "contract" and "module" not in first.info, ref
        assert first.program == must(lean(module(first.op, first.version))), ref
        slugs = [s.slug for s in items]
        assert len(set(slugs)) == len(items), f"{ref}: repeated slug"
        if first.op in OPS and first.version == NEW:
            # L: retain the named intermediate ideas. A new idea or order needs no new version.
            required = set(LADDERS[first.op.removesuffix("_url")].split())
            assert required <= set(slugs), f"{ref}: missing {required - set(slugs)}"
        for step in items:
            fields = {"slug", "title", "idea", "why", "learn"}
            if step.slug != "contract":
                fields |= {"module", "shape"}
            assert set(step.info) == fields and all(v.strip() for v in step.info.values()), step.key
            text = " ".join(step.info[k] for k in ("idea", "why", "learn"))
            assert not re.search(r"\bfastest\b|\d\s*(?:ns|[µμ]s|ms)\b", text, re.I), (step.key, text)
        for step in others:
            assert re.fullmatch(r"[a-z0-9-]+", step.slug), step.key
            assert step.slug.replace("-", "") == step.program.stem.lower(), step.key
            assert step.info["shape"] in {"abi", "fn"}, step.key
            if step.info["shape"] == "abi":
                assert any(o["name"] == "oneResultBytes" for o in registry[ref]["obligations"]), step.key


@case("series.self-contained")
def standalone(ctx: Context) -> None:
    used = set()
    for items in steps().values():
        for step in items[1:]:
            program = must(step.program)
            used.add(program)
            assert all(m.startswith("Fvdep.") for m in imports(program)), f"{step.key}: non-library import"
            ident = step.series["constant"].split(".")[-1]
            if step.op in OPS:
                assert ident == name(step.op), f"{step.key}: wrong constant {ident}"
            target = rf"\b(?:[\w.]+\.)?{re.escape(ident)}\b"
            assert re.search(r"\bdef\s+" + target, clean(read(program))), f"{step.key}: missing program"
            assert re.search(r"\btheorem\s+" + target, clean(read(step.proof))), f"{step.key}: missing proof"
    actual = set((STEPS / "Steps").rglob("*.lean"))
    assert used == actual, f"unlisted step modules: {actual - used}"
    for pkg in ("Fvdep", "FvdepProofs", "FvdepPreview"):
        for path in [ROOT / f"{pkg}.lean", *(ROOT / pkg).rglob("*.lean")]:
            assert not any(m.split(".")[0] in {"Steps", "StepsProof", "Statements"} for m in imports(path)), path


@case("series.examples")
def examples(ctx: Context) -> None:
    for ref, meta in all_series().items():
        op, version = ref.split("@")
        examples = meta["examples"]
        assert examples, f"{ref}: no examples"
        for ex in examples:
            assert len(set(ex) - {"note"}) == 1 and ex["note"].strip(), ref  # S8: one input, its member = its form
        if op in OPS:
            inputs = [reference.example_args(e) for e in examples]
            results = [reference.answer(op, args) for args in inputs]
            assert any(x is not None for x in results), f"{ref}: no accepted example"
            if op.startswith("base64.decode") or op == "semver.parse":
                assert None in results, f"{ref}: no refused example"
            differential(ctx, op, version, inputs)


def digest(s: str) -> bool:
    return bool(re.fullmatch("[0-9a-f]{64}", s))


@case("records.proven")
def records(ctx: Context) -> None:
    rows = receipts()
    items = {step.key: step for group in steps().values() for step in group}
    assert rows.keys() == items.keys(), f"proven vs series: {rows.keys() ^ items.keys()}"
    closures: dict[str, str] = {}
    for key, step in items.items():
        row = rows[key]
        assert set(row) == {"request", "digests", "verification_profile"} and row["verification_profile"], key
        request, hashes = row["request"], row["digests"]
        assert set(request) == REQUEST and request["impl"] and request["proof"], key
        assert (request["module"], request["version"]) == (step.op, step.version), key
        assert request["shape"] in {"fn", "abi"} and set(hashes) == DIGESTS, key
        assert all(digest(h) for h in hashes.values()), key
        # U8 C3: index and receipt use different domain tags over the same files.
        assert closures.setdefault(step.ref, hashes["spec_closure"]) == hashes["spec_closure"], key
        if step.slug != "contract":
            assert request["shape"] == step.info["shape"], key
            for field in ("impl", "proof"):
                assert request[field].split(".")[-1] == step.series["constant"].split(".")[-1], (key, field)


@case("records.remake")
def remake(ctx: Context) -> None:
    # R1, R2, R4 + G1: one project per row, including the rfl wrapper of the contract.
    script = must(STEPS / "record.py")
    before = {p: must(p).read_bytes() for p in (RECORDS / "proven.json", RECORDS / "examples.json")}
    run("bash", "tools/pidns-check.sh")
    run(sys.executable, "-I", script)
    assert all(p.read_bytes() == raw for p, raw in before.items()), "record.py changed a record"


def copy_program(ctx: Context, step: Step, row: dict) -> Path:
    # The proof may need auxiliary modules. Only the one reader-copied program enters phase 1.
    files = {step.mod: step.program}
    pending = [step.proof_module]
    while pending:
        mod = pending.pop()
        if mod in files:
            continue
        files[mod] = must(lean(mod, STEPS))
        pending.extend(m for m in imports(files[mod]) if m.startswith(("Steps.", "StepsProof.")))
    request = row["request"]
    entry = {"version": step.version, "shape": step.info["shape"], "impl_modules": [step.mod],
             "proof_modules": sorted(files.keys() - {step.mod}), "impl": request["impl"], "proof": request["proof"]}
    project = ctx.client.project(f"copy-{ctx.tmp.name}-{step.op}", {step.op: entry})
    for mod, src in files.items():
        target = lean(mod, project)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, target)
    return project


def sample_case(op: str) -> None:
    @case(f"copy.{op}")
    def copy(ctx: Context) -> None:
        ref = f"{op}@{NEW}"
        items = steps()[ref]
        step = ctx.rng.choice(items[1:])
        row = receipts()[step.key]
        project = copy_program(ctx, step, row)
        result = ctx.client.result("check", cwd=project)
        assert len(result["modules"]) == 1 and not result["wrote"], step.key
        receipt = proven(result["modules"][0], op, NEW)
        for field, keys in (("request", REQUEST), ("digests", DIGESTS)):
            got = {k: receipt[field][k] for k in keys}
            assert got == row[field], f"{step.key}: copied {field} vs record: {got} vs {row[field]}"
        assert receipt["verification_profile"] == row["verification_profile"], step.key


for operation in OPS:
    sample_case(operation)


@case("copy.wrong-program")
def wrong_program(ctx: Context) -> None:
    step = ctx.rng.choice(steps()[f"base64.encode@{NEW}"][1:])
    row = receipts()[step.key]
    project = copy_program(ctx, step, row)
    # The replacement compiles to the right type, but ignores its input. Use a closed proof
    # attempt that has no dependencies on helpers private to the original program.
    mod = module(step.op, NEW)
    impl = row["request"]["impl"]
    theorem = row["request"]["proof"]
    expected = f"{mod}.encode"
    bad = "fun (_ : List UInt8) => ([] : List Char)"
    if step.info["shape"] == "abi":
        expected = f"Fvdep.Abi.V1_0_0.encoder {expected}"
        bad = "fun (_ : ByteArray) => ByteArray.empty"
    header = f"import {mod}\nimport Fvdep.Abi.V1_0_0\n\ndef {impl} := "
    lean(step.proof_module, project).write_text(
        f"import {step.mod}\n\ntheorem {theorem} : {impl} = {expected} := rfl\n")
    source = lean(step.mod, project)
    source.write_text(header + expected + "\n")
    control = ctx.client.result("check", cwd=project)
    proven(control["modules"][0], step.op, step.version)
    source.write_text(header + bad + "\n")
    result = ctx.client.result("check", cwd=project, rc=1)
    entry, = result["modules"]
    assert entry["verdict"] == "not_proven" and not entry["policy_met"] and not entry["receipt"], entry
    assert not result["wrote"] and not (project / "fvdep.lock").exists(), step.key
