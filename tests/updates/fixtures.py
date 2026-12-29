"""Local library fixtures. Hand-written feeds label metadata tests; proof cases use built registries."""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import tomllib
from pathlib import Path
from typing import Any

from baseline import first_versions

from .harness import ROOT, Context, canon, clone, put_json, read_json

OP = "base64.encode"
OTHER = "base64.decode"
PROFILE = "npm:base64-js@1.5.1"
V0 = "1.0.0"
BASE = "Fvdep.Base64.Encode.V1_0_0"
FEED = "lifecycle-v1.json"
OLD_TOOLCHAIN = "leanprover/lean4:v4.34.0"  # migration simulations only: never replayed
CONSUMERS = ROOT / "tests/acceptance/fixtures/consumers"
# Siblings 1.1.0 + 1.2.0, 1.10.0 descends from 1.1.0. Open/trusts/unrenderable/missing locators.
VARIANTS = (
    ("1.1.0", V0, "proven"), ("1.2.0", V0, "proven"),
    ("1.3.0", V0, "open"), ("1.4.0", V0, "trusts"),
    ("1.5.0", V0, "quoted"), ("1.6.0", V0, "missing"),
    ("1.10.0", "1.1.0", "proven"), ("2.0.0", None, "different"),
)


def vkey(version: str) -> tuple[int, ...]:
    return tuple(map(int, version.split(".")))


def suffix(version: str) -> str:
    return "V" + version.replace(".", "_")


def proof_registry(version: str) -> str:
    return f"FvdepProofs.Registry.Base64.Encode.{suffix(version)}"


def locator(version: str) -> str:
    return f"{proof_registry(version)}.compatible"


def source_spec(version: str) -> str:
    return f"Fvdep.Base64.Encode.{suffix(version)}"


def operation(version: str = V0, id: str = OP, parent: str | None = None,
              status: str = "proven", theorem: str | None = None) -> dict[str, Any]:
    return {"id": id, "version": version, "compat": None if parent is None else {
        "version": parent, "status": status, "theorem": theorem}}


def notice(version: str = V0, *, id: str = OP, reason: str = "superseded contract", replacement: str | None = None) -> dict[str, Any]:
    return {"id": id, "version": version, "reason": reason, "replacement": replacement}


def removed(row: dict[str, Any], commit: str, toolchain: str, *, kind: str = "operation") -> dict[str, Any]:
    return {"id": row["id"], "version": row["version"], "kind": kind, "digest": row["digest"],
            "last_commit": commit, "toolchain": toolchain}


def document(operations: list[dict[str, Any]] | None = None, *, notices: list[dict[str, Any]] | None = None,
             profiles: list[dict[str, Any]] | None = None, removed_rows: list[dict[str, Any]] | None = None,
             toolchain: str | None = None) -> dict[str, Any]:
    return {"schema": 1, "toolchain": toolchain or (ROOT / "lean-toolchain").read_text().strip(),
            "operations": sorted(operations if operations is not None else [operation()], key=lambda o: (o["id"], vkey(o["version"]))),
            "notices": notices or [], "profiles": sorted(profiles or [], key=lambda p: (p["id"], vkey(p["version"]))),
            "removed": [{k: v for k, v in r.items() if k != "digest"} for r in removed_rows or []]}


def variant_locators() -> dict[tuple[str, str], str | None]:
    return {(OP, version): (locator(version) if form in {"proven", "open", "trusts"} else None)
            for version, parent, form in VARIANTS if parent is not None}


def projection(index: dict[str, Any], locators: dict[tuple[str, str], str | None] | None = None) -> dict[str, Any]:
    # A2 independent field projection; no CLI feed output used to derive expected bytes.
    operations = []
    for row in index["operations"]:
        compat = row["compat"]
        edge = None if compat is None else {"version": compat["version"], "status": compat["status"],
                                          "theorem": (locators or {}).get((row["id"], row["version"]))}
        operations.append({"id": row["id"], "version": row["version"], "compat": edge})
    return {"schema": 1, "toolchain": index["toolchain"], "notices": clone(index["notices"]), "operations": operations,
            "profiles": [{k: row[k] for k in ("area", "id", "version")} for row in index.get("profiles", [])],
            "removed": [{k: v for k, v in row.items() if k != "digest"} for row in index["removed"]]}


def from_index(index: dict[str, Any], id: str, version: str = V0, *, kind: str = "operations") -> dict[str, Any]:
    rows = [row for row in index[kind] if (row["id"], row["version"]) == (id, version)]
    assert len(rows) == 1, (id, version, kind)
    return rows[0]


def copy_library(path: Path) -> None:
    path.mkdir(parents=True, exist_ok=True)
    for name in ("Fvdep", "FvdepProofs", "FvdepPreview"):
        shutil.copytree(ROOT / name, path / name)
    for name in ("Fvdep.lean", "FvdepProofs.lean", "FvdepPreview.lean", "lean-toolchain", "lakefile.lean", "index.json"):
        shutil.copy2(ROOT / name, path / name)
    first_versions(path)


def library(ctx: Context, *, feed: bool = True, versions: bool = False) -> tuple[Path, str]:
    target = ctx.path("library")
    if versions:
        assert ctx.variants is not None, "versioned library setup not requested"
        shutil.copytree(ctx.variants, target, ignore=shutil.ignore_patterns(".lake"))
        pin = ctx.git(target, "rev-parse", "HEAD")
    else:
        copy_library(target)
        if feed:
            put_json(target / FEED, projection(read_json(target / "index.json")))
        ctx.init_git(target)
        pin = ctx.commit(target, "launch fixture")
    ctx.source(target)
    return target, pin


def feed_library(ctx: Context, value: dict[str, Any] | bytes | None = None) -> tuple[Path, str]:
    # F1 requires no code root. Metadata-only fixture, not an admitted library.
    target = ctx.path("feed")
    ctx.init_git(target)
    if value is not None:
        (target / FEED).write_bytes(value if isinstance(value, bytes) else canon(value))
    pin = ctx.commit(target, "feed-only fixture")
    ctx.source(target)
    return target, pin


def head(ctx: Context, root: Path, value: dict[str, Any] | bytes, *, message: str = "update feed") -> str:
    if isinstance(value, bytes):
        (root / FEED).write_bytes(value)
    else:
        put_json(root / FEED, value)
    return ctx.commit(root, message)


def pin_index(ctx: Context, root: Path, value: dict[str, Any], *, feed: bool = True) -> str:
    # Hand-written index metadata for data-only reads and migration simulation.
    put_json(root / "index.json", value)
    if feed:
        put_json(root / FEED, projection(value, variant_locators()))
    return ctx.commit(root, "index metadata fixture")


def append_notice_source(root: Path, notices: list[dict[str, Any]]) -> None:
    def lean_value(n: dict[str, Any]) -> str:
        replacement = "none" if n["replacement"] is None else "some " + json.dumps(n["replacement"])
        return (f'{{ id := {json.dumps(n["id"])}, version := {json.dumps(n["version"])}, '
                f'reason := {json.dumps(n["reason"], ensure_ascii=False)}, replacement := {replacement} }}')
    body = ",\n  ".join(map(lean_value, notices))
    (root / "Fvdep/Registry/Notices.lean").write_text(
        "import Fvdep.Registry.Types.V1\nnamespace Fvdep.Registry\n"
        f"def notices : List Fvdep.Registry.Types.V1.Notice := [{body}]\nend Fvdep.Registry\n")


def removed_source(root: Path, records: list[dict[str, Any]]) -> None:
    body = ",\n  ".join(
        f'{{ id := {json.dumps(r["id"])}, version := {json.dumps(r["version"])}, kind := .{r["kind"]}, '
        f'digest := {json.dumps(r["digest"])}, toolchain := {json.dumps(r["toolchain"])}, lastCommit := {json.dumps(r["last_commit"])} }}'
        for r in records)
    (root / "Fvdep/Registry/Removed.lean").write_text(
        "import Fvdep.Registry.Types.V1\nnamespace Fvdep.Registry\n"
        f"def removed : List Fvdep.Registry.Types.V1.Removed := [{body}]\nend Fvdep.Registry\n")


def module(root: Path, name: str, text: str) -> Path:
    path = root / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


def add_versions(root: Path) -> None:
    entries: list[str] = []
    proofs: list[str] = []
    q = chr(96) * 2
    for version, parent, form in VARIANTS:
        spec = source_spec(version)
        entry = f"Fvdep.Registry.Base64.Encode.{suffix(version)}"
        proof = proof_registry(version)
        # The siblings import their common ancestor, not one another. The theorem says equality.
        ancestor = source_spec(parent or V0)
        body = f"fun xs => ({BASE}.encode xs).reverse" if form == "different" else f"{ancestor}.encode"
        module(root, spec, f"import {ancestor}\nnamespace {spec}\ndef encode : List UInt8 → List Char := {body}\ndef total : Prop := True\nend {spec}\n")
        compat_value = 'none' if parent is None else 'some ' + json.dumps(parent)
        module(root, entry, f'''import {spec}
import Fvdep.Abi.V1_0_0
import Fvdep.Registry.Types.V1
namespace {entry}
def entry : Fvdep.Registry.Types.V1.Module := {{
  id := "{OP}", version := "{version}", spec := {q}{spec}.encode,
  obligations := [{q}{spec}.total], abi := some {q}Fvdep.Abi.V1_0_0.encoder,
  compat := {compat_value} }}
end {entry}
''')
        declaration = ""
        compat_ref = "none"
        extra_import = ""
        if parent is not None and form != "missing":
            name = "«two words»" if form == "quoted" else "compatible"
            statement = f"@{spec}.encode = @{ancestor}.encode"
            value = "rfl"
            if form == "open":
                declaration += "set_option warningAsError false in\n"
                value = "sorry"
            elif form == "trusts":
                declaration += f"axiom assumedEquality : {statement}\n"
                value = "assumedEquality"
            # A separate proof module imported by the proof registry exercises T4's closure.
            if version == "1.1.0":
                helper = proof + ".Helper"
                module(root, helper, f"import {entry}\nnamespace {helper}\ntheorem equality : {statement} := rfl\nend {helper}\n")
                value = helper + ".equality"
                extra_import = f"import {helper}\n"
            declaration += f"theorem {name} : {statement} := {value}\n"
            compat_ref = f"some {q}{proof}.{name}"
        module(root, proof, f'''import {entry}
{extra_import}namespace {proof}
theorem total_proof : {spec}.total := True.intro
{declaration}def proofs : Fvdep.Registry.Types.V1.Proofs := {{
  obligations := [({q}{spec}.total, {q}{proof}.total_proof)],
  compat := {compat_ref} }}
end {proof}
''')
        entries.append(entry)
        proofs.append(proof)
    registry = root / "Fvdep/Registry.lean"
    source = registry.read_text()
    anchor = "def modules : List Fvdep.Registry.Types.V1.Module :="
    assert source.count(anchor) == 1
    source = source.replace(anchor, anchor.replace("modules", "updatesBaseModules"), 1)
    anchor2 = "def profiles : List Fvdep.Registry.ProfileTypes.V1.Profile :="
    assert source.count(anchor2) == 1
    values = ", ".join(f"{entry}.entry" for entry in entries)
    insertion = f"def modules : List Fvdep.Registry.Types.V1.Module := updatesBaseModules ++ [{values}]\n\n"
    registry.write_text("".join(f"import {entry}\n" for entry in entries) + source.replace(anchor2, insertion + anchor2))
    root_proofs = root / "FvdepProofs.lean"
    root_proofs.write_text("".join(f"import {proof}\n" for proof in proofs) + root_proofs.read_text())


def before_promotion(index: dict[str, Any]) -> dict[str, Any]:
    """The index while base64-js had one published + one preview entry holding an operation (1.0.0, 1.1.0)."""
    index["profiles"] = [p for p in index["profiles"] if p["id"] != PROFILE or p["version"] in (V0, "1.1.0")]
    return index


def entry_digest(root: Path, entry: str) -> str:
    """Contract U4 C4 apart from fvdep: SHA-256 over the entry's framed `Fvdep` source closure."""
    def field(data: bytes) -> bytes:
        return len(data).to_bytes(8, "big") + data
    files: dict[bytes, bytes] = {}
    todo = [entry]
    while todo:
        name = todo.pop()
        path = name.replace(".", "/") + ".lean"
        if name.split(".")[0] != "Fvdep" or path.encode() in files:
            continue
        files[path.encode()] = data = (root / path).read_bytes()
        todo += re.findall(r"(?m)^import ([A-Za-z0-9_.]+)\s*$", data.decode())
    frame = field(b"fvdep/entry/1") + len(files).to_bytes(8, "big")
    return hashlib.sha256(frame + b"".join(field(p) + field(files[p]) for p in sorted(files))).hexdigest()


def add_decode(root: Path, version: str) -> None:
    """`base64.decode@<version>` = the launch contract under a new name (its index row = the caller's)."""
    q = chr(96) * 2
    old = "Fvdep.Base64.Decode.V1_0_0"
    spec, entry = f"Fvdep.Base64.Decode.{suffix(version)}", f"Fvdep.Registry.Base64.Decode.{suffix(version)}"
    proof = f"FvdepProofs.Registry.Base64.Decode.{suffix(version)}"
    module(root, spec, f"import {old}\nnamespace {spec}\ndef decode : List Char → Option (List UInt8) := {old}.decode\n"
                       f"def total : Prop := True\nend {spec}\n")
    module(root, entry, f'''import {spec}
import Fvdep.Registry.Types.V1
namespace {entry}
def entry : Fvdep.Registry.Types.V1.Module := {{
  id := "{OTHER}", version := "{version}", spec := {q}{spec}.decode,
  obligations := [{q}{spec}.total], abi := none, compat := none }}
end {entry}
''')
    module(root, proof, f'''import {entry}
namespace {proof}
theorem total_proof : {spec}.total := True.intro
def proofs : Fvdep.Registry.Types.V1.Proofs := {{
  obligations := [({q}{spec}.total, {q}{proof}.total_proof)], compat := none }}
end {proof}
''')
    registry = root / "Fvdep/Registry.lean"
    source = registry.read_text()
    anchor = "Module := updatesBaseModules ++ ["
    assert source.count(anchor) == 1
    registry.write_text(f"import {entry}\n" + source.replace(anchor, f"{anchor}{entry}.entry, "))
    proofs = root / "FvdepProofs.lean"
    proofs.write_text(f"import {proof}\n" + proofs.read_text())


def build_variants(fvdep: Path, dev: Path, workspace: Path) -> Path:
    context = Context(fvdep, dev, workspace)
    try:
        root, base = library(context)
        add_versions(root)
        # The pre-U11 binary can build the index; feed metadata for subsequent cases is constructed apart.
        context.call("index", cwd=root).code(0)
        index = read_json(root / "index.json")
        wanted = {"proven": "proven", "quoted": "proven", "open": "open", "trusts": "trusts", "missing": "open"}
        for version, parent, form in VARIANTS:
            row = from_index(index, OP, version)
            if parent is None:
                assert row["compat"] is None
            else:
                assert (row["compat"]["version"], row["compat"]["status"]) == (parent, wanted[form]), row
        put_json(root / FEED, projection(index, variant_locators()))
        # Exclude index's local build state from fixture commits.
        shutil.rmtree(root / ".lake", ignore_errors=True)
        context.commit(root, "version fixture forest")
        target = workspace / "variants"
        shutil.copytree(root, target)
        assert context.git(target, "rev-parse", "HEAD^") == base
        print(f"variants: {len(VARIANTS)} new operation versions", flush=True)
        return target
    finally:
        context.close()


def build_seed(fvdep: Path, dev: Path, workspace: Path) -> Path | None:
    context = Context(fvdep, dev, workspace)
    try:
        library(context)
        target = workspace / "seed"
        for id in (OP, OTHER):
            r = context.call("oracle", f"{id}@{V0}", data="", env={"FVDEP_CACHE": str(target)})
            if r.rc:
                print(f"seed: unavailable, {r.err[-400:]}", flush=True)
                return None
        print("seed: base64 encode + decode library fills", flush=True)
        return target
    finally:
        context.close()


def differential(version: str = V0) -> dict[str, Any]:
    return {"version": version, "evidence": "differential", "adapter": ["python3", "-I", "adapter.py"]}


def proof_entry(version: str = V0, *, proof_for: str | None = None, shape: str = "fn") -> dict[str, Any]:
    result = {"version": version, "shape": shape, "impl_modules": ["Impl"], "proof_modules": ["Proof"],
              "impl": "Impl.encode", "proof": "Proof.encode_eq"}
    if proof_for is not None:
        result["proof_for"] = proof_for
    return result


def consumer(ctx: Context, pin: str, *, version: str = V0, proof_for: str | None = None,
             original: str | None = None, shape: str = "fn", policy: str = "required", both: bool = False) -> Path:
    project = ctx.path("consumer")
    shutil.copytree(CONSUMERS / f"honest-{shape}", project)
    for path in project.rglob("*.lean.in"):
        target = path.with_suffix("")
        target.write_text(path.read_text().replace(BASE, source_spec(original or proof_for or version)))
        path.unlink()
    entries = {OP: proof_entry(version, proof_for=proof_for, shape=shape)}
    if both:
        assert shape == "abi"
        entries[OTHER] = {"version": V0, "shape": "abi", "impl_modules": ["Impl"], "proof_modules": ["Proof"],
                          "impl": "Impl.decode", "proof": "Proof.decode_eq"}
    return ctx.manifest(pin, entries, policy=policy, project=project)


def differential_project(ctx: Context, pin: str, *, policy: str = "development") -> Path:
    project = ctx.manifest(pin, {OP: differential()}, policy=policy)
    # Real adapter protocol: standard-library reference encoder; never consults fvdep oracle.
    (project / "adapter.py").write_text('''import base64
import json
import sys
for line in sys.stdin:
    request = json.loads(line)
    print(json.dumps({"ok": base64.b64encode(bytes.fromhex(request["args"][0])).decode("ascii")}))
''')
    return project


def read_manifest(project: Path) -> dict[str, Any]:
    return tomllib.loads((project / "fvdep.toml").read_text())


def set_version(ctx: Context, project: Path, *, version: str, proof_for: str | None = None, pin: str | None = None) -> None:
    doc = read_manifest(project)
    row = doc["modules"][OP]
    row["version"] = version
    row.pop("proof_for", None)
    if proof_for is not None:
        row["proof_for"] = proof_for
    ctx.manifest(pin or doc["library"]["commit"], doc["modules"], policy=doc["policy"]["proof"], project=project)


def build_small(fvdep: Path, dev: Path, workspace: Path) -> Path:
    """Small code fixture for repeated index comparisons: one honest identity + one True obligation."""
    target = workspace / "small-library"
    target.mkdir()
    for name in ("lean-toolchain", "lakefile.lean", "Fvdep/Version.lean", "Fvdep/Registry/Types/V1.lean",
                 "Fvdep/Registry/ProfileTypes/V1.lean", "Fvdep/Profile/V1_0_0.lean"):
        dest = target / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, dest)
    q = chr(96) * 2
    spec = "Fvdep.Trial.Echo.V1_0_0"
    reg = "Fvdep.Registry.Trial.Echo.V1_0_0"
    proof = "FvdepProofs.Registry.Trial.Echo.V1_0_0"
    module(target, spec, f"namespace {spec}\ndef echo : Nat → Nat := fun x => x\ndef total : Prop := True\nend {spec}\n")
    module(target, reg, f'''import {spec}
import Fvdep.Registry.Types.V1
namespace {reg}
def entry : Fvdep.Registry.Types.V1.Module := {{
  id := "trial.echo", version := "1.0.0", spec := {q}{spec}.echo,
  obligations := [{q}{spec}.total], abi := none, compat := none }}
end {reg}
''')
    module(target, proof, f'''import {reg}
namespace {proof}
theorem total_proof : {spec}.total := True.intro
def proofs : Fvdep.Registry.Types.V1.Proofs := {{
  obligations := [({q}{spec}.total, {q}{proof}.total_proof)], compat := none }}
end {proof}
''')
    module(target, "Fvdep.Registry", f'''import {reg}
import Fvdep.Registry.ProfileTypes.V1
namespace Fvdep.Registry
def modules : List Fvdep.Registry.Types.V1.Module := [{reg}.entry]
def profiles : List Fvdep.Registry.ProfileTypes.V1.Profile := []
end Fvdep.Registry
''')
    module(target, "Fvdep.Registry.Notices", '''import Fvdep.Registry.Types.V1
namespace Fvdep.Registry
def notices : List Fvdep.Registry.Types.V1.Notice := []
end Fvdep.Registry
''')
    module(target, "Fvdep.Registry.Removed", '''import Fvdep.Registry.Types.V1
namespace Fvdep.Registry
def removed : List Fvdep.Registry.Types.V1.Removed := []
end Fvdep.Registry
''')
    module(target, "Fvdep", "import Fvdep.Registry\nimport Fvdep.Registry.Notices\nimport Fvdep.Registry.Removed\nimport Fvdep.Version\n")
    module(target, "FvdepProofs", f"import {proof}\n")
    module(target, "FvdepPreview.Registry", '''import Fvdep.Registry.ProfileTypes.V1
namespace FvdepPreview.Registry
def profiles : List Fvdep.Registry.ProfileTypes.V1.Profile := []
end FvdepPreview.Registry
''')
    module(target, "FvdepPreview", "import Fvdep\nimport FvdepPreview.Registry\n")
    ctx = Context(fvdep, dev, workspace)
    try:
        ctx.call("index", cwd=target).code(0)
        index = read_json(target / "index.json")
        assert [(r["id"], r["version"]) for r in index["operations"]] == [("trial.echo", V0)]
        put_json(target / FEED, projection(index))
        shutil.rmtree(target / ".lake", ignore_errors=True)
        return target
    finally:
        ctx.close()


def small_library(ctx: Context, *, feed: bool = True) -> Path:
    assert ctx.small is not None
    dest = ctx.path("small-library")
    shutil.copytree(ctx.small, dest)
    if not feed:
        (dest / FEED).unlink()
    return dest
