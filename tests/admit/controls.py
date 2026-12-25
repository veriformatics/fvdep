"""U7 Part B G: admission's controls over fixture libraries (contract B·G's list) — each a small
library from the index suite's generator (`tests/index/fixtures.py`: one `base64.encode` entry with
a trivial spec + its proofs, varied per control), `fvdep admit <dir>` on one shared FVDEP_CACHE; a
control passes when the exit code + stdout lines (EREs, whole-line, in order) are its own.
Usage: python3 -I tests/admit/controls.py <fvdep> <cache> [--case <id>] [--jobs N] [--show]."""
from __future__ import annotations

import concurrent.futures
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Callable

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from tests.index import fixtures as fx  # noqa: E402 -- the index suite's generator, checkout-local
from tests.profiles import fixtures as pf  # noqa: E402 -- tester-13's profile fixtures, checkout-local

S, E, P, R = fx.S, fx.E, fx.P, fx.R
ENC = "base64.encode@1.0.0"


def esc(text: str) -> str:
    return re.escape(text)


def name(*parts: str) -> str:
    """A structurally built `Name` (no double-backtick reference: no import needed)."""
    return "(Lean.Name.mkStr" + str(len(parts)) + " " + " ".join(fx.quoted(x) for x in parts) + ")"


def proofs_mapping(lib: fx.Library, pairs: list[tuple[str, str]], extra: str = "") -> None:
    refs = ", ".join(f"(``{S}.{o}, ``{t})" for o, t in pairs)
    lib.proofs(source=f"""import {E}
namespace {P}
theorem bits : {S}.bits := True.intro
theorem length : {S}.length := True.intro
{extra}def proofs : {R}.Proofs := {{
  obligations := [{refs}]
  compat := none
}}
end {P}
""")


def mixed(lib: fx.Library) -> None:
    entry = lib.add_version("1.0.1")
    proof = "FvdepProofs.Registry.Base64.Encode.V1_0_1"
    spec = "Fvdep.Base64.Encode.V1_0_1"
    lib.proofs(source=f"""import {entry}
namespace {proof}
theorem bits : {spec}.bits := True.intro
theorem length : {spec}.length := sorry
def proofs : {R}.Proofs := {{
  obligations := [(``{spec}.bits, ``{proof}.bits), (``{spec}.length, ``{proof}.length)]
  compat := none
}}
end {proof}
""", module=proof)
    lib.registry([E, entry])


def compat(lib: fx.Library) -> None:
    lib.registry([E, lib.add_version("1.1.0", compat="1.0.0")])


def unmapped(lib: fx.Library) -> None:
    proofs_mapping(lib, [("bits", P + ".bits")])


def twice(lib: fx.Library) -> None:
    proofs_mapping(lib, [("bits", P + ".bits"), ("bits", P + ".bits"), ("length", P + ".length")])


def missing_theorem(lib: fx.Library) -> None:
    # The mapped name built structurally: the registry elaborates, the theorem is absent (B6 (3)).
    nope = name(*P.split("."), "nope")
    lib.proofs(source=f"""import {E}
namespace {P}
theorem bits : {S}.bits := True.intro
theorem length : {S}.length := True.intro
def proofs : {R}.Proofs := {{
  obligations := [(``{S}.bits, {nope}), (``{S}.length, ``{P}.length)]
  compat := none
}}
end {P}
""")


def no_registry(lib: fx.Library) -> None:
    (lib.root / (P.replace(".", "/") + ".lean")).unlink()
    (lib.root / "FvdepProofs.lean").write_text("/-! No proof registry. -/\n")


def forged(lib: fx.Library) -> None:
    # `bits` false here: `True.intro` (added under `debug.skipKernelTC`) proves nothing.
    lib.spec(f"""namespace {S}
def encode (_ : List UInt8) : List Char := []
def bits : Prop := False
def length : Prop := True
end {S}
""")
    lib.proofs(source=f"""import {E}
import Lean
namespace {P}
open Lean Elab Term Meta in
set_option debug.skipKernelTC true in
run_elab
  addDecl (.thmDecl
    {{ name := `{P}.bits, levelParams := []
      type := mkConst ``{S}.bits, value := mkConst ``True.intro }})
theorem length : {S}.length := True.intro
def proofs : {R}.Proofs := {{
  obligations := [(``{S}.bits, ``{P}.bits), (``{S}.length, ``{P}.length)]
  compat := none
}}
end {P}
""")


def zero_statement(lib: fx.Library) -> None:
    lib.entry(obligations=[])


MANY = [f"1.0.{k}" for k in range(6)]


def many_roots(lib: fx.Library) -> None:
    # The export e1 names every obligation: past bwrap's 9,000 arguments in all, a registry's
    # roots travel in the step's sources (U5 P4, R8). Each entry stops at its first unproven one;
    # six of them, since one definition's list compiles within Lean's recursion depth to about 2,000.
    for version in MANY:
        module = "V" + version.replace(".", "_")
        spec = "Fvdep.Base64.Encode." + module
        if version != "1.0.0":
            lib.add_version(version)
        names = ["bits", "length", *(f"p{i}" for i in range(1500))]
        defs = "\n".join(f"def {o} : Prop := True" for o in names)
        lib.spec(f"""namespace {spec}
def encode (_ : List UInt8) : List Char := []
{defs}
end {spec}
""", spec)
        lib.entry(module="Fvdep.Registry.Base64.Encode." + module, spec=spec + ".encode",
                  version=version, obligations=[f"{spec}.{o}" for o in names])
    lib.registry(["Fvdep.Registry.Base64.Encode.V" + v.replace(".", "_") for v in MANY])


def v5a(lib: fx.Library) -> None:
    sp = S.split(".")
    obls = ", ".join(name(*sp, o) for o in ("bits", "length"))
    fx.write(lib.root, E, f"""import {R}
namespace {E}
def entry : {R}.Module := {{
  id := "base64.encode"
  version := "1.0.0"
  spec := {name(*sp, "encode")}
  obligations := [{obls}]
  abi := none
  compat := none
}}
end {E}
""")
    lib.proofs(source=f"""import {S}
import {E}
namespace {P}
theorem bits : {S}.bits := True.intro
theorem length : {S}.length := True.intro
def proofs : {R}.Proofs := {{
  obligations := [(``{S}.bits, ``{P}.bits), (``{S}.length, ``{P}.length)]
  compat := none
}}
end {P}
""")
    # The spec built in phase 1 through the root (else B4's roots check refuses it first).
    with (lib.root / "Fvdep.lean").open("a") as stream:
        stream.write(f"import {S}\n")


def budget(lib: fx.Library) -> None:
    # A registry whose `let` chain doubles its list 22 times: its expanded tree passes 10^6 nodes.
    lets = "".join(f"  let l{i + 1} := l{i} ++ l{i}\n" for i in range(22))
    lib.registry([E], expression=f"\n  let l0 := [{E}.entry]\n{lets}  l22")


def c6_after_rules(lib: fx.Library) -> None:
    # V9-valid (its notice), but its toolchain text passes C6's label bound (1,024 bytes).
    lib.notices([{"id": "base64.old", "version": "1.0.0", "reason": "removed",
                  "replacement": None}])
    lib.removed([{"id": "base64.old", "version": "1.0.0", "digest": "a" * 64,
                  "toolchain": "leanprover/lean4:" + "v" * 1100, "lastCommit": "b" * 40}])


def profile_listed(lib: fx.Library) -> None:
    # U10 R4 + B1: a published profile entry, read through C2; the fixture library holds no algebra
    # module, so P0's constants (B1's candidate roots, P0's subject) refuse at B4 (consultant-22 R6).
    module = "Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0"
    lib.profile_entry(module, "npm:fixture@1", "1.0.0")
    lib.registry([E], profiles="[" + module + ".entry]", extra_imports=[module])


def preview_listed(lib: fx.Library) -> None:
    # U10 R4 + B1: a preview entry, e1a + e1 over `FvdepPreview.Registry.profiles`; P0's constants
    # refuse at B4 as for profile_listed.
    module = "FvdepPreview.Registry.Profiles.Npm.Fixture.V1_0_0"
    lib.profile_entry(module, "npm:fixture@1", "1.0.0")
    lib.preview_registry([module])


def misplaced_entry(lib: fx.Library) -> None:
    # U10 close (round 2's guess): an entry declared in a module of the closure outside the
    # entry-file forms keeps V1's reason in admission, as `fvdep index` names it — B4's guess takes
    # `<M>.entry` as `M`'s for every module of the phase-1 closure.
    module = "Fvdep.Registry.Base64.Encode.Extra.V1_0_0"
    lib.entry(module=module)
    lib.proofs(entry=module)
    (lib.root / (E.replace(".", "/") + ".lean")).unlink()
    lib.registry([module])


# id → (the library's change, exit code, stdout EREs in order); expectations = the contract's
# texts (B6, B7, C9 via B5), pinned after one observed run matched each template.
CONTROLS: dict[str, tuple[Callable[[fx.Library], None], int, list[str]]] = {
    "mixed": (mixed, 1, [esc("ADMITTED " + ENC), esc("REFUSED base64.encode@1.0.1: proof build failed (")
                         + "FvdepProofs/Registry/Base64/Encode/V1_0_1\\.lean:[0-9]+: declaration uses "
                         + "`sorry`\\)"]),
    "compat": (compat, 0, [esc("ADMITTED " + ENC), esc("ADMITTED base64.encode@1.1.0")]),
    "unmapped": (unmapped, 1, [esc(f"REFUSED {ENC}: {S}.length has no proof")]),
    "twice": (twice, 1, [esc(f"REFUSED {ENC}: {S}.bits is mapped twice")]),
    "missing-theorem": (missing_theorem, 1, [esc(f"REFUSED {ENC}: {P}.nope is absent")]),
    "no-registry": (no_registry, 1, [esc(f"REFUSED {ENC}: no proof registry")]),
    "forged": (forged, 1, [esc(f"REFUSED {ENC}: kernel lean rejected the proof"), "  detail: .+"]),
    "zero-statement": (zero_statement, 1, [esc(f"REFUSED {ENC}: no statement to prove")]),
    "many-roots": (many_roots, 1, [
        esc(f"REFUSED base64.encode@{v}: Fvdep.Base64.Encode.V{v.replace('.', '_')}.p0 has no proof")
        for v in MANY]),
    "v5a": (v5a, 1, [esc(f"REFUSED {ENC}: {S} is not imported by the entry module {E}")]),
    "misplaced-entry": (misplaced_entry, 1, [esc(f"REFUSED {ENC}: the entry is declared in "
                                                 f"Fvdep.Registry.Base64.Encode.Extra.V1_0_0, not {E}")]),
    "budget": (budget, 1, [esc("REFUSED library: Fvdep.Registry.modules passes its decode budget "
                               "of 1000000 nodes")]),
    "c6-after-rules": (c6_after_rules, 1, [esc("REFUSED library: The index is outside schema 2: "
                                                "/removed/0/toolchain bad_value string.")]),
    "profile-listed": (profile_listed, 1, [esc("REFUSED Fvdep.Profile.V1_0_0: "
                                               "Fvdep.Profile.V1_0_0.Deviation names no declaration "
                                               "of the library")]),
    "preview-listed": (preview_listed, 1, [esc("REFUSED Fvdep.Profile.V1_0_0: "
                                               "Fvdep.Profile.V1_0_0.Deviation names no declaration "
                                               "of the library")]),
}

# id → the ERE the last nonblank stderr line must match (a control whose verdict is on stderr).
STDERR: dict[str, str] = {}


def later_claim(root: Path) -> None:
    # U10 B2 (MAIN): a published profile = U7's path over every claim — a later claim's wrong proof
    # refuses the entry (a judge reading the first claim alone would admit it).
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    lib.add(pf.Profile(operations=[pf.overlap_op()], proof_kinds=["good", "good", "wrong"]))
    lib.finish()


def preview_compat(root: Path) -> None:
    # U10 B2 (ii) (MAIN, consultant-22 R10): a preview's proof registry mapping a compat theorem =
    # C5's ignored warning, as a published entry's; its claim stays judged.
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    p = lib.add(pf.Profile(area="preview", proofs_mode="extra", proof_kinds=["good"]))
    lib.finish()
    path = root / pf.module_path(p.proof_module)
    text = path.read_text()
    assert text.count("compat := none") == 1
    path.write_text(text.replace("compat := none", f"compat := some ({pf.QNAME}{p.proof_module}.other)"))


PREVIEW_COMPAT = f"{pf.ID}@{pf.VERSION}"

CAUSE = pf.Profile(area="preview", operations=[pf.Operation("first"), pf.Operation("second")],
                   proof_kinds=["good", "good"])


def preview_cause(root: Path) -> None:
    # U10 B2 (iv) (MAIN, consultant-22 R11): through the shipped path, a failed claim's detail = S's
    # recorded cause (its mapped constant an axiom: `is not a theorem`, not E5's generic text), the
    # passing claim `not judged`. (Lean 4.35 refuses a `def` of a proposition at build.)
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    lib.add(CAUSE)
    lib.finish()
    path = root / pf.module_path(CAUSE.proof_module)
    lines = path.read_text().splitlines()
    hits = [i for i, x in enumerate(lines) if x.startswith("theorem proof1 : ")]
    assert len(hits) == 1, hits
    i = hits[0]
    end = i + 1
    while end < len(lines) and lines[end].startswith("  "):
        end += 1  # the theorem's tactic block
    lines[i:end] = ["axiom proof1 : " + lines[i].removeprefix("theorem proof1 : ").split(" := ")[0]]
    path.write_text("\n".join(lines) + "\n")


CAUSE_1, CAUSE_2 = CAUSE.claims()


def preview_helper(root: Path) -> None:
    # U10 close (reviewer-41 X1): the preview list read through a helper its own module declares
    # under another name (`FvdepPreview.Lists`, not `FvdepPreview.Registry`; U6 I2's ownership
    # wants the first component alone) = `fvdep index`'s reading (contract R4: that module's helper
    # constants); admission's provisional read must not refuse it by the helper's name.
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    p = lib.add(pf.Profile(area="preview", proof_kinds=["good"]))
    lib.finish(preview_expr="FvdepPreview.Lists.chunk",
               preview_helpers=("end FvdepPreview.Registry\n\n"
                                f"def FvdepPreview.Lists.chunk : List {pf.TYPES}.Profile := [{p.entry}.entry]\n\n"
                                "namespace FvdepPreview.Registry"))


def preview_helper_unowned(root: Path) -> None:
    # The guess's premise: a helper whose first component is not its module's = U6 I2's ownership
    # refusal at the barrier, before any registry read.
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    p = lib.add(pf.Profile(area="preview", proof_kinds=["good"]))
    lib.finish(preview_expr="PackageLists.chunk",
               preview_helpers=("end FvdepPreview.Registry\n\n"
                                f"def PackageLists.chunk : List {pf.TYPES}.Profile := [{p.entry}.entry]\n\n"
                                "namespace FvdepPreview.Registry"))


def preview_helper_entry(root: Path) -> None:
    # U10 close round 2 (reviewer-45 41-X1): a helper of the preview registry module named
    # `<X>.entry` with no module `X` = that module's list helper, as `fvdep index` reads it;
    # admission's provisional read must not take it for the entry of a module `X`.
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    p = lib.add(pf.Profile(area="preview", proof_kinds=["good"]))
    lib.finish(preview_expr="FvdepPreview.Lists.entry",
               preview_helpers=("end FvdepPreview.Registry\n\n"
                                f"def FvdepPreview.Lists.entry : List {pf.TYPES}.Profile := [{p.entry}.entry]\n\n"
                                "namespace FvdepPreview.Registry"))


def preview_helper_private(root: Path) -> None:
    # U10 close round 3 (reviewer-47 G1): a `private` helper of the preview registry module (U6
    # admits the modifier; I2's ownership reads the written name) exports as
    # `_private.FvdepPreview.Registry.0.FvdepPreview.Lists.chunk`, the declaring module inside its
    # name; `fvdep index` reads it as that module's helper, so admission's provisional read must too.
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    p = lib.add(pf.Profile(area="preview", proof_kinds=["good"]))
    lib.finish(preview_expr="FvdepPreview.Lists.chunk",
               preview_helpers=("end FvdepPreview.Registry\n\n"
                                f"private def FvdepPreview.Lists.chunk : List {pf.TYPES}.Profile := "
                                f"[{p.entry}.entry]\n\n"
                                "namespace FvdepPreview.Registry"))


def preview_helper_elsewhere(root: Path) -> None:
    # A helper another module declares (owned there) = C2's form refusal: the preview list reads
    # through `FvdepPreview.Registry`'s own helpers alone.
    lib = pf.Library(root, REPO, REPO, keys=("step",))
    p = lib.add(pf.Profile(area="preview", proof_kinds=["good"]))
    lib.finish(preview_expr="FvdepPreview.Helpers.chunk")
    helpers = "FvdepPreview.Helpers"
    pf.write(root, helpers, pf.imports([pf.TYPES, p.entry]) +
             f"\ndef FvdepPreview.Helpers.chunk : List {pf.TYPES}.Profile := [{p.entry}.entry]\n")
    path = root / pf.module_path("FvdepPreview.Registry")
    path.write_text(f"import {helpers}\n" + path.read_text())


HELPER = f"{pf.ID}@{pf.VERSION}"

# id → a library built from tester-13's profile fixtures at the given root (in place of the index
# suite's), its exit code + stdout EREs.
BUILDERS: dict[str, tuple[Callable[[Path], None], int, list[str]]] = {
    "profile-later-claim": (later_claim, 1, [esc("ADMITTED trial.step@1.0.0"),
                                             esc(f"REFUSED {pf.ID}@{pf.VERSION}: the proof does not "
                                                 "prove the required statement")]),
    "preview-ignored-compat": (preview_compat, 0, [esc("ADMITTED trial.step@1.0.0"),
                                                   esc(f"PREVIEW {PREVIEW_COMPAT}: every claim proven")]),
    "preview-cause": (preview_cause, 0, [esc("ADMITTED trial.step@1.0.0"),
                                         esc(f"PREVIEW {CAUSE.subject}: 2 of 2 claims unproven"),
                                         esc(f"  detail: {CAUSE_1}: not judged: {CAUSE_2} failed"),
                                         esc(f"  detail: {CAUSE_2}: the proof {CAUSE.proof_module}.proof1 "
                                             "is not a theorem")]),
    "preview-helper": (preview_helper, 0, [esc("ADMITTED trial.step@1.0.0"),
                                           esc(f"PREVIEW {HELPER}: every claim proven")]),
    "preview-helper-entry": (preview_helper_entry, 0, [esc("ADMITTED trial.step@1.0.0"),
                                                       esc(f"PREVIEW {HELPER}: every claim proven")]),
    "preview-helper-private": (preview_helper_private, 0, [esc("ADMITTED trial.step@1.0.0"),
                                                           esc(f"PREVIEW {HELPER}: every claim proven")]),
    "preview-helper-unowned": (preview_helper_unowned, 1, [
        esc("REFUSED library: FvdepPreview.Registry 7:4 ownership PackageLists.chunk")]),
    "preview-helper-elsewhere": (preview_helper_elsewhere, 1, [
        esc("REFUSED library: the registry uses a form fvdep cannot read: FvdepPreview.Registry.profiles")]),
}

# id → an ERE some nonblank stderr line must match (a warning beside the results).
STDERR_ANY: dict[str, str] = {
    "preview-ignored-compat": esc(f"Warning: {PREVIEW_COMPAT}: the compat theorem ") + r"\S+" +
    esc(" is ignored: no compat is declared."),
}


# Contract U11 M2's maintainer half (a simulation: the old toolchain is a fixture string, never
# replayed). Commit A = a fixture library from tester-13's generator (`trial.step`, `trial.mix` + a
# published profile over `trial.mix`) whose `lean-toolchain`, `index.json` + feed name a fake older
# toolchain; on this toolchain admission refuses `trial.mix` (a proof v1's kernels reject, added under
# `debug.skipKernelTC`); the maintainers remove it + its dependent profile with notices + removed
# records; `fvdep index` regenerates both documents; admission of the survivors against A = green;
# `fvdep-dev index history` = green before + after the commit. The same removal without the
# toolchain change + a wrong `lastCommit` or toolchain = history's lines (admission's C7 = the same
# `history` over its candidate index: tester-13's `admit.base-history` pins that wiring).
OLD_TOOLCHAIN = "leanprover/lean4:v4.34.0"
MIX = pf.CONTRACTS["mix"]
MIG = pf.Profile(id="npm:migrate@1", pname="Npm.Migrate", operations=[pf.Operation(name="mix", kind="mix")])
MIX_SUBJECT = f"{MIX.id}@1.0.0"
FORGED_MIX = f"""import {MIX.entry}
import Lean
namespace {MIX.proofs}
open Lean Elab Term Meta in
set_option debug.skipKernelTC true in
run_elab
  addDecl (.thmDecl
    {{ name := `{MIX.proofs}.lawProof, levelParams := []
      type := mkConst ``{MIX.spec_module}.law, value := mkConst ``Nat.zero }})
def proofs : {pf.REG}.Proofs := {{
  obligations := [(``{MIX.spec_module}.law, ``{MIX.proofs}.lawProof)]
  compat := none
}}
end {MIX.proofs}
"""


def registry_list(root: Path, name: str, ty: str, items: list[str]) -> None:
    pf.write(root, f"Fvdep.Registry.{name}", pf.namespace(
        "Fvdep.Registry", f"def {name.lower()} : List {pf.REG}.{ty} := [{', '.join(items)}]", [pf.REG]))


def notice(entry_id: str, reason: str) -> str:
    return (f"{{ id := {pf.quoted(entry_id)}, version := \"1.0.0\", reason := {pf.quoted(reason)}, "
            "replacement := none }")


def removed(entry_id: str, digest: str, toolchain: str, last: str, kind: str) -> str:
    return (f"{{ id := {pf.quoted(entry_id)}, version := \"1.0.0\", digest := {pf.quoted(digest)}, "
            f"toolchain := {pf.quoted(toolchain)}, lastCommit := {pf.quoted(last)}, kind := .{kind} }}")


def row(doc: dict, key: str, entry_id: str) -> dict:
    hits = [r for r in doc[key] if r["id"] == entry_id]
    assert len(hits) == 1, (key, entry_id, hits)
    return hits[0]


def migration(fvdep: str, cache: str, show: bool) -> tuple[bool, str]:
    fvdep = str(Path(fvdep).resolve())  # `fvdep index` runs inside the fixture library
    dev = str(Path(fvdep).with_name("fvdep-dev"))
    env = os.environ | {"FVDEP_CACHE": cache}
    seen: list[str] = []

    def run(argv: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
        r = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, env=env, timeout=1800,
                           check=False)
        seen.append(f"{Path(argv[0]).name} {argv[1]} rc={r.returncode}: " + " | ".join(
            (r.stdout.splitlines() + [x for x in r.stderr.splitlines() if x])[:6]))
        return r

    def expect(cond: bool, what: str) -> None:
        if not cond:
            raise AssertionError(what)

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "lib"
        try:
            lib = pf.Library(root, REPO, REPO, keys=("step", "mix"))
            lib.add(MIG)
            lib.finish()
            current = (root / "lean-toolchain").read_text().strip()
            expect(current != OLD_TOOLCHAIN, "the fake toolchain equals this one")
            expect(run([fvdep, "index"], root).returncode == 0, "index at A")
            docs = {}
            for name in ("index.json", "lifecycle-v1.json"):
                doc = json.loads((root / name).read_text())
                expect(doc["toolchain"] == current, f"{name} names another toolchain")
                doc["toolchain"] = OLD_TOOLCHAIN
                (root / name).write_bytes(pf.doc_bytes(doc))
                docs[name] = doc
            (root / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
            pf.init_git(root)
            a = pf.commit(root, None, "A: a fake older toolchain")
            # B: this toolchain, where v1's kernels reject trial.mix's proof.
            (root / "lean-toolchain").write_text(current + "\n")
            pf.write(root, MIX.proofs, FORGED_MIX)
            r = run([fvdep, "admit", str(root), "--base", a])
            lines = r.stdout.splitlines()
            expect(r.returncode == 1 and lines[:2] == ["ADMITTED trial.step@1.0.0",
                                                       f"REFUSED {MIX_SUBJECT}: kernel lean rejected the proof"],
                   "admission at B before the removal")
            # The maintainers' removal: trial.mix + its dependent profile leave the tree.
            for module in (MIX.spec_module, MIX.entry, MIX.proofs, MIG.model_module, MIG.entry, MIG.proof_module):
                (root / pf.module_path(module)).unlink()
            lib.keys, lib.profiles, lib.listed = ("step",), [], []
            lib.finish()
            old = docs["index.json"]
            registry_list(root, "Notices", "Notice", [
                notice(MIX.id, "its proof fails under this toolchain"),
                notice(MIG.id, f"its contract {MIX_SUBJECT} was removed")])
            registry_list(root, "Removed", "Removed", [
                removed(MIX.id, row(old, "operations", MIX.id)["digest"], OLD_TOOLCHAIN, a, "operation"),
                removed(MIG.id, row(old, "profiles", MIG.id)["digest"], OLD_TOOLCHAIN, a, "profile")])
            expect(run([fvdep, "index"], root).returncode == 0, "index at B")
            new = json.loads((root / "index.json").read_text())
            feed = json.loads((root / "lifecycle-v1.json").read_text())
            gone = {(r["kind"], r["id"], r["toolchain"], r["last_commit"]) for r in new["removed"]}
            expect(new["toolchain"] == feed["toolchain"] == current
                   and [r["id"] for r in new["operations"]] == ["trial.step"] and new["profiles"] == []
                   and gone == {("operation", MIX.id, OLD_TOOLCHAIN, a), ("profile", MIG.id, OLD_TOOLCHAIN, a)}
                   and sorted(n["id"] for n in new["notices"]) == sorted([MIX.id, MIG.id])
                   and sorted(r["id"] for r in feed["removed"]) == sorted([MIX.id, MIG.id])
                   and sorted(n["id"] for n in feed["notices"]) == sorted([MIX.id, MIG.id]),
                   "the regenerated index + feed")
            r = run([fvdep, "admit", str(root), "--base", a])
            expect(r.returncode == 0 and r.stdout.splitlines() == ["ADMITTED trial.step@1.0.0"],
                   "admission of the survivors against A")
            expect(run([dev, "index", "history", str(root)]).returncode == 0, "history before the commit")
            # Negatives (history's lines), each on the regenerated bytes, restored after.
            regenerated = (root / "index.json").read_bytes()
            prof = f"profile {MIG.subject}"

            def negative(change: Callable[[dict], None], wanted: list[str], what: str) -> None:
                doc = json.loads(regenerated)
                change(doc)
                (root / "index.json").write_bytes(pf.doc_bytes(doc))
                r = run([dev, "index", "history", str(root)])
                text = r.stdout + r.stderr
                (root / "index.json").write_bytes(regenerated)
                expect(r.returncode == 1 and all(w in text for w in wanted), what)

            def same_toolchain(doc: dict) -> None:
                doc["toolchain"] = OLD_TOOLCHAIN

            def last_commit(doc: dict) -> None:
                next(r for r in doc["removed"] if r["id"] == MIX.id)["last_commit"] = "d" * 40

            def toolchain(doc: dict) -> None:
                next(r for r in doc["removed"] if r["id"] == MIG.id)["toolchain"] = "leanprover/lean4:v0.0.1"
            negative(same_toolchain, [f"{MIX_SUBJECT} was removed without a toolchain change",
                                      f"{prof} was removed without a toolchain change"],
                     "the same removal without the toolchain change")
            negative(last_commit, [f"{MIX_SUBJECT}: the removal names lastCommit {'d' * 40}, expected {a}"],
                     "a wrong lastCommit")
            negative(toolchain, [f"{prof}: the removal names toolchain leanprover/lean4:v0.0.1, expected "
                                 f"{OLD_TOOLCHAIN}"], "a wrong toolchain")
            pf.commit(root, None, "B: the migration")
            expect(run([dev, "index", "history", str(root)]).returncode == 0, "history after the commit")
        except (AssertionError, KeyError, StopIteration, OSError, ValueError) as exc:
            return False, "FAIL admit.control.migration: " + str(exc) + "\n" + "\n".join("  " + x for x in seen)
    if show:
        return True, "SHOW migration\n" + "\n".join("  " + x for x in seen)
    return True, "PASS admit.control.migration"


KEPT = re.compile(r"kernel verdicts of earlier fvdep commands on this machine are in use \(.*/verdict/v1\)")


def kept_verdicts(fvdep: str, _cache: str, show: bool) -> tuple[bool, str]:
    """U7 K5b on a cache of its own: a second admission takes every accept from the first one's
    files + says so before its results; another proof runs every kernel; a stale file under each
    name answers nothing; a proof's build code reaches no store."""
    seen: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        root, own = Path(tmp) / "lib", Path(tmp) / "cache"
        lib = fx.Library(root, REPO)

        def admit(what: str) -> bool:
            r = subprocess.run([fvdep, "admit", str(root)], capture_output=True, text=True,
                               env=os.environ | {"FVDEP_CACHE": str(own)}, timeout=1800, check=False)
            told = [n for n, x in enumerate(r.stderr.splitlines()) if KEPT.fullmatch(x)]
            seen.append(f"{what}: rc={r.returncode} {r.stdout.strip()} told={told}")
            assert r.returncode == 0 and r.stdout == f"ADMITTED {ENC}\n", what + "\n" + r.stderr[-900:]
            scope = next(n for n, x in enumerate(r.stderr.splitlines()) if x.startswith("Admitted scope: "))
            assert len(told) <= 1 and all(n < scope for n in told), f"{what}: the notice at {told}"
            return bool(told)

        def files() -> list[Path]:
            return sorted((own / "verdict/v1").iterdir())
        try:
            assert not admit("first"), "the first command found kept verdicts"
            first = files()
            assert len(first) == 3, f"{len(first)} files: one export, three kernels"
            made = [f.stat().st_mtime_ns for f in first]
            assert admit("again"), "the second command took no kept verdict"
            assert [f.stat().st_mtime_ns for f in files()] == made, "the second command ran a kernel"
            contents = [f.read_bytes() for f in first]
            for f, other in zip(first, contents[1:] + contents[:1], strict=True):
                f.write_bytes(other)
            assert not admit("stale"), "a stale file answered"
            assert [f.read_bytes() for f in files()] == contents, "the stale files were not replaced"
            # Its build code writes into the store: the sandbox shows it none.
            proofs_mapping(lib, [("bits", f"{P}.bits"), ("length", f"{P}.length")], extra=f"""#eval show IO Unit from do
  try
    IO.FS.createDirAll "{own}/verdict/v1"
    IO.FS.writeFile "{own}/verdict/v1/planted" "x"
  catch _ => pure ()
""")
            source = lib.root / (P.replace(".", "/") + ".lean")
            source.write_text(source.read_text().replace(".length := True.intro", ".length := id True.intro"))
            assert not admit("another proof"), "a kept verdict answered for another proof"
            assert len(files()) == 6, f"{len(files())} files: another export, three kernels"
            assert own / "verdict/v1/planted" not in files(), "a proof's build code wrote into the store"
        except (AssertionError, OSError) as exc:
            return False, f"FAIL admit.control.kept-verdicts: {exc}\n" + "\n".join("  " + x for x in seen)
    if show:
        return True, "SHOW kept-verdicts\n" + "\n".join("  " + x for x in seen)
    return True, "PASS admit.control.kept-verdicts"


def run_footprint(fvdep: str, _cache: str, show: bool) -> tuple[bool, str]:
    """U5 P0: at every step's start the run directory holds the inputs of that step or kernel phase
    alone, none an earlier one staged (read by a `bwrap` first on PATH that lists it, then runs the
    real one)."""
    with tempfile.TemporaryDirectory() as tmp:
        top = Path(tmp)
        root, own, listed, shim = top / "lib", top / "cache", top / "listed", top / "shim"
        compat(fx.Library(root, REPO))
        shim.mkdir()
        (shim / "bwrap").write_text(f'#!/bin/sh\nls "{own}"/runs/*/ | tr "\\n" " " >>"{listed}"\necho >>"{listed}"\n'
                                    f'exec "{shutil.which("bwrap")}" "$@"\n')
        (shim / "bwrap").chmod(0o755)
        r = subprocess.run([fvdep, "admit", str(root)], capture_output=True, text=True, timeout=1800, check=False,
                           env=os.environ | {"FVDEP_CACHE": str(own), "PATH": f"{shim}:{os.environ['PATH']}"})
        starts = [re.findall(r"\b(step|prior|e2|kernels)-(\d+)", line) for line in listed.read_text().splitlines()]
    phases = {n for names in starts for kind, n in names if kind == "kernels"}
    over = [names for names in starts if len({n for _, n in names}) > 1]
    text = f"rc={r.returncode} steps={len(starts)} kernel phases={len(phases)} over={len(over)} {over[-1:]}"
    if show:
        return True, "SHOW run-footprint " + text
    ok = r.returncode == 0 and len(phases) >= 2 and any(k == "step" for names in starts for k, _ in names) and not over
    return ok, ("PASS" if ok else "FAIL") + " admit.control.run-footprint" + ("" if ok else " " + text)


# id → a multi-step scenario over its own fixture repository (its verdict = its own checks).
SCENARIOS: dict[str, Callable[[str, str, bool], tuple[bool, str]]] = {
    "migration": migration, "kept-verdicts": kept_verdicts, "run-footprint": run_footprint}


def run_one(cid: str, fvdep: str, cache: str, show: bool) -> tuple[bool, str]:
    if cid in SCENARIOS:
        return SCENARIOS[cid](fvdep, cache, show)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "lib"
        if cid in BUILDERS:
            build, want_rc, want = BUILDERS[cid]
            build(root)
        else:
            change, want_rc, want = CONTROLS[cid]
            change(fx.Library(root, REPO))
        r = subprocess.run([fvdep, "admit", str(root)], capture_output=True, text=True,
                           env=os.environ | {"FVDEP_CACHE": cache},
                           timeout=1800, check=False)
    lines = r.stdout.splitlines()
    detail = (lines + [x for x in r.stderr.splitlines() if x][-3:])
    if show:
        return True, f"SHOW {cid} rc={r.returncode}\n" + "\n".join("  " + x for x in detail)
    # A control's lines = its EREs in order; `  detail:` lines past the last ERE are allowed.
    # K5b's notice depends on which control ran first on the shared cache.
    errs = [x for x in r.stderr.splitlines() if x.strip() and not KEPT.fullmatch(x)]
    ok = r.returncode == want_rc and len(lines) >= len(want) and all(
        re.fullmatch(w, x) for w, x in zip(want, lines[:len(want)], strict=True)) and all(
        x.startswith("  detail: ") for x in lines[len(want):]) and (
        cid not in STDERR or bool(errs) and re.fullmatch(STDERR[cid], errs[-1]) is not None) and (
        cid not in STDERR_ANY or any(re.fullmatch(STDERR_ANY[cid], x) for x in errs))
    if ok:
        return True, f"PASS admit.control.{cid}"
    return False, f"FAIL admit.control.{cid} rc={r.returncode} (want {want_rc})\n" + "\n".join(
        "  " + x for x in detail)


def main() -> int:
    args = sys.argv[1:]
    if len(args) < 2:
        print(__doc__)
        return 2
    fvdep, cache, rest = args[0], args[1], args[2:]
    only = rest[rest.index("--case") + 1] if "--case" in rest else ""
    jobs = int(rest[rest.index("--jobs") + 1]) if "--jobs" in rest else 4
    show = "--show" in rest
    ids = [c for c in [*SCENARIOS, *CONTROLS, *BUILDERS] if not only or f"admit.control.{c}" == only]
    if not ids:
        print(f"controls: no case named {only}")
        return 2
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(lambda c: run_one(c, fvdep, cache, show), ids))
    for _, text in results:
        print(text, flush=True)
    return 0 if all(ok for ok, _ in results) else 1


if __name__ == "__main__":
    sys.exit(main())
