"""U7 Part B G: admission's controls over fixture libraries (contract B·G's list) — each a small
library from the index suite's generator (`tests/index/fixtures.py`: one `base64.encode` entry with
a trivial spec + its proofs, varied per control), `fvdep admit <dir>` on one shared FVDEP_CACHE; a
control passes when the exit code + stdout lines (EREs, whole-line, in order) are its own.
Usage: python3 -I tests/admit/controls.py <fvdep> <cache> [--case <id>] [--jobs N] [--show]."""
from __future__ import annotations

import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Callable

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from tests.index import fixtures as fx  # noqa: E402 -- the index suite's generator, checkout-local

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
    # U10 R4 + P0: a published profile entry, read through C2; admission observes no algebra file until
    # U10-D, so P0's file clause = a load refusal = infrastructure (B1).
    module = "Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0"
    lib.profile_entry(module, "npm:fixture@1", "1.0.0")
    lib.registry([E], profiles="[" + module + ".entry]", extra_imports=[module])


def preview_listed(lib: fx.Library) -> None:
    # U10 R4 + B1: a preview entry, e1a + e1 over `FvdepPreview.Registry.profiles`; P0's load refusal
    # as for profile_listed.
    module = "FvdepPreview.Registry.Profiles.Npm.Fixture.V1_0_0"
    lib.profile_entry(module, "npm:fixture@1", "1.0.0")
    lib.preview_registry([module])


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
    "v5a": (v5a, 1, [esc(f"REFUSED {ENC}: {S} is not imported by the entry module {E}")]),
    "budget": (budget, 1, [esc("REFUSED library: Fvdep.Registry.modules passes its decode budget "
                               "of 1000000 nodes")]),
    "c6-after-rules": (c6_after_rules, 1, [esc("REFUSED library: The index is outside schema 2: "
                                                "/removed/0/toolchain bad_value string.")]),
    "profile-listed": (profile_listed, 2, []),
    "preview-listed": (preview_listed, 2, []),
}

# id → the ERE the last nonblank stderr line must match (a control whose verdict is on stderr).
STDERR: dict[str, str] = {
    "profile-listed": esc("infra io: no algebra file observed for Fvdep.Profile.V1_0_0"),
    "preview-listed": esc("infra io: no algebra file observed for Fvdep.Profile.V1_0_0"),
}


def run_one(cid: str, fvdep: str, cache: str, show: bool) -> tuple[bool, str]:
    change, want_rc, want = CONTROLS[cid]
    with tempfile.TemporaryDirectory() as tmp:
        lib = fx.Library(Path(tmp) / "lib", REPO)
        change(lib)
        r = subprocess.run([fvdep, "admit", str(lib.root)], capture_output=True, text=True,
                           env=os.environ | {"FVDEP_CACHE": cache},
                           timeout=1800, check=False)
    lines = r.stdout.splitlines()
    detail = (lines + [x for x in r.stderr.splitlines() if x][-3:])
    if show:
        return True, f"SHOW {cid} rc={r.returncode}\n" + "\n".join("  " + x for x in detail)
    # A control's lines = its EREs in order; `  detail:` lines past the last ERE are allowed.
    errs = [x for x in r.stderr.splitlines() if x.strip()]
    ok = r.returncode == want_rc and len(lines) >= len(want) and all(
        re.fullmatch(w, x) for w, x in zip(want, lines[:len(want)], strict=True)) and all(
        x.startswith("  detail: ") for x in lines[len(want):]) and (
        cid not in STDERR or bool(errs) and re.fullmatch(STDERR[cid], errs[-1]) is not None)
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
    ids = [c for c in CONTROLS if not only or f"admit.control.{c}" == only]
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
