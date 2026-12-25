#!/usr/bin/env python3
"""The source rule's cases (contract U2 L5; `fvdep-ledger --source-files`, tool/FvdepLedger/Source.lean):
each text → exactly its findings, in one run of the checker. Prints PASS|FAIL per case, exit 1 = a
failed one. Usage: python3 -I tests/ledger/source.py CHECKER… (its command line up to the mode)."""

from __future__ import annotations

from pathlib import Path
import re
import subprocess
import sys
import tempfile

FIXTURES = "FvdepLedgerFixtures"
# id, the module's text, its findings ("LINE: WHAT").
CASES: list[tuple[str, str, list[str]]] = [
    ("clean", "import Init\n\nnamespace A\n/-- @[csimp] -/\n@[inline] def a : Nat := 1\nend A\n", []),
    ("comment-string", '/- @[csimp] macro -/ -- initialize\ndef s := "@[init] macro"\n', []),
    ("command-words-as-names", "inductive E where\n  | syntax (l : Nat)\n  | opaque\ndef g : E := .syntax 1\n", []),
    ("csimp", "def f := 1\ndef g := 1\n@[csimp] theorem t : @f = @g := rfl\n", ["3: attribute csimp"]),
    ("csimp-beside", "@[inline, csimp] def f := 1\n", ["1: attribute csimp"]),
    (
        "csimp-local",
        "def f := 1\ndef g := 1\n@[local csimp] theorem t : @f = @g := rfl\n",
        ["3: attribute local csimp", "3: attribute csimp"],
    ),
    ("simp-scoped", "@[scoped simp] theorem t : 1 = 1 := rfl\n", ["1: attribute scoped simp"]),
    # A quote inside an interpolated string's code: no text rule keeps count past it.
    (
        "csimp-between-quotes",
        "def a : String := s!\"{ '\"' }\"\n@[local csimp] theorem t : @a = @a := rfl\ndef b : Char := '\"'\n",
        ["2: attribute local csimp", "2: attribute csimp"],
    ),
    ("attribute-command", "attribute [csimp] foo\n", ["1: command attribute", "1: attribute csimp"]),
    ("init", "@[init act] def a : Nat := 3\n", ["1: attribute init"]),
    ("initialize-indented", "  initialize x : Nat ← pure 1\n", ["1: command initialize"]),
    ("initialize-in", "open Nat in initialize pure ()\n", ["1: command initialize"]),
    ("macro-behind", 'def a := 1 macro "x" : term => `(1)\n', ["1: command macro"]),
    ("macro-mutual", 'mutual\ndef a := 1\nmacro "x" : term => `(1)\nend\n', ["3: command macro"]),
    ("simproc", "dsimproc_decl p (1) := fun _ => return .continue\n", ["1: command command_Dsimproc_decl_(_):=_"]),
    ("eval", "#eval 1\n", ["1: command eval"]),
    ("run-tac", "theorem t : True := by\n  run_tac pure ()\n  trivial\n", ["2: program runTac"]),
    ("by-elab", "def a : Nat := by_elab\n  return default\n", ["1: program byElab"]),
    ("option", "set_option compiler.extract_closed false in\ndef a := 1\n", ["1: option compiler.extract_closed"]),
    ("option-bound", "set_option maxHeartbeats 400000 in\ndef a := 1\n", []),
    ("unsafe-rec", "unsafe def f._unsafe_rec (n : Nat) : Nat := n\n", ["1: name f._unsafe_rec"]),
    (
        "unsafe-rec-where",
        "def f (n : Nat) : Nat := g n\nwhere\n  g n := n\n  _unsafe_rec (n : Nat) : Nat := 7\n",
        ["4: name _unsafe_rec"],
    ),
    ("unread", "def a := )\n", ["1: unread: Lean's parser refuses the text"]),
]


def main() -> int:
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        files = [Path(tmp, f"{name}.lean") for name, _, _ in CASES]
        for file, (_, text, _) in zip(files, CASES, strict=True):
            file.write_text(text, encoding="utf-8")
        run = subprocess.run([*sys.argv[1:], "--source-files", *files], capture_output=True, text=True, check=False)
    found = run.stderr.splitlines()
    for file, (name, _, want) in zip(files, CASES, strict=True):
        head = f"ledger: {file}: source: line "
        got = [line.removeprefix(head) for line in found if line.startswith(head)]
        failed += got != want
        print(f"{'PASS' if got == want else 'FAIL'} source.{name}" + ("" if got == want else f": {got}, want {want}"))
    total = sum(len(want) for _, _, want in CASES)
    ends = run.returncode == 1 and len(found) == total and run.stdout == f"source: {len(CASES)} modules, {total} findings\n"
    print(f"{'PASS' if ends else 'FAIL'} source.run" + ("" if ends else f": exit {run.returncode}, {run.stdout!r} {found}"))
    # The programs' modules come from the built environment: a finding in an import of the root named.
    run = subprocess.run([*sys.argv[1:], "--source", f"{FIXTURES}.CsimpImported"], capture_output=True, text=True, check=False)
    imported = run.returncode == 1 and re.fullmatch(
        rf"ledger: {FIXTURES}\.CsimpOwned: source: line \d+: attribute csimp\n", run.stderr
    )
    print(f"{'PASS' if imported else 'FAIL'} source.imported" + ("" if imported else f": exit {run.returncode}, {run.stderr!r}"))
    return 1 if failed or not ends or not imported else 0


if __name__ == "__main__":
    sys.exit(main())
