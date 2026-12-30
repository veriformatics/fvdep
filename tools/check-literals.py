#!/usr/bin/env python3
"""Big literals in the compiled C (stage lean-build, after its builds): in every shipped module's C
(tool/FvdepCore/**, tool/FvdepIO/** + the shipped executables' root modules), lean_cstr_to_nat = a
GMP parse of a decimal literal stays inside _init_ functions: once at start, never per evaluation.
Lean writes a literal below 2^64 as a machine word + moves one from 2^63 up into a closed term's
_init_ itself; a toolchain that stops, or compiler.extract_closed false in a module, is red here.
What stands inside a string literal is no code (the embedded text of c/wasm/number.c defines that
function): strings are emptied before the search.
Prints <C file>: <function> per finding, or a shipped module without its C. Exit 1 = findings.
Usage: python3 -I tools/check-literals.py (from anywhere; reads tool/.lake/build/ir)."""

from __future__ import annotations

from pathlib import Path
import re
import sys

TOOL = Path(__file__).resolve().parents[1] / "tool"
IR = TOOL / ".lake" / "build" / "ir"
ROOTS = ("Main", "StepMain", "ParseMain", "GrowMain", "FvdepCore", "FvdepIO")
# An emitted definition's first line: return type, name, parameters, the opening brace.
HEAD = re.compile(r"^\S.*?\b(\w+)\([^()]*\)\s*\{$")
STRING = re.compile(r'"(?:[^"\\]|\\.)*"')


def shipped() -> list[Path]:
    files = [TOOL / f"{root}.lean" for root in ROOTS]
    files += sorted((TOOL / "FvdepCore").rglob("*.lean")) + sorted((TOOL / "FvdepIO").rglob("*.lean"))
    return [f.relative_to(TOOL).with_suffix(".c") for f in files]


def main() -> int:
    problems: list[str] = []
    for rel in shipped():
        path = IR / rel
        if not path.is_file():
            problems.append(f"{rel}: not built")
            continue
        function = "(no function)"
        for line in path.read_text(encoding="utf-8").splitlines():
            if head := HEAD.match(line):
                function = head[1]
            elif "lean_cstr_to_nat(" in STRING.sub('""', line) and not function.startswith("_init_"):
                problems.append(f"{rel}: {function} parses a decimal literal at each call")
    for problem in problems:
        print(f"literals: {problem}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
