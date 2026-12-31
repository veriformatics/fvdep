#!/usr/bin/env python3
"""A panic inside Lean while it compiled a module (stage lean-build, after its builds): Lean prints
"PANIC at ...", goes on with a default value + exits 0, so Lake calls the module built; the lines stand
in the module's trace alone (Lake's "log" there, replayed by every later build). The compiled
code = the checked term is an assumption of every delivery; such a panic says that the compiler broke
one of its own -> red, for every module of the three packages.
PLANTED = the one module that makes Lean's C emitter panic on purpose (a ledger fixture; nothing links
it): its panic must be found, else this reader is blind (a Lake that logs elsewhere).
A module without a trace = one that no target of lean-build builds: its warnings + lints reach nobody.
Prints <source>: <count> panics, the first ... or the missing trace, one line each. Exit 1 = findings.
Usage: python3 -I tools/check-panics.py (from anywhere; reads each package's .lake/build/lib/lean)."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MARK = "PANIC at "
PLANTED = "tool/FvdepLedgerFixtures/UnsafeRecBeside.lean"
# Package directory -> its sources, as git pathspecs (the library's package holds other packages too).
PACKAGES = {
    "": ["Fvdep*.lean", "Fvdep/**", "FvdepPreview/**", "FvdepProofs/**"],
    "tool": ["tool/**"],
    "steps": ["steps/**"],
}


def sources(specs: list[str]) -> list[str]:
    listed = subprocess.run(
        ["git", "ls-files", "-co", "--exclude-standard", "-z", "--", *(f":(glob){s}" for s in specs)],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout.split("\0")
    return [f for f in listed if f.endswith(".lean") and Path(f).name != "lakefile.lean" and (ROOT / f).is_file()]


def panics(trace: Path) -> list[str]:
    text = trace.read_text(encoding="utf-8")
    if MARK not in text:
        return []
    messages = [entry["message"] for entry in json.loads(text)["log"]]
    return [line for m in messages for line in m.splitlines() if MARK in line]


def main() -> int:
    problems: list[str] = []
    planted = False
    for package, specs in PACKAGES.items():
        found = sources(specs)
        if not found:
            problems.append(f"{package or '.'}: no module found")
        for source in found:
            module = Path(source).relative_to(package).with_suffix(".trace")
            trace = ROOT / package / ".lake" / "build" / "lib" / "lean" / module
            if not trace.is_file():
                problems.append(f"{source}: no trace: no target of lean-build builds it")
                continue
            lines = panics(trace)
            if source == PLANTED:
                planted = bool(lines)
            elif lines:
                problems.append(f"{source}: {len(lines)} panics while Lean compiled it, the first: {lines[0]}")
    if not planted:
        problems.append(f"{PLANTED}: its planted panic is not in its trace: this check reads nothing")
    for problem in problems:
        print(f"panics: {problem}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
