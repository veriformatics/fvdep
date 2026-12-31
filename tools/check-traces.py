#!/usr/bin/env python3
"""A module's build says nothing (stage lean-build, after its builds): a panic inside Lean ends in a
default value + exit 0, so Lake calls the module built + its C ships; the panic's text (any text: "PANIC
at ...", "Error: index out of bounds", what the caller of `panic` wrote) stands in the module's trace
alone (Lake's "log" there, replayed by every later build). The compiled code = the checked term is an
assumption of every delivery -> any entry but Lake's own command lines = red, for every module of the
three packages: no list of a panic's spellings. SPEAK = the ledger fixtures that must say something
(nothing links them): each says its message + nothing beside it, else this reader is blind (a Lake that
logs elsewhere). A trace that is missing, unreadable or synthetic (its artifacts restored from Lake's
cache, its log lost) = red too. Prints one line per finding. Exit 1 = findings.
Usage: python3 -I tools/check-traces.py (from anywhere; reads each package's .lake/build/lib/lean)
     | --modules PACKAGE-DIRECTORY: its modules, one a line, as targets of `lake build` (lean-build names
each: Lake refuses one outside every library + leaves no trace older than its source); a file name that
needs Lean's quotes (a space splits one target into two) = refused."""

from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
# Each pattern = the whole message: words of a panic behind the expected ones make it another.
SPEAK = {
    "tool/FvdepLedgerFixtures/DocHashOracle.lean": r"\S+: ORACLE_HASH_DECIMAL=\d+",
    "tool/FvdepLedgerFixtures/NotTheorem.lean": r"\S+: Definition `proof` is a proposition; .*\n\nNote: .*",
    "tool/FvdepLedgerFixtures/Sorry.lean": r"\S+: declaration uses `sorry`",
    # Its hand-written `_unsafe_rec` makes Lean's C emitter panic.
    "tool/FvdepLedgerFixtures/UnsafeRecBeside.lean": r"stderr:(\n(PANIC at .*| *))+",
}
# Package directory -> its sources, as git pathspecs (the library's directory holds other packages too).
PACKAGES = {
    ".": ["Fvdep*.lean", "Fvdep/**", "FvdepPreview/**", "FvdepProofs/**"],
    "tool": ["tool/**"],
    "steps": ["steps/**"],
}


def sources(package: str) -> list[Path]:
    """The package's modules, as paths from its directory."""
    listed = subprocess.run(
        ["git", "ls-files", "-co", "--exclude-standard", "-z", "--", *(f":(glob){s}" for s in PACKAGES[package])],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout.split("\0")
    files = [Path(f).relative_to(package) for f in listed if f.endswith(".lean") and (ROOT / f).is_file()]
    return [f for f in files if f != Path("lakefile.lean")]


def finding(trace: Path, speech: str) -> str:
    """What is wrong with a module's trace, whose build must say SPEECH alone; empty = nothing."""
    if not trace.is_file():
        return "no trace"
    try:
        read = json.loads(trace.read_text(encoding="utf-8"))
        entries = [(entry["level"], entry["message"]) for entry in read["log"]]
        synthetic = read["synthetic"]
        if not isinstance(read["log"], list) or not all(isinstance(text, str) for entry in entries for text in entry):
            raise TypeError("its log is no list of messages")
    except (ValueError, KeyError, TypeError) as why:
        return f"an unreadable trace ({type(why).__name__}: {why})"
    if synthetic is not False:
        return "its artifacts came from a cache, without what Lean said while it compiled them"
    said = [message for level, message in entries if level != "trace"]
    if speech:
        if not said:
            return f"it no longer says {speech!r}: this check reads nothing"
        said = [message for message in said if not re.fullmatch(speech, message)]
    if said:
        head = " | ".join(line.strip() for line in said[0].splitlines()[:2])
        return f"Lean said while it compiled it: {head[:300]}"
    return ""


def main() -> int:
    if len(sys.argv) == 3 and sys.argv[1] == "--modules" and sys.argv[2] in PACKAGES:
        modules = [source.with_suffix("").parts for source in sources(sys.argv[2])]
        quoted = [m for m in modules if not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", part) for part in m)]
        for module in quoted:
            print(f"traces: {'/'.join(module)}.lean: no plain module name: rename the file", file=sys.stderr)
        for module in modules:
            print("+" + ".".join(module))
        return 1 if quoted else 0
    if len(sys.argv) != 1:
        print("usage: tools/check-traces.py [--modules PACKAGE-DIRECTORY]", file=sys.stderr)
        return 2
    problems: list[str] = []
    unheard = set(SPEAK)
    for package in PACKAGES:
        for source in sources(package):
            name = (Path(package) / source).as_posix()
            unheard.discard(name)
            trace = ROOT / package / ".lake" / "build" / "lib" / "lean" / source.with_suffix(".trace")
            if what := finding(trace, SPEAK.get(name, "")):
                problems.append(f"{name}: {what}")
    problems += [f"{name}: this fixture is gone: this check has lost a control" for name in sorted(unheard)]
    for problem in problems:
        print(f"traces: {problem}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
