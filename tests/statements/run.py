#!/usr/bin/env python3
"""Acceptance: python3 -I tests/statements/run.py [--merged] [--unit U14] [-k substring].

MANIFEST status: `unmerged` = its unit is still ahead; `merged` = the gate's stage `statements-suite` runs it
(`--merged`); `stage:<name>` = merged too, but its command is the whole of that gate stage (every step judged: ten
minutes), which runs it once for both."""

import argparse
import csv
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1]))
from tests.statements import contracts, measure, reader, series  # noqa: E402, F401 — register the isolated suite.
from tests.statements.support import CASES, SEED, Consumer, Context  # noqa: E402 — load from this tree under -I.


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-k", action="append", default=[], metavar="TEXT", help="keep names containing TEXT")
    parser.add_argument("--unit", action="append", default=[])
    parser.add_argument("--merged", action="store_true")
    args = parser.parse_args()
    with (HERE / "MANIFEST.tsv").open(newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert rows and len(rows) == len(CASES) and {r["id"] for r in rows} == CASES.keys(), "MANIFEST vs cases"
    assert all(r["unit"] in {"U14", "U15", "U16", "U17", "U18", "U20"} and
               r["status"] in {"merged", "unmerged", "stage:steps"} for r in rows), "bad unit or status"
    selected = [r["id"] for r in rows if (not args.merged or r["status"] == "merged")
                and (not args.unit or r["unit"] in args.unit)
                and (not args.k or any(s in r["id"] for s in args.k))]
    if not selected:
        print("no matching cases", file=sys.stderr)
        return 1
    print(f"FVDEP_TEST_SEED={SEED} ({len(selected)} cases)", flush=True)
    times = {}
    failures = 0
    with tempfile.TemporaryDirectory(prefix="statements.") as tmp:
        client = Consumer(Path(tmp))
        for label in selected:
            start = time.monotonic()
            outcome = "PASS"
            detail = ""
            try:
                CASES[label](Context(label, client))
            except Exception as exc:
                failures += 1
                outcome = "FAIL"
                detail = ": " + " ".join(str(exc).split()) if str(exc) else f": {type(exc).__name__}"
            times[label] = time.monotonic() - start
            print(f"{outcome} {label} ({times[label]:.3f}s){detail[:900]}", flush=True)
    slow = max(times, key=lambda k: times[k])
    print(f"{len(times)} cases, {failures} failed; slowest {slow} ({times[slow]:.3f}s)")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
