#!/usr/bin/env python3
"""U13 contract suite: fvdep-grow + the dev clock seam, with no live HTTP."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.dont_write_bytecode = True
h = importlib.import_module("growth.harness")

GROUPS = ("state_cases", "rank_cases", "scheduler_cases", "ecosystem_cases", "attempt_cases", "admission_cases",
          "fault_cases")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("grow", "dev", "fvdep"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--jobs", type=int, default=4, choices=range(1, 5))
    parser.add_argument("--only", default="", help="Keep case IDs containing this substring.")
    parser.add_argument("--list", action="store_true", help="Print the case manifest without running it.")
    parser.add_argument("--evidence", action="store_true", help="Append each case's result as JSON.")
    args = parser.parse_args()
    cases: list[h.Case] = []
    for group in GROUPS:
        importlib.import_module("growth." + group).register(cases)
    rows = [["id", "clause", "expectation"], *[[c.id, c.clause, c.expectation] for c in cases]]
    assert len({c.id for c in cases}) == len(cases), "duplicate case ID"
    selected = [c for c in cases if args.only in c.id]
    if args.list:
        csv.writer(sys.stdout, delimiter="\t", lineterminator="\n").writerows(rows)
        return 0
    if not selected:
        parser.error("no cases selected")
    if any(getattr(args, name) is None for name in ("grow", "dev", "fvdep")):
        parser.error("--grow, --dev and --fvdep are required to run cases")
    with (h.HERE / "MANIFEST.tsv").open(encoding="utf-8", newline="") as manifest:
        assert list(csv.reader(manifest, delimiter="\t")) == rows, "growth manifest differs from registrations"
    bins = {name: getattr(args, name).resolve() for name in ("grow", "dev", "fvdep")}
    missing = [f"--{name} {path.name}" for name, path in bins.items()
               if not path.is_file() or not os.access(path, os.X_OK)]
    # A negative preflight case can reach the sandbox if its guard regresses.
    if not missing:
        guard = subprocess.run(["bash", str(h.ROOT / "tools/pidns-check.sh")], check=False)
        if guard.returncode:
            return guard.returncode
    seed = int(os.environ.get("FVDEP_TEST_SEED", "0x13F7DE9"), 0)
    print(f"growth: seed={seed:#x} cases={len(selected)} jobs={args.jobs}", flush=True)
    start = time.monotonic()
    outcomes = []
    with tempfile.TemporaryDirectory(prefix="fvdep-growth-") as tmp:
        suite = h.Suite(Path(tmp).resolve(), bins, seed, missing)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            ordered = sorted(enumerate(selected), key=lambda pair: not pair[1].admission)
            futures = [pool.submit(suite.run, i, case) for i, case in ordered]
            for task in futures:
                result = task.result()
                suffix = " | " + json.dumps(result, ensure_ascii=True) if args.evidence else ""
                issue = f": {result['error']}" if result["error"] else ""
                print(f"{result['verdict']} {result['id']}{issue}{suffix}", flush=True)
                outcomes.append(result)
    failures = sum(r["verdict"] == "FAIL" for r in outcomes)
    slowest = max(outcomes, key=lambda r: r["seconds"])
    print(f"Slowest: {slowest['id']} {slowest['seconds']:.3f}s")
    print(f"growth: {len(outcomes) - failures} passed, {failures} failed, {time.monotonic() - start:.3f}s")
    # POSIX exit status is one byte: an all-red run must not wrap to green.
    return min(255, failures)


if __name__ == "__main__":
    sys.exit(main())
