#!/usr/bin/env python3
"""U11 black-box suite; fixed expectations, one cache per case."""
from __future__ import annotations

import argparse
import csv
import importlib
import json
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(HERE.parent))
    __package__ = "updates"
from .harness import CASES, ROOT, SEED, Case, Context  # noqa: E402 — isolated suite imports.


def load() -> None:
    for path in sorted(HERE.glob("cases_*.py")):
        importlib.import_module("." + path.stem, package=__package__)


def manifest(write: bool) -> None:
    rows = [(test.id, test.clause, test.expectation) for test in sorted(CASES.values(), key=lambda c: c.id)]
    path = HERE / "MANIFEST.tsv"
    if write:
        with path.open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(["id", "clause", "expectation"])
            writer.writerows(rows)
    else:
        with path.open(newline="") as stream:
            assert list(csv.reader(stream, delimiter="\t")) == [["id", "clause", "expectation"], *map(list, rows)], "MANIFEST.tsv != cases"


INDEX = {"index", "small-index", "variants-index"}
HEAVY = INDEX | {"proof", "variants"}
Outcome = tuple[str, list[dict[str, Any]], str, float]


def execute(test: Case, fvdep: Path, dev: Path, workspace: Path, seed: Path | None, variants: Path | None, small: Path | None) -> Outcome:
    start = time.monotonic()
    context = Context(fvdep, dev, workspace, seed=seed if test.setup in {"proof", "variants"} else None, variants=variants, small=small)
    outcome = "PASS"
    detail = ""
    try:
        test.run(context)
    except Exception as exc:
        outcome, detail = "FAIL", f"{type(exc).__name__}: {str(exc)[:2800]}"
    finally:
        context.close()
    return outcome, context.observations, detail, time.monotonic() - start


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fvdep", type=Path)
    parser.add_argument("--dev", type=Path)
    parser.add_argument("--jobs", type=int, default=4, choices=range(1, 5))
    parser.add_argument("--only", action="append", default=[], help="Substring(s) of case ids (union).")
    parser.add_argument("--exact", action="append", default=[], help="Exact id(s), also selected.")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--write-manifest", action="store_true")
    parser.add_argument("--observations", action="store_true", help="JSON evidence of each CLI invocation.")
    args = parser.parse_args()
    load()
    manifest(args.write_manifest)
    if args.write_manifest:
        return 0
    selected = [test for test in CASES.values() if not (args.only or args.exact)
                or any(text in test.id for text in args.only) or test.id in args.exact]
    if not selected or (set(args.exact) - CASES.keys()):
        parser.error("no matching cases or unknown exact id")
    if args.list:
        for test in sorted(selected, key=lambda c: c.id):
            print(f"{test.id}\t{test.clause}\t{test.expectation}")
        return 0
    if not args.fvdep or not args.dev:
        parser.error("--fvdep and --dev required")
    fvdep, dev = args.fvdep.resolve(strict=True), args.dev.resolve(strict=True)
    if not all(os.access(path, os.X_OK) for path in (fvdep, dev)):
        parser.error("both binaries must be executable")
    # Every run that may spawn the sandbox must first establish the outer PID containment.
    subprocess.run(["bash", str(ROOT / "tools/pidns-check.sh")], cwd=ROOT, check=True)
    start = time.monotonic()
    print(f"seed={os.environ.get('FVDEP_TEST_SEED', str(SEED))}; tests={len(selected)}; jobs={args.jobs}", flush=True)
    durations: list[tuple[float, str]] = []
    failures = 0
    # Avoid filling the vflab unit's sized /tmp tmpfs with duplicated fixture trees and build artifacts.
    scratch = ROOT / ".lake"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="updates-") as directory:
        workspace = Path(directory)
        seed: Path | None = None
        variants: Path | None = None
        small: Path | None = None
        if any(test.setup in {"proof", "variants"} for test in selected):
            from .fixtures import build_seed
            seed = build_seed(fvdep, dev, workspace)
        if any(test.setup in {"variants", "variants-index", "variants-light"} for test in selected):
            from .fixtures import build_variants
            variants = build_variants(fvdep, dev, workspace)
        if any(test.setup == "small-index" for test in selected):
            from .fixtures import build_small
            small = build_small(fvdep, dev, workspace)
        # No two index builders; no more than two substantial cases in the 7-GiB vflab unit.
        # Dispatch eligible work instead of blocking worker threads on those resource limits.
        pending = sorted(selected, key=lambda c: (0 if c.setup in INDEX else 1 if c.setup in HEAVY else 2, c.id))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            running: dict[Future[Outcome], Case] = {}
            while pending or running:
                while len(running) < args.jobs and pending:
                    indexes = sum(test.setup in INDEX for test in running.values())
                    heavy = sum(test.setup in HEAVY for test in running.values())
                    slot = next((i for i, test in enumerate(pending)
                                 if (test.setup not in INDEX or indexes == 0)
                                 and (test.setup not in HEAVY or heavy < 2)), None)
                    if slot is None:
                        break
                    test = pending.pop(slot)
                    running[pool.submit(execute, test, fvdep, dev, workspace, seed, variants, small)] = test
                completed, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in sorted(completed, key=lambda f: running[f].id):
                    test = running.pop(future)
                    outcome, observations, detail, elapsed = future.result()
                    print(f"{outcome} {test.id}" + (f": {detail.replace(chr(10), ' ')}" if detail else ""), flush=True)
                    if args.observations:
                        print("OBS " + json.dumps({"id": test.id, "outcome": outcome, "calls": observations,
                                                    "seconds": round(elapsed, 3)}, ensure_ascii=True), flush=True)
                    failures += outcome != "PASS"
                    durations.append((elapsed, test.id))
    slowest = max(durations)
    print(f"Slowest case: {slowest[1]} {slowest[0]:.2f}s")
    print(f"tests={len(selected)} passed={len(selected)-failures} failed={failures} wall={time.monotonic()-start:.2f}s")
    return min(failures, 255)


if __name__ == "__main__":
    sys.exit(main())
