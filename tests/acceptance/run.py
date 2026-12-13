#!/usr/bin/env python3
"""Run the contract-only suite: python3 -I tests/acceptance/run.py [--merged] [--unit U1] [--jobs N]."""
from __future__ import annotations

import argparse
import csv
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
from harness import CASES, SEED, SEED_ENV, Context  # noqa: E402 — isolated mode loads only this suite.

SEED_MIN = 4  # fewer selected cases run cold (one case alone = the unseeded path)
# The cases that build or admit a library (≈ 3 GB each): gate stages `acceptance-library-1` + `-2` (its two halves,
# one CI shard each); every other = `acceptance`.
# Start order = this order: the admissions are the longest single cases (the pool's makespan).
LIBRARY_BUILDS = ("library.admit-", "updates.retraction.", "library.index-", "library.identity-",
                  "library.latest-numeric-version", "library.project-snapshot",
                  "updates.observed-retraction-persists", "updates.development-retracted-proof",
                  "updates.status-test-evidence-before-retraction", "updates.outdated.",
                  "updates.fetch-failed-keeps-last-time", "updates.diff-compat",
                  "updates.default-skips-retracted-latest", "updates.pin-move-rechecks-all",
                  "updates.status-global-disagreement-first", "updates.upgrade-")
LAUNCH = ("base64.encode", "base64.decode", "base64.encode_url", "base64.decode_url", "semver.parse", "semver.compare")


def load() -> dict[str, str]:
    for path in sorted(HERE.glob("test_*.py")):
        spec = importlib.util.spec_from_file_location(path.stem, path)
        assert spec is not None and spec.loader is not None
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    with (HERE / "MANIFEST.tsv").open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    assert rows, "MANIFEST.tsv is empty"
    assert len({row["id"] for row in rows}) == len(rows), "duplicate MANIFEST id"
    assert set(CASES) == {row["id"] for row in rows}, "MANIFEST and discovered cases differ"
    for row in rows:
        test = CASES[row["id"]]
        assert list(row) == ["id", "unit", "source", "predicate", "kind", "status"]
        assert row["status"] in {"merged", "unmerged"}, (row["id"], row["status"])
        for field in ("unit", "source", "predicate", "kind"):
            assert row[field] == getattr(test, field), (row["id"], field)
    return {row["id"]: row["status"] for row in rows}


def build_seed(root: Path) -> str | None:
    """One warm cache per run (setup built once; fvdep validates every seeded entry + the toolchain record at
    use, so the cases' checks are unchanged): T1's fingerprint record + the tree's library fills, made through
    the public CLI — `fvdep oracle <op>@1.0.0` on an empty batch per launch operation (K3's fills + the view;
    no evaluation step). A failure here = a cold run: the cases report what is wrong."""
    start = time.monotonic()
    context = Context()
    try:
        context.env["FVDEP_CACHE"] = str(root / "cache")
        context.library()
        with ThreadPoolExecutor(max_workers=3) as pool:
            results = list(pool.map(lambda op: context.call("oracle", f"{op}@1.0.0", data=""), LAUNCH))
        for result in results:
            if result.returncode != 0:
                why = (result.stderr.strip().splitlines() or [f"exit {result.returncode}"])[-1]
                print(f"seed: unavailable ({why})", flush=True)
                return None
    except (AssertionError, OSError) as exc:
        print(f"seed: unavailable ({type(exc).__name__}: {exc})", flush=True)
        return None
    finally:
        context.close()
    entries = sum(1 for _ in (root / "cache/build/v1/entries").glob("*"))
    print(f"seed: {entries} entries in {time.monotonic() - start:.1f} s", flush=True)
    return str(root / "cache")


def run_case(test) -> bool:
    """One case → its PASS/FAIL line (+ the traceback of an unexpected exception) on stdout."""
    context = None
    try:
        # Preflight every case, including properties, before creating any fixture.
        context = Context()
        test.run(context)
    except Exception as exc:
        print(f"FAIL {test.id}: {type(exc).__name__}: {exc}", flush=True)
        if not isinstance(exc, AssertionError):
            traceback.print_exc(file=sys.stdout)
        return False
    else:
        print(f"PASS {test.id}", flush=True)
        return True
    finally:
        if context is not None:
            context.close()


def worker(case_id: str) -> tuple[bool, str, str, float]:
    """`--case ID` in its own process (a Context per case; fvdep's state + temp dirs per Context)."""
    start = time.monotonic()
    proc = subprocess.run([sys.executable, "-I", str(Path(__file__).resolve()), "--case", case_id],
                          capture_output=True, text=True, encoding="utf-8", errors="replace", check=False)
    out = proc.stdout
    passed = proc.returncode == 0 and f"PASS {case_id}\n" in out
    if not passed and f"FAIL {case_id}:" not in out:
        out += f"FAIL {case_id}: the case's process exited with code {proc.returncode}\n"
    return passed, out, proc.stderr, time.monotonic() - start


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="List selected MANIFEST ids without invoking fvdep.")
    parser.add_argument("--merged", action="store_true",
                        help="Select the cases merged into the gate (MANIFEST status merged).")
    parser.add_argument("--unit", choices=[f"U{i}" for i in range(1, 16)])
    parser.add_argument("-k", default="", metavar="SUBSTRING", help="Select ids containing this text.")
    parser.add_argument("--part", choices=("library", "library-1", "library-2", "rest"),
                        help="library = the cases that build or admit a library (library-1, library-2 = its two "
                             "halves: a snake over its order, each in its own CI job); rest = every other case.")
    parser.add_argument("--jobs", type=int, metavar="1-8", default=os.environ.get("FVDEP_ACCEPTANCE_JOBS", "3"),
                        help="Cases at once, each in its own process (default FVDEP_ACCEPTANCE_JOBS, else 3).")
    parser.add_argument("--case", metavar="ID", help="Run exactly this case in this process (the parallel worker).")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 8:
        parser.error("--jobs (FVDEP_ACCEPTANCE_JOBS) must be 1-8")
    status = load()
    if args.case is not None:
        return 0 if run_case(CASES[args.case]) else 1
    library = args.part is not None and args.part.startswith("library")
    selected = [test for test in CASES.values()
                if (args.unit is None or test.unit == args.unit)
                and (not args.merged or status[test.id] == "merged")
                and (args.part is None or library == test.id.startswith(LIBRARY_BUILDS))]
    selected.sort(key=lambda test: (int(test.unit[1:]), test.id))
    if library:
        selected.sort(key=lambda test: next(i for i, p in enumerate(LIBRARY_BUILDS) if test.id.startswith(p)))
    if args.part in ("library-1", "library-2"):
        # A half = a snake over the order (rows of two, every other row reversed: the long admissions
        # spread), dealt before -k narrows, so a narrowed case keeps its half.
        half = int(args.part[-1]) - 1
        selected = [test for i, test in enumerate(selected) if (i % 2 if i // 2 % 2 == 0 else 1 - i % 2) == half]
    selected = [test for test in selected if args.k in test.id]
    if not selected:
        parser.error("no tests match the selection")
    if args.list:
        for test in selected:
            print(f"{test.id}\t{test.unit}\t{test.kind}\t{test.predicate}")
        return 0
    print(f"seed={SEED} (0x{SEED:x}); tests={len(selected)}; jobs={args.jobs}", flush=True)
    seed_root = None
    if len(selected) >= SEED_MIN and not os.environ.get("FVDEP_ACCEPTANCE_COLD"):
        seed_root = Path(tempfile.mkdtemp(prefix="fvdep-acceptance-seed-"))
        seed = build_seed(seed_root)
        if seed:
            os.environ[SEED_ENV] = seed
    try:
        return run_selected(selected, args.jobs)
    finally:
        if seed_root is not None:
            shutil.rmtree(seed_root, ignore_errors=True)


def run_selected(selected, jobs: int) -> int:
    failures = 0
    durations = []
    if jobs == 1:
        for test in selected:
            start = time.monotonic()
            failures += not run_case(test)
            durations.append((time.monotonic() - start, test.id))
    else:
        # Results print in case order: a case's lines wait for the cases before it.
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            runs = [(test.id, pool.submit(worker, test.id)) for test in selected]
            for case_id, run in runs:
                passed, out, err, seconds = run.result()
                sys.stdout.write(out)
                sys.stdout.flush()
                sys.stderr.write(err)
                sys.stderr.flush()
                failures += not passed
                durations.append((seconds, case_id))
    print("Slowest tests:")
    for seconds, id in sorted(durations, reverse=True)[:None if os.environ.get("FVDEP_ACCEPTANCE_TIMES") else 5]:
        print(f"  {id} {seconds:.3f}s")
    print(f"tests={len(selected)} passed={len(selected) - failures} failed={failures}")
    # POSIX status is one byte: 256 failures must never become a false green.
    return min(failures, 255)


if __name__ == "__main__":
    sys.exit(main())
