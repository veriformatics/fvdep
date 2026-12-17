#!/usr/bin/env python3
"""U12 blind suite; all inputs are data; all fvdep execution goes through its CLI."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from time import monotonic
from typing import Any

# -I excludes the script directory. Only suite-owned modules live here.
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.dont_write_bytecode = True
from tests.scan.harness import CASES, Case, Context, seed_library  # noqa: E402 — -I needs the explicit root above

GROUPS = ("command_cases", "syntax_cases", "pnpm_cases", "npm_cases", "cargo_cases", "uv_cases",
          "lake_cases", "class_cases", "budget_cases")
SEED = 0xF4DE_0012


def clean(text: str) -> str:
    return re.sub(r"/" + r"home/[^\s'\"()]+", "<home-path>", text.replace("\n", "\\n"))


def run_one(case: Case, tmp: Path, bin_path: Path, library: Path, pin: str) -> tuple[dict[str, Any], float]:
    since = monotonic()
    with tempfile.TemporaryDirectory(dir=tmp, prefix=case.id + "-") as where:
        ctx = Context(Path(where), bin_path, library, pin)
        result = dict(id=case.id, verdict="pass", calls=ctx.calls)
        try:
            case.fn(ctx)
            assert ctx.calls, "no public command observed"
        except Exception as exc:
            result["verdict"] = "fail"
            detail = clean(str(exc).replace(where, "$CASE"))[:900]
            print(f"FAIL {case.id}: {type(exc).__name__}: {detail}", flush=True)
        else:
            print(f"PASS {case.id}", flush=True)
        for observation in ctx.calls:
            if observation["stderr"] is not None:
                observation["stderr"] = clean(observation["stderr"])
    return result, monotonic() - since


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fvdep", type=Path)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--only", default="", help="case-id substring")
    parser.add_argument("--manifest", action="store_true", help="print case registry as TSV; no commands executed")
    parser.add_argument("--record", type=Path, help="write per-case CLI observations as JSONL")
    args = parser.parse_args()
    for name in GROUPS:
        importlib.import_module(f"tests.scan.{name}")
    cases = sorted(CASES, key=lambda c: c.id)
    assert len(set(c.id for c in cases)) == len(cases), "repeated case id"
    if args.manifest:
        print("id\tclause\texpectation")
        for c in cases:
            print(c.id, c.clause, c.expects, sep="\t")
        return 0
    if args.fvdep is None:
        parser.error("--fvdep is required")
    bin_path = args.fvdep.resolve()
    if not bin_path.is_file() or not os.access(bin_path, os.X_OK):
        parser.error(f"not an executable: {bin_path}")
    selected = [c for c in cases if args.only in c.id]
    if not selected:
        parser.error(f"no case id contains {args.only!r}")
    since = monotonic()
    seed = int(os.environ.get("FVDEP_TEST_SEED", str(SEED)), 0)
    print(f"scan-suite: {len(selected)}/{len(cases)} cases; jobs={args.jobs}; seed={seed}", flush=True)
    with tempfile.TemporaryDirectory(prefix="fvdep-scan-") as where:
        tmp = Path(where).resolve()
        library = tmp / "seed"
        pin = seed_library(library)
        # Million-record / 64-MiB output cases must not multiply the peak by --jobs.
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            running = [pool.submit(run_one, c, tmp, bin_path, library, pin) for c in selected if not c.heavy]
            results = [task.result() for task in running]
        results.extend(run_one(c, tmp, bin_path, library, pin) for c in selected if c.heavy)
    if args.record is not None:
        with args.record.open("w", encoding="utf-8") as file:
            for evidence, _ in sorted(results, key=lambda p: p[0]["id"]):
                file.write(json.dumps(evidence, ensure_ascii=True, sort_keys=True) + "\n")
    worst, elapsed = max(results, key=lambda p: p[1])
    failed = sum(e["verdict"] == "fail" for e, _ in results)
    print(f"scan-suite: {len(results) - failed} passed; {failed} failed; {monotonic() - since:.2f}s; "
          f"slowest {worst['id']} ({elapsed:.2f}s)")
    return min(failed, 255)


if __name__ == "__main__":
    raise SystemExit(main())
