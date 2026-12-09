#!/usr/bin/env python3
"""Blind U10 CLI suite; contract inputs, independent expectations, one cache per run."""
from __future__ import annotations

import argparse
import csv
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DEFAULT_SEED = 0xF4DE_1001
GROUPS = ("schema_cases", "library_cases", "admit_cases", "command_cases")
sys.dont_write_bytecode = True


def load(name: str) -> Any:
    spec = importlib.util.spec_from_file_location("profile_tests_" + name, HERE / (name + ".py"))
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def compact(value: Any, cap: int = 400) -> str:
    text = repr(value)
    return text if len(text) <= cap else text[:cap] + f"… ({len(text)} chars)"


def eq(got: Any, want: Any, at: str = "") -> None:
    assert got == want, f"{at}: got={compact(got)} want={compact(want)}"


class FixtureError(Exception):
    """A fixture/preflight failure = no product credit."""


@dataclass
class Case:
    id: str
    clause: str
    expectation: str
    check: Callable[[Context], None]


@dataclass
class Result:
    code: int
    out: bytes
    err: bytes
    argv: list[str]

    @property
    def last(self) -> str:
        return next(iter(self.err.decode(errors="replace").splitlines()[-1:]), "")

    @property
    def lines(self) -> list[str]:
        return self.out.decode(errors="strict").splitlines()

    def expect(self, code: int, out: bytes | None = None, last: str | None = None) -> None:
        eq(self.code, code, "exit")
        if out is not None:
            eq(self.out, out, "stdout")
        if last is not None:
            eq(self.last, last, "last stderr line")

    def evidence(self) -> dict[str, Any]:
        err = self.err.decode(errors="replace").splitlines()
        out = self.out.decode(errors="replace").splitlines()
        return {"argv": self.argv, "exit": self.code, "stderr": err[0] if err else "",
                "last_stderr": err[-1] if err else "", "stdout_prefix": (out[0][:240] if out else "")}


class Suite:
    def __init__(self, args: argparse.Namespace, work: Path):
        self.args, self.work = args, work
        self.root, self.here, self.fx = ROOT, HERE, load("fixtures")
        self.api_root = args.fixture_api.resolve() if args.fixture_api else self.root
        self.seed = int(os.environ.get("FVDEP_TEST_SEED", str(DEFAULT_SEED)), 0)
        self.cases: list[Case] = []
        self.memo: dict[str, Future[Any]] = {}
        self.lock = threading.Lock()
        # Index's live Lean environment is larger than the small fixture sources suggest.
        self.heavy = threading.BoundedSemaphore(min(args.jobs, 2))
        self.cache = work / "cache"
        self.cache.mkdir()

    def add(self, name: str, clause: str, expectation: str, check: Callable[[Context], None]) -> None:
        self.cases.append(Case(name, clause, expectation, check))

    def once(self, key: str, make: Callable[[], Any]) -> Any:
        with self.lock:
            existing = key in self.memo
            future = self.memo.setdefault(key, Future())
        if not existing:
            try:
                future.set_result(make())
            except BaseException as exc:
                future.set_exception(exc)
        return future.result()


class Context:
    def __init__(self, suite: Suite, work: Path):
        self.suite, self.fx, self.work = suite, suite.fx, work
        self.work.mkdir(parents=True)
        self.env = {**os.environ, "FVDEP_CACHE": str(suite.cache),
                    "FVDEP_LIBRARY_URL": str(work / "unused-source")}
        self.observations: list[dict[str, Any]] = []

    def call(self, args: list[str], *, cwd: Path | None = None, data: bytes = b"", dev: bool = False,
             env: dict[str, str] | None = None, heavy: bool = False) -> Result:
        binary = self.suite.args.dev if dev else self.suite.args.fvdep
        label = "fvdep-dev" if dev else "fvdep"
        argv = [label, *args]
        try:
            if heavy:
                self.suite.heavy.acquire()
            proc = subprocess.run([str(binary.resolve()), *args], cwd=cwd or self.work,
                                  env={**self.env, **(env or {})}, input=data, capture_output=True,
                                  timeout=1800, check=False)
        except subprocess.TimeoutExpired as exc:
            raise FixtureError(f"product command timed out: {argv}") from exc
        finally:
            if heavy:
                self.suite.heavy.release()
        result = Result(proc.returncode, proc.stdout, proc.stderr, argv)
        self.observations.append(result.evidence())
        return result

    def shared(self, key: str, make: Callable[[Context], Any]) -> Any:
        def compute() -> tuple[Any, list[dict[str, Any]], Exception | None]:
            child = Context(self.suite, self.suite.work / ("shared-" + key))
            try:
                return make(child), child.observations, None
            except Exception as exc:
                return None, child.observations, exc
        value, evidence, error = self.suite.once(key, compute)
        self.observations.extend(evidence)
        if error is not None:
            raise error
        return value

    def qualify(self, lib: Any, *, bad_proof: bool = False) -> None:
        if not self.suite.args.qualify_fixtures:
            return
        # The user-authored fixtures compile; this is independent of fvdep's diagnostic under test.
        targets = ["Fvdep", "FvdepPreview"] + ([] if bad_proof else ["FvdepProofs"])
        commands = [["lake", "build", *targets]]
        commands += [["lake", "env", "lean", self.fx.module_path(name)] for name in lib.profile_modules]
        with self.suite.heavy:
            for argv in commands:
                proc = subprocess.run(argv, cwd=lib.root, env=self.env, capture_output=True,
                                      timeout=600, check=False)
                self.observations.append(Result(proc.returncode, proc.stdout, proc.stderr, argv).evidence())
                if proc.returncode:
                    output = (proc.stdout + proc.stderr).decode(errors="replace")
                    errors = [line for line in output.splitlines() if line.startswith("error:")]
                    raise FixtureError(f"fixture compile {argv}: rc={proc.returncode}: {errors or output[-1800:]}")

    def decode(self, data: bytes) -> Result:
        path = self.work / "input.json"
        path.write_bytes(data)
        return self.call(["index", "decode", str(path)], dev=True)

    def seed_cache(self) -> None:
        lib = self.fx.Library(self.work / "seed-library", self.suite.root, self.suite.api_root)
        lib.finish()
        lib.publish(schema=1)
        for op in lib.contracts:
            result = self.call(["oracle", op + "@1.0.0"], data=b"", heavy=True,
                               env={"FVDEP_LIBRARY_URL": str(lib.root)})
            if result.code != 0:
                print(f"seed unavailable: {op}: exit={result.code} {result.last}", flush=True)
                return
        print(f"seed ready: {len(lib.contracts)} trial operations", flush=True)


def run_case(suite: Suite, case: Case) -> tuple[bool, str, float]:
    start = time.monotonic()
    ctx = Context(suite, suite.work / ("case-" + case.id))
    ok = True
    issue = ""
    try:
        case.check(ctx)
    except Exception as exc:
        ok = False
        issue = f"{type(exc).__name__}: {exc}"
        issue = " " + issue.replace("\n", "\\n").replace("\r", "\\r")
    seconds = time.monotonic() - start
    outcome = {"seconds": round(seconds, 3), "calls": ctx.observations}
    return ok, f"{'PASS' if ok else 'FAIL'} {case.id}{issue} | {json.dumps(outcome, ensure_ascii=True)}", seconds


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fvdep", type=Path)
    parser.add_argument("--dev", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", action="append", default=[], help="Select case IDs containing any supplied text.")
    parser.add_argument("--exact", action="append", default=[], help="Select case IDs equal to a supplied text.")
    parser.add_argument("--list", action="store_true", help="Print the manifest; no fvdep call.")
    parser.add_argument("--qualify-fixtures", action="store_true", help="Build fixture modules before the CLI checks.")
    parser.add_argument("--fixture-api", type=Path,
                        help="Baseline red only: copy public algebra + record types from this tree into fixtures.")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 4:
        parser.error("--jobs must be 1..4")
    if not args.list:
        for name in ("fvdep", "dev"):
            binary = getattr(args, name)
            if binary is None or not binary.is_file() or not os.access(binary, os.X_OK):
                parser.error(f"--{name} must name an executable file")
    with tempfile.TemporaryDirectory(prefix="fvdep-profile-tests-") as temp:
        suite = Suite(args, Path(temp))
        for name in GROUPS:
            load(name).register(suite)
        rows = [(case.id, case.clause, case.expectation) for case in suite.cases]
        assert len(rows) == len({r[0] for r in rows}), "duplicate case id"
        unknown = [text for text in args.exact if text not in {case.id for case in suite.cases}]
        if unknown:
            parser.error(f"--exact names no case: {unknown[0]}")
        chosen = args.only or args.exact
        selected = [case for case in suite.cases
                    if not chosen or any(text in case.id for text in args.only) or case.id in args.exact]
        if args.list:
            print("id\tclause\texpectation")
            for case in selected:
                print("\t".join((case.id, case.clause, case.expectation)))
            return 0
        with (HERE / "MANIFEST.tsv").open(newline="") as stream:
            manifest = list(csv.reader(stream, delimiter="\t"))
        eq(manifest, [["id", "clause", "expectation"], *map(list, rows)], "MANIFEST")
        if not selected:
            parser.error("no cases selected")
        subprocess.run(["bash", str(ROOT / "tools/pidns-check.sh")], check=True)
        print(f"seed={suite.seed} (0x{suite.seed:x}); cases={len(selected)}; jobs={args.jobs}", flush=True)
        start = time.monotonic()
        if any(case.id.startswith(("admit.", "oracle.", "check.")) for case in selected):
            try:
                Context(suite, suite.work / "seed").seed_cache()
            except (AssertionError, OSError, FixtureError) as exc:
                print(f"seed unavailable: {exc}", flush=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            # Schedule heavier groups first; print each result once on completion.
            ordered = sorted(selected, key=lambda case: (
                0 if case.id.startswith("admit.") else 1 if case.id.startswith("index.") else 2, case.id))
            futures = [pool.submit(run_case, suite, case) for case in ordered]
            records = []
            for case, future in zip(ordered, futures, strict=True):
                passed, text, seconds = future.result()
                print(text, flush=True)
                records.append((passed, seconds, case.id))
        failures = sum(not item[0] for item in records)
        _, seconds, name = max(records, key=lambda item: item[1])
        print(f"Slowest: {name} {seconds:.3f}s")
        print(f"cases={len(records)} passed={len(records) - failures} failed={failures} wall={time.monotonic() - start:.3f}s")
        # POSIX status is one byte: a full-red suite must never wrap to zero.
        return min(failures, 255)


if __name__ == "__main__":
    sys.exit(main())
