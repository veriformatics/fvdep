#!/usr/bin/env python3
"""Contract U5 T3 + its Measured lines: what each launch case uses of every T3 limit, + the bytes its fills add
to the build cache.

    python3 -I tests/judge/limits.py <fvdep-dev> [--runs 3] [--case <name>]

Each case of tests/judge/run.sh's CASES table runs alone against its own empty FVDEP_CACHE, behind a
bwrap placed first on PATH (T1's test seam): the seam runs the real bwrap with R1's arguments
unchanged but for the step's init, which is this file's INIT (--as-pid-1) instead of bwrap's own
reaper. INIT starts fvdep-step + samples both tmpfs (their use, their largest file) every 10 ms, so a
file removed before the step ends still counts, one gone between two samples does not; the helper's kill(-1) never reaches it (init). Streams + the frame pass through
the seam, counted. fvdep's own code + its verdicts are what a plain run has.

Exit 0 = every case PROVEN + every quantity measured in it; the last lines = one maximum per quantity."""

import argparse
import fcntl
import json
import os
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

HELPER = "/fvdep/step/fvdep-step"
ROOT = Path(__file__).resolve().parents[2]
INIT = """
import json, os, stat, sys, time
os.set_inheritable(9, False)
pid = os.posix_spawn(sys.argv[1], sys.argv[1:], os.environ)
os.close(4)
used = {"/fvdep/work": 0, "/tmp": 0}
largest = 0
def files(top):
    for d, _, names in os.walk(top):
        for n in names:
            try:
                s = os.lstat(os.path.join(d, n))
            except FileNotFoundError:
                continue
            if stat.S_ISREG(s.st_mode):
                yield s.st_size
def sample():
    global largest
    for m in used:
        s = os.statvfs(m)
        used[m] = max(used[m], (s.f_blocks - s.f_bfree) * s.f_frsize)
        largest = max([largest, *files(m)])
code = None
while code is None:
    sample()
    try:
        while (r := os.waitpid(-1, os.WNOHANG))[0]:
            if r[0] == pid:
                code = os.waitstatus_to_exitcode(r[1])
    except ChildProcessError:
        pass
    if code is None:
        time.sleep(0.01)
sample()
os.write(9, json.dumps({"work": used["/fvdep/work"], "tmp": used["/tmp"],
    "file": largest,
    "sources": list(files("/fvdep/src"))}).encode())
sys.exit(code if code >= 0 else 128 - code)
"""


def seam(real: str, log: str, args: list[str]) -> int:
    """One bwrap call: the step metered, its record appended to log."""
    if HELPER not in args:
        os.execv(real, ["bwrap", *args])
    at = args.index(HELPER)
    if args[at - 1] != "--":
        raise SystemExit("limits: the step does not follow --")
    argv = args[: at - 1] + ["--as-pid-1", "--", "/usr/bin/python3", "-I", "-c", INIT] + args[at:]
    ends = {}
    for fd in (1, 2, 4, 9):
        r, w = os.pipe()
        ends[fd] = [fcntl.fcntl(x, fcntl.F_DUPFD_CLOEXEC, 20) for x in (r, w)]
        os.close(r)
        os.close(w)
    start = time.monotonic_ns()
    pid = os.fork()
    if pid == 0:
        for fd, (_, w) in ends.items():
            os.dup2(w, fd)
        os.execv(real, ["bwrap", *argv])
    os.close(3)
    for _, w in ends.values():
        os.close(w)
    count = {1: 0, 2: 0, 4: 0}
    note = bytearray()

    def pump(fd: int) -> None:
        while chunk := os.read(ends[fd][0], 1 << 20):
            if fd == 9:
                note.extend(chunk)
                continue
            count[fd] += len(chunk)
            while chunk:
                chunk = chunk[os.write(fd, chunk) :]
        if fd != 9:
            os.close(fd)

    pumps = [threading.Thread(target=pump, args=(fd,)) for fd in ends]
    for t in pumps:
        t.start()
    for t in pumps:
        t.join()
    code = os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])
    end = time.monotonic_ns()
    binds = {args[i + 2]: args[i + 1] for i, a in enumerate(args) if a == "--ro-bind"}
    rec = {
        "src": binds.get("/fvdep/src", ""),
        "argv": args[at + 1 :],
        "start": start,
        "end": end,
        "stdout": count[1],
        "stderr": count[2],
        "frame": count[4],
    } | json.loads(bytes(note) or b'{"lost": true}')
    with open(log, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")
    return code if code >= 0 else 128 - code


def kind(rec: dict) -> tuple[str, str]:
    """(kind, phase) of a step: the source directory its spec binds + its program name it."""
    src = Path(rec["src"])
    if "leanexport" in rec["argv"]:
        return "export", ""
    if src.name.startswith("src-"):
        return "fill", ""
    if src.parent.name in ("src1", "src2"):
        return "compile", src.parent.name[-1]
    if src.name.startswith("roots") and src.name.endswith("-library"):
        return "library-roots", src.name[5]
    if src.name.startswith("roots") and src.name.endswith("-consumer"):
        return "roots", src.name[5]
    return "other", ""


def cases() -> list[list[str]]:
    """tests/judge/run.sh's CASES table (one list of launch cases)."""
    text = (ROOT / "tests/judge/run.sh").read_text()
    table = text.split("\nCASES='", 1)[1].split("'", 1)[0]
    return [line.split("|") for line in table.splitlines()]


def measure(dev: str, case: list[str], real: str) -> tuple[list[tuple[str, int, str]], str]:
    """One case alone: (quantity, value, where) observations + a failure's text."""
    name, ident, manifest, module, spec, abi_module, abi, impl = case
    with tempfile.TemporaryDirectory(prefix="limits.") as tmp:
        log, cache, bin_ = Path(tmp, "log"), Path(tmp, "cache"), Path(tmp, "bin")
        bin_.mkdir()
        cache.mkdir()
        proxy = bin_ / "bwrap"
        proxy.write_text(f'#!/bin/sh\nexec python3 -I {Path(__file__).resolve()} --seam {real} {log} "$@"\n')
        proxy.chmod(0o755)
        cmd = [dev, "phase", "check", "examples/launch", ident, "--library", ".", "--spec-module", module]
        cmd += ["--spec", spec, "--manifest", f"examples/launch/{manifest}", "--profile", "--judge"]
        if abi_module:
            cmd += ["--abi-module", abi_module, "--abi", abi]
        env = os.environ | {"FVDEP_CACHE": str(cache), "PATH": f"{bin_}:{os.environ['PATH']}"}
        r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, check=False)
        if r.returncode != 0 or f"PROVEN {ident}@1.0.0 {impl}" not in r.stdout.splitlines():
            return [], f"{name}: exit {r.returncode}\n{(r.stdout + r.stderr)[-1500:]}"
        steps = [json.loads(line) for line in log.read_text().splitlines()]
        entries = [p for p in (cache / "build/v1/entries").rglob("*") if p.is_file() and p.name != "used"]
        seen = [("cacheBytes", sum(p.stat().st_size for p in entries), f"{name} {len(entries)} files")]
    if any(s.get("lost") for s in steps):
        return [], f"{name}: a step without its init's record"
    window, total = {}, 0
    phase = "1"
    for s in steps:
        what, n = kind(s)
        phase = n or phase
        at = f"{name} {what} {Path(s['src']).name[:20]}"
        ms = (s["end"] - s["start"]) // 1000000
        if what == "other":  # the profile's parse + the kernels: under U6's + the profile's limits
            continue
        seen += [
            ("diagnosticBytes", max(s["stdout"], s["stderr"]), at),
            ("frameBytes", s["frame"], at),
            ("fileBytes", s["file"], at),
            ("workBytes", s["work"], at),
            ("tmpBytes", s["tmp"], at),
        ]
        if what in ("fill", "library-roots"):
            seen.append(("fillBudget", ms, at))
        if what in ("fill", "compile"):
            seen.append(("sourceBytes.file", max(s["sources"]), at))
        if what == "compile":
            total += sum(s["sources"])
        if what in ("compile", "roots", "export"):
            window.setdefault(phase, s["start"])
        if what == "export":
            seen.append(("exportBytes", s["file"], at))
            seen.append(("phaseDeadline", (s["end"] - window[phase]) // 1000000, f"{name} phase {phase}"))
            phase = "2"
    seen.append(("sourceBytes.total", total, name))
    return seen, ""


# T3's defaults (FvdepCore.Sandbox.Limits, CacheLimits, SourceLimits) in each quantity's own unit.
DEFAULTS = {
    "phaseDeadline": (600000, "ms"),
    "fillBudget": (600000, "ms"),
    "workBytes": (1 << 30, "B"),
    "tmpBytes": (256 << 20, "B"),
    "diagnosticBytes": (64 << 10, "B"),
    "frameBytes": (256 << 20, "B"),
    "fileBytes": (128 << 20, "B"),
    "exportBytes": (128 << 20, "B"),
    "sourceBytes.file": (1 << 20, "B"),
    "sourceBytes.total": (16 << 20, "B"),
    "cacheBytes": (4 << 30, "B"),
}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("dev")
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--case")
    a = ap.parse_args()
    dev, real = str(Path(a.dev).resolve()), shutil.which("bwrap")
    chosen = [c for c in cases() if a.case in (None, c[0])]
    if not chosen or real is None:
        print("limits: no such case, or no bwrap")
        return 2
    best: dict[str, tuple[int, str]] = {}
    failed = 0
    for run in range(1, a.runs + 1):
        load = os.getloadavg()[0]
        top: dict[str, tuple[int, str]] = {}
        for case in chosen:
            seen, why = measure(dev, case, real)
            if why:
                failed += 1
                print(f"limits: FAIL {why}")
            elif absent := DEFAULTS.keys() - {q for q, _, _ in seen}:
                failed += 1
                print(f"limits: FAIL {case[0]}: no measure of {', '.join(sorted(absent))}")
            for q, v, at in seen:
                top[q] = max(top.get(q, (-1, "")), (v, at))
                best[q] = max(best.get(q, (-1, "")), (v, at))
        parts = " ".join(f"{q}={v}" for q, (v, _) in top.items())
        print(f"run {run}: load {load:.1f} -> {os.getloadavg()[0]:.1f}; {parts}", flush=True)
    for q, (cap, unit) in DEFAULTS.items():
        if q not in best:
            failed += 1
            print(f"limits: FAIL no measure of {q}")
            continue
        v, at = best[q]
        print(f"limit {q} {v} {unit} of {cap} = {100 * v / cap:.1f} % ({at})")
    print(f"limits: {len(chosen)} cases x {a.runs} runs, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    if sys.argv[1:2] == ["--seam"]:
        sys.exit(seam(sys.argv[2], sys.argv[3], sys.argv[4:]))
    sys.exit(main())
