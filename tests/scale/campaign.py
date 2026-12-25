#!/usr/bin/env python3
"""The library scaling campaign (campaign tier; contracts U4 C1, U7 part B, U8 C + K).

    python3 -I tests/scale/campaign.py <bin directory> <new work directory> [--entries 100]
        [--changed <bin directory>] [--only index,admit,consumer]

Over a synthetic library of at least --entries entries (`generate.py`), one run at a time, each
line = one measured command: `MEASURE <group>.<step> rc=… wall=…s rss=…MiB files=…MiB temp=…MiB
steps=…`:

- index: `fvdep index` on a cold build, again unchanged (no-op), after one entry was added, with
  another verification profile;
- admit: `fvdep admit` of the library: cold cache, no-op, after one entry was added, with another
  verification profile;
- consumer: examples/launch (every contract's module) against that library: `fvdep check` on a cold
  cache, no-op, with its pin moved to the library that holds one more entry, with another
  verification profile.

rss = the largest single process of the command's tree (wait4). files = the bytes the step added
under its build + cache directories. temp = the most its run directories held (read every 10 s).
steps = the sandboxed steps it launched per program, read from a
`bwrap` first on PATH that logs + runs the real one; for `index` = Lake's own built targets.
--changed = a build of the same tree whose verification profile has another id (the forced change);
without it that step is left out. Exit 0 = every command ended as expected."""
from __future__ import annotations

import argparse
from collections import Counter
import contextlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from tests.scale import generate  # noqa: E402

PROGRAMS = ("leanexport", "leanchecker", "con-leche", "nanoda_bin", "fvdep-parse", "lean", "leanc")
#: One operation's entry copied alone: its own modules one patch up, its shared ones unchanged.
ADDED = "Base64/Encode"


def size(*dirs: Path) -> int:
    total = 0
    for top in dirs:
        for here, _, names in os.walk(top):
            for name in names:
                with contextlib.suppress(FileNotFoundError):  # a running command removes its own
                    total += os.lstat(os.path.join(here, name)).st_blocks * 512
    return total


class Campaign:
    def __init__(self, work: Path, bin_dir: Path, changed: Path | None) -> None:
        self.work, self.bin, self.changed = work, bin_dir, changed
        self.ok = True
        shim = work / "shim"
        shim.mkdir(parents=True)
        self.log = work / "steps.log"
        real = shutil.which("bwrap") or sys.exit("campaign: bwrap is not on PATH")
        text = f'#!/bin/sh\nprintf "%s\\n" "$*" >>"{self.log}"\nexec "{real}" "$@"\n'
        subprocess.run(["tee", str(shim / "bwrap")], input=text.encode(), stdout=subprocess.DEVNULL, check=True)
        (shim / "bwrap").chmod(0o755)
        self.env = dict(os.environ, PATH=f"{shim}{os.pathsep}{os.environ['PATH']}")

    def steps(self) -> str:
        if not self.log.exists():
            return "-"
        count: Counter[str] = Counter()
        for line in self.log.read_text(errors="replace").splitlines():
            words = [Path(w).name for w in line.partition(" -- ")[2].split()]
            count[next((p for p in PROGRAMS if p in words), "other")] += 1
        return ",".join(f"{k}:{v}" for k, v in sorted(count.items()))

    def run(self, name: str, argv: list[str], cwd: Path, dirs: list[Path], *, rc: int = 0,
            env: dict[str, str] | None = None) -> str:
        self.log.unlink(missing_ok=True)
        before, out = size(*dirs), self.work / f"{name}.out"
        temp, ended = [0], threading.Event()

        def watch() -> None:
            while not ended.wait(10):
                temp[0] = max(temp[0], size(*(d / "runs" for d in dirs)))

        threading.Thread(target=watch, daemon=True).start()
        start = time.monotonic()
        with out.open("wb") as sink:
            child = subprocess.Popen(argv, cwd=cwd, env=self.env | (env or {}), stdout=sink, stderr=sink)
            _, status, used = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic() - start
        ended.set()
        text = out.read_text(errors="replace")
        jobs = re.findall(r"\((\d+) jobs\)", text)
        built = len(re.findall(r"^✔ \[", text, re.M))
        extra = f" lake-jobs={jobs[-1]} built={built}" if jobs else ""
        print(f"MEASURE {name} rc={child.returncode} wall={wall:.1f}s rss={used.ru_maxrss / 1024:.0f}MiB "
              f"files={(size(*dirs) - before) / 2**20:.1f}MiB temp={temp[0] / 2**20:.1f}MiB "
              f"steps={self.steps()}{extra}", flush=True)
        if child.returncode != rc:
            self.ok = False
            print("\n".join("  " + line[:300] for line in text.splitlines()[-12:]), flush=True)
        return text


def git(cwd: Path, *args: str) -> str:
    who = {f"GIT_{r}_{k}": v for r in ("AUTHOR", "COMMITTER") for k, v in (("NAME", "c"), ("EMAIL", "c@example.invalid"))}
    return subprocess.run(["git", "-c", "core.hooksPath=/dev/null", *args], cwd=cwd, env=os.environ | who,
                          text=True, capture_output=True, check=True).stdout.strip()


def commit(lib: Path) -> str:
    if not (lib / ".git").exists():
        (lib / ".gitignore").write_text(".lake/\n")
        git(lib, "init", "-q", "--initial-branch=main")
    git(lib, "add", "-A")
    git(lib, "commit", "-qm", "library")
    return git(lib, "rev-parse", "HEAD")


def add_entry(lib: Path, version: int) -> None:
    """One more entry: the first operation at patch `version`, over the shared modules it had."""
    old, new = ADDED.replace("/", ".") + ".V1_0_0", ADDED.replace("/", ".") + f".V1_0_{version}"
    for base in ("Fvdep", "Fvdep/Registry", "FvdepProofs", "FvdepProofs/Registry"):
        src = lib / base / ADDED / "V1_0_0.lean"
        text = src.read_text().replace(old, new)
        if base.endswith("Registry"):
            text = text.replace('version := "1.0.0"', f'version := "1.0.{version}"')
        src.with_name(f"V1_0_{version}.lean").write_text(text)
    root = lib / "Fvdep/Registry.lean"
    text = root.read_text().replace(f"Fvdep.Registry.{old}.entry,", f"Fvdep.Registry.{old}.entry, Fvdep.Registry.{new}.entry,", 1)
    root.write_text(f"import Fvdep.Registry.{new}\n" + text)
    proofs = lib / "FvdepProofs.lean"
    proofs.write_text(f"import FvdepProofs.Registry.{new}\n" + proofs.read_text())


def main() -> int:
    args = argparse.ArgumentParser(add_help=False)
    args.add_argument("bin", type=Path)
    args.add_argument("work", type=Path)
    args.add_argument("--entries", type=int, default=100)
    args.add_argument("--changed", type=Path)
    args.add_argument("--only", default="index,admit,consumer")
    a = args.parse_args()
    work, only = a.work.resolve(), set(a.only.split(","))
    work.mkdir(parents=True)
    c = Campaign(work, a.bin.resolve(), a.changed.resolve() if a.changed else None)
    one = generate.copies(0, work / "probe", ROOT)["entries"]
    shutil.rmtree(work / "probe")
    count = max(0, -(-a.entries // one) - 1)
    lib = work / "library"
    made = generate.copies(count, lib, ROOT)
    for name in ("index.json", "lifecycle-v1.json", "lake-manifest.json"):
        if (ROOT / name).exists():
            shutil.copy2(ROOT / name, lib / name)
    print(f"LIBRARY copies={count} " + " ".join(f"{k}={v}" for k, v in made.items())
          + f" bytes={sum(p.stat().st_size for p in lib.rglob('*.lean'))}", flush=True)
    fvdep = str(c.bin / "fvdep")
    lake = [lib / ".lake"]
    if "index" in only:
        c.run("index.cold", [fvdep, "index"], lib, lake)
        c.run("index.noop", [fvdep, "index"], lib, lake)
    first = commit(lib)
    cache = work / "cache-admit"
    admit = {"FVDEP_CACHE": str(cache)}
    if "admit" in only:
        for step in ("cold", "noop"):
            c.run(f"admit.{step}", [fvdep, "admit", str(lib)], work, [cache], env=admit)
    add_entry(lib, count + 1)
    if "index" in only:
        c.run("index.added", [fvdep, "index"], lib, lake)
    second = commit(lib)
    if "admit" in only:
        c.run("admit.added", [fvdep, "admit", str(lib)], work, [cache], env=admit)
        if c.changed:
            c.run("admit.profile", [str(c.changed / "fvdep"), "admit", str(lib)], work, [cache], env=admit)
    if "consumer" in only:
        proj, own = work / "consumer", work / "cache-consumer"
        shutil.copytree(ROOT / "examples/launch", proj)
        (proj / "fvdep-abi.toml").unlink()
        env = {"FVDEP_CACHE": str(own), "FVDEP_LIBRARY_URL": str(lib)}

        def pin(commit_id: str) -> None:
            text = (proj / "fvdep.toml").read_text()
            (proj / "fvdep.toml").write_text(re.sub(r'(?m)^commit = ".*"$', f'commit = "{commit_id}"', text))

        pin(first)
        for step in ("cold", "noop"):
            c.run(f"consumer.{step}", [fvdep, "check"], proj, [own], env=env)
        pin(second)
        c.run("consumer.added", [fvdep, "check"], proj, [own], env=env)
        if c.changed:
            c.run("consumer.profile", [str(c.changed / "fvdep"), "check"], proj, [own], env=env)
    return 0 if c.ok else 1


if __name__ == "__main__":
    sys.exit(main())
