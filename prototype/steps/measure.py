#!/usr/bin/env python3
"""Speed + memory of every step, one process per step and size → measured.tsv on stdout.
Usage: measure.py BENCH (the built binary). Best of several rounds: other work on the machine only ever
makes a round slower."""

import os
import platform
import subprocess
import sys
from datetime import datetime, timezone

STEPS = [f"encode/{n}" for n in range(1, 8)] + [f"decode/{n}" for n in range(1, 6)]
LISTS = {f"{op}/{n}" for op in ("encode", "decode") for n in (1, 2, 3)}
SIZES = {1_000: 2000, 1_000_000: 60, 30_000_000: 12}


def processor() -> str:
    with open("/proc/cpuinfo") as info:
        for line in info:
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    return platform.machine()


print(f"#processor\t{processor()}, {os.cpu_count()} threads")
print(f"#date\t{datetime.now(timezone.utc):%Y-%m-%d}")
for step in STEPS:
    for size, rounds in SIZES.items():
        if step in LISTS:
            if size > 1_000_000:
                continue
            rounds = max(5, rounds // 10)
        child = subprocess.Popen(
            ["./" + sys.argv[1], step, str(size), str(rounds)], stdout=subprocess.PIPE
        )
        assert child.stdout is not None
        line = child.stdout.read().decode().split()
        _, status, usage = os.wait4(child.pid, 0)
        if status:
            raise SystemExit(f"{step} {size}: bench failed")
        print(f"{step}\t{size}\t{line[2]}\t{usage.ru_maxrss}")
