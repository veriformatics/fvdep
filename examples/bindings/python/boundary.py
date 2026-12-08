"""Boundary tests (docs/contracts/U9-clib.md G2) of the Python binding.

argv = <cases.jsonl> <library>... ; each case line = {stem, name, in, out} (hex; out null = a
rejection), from tests/bindings/run.py's independent RFC 4648 reference. Modes: plain (every case),
offset (each case <= 64 KiB as a slice at offset 3 of a larger buffer), threads (4 threads x 3 rounds
over the cases <= 4 KiB), own (an ownership loop: 300 encode + decode round trips of 256 KiB, the
resident set growing < 64 MiB). Prints PASS <mode> <count> or FAIL <mode> <case>: <detail>; exit 1
on any FAIL.
"""

from __future__ import annotations

import json
import os
import sys
import threading
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fvdep_base64 import Module  # noqa: E402

failed = 0


def report(mode: str, bad: list[str], count: int) -> None:
    global failed
    for b in bad[:10]:
        print(f"FAIL {mode} {b}", flush=True)
    failed += len(bad)
    if not bad:
        print(f"PASS {mode} {count}", flush=True)


def rss() -> int:
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")


def main() -> int:
    mods = {m.stem: m for m in (Module(p) for p in sys.argv[2:])}
    cases = []
    with open(sys.argv[1]) as f:
        for line in f:
            c = json.loads(line)
            want = None if c["out"] is None else bytes.fromhex(c["out"])
            cases.append((c["stem"], c["name"], bytes.fromhex(c["in"]), want))

    def check(stem: str, name: str, data: bytes | memoryview, want: bytes | None) -> str | None:
        got = mods[stem].call(data)
        if got != want:
            show = "rejected" if got is None else got[:24].hex()
            return f"{stem}.{name}: got {show} ({'-' if got is None else len(got)} bytes)"
        return None

    bad = [b for c in cases if (b := check(*c))]
    report("plain", bad, len(cases))

    small = [c for c in cases if len(c[2]) <= 65536]
    bad = []
    for stem, name, data, want in small:
        buf = b"\xa5" * 3 + data + b"\x5a" * 5
        if (b := check(stem, name, memoryview(buf)[3:3 + len(data)], want)):
            bad.append(b)
    report("offset", bad, len(small))

    tiny = [c for c in cases if len(c[2]) <= 4096]
    lock = threading.Lock()
    bad = []

    def worker() -> None:
        for _ in range(3):
            for c in tiny:
                if (b := check(*c)):
                    with lock:
                        bad.append(b)

    threads = [threading.Thread(target=worker) for _ in range(4)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    report("threads", bad, 4 * 3 * len(tiny))

    enc, dec = mods["base64_encode"], mods["base64_decode"]
    data = bytes(range(256)) * 1024
    for _ in range(30):
        dec.call(enc.call(data) or b"")
    before = rss()
    bad = []
    for i in range(300):
        if dec.call(enc.call(data) or b"") != data:
            bad.append(f"round trip {i}")
            break
    grown = rss() - before
    if grown >= 64 << 20:
        bad.append(f"resident set grew {grown >> 20} MiB over 300 round trips")
    report("own", bad, 300)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
