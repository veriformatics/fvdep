"""P2's qualification (contract docs/contracts/U9-clib.md P2): run the C step's commands outside the
sandbox under strace -ff, attribute every successful open + exec to the toolchain processes (leanc,
clang, ld.lld), and print the native manifest's entries or check them against the committed module.

Usage: clib-native.py <toolchain> <scratch> <shim dir> print|--check <Native.lean>
"""
import hashlib
import json
import os
import re
import subprocess
import sys

T, S, SHIM, MODE, LEAN = sys.argv[1:6]
WORK = os.path.join(S, "work")
TOOLS = {os.path.join(T, "bin", b) for b in ("leanc", "clang", "ld.lld")}
os.makedirs(os.path.join(WORK, "obj"), exist_ok=True)
os.makedirs(os.path.join(WORK, "out"), exist_ok=True)
os.makedirs(os.path.join(S, "tr"), exist_ok=True)


def host(a):
    for old, new in (("/fvdep/sysroot", T), ("/fvdep/src/c", os.path.join(S, "c")),
                     ("/fvdep/src/shim", SHIM), ("/fvdep/work", WORK)):
        a = a.replace(old, new)
    return a


cmds = [json.loads(line) for line in open(os.path.join(S, "cmds.jsonl"))]
for i, c in enumerate(cmds):
    argv = [host(a) for a in c]
    r = subprocess.run(["strace", "-ff", "-qq", "-e", "trace=execve,open,openat,openat2", "-o",
                        os.path.join(S, "tr", "c%d" % i)] + argv, cwd=WORK)
    if r.returncode != 0:
        sys.exit("command %d failed: %d" % (i, r.returncode))

pat = re.compile(r'^(\w+)\((.*)\)\s+=\s+(-?\d+|\?)')
used = set()
for name in os.listdir(os.path.join(S, "tr")):
    prog, opened = None, set()
    for line in open(os.path.join(S, "tr", name)):
        m = pat.match(line)
        if not m or m.group(3) in ("-1", "?"):
            continue
        p = re.findall(r'"([^"]*)"', m.group(2))
        if not p or not p[0].startswith("/"):
            continue
        n = os.path.normpath(p[0])
        if m.group(1) == "execve":
            prog = n
        if n.startswith(T + "/") and not os.path.isdir(n):
            opened.add(n[len(T) + 1:])
    if prog in TOOLS:
        used |= opened

rows = []
for r in sorted(used, key=lambda x: x.encode()):
    full = os.path.join(T, r)
    h = hashlib.sha256(open(full, "rb").read()).hexdigest()
    rows.append((r, h, 365 if os.stat(full).st_mode & 0o111 else 292))

if MODE == "--check":
    text = open(LEAN).read()
    have = [(a, b, int(c)) for a, b, c in
            re.findall(r'\u27e8"([^"]+)",\s*"([0-9a-f]{64})",\s*(\d+)\u27e9', text)]
    if have != rows:
        for x in sorted(set(have) ^ set(rows)):
            print("differs:", x)
        sys.exit(1)
    print("native manifest: %d files, %d bytes, as committed"
          % (len(rows), sum(os.path.getsize(os.path.join(T, r[0])) for r in rows)))
else:
    for r in rows:
        print('\u27e8"%s",\n      "%s", %d\u27e9' % r)
