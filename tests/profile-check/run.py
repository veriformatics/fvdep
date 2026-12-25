#!/usr/bin/env python3
"""Stage `profile-check` (docs/contracts/U10-profiles.md H2): every profile entry against its
package through the shipped CLI. From the tree's root, over a library repository built from the tree
(one commit = FVDEP_LIBRARY_URL's head) + a fresh cache, `fvdep profile <p>@<v> --check -- <argv>
--runtime <name> <version>` (the row's runtime) must exit 0 + print exactly
`MODEL MATCHES <p>@<v> (<n> inputs)`, n = the census (tests/profile-check/Census.lean: each operation's
evaluated samples + its deviations' witnesses). Before any run: tests/profile-check/entries.tsv lists
every nonempty profile row of index.json once, the rows' operations = `LAUNCH` (contract L1–L4 + growth),
the census agrees with the rows, each measured archive's digest = its row's artifact. The trees
(`TREES`, pinned by tools/trees.lock) are installed by
tools/fetch-tools.sh; the Rust harness is built here into .gate/profile-check/bin (on PATH).
Usage: bash tests/profile-check/run.sh [--entry <p>@<v>] (--entry: that entry's run alone — a narrowed
run vouches for nothing; every check before the runs still runs; an --entry naming no listed entry
fails).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / "tests/profile-check"
FVDEP = ROOT / "tool/.lake/build/bin/fvdep"
WORK = ROOT / ".gate/profile-check"
SKIP = {".scratch", ".git", ".gate", ".tools", "tests", "tool", "examples"}
TREES = ("profile-node", "profile-rust", "base64-js", "semver", "semver-7.8.6", "base64-crate", "cpython",
         "escape-string-regexp", "pyjwt", "semver-crate")
# The library's profiles (contract U10 L1–L4 + the growth merges' rows, U13 M2): each id's operations over its
# nonempty entries.
LAUNCH = {
    "crates:semver@1.0.28": {"Version.parse", "Version.cmp_precedence", "Version.cmp"},
    "crates:base64@0.22.1": {"STANDARD.encode", "STANDARD.decode", "URL_SAFE.encode", "URL_SAFE.decode"},
    "cpython:base64@3.14": {"b64encode", "urlsafe_b64encode", "b64decode_validate"},
    "npm:base64-js@1.5.1": {"fromByteArray", "toByteArray"},
    "npm:escape-string-regexp@5.0.0": {"escapeStringRegexp"},
    "npm:semver@7.7.3": {"parse", "valid", "compare"},
    "npm:semver@7.8.6": {"parse", "valid", "compare"},
    "pypi:pyjwt@2.15.1": {"base64url_encode", "base64url_decode"},
}
# Each measured crate's tree: its name, version, edition + default features.
CRATES = {
    "base64-crate": ("base64", "0.22.1", "2018", ("default", "std", "alloc")),
    "semver-crate": ("semver", "1.0.28", "2021", ("default", "std")),
}
# Each id's measured archive: its tree + the digest its profile's artifact names.
ARTIFACT = {
    "crates:base64@0.22.1": ("base64-crate", "sha256"),
    "cpython:base64@3.14": ("cpython", "sha256"),
    "npm:base64-js@1.5.1": ("base64-js", "sha512"),
    "npm:escape-string-regexp@5.0.0": ("escape-string-regexp", "sha512"),
    "npm:semver@7.7.3": ("semver", "sha512"),
    "crates:semver@1.0.28": ("semver-crate", "sha256"),
    "npm:semver@7.8.6": ("semver-7.8.6", "sha512"),
    "pypi:pyjwt@2.15.1": ("pyjwt", "sha256"),
}
failures: list[str] = []


def log(msg: str) -> None:
    print(f"profile-check: {msg}", flush=True)


def fail(msg: str) -> None:
    failures.append(msg)
    print(f"FAIL {msg}", flush=True)


def run(argv: list[str], cwd: Path, env: dict[str, str] | None = None,
        timeout: int = 3600) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=timeout)


def must(argv: list[str], cwd: Path, env: dict[str, str] | None = None) -> str:
    p = run(argv, cwd, env)
    if p.returncode != 0:
        sys.stdout.write(p.stdout.decode(errors="replace"))
        sys.stdout.write(p.stderr.decode(errors="replace"))
        raise SystemExit(f"profile-check: {' '.join(argv)} exited {p.returncode}")
    return p.stdout.decode()


def pins() -> dict[str, list[tuple[str, str, str]]]:
    out: dict[str, list[tuple[str, str, str]]] = {}
    for line in (ROOT / "tools/trees.lock").read_text(encoding="utf-8").splitlines():
        cols = line.split()
        if len(cols) == 5 and not line.startswith("#"):
            out.setdefault(cols[0], []).append((cols[1], cols[3], cols[4]))
    return out


def archive(name: str, pin: list[tuple[str, str, str]]) -> Path:
    version, _digest, url = pin[0]
    return ROOT / ".tools/cache" / f"{name}-{version}-{url.rsplit('/', 1)[1]}"


def install(lock: dict[str, list[tuple[str, str, str]]]) -> None:
    """The trees; a measured archive missing from the cache (a stamp hit skips the download) is fetched
    again by its pin, so its bytes are always the ones checked."""
    for tree, _kind in ARTIFACT.values():
        if not archive(tree, lock[tree]).is_file():
            (ROOT / ".tools" / f".{tree}.stamp").unlink(missing_ok=True)
    must(["bash", "tools/fetch-tools.sh", *TREES], ROOT)


def build_rust(bin_dir: Path) -> None:
    rustc = str(ROOT / ".tools/profile-rust/bin/rustc")
    meta = dict(line.split(": ", 1) for line in must([rustc, "-vV"], ROOT).splitlines() if ": " in line)
    bin_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, FVDEP_RUSTC_VERSION=meta["release"], FVDEP_RUSTC_TARGET=meta["host"])
    for tree, (name, version, edition, features) in CRATES.items():
        rlib = bin_dir.parent / f"lib{name}.rlib"
        must([rustc, "--edition", edition, "--crate-type", "rlib", "--crate-name", name, "-C", "opt-level=2",
              *(x for f in features for x in ("--cfg", f'feature="{f}"')),
              str(ROOT / ".tools" / tree / "src/lib.rs"), "-o", str(rlib)], ROOT)
        must([rustc, "--edition", "2021", "-C", "opt-level=2",
              str(ROOT / "profiles/crates" / name / version / "adapter.rs"), "--extern", f"{name}={rlib}",
              "-o", str(bin_dir / f"fvdep-profile-crates-{name}")], ROOT, env)


def library(base: Path) -> None:
    """The tree's library paths as one commit."""
    lib = base / "library"
    names = must(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], ROOT).split("\0")
    for name in names:
        if not name or name.split("/", 1)[0] in SKIP or not (ROOT / name).exists():
            continue
        (lib / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, lib / name)
    must(["git", "init", "-q", "--initial-branch=main"], lib)
    must(["git", "add", "-A"], lib)
    must(["git", "-c", "maintenance.auto=false", "-c", "user.name=profile-check", "-c", "user.email=profile-check@invalid", "commit", "-qm",
          "library"], lib)


def census() -> dict[str, tuple[str, int, set[str]]]:
    out: dict[str, tuple[str, int, set[str]]] = {}
    for line in must(["lake", "env", "lean", str(HERE / "Census.lean")], ROOT).splitlines():
        if line.startswith("census\t"):
            _tag, key, area, n, ops = line.split("\t")
            out[key] = (area, int(n), set(ops.split(",")))
    return out


def entries() -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for line in (HERE / "entries.tsv").read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        key, *argv = line.split("\t")
        if key in out:
            fail(f"{key} is listed twice in tests/profile-check/entries.tsv")
        out[key] = argv
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--entry")
    args = ap.parse_args()
    lock = pins()
    install(lock)
    rows = {f"{r['id']}@{r['version']}": r for r in json.loads((ROOT / "index.json").read_text())["profiles"]
            if r["operations"]}
    listed = entries()
    if args.entry is not None and args.entry not in listed:
        fail(f"--entry {args.entry} names no entry of tests/profile-check/entries.tsv")
    for key in sorted(rows.keys() - listed.keys()):
        fail(f"{key} is not listed in tests/profile-check/entries.tsv")
    for key in sorted(listed.keys() - rows.keys()):
        fail(f"{key} is listed in tests/profile-check/entries.tsv but is no nonempty profile row")
    ids: dict[str, set[str]] = {}
    for r in rows.values():
        ids.setdefault(r["id"], set()).update(op["name"] for op in r["operations"])
    if ids != LAUNCH:
        fail(f"the profile rows' operations {sorted((i, sorted(o)) for i, o in ids.items())} are not the "
             f"launch set {sorted((i, sorted(o)) for i, o in LAUNCH.items())}")
    counted = census()
    if counted.keys() != rows.keys():
        fail(f"the census lists {sorted(counted)}, index.json {sorted(rows)}")
    for key, (area, _n, ops) in counted.items():
        r = rows.get(key)
        if r is not None and (r["area"] != area or ops != {op["name"] for op in r["operations"]}):
            fail(f"{key}: the census ({area}, {sorted(ops)}) differs from its index row")
    for pid, (tree, kind) in ARTIFACT.items():
        data = archive(tree, lock[tree]).read_bytes()
        got = f"{kind}:{hashlib.new(kind, data).hexdigest()}"
        for key, r in rows.items():
            if r["id"] == pid and r["artifact"] != got:
                fail(f"{key}: its artifact {r['artifact']} is not the archive's {got}")
    if failures:
        return 1
    if WORK.exists():
        shutil.rmtree(WORK)
    bin_dir = WORK / "bin"
    build_rust(bin_dir)
    library(WORK)
    path = os.pathsep.join([str(bin_dir), str(ROOT / ".tools/profile-node/bin"), str(ROOT / ".tools/cpython/bin"),
                            os.environ.get("PATH", "")])
    env = dict(os.environ, PATH=path, FVDEP_LIBRARY_URL=str(WORK / "library"), FVDEP_CACHE=str(WORK / "cache"))
    for key in sorted(listed):
        if args.entry is not None and key != args.entry:
            continue
        r = rows.get(key)
        if r is None or key not in counted:
            continue
        name, version = r["runtime"].split(" ", 1)
        argv = [str(FVDEP), "profile", key, "--check", "--", *listed[key], "--runtime", name, version]
        p = run(argv, ROOT, env)
        want = f"MODEL MATCHES {key} ({counted[key][1]} inputs)\n".encode()
        if p.returncode == 0 and p.stdout == want:
            print(f"PASS {key}: {want.decode().strip()}", flush=True)
        else:
            fail(f"{key}: exit {p.returncode}, stdout {p.stdout.decode(errors='replace')!r}, expected "
                 f"{want.decode()!r}; stderr {p.stderr.decode(errors='replace')[-2000:]!r}")
    shutil.rmtree(WORK / "cache", ignore_errors=True)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
