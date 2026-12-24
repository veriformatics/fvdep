#!/usr/bin/env python3
"""Stage `clib` (docs/contracts/U9-clib.md G1-G5): the four launch base64 C libraries built by
the shipped CLI (`fvdep lock` + `fvdep build-lib` on a copy of examples/launch under its abi
manifest), then each example binding (examples/bindings/<name>) over them:
- boundary: the binding's own test program over the byte-level cases (vs tests/library/reference.py);
- protocol: its adapter over requests built from the same cases (protocol v1, docs/interface.md §8);
- differential: `fvdep check` on a fixture whose four entries run the adapter (G3): four MATCHED.
+ one positive control: a fixture whose base64.encode_url library is base64.encode's -> not exit 0.
`arrays` = the four libraries of examples/arrays: boundary + protocol through the Python binding, then
their cost beside the npm package base64-js (G6; control: the launch libraries fail the same bound).
Usage: bash tests/bindings/run.sh [--keep DIR] [--bindings a,b] [--unfrozen] (builds the CLI, refuses a
host PID namespace, then runs this file; --keep: DIR as the work directory, kept + reused step by
step; --unfrozen: pnpm + cargo resolve afresh, no lockfile check).
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
# tests/library's RFC 4648 reference by path (another reference.py sits on the type checker's path)
_spec = importlib.util.spec_from_file_location("rfc4648_reference", ROOT / "tests/library/reference.py")
assert _spec is not None and _spec.loader is not None
reference = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(reference)

FVDEP = ROOT / "tool/.lake/build/bin/fvdep"
SKIP = {".scratch", ".git", "tests", "tool", "examples"}
OPS = ("encode", "decode", "encode_url", "decode_url")
# library stem -> (protocol op, decoder?, url alphabet?)
STEMS = {
    "base64_encode": ("encode", False, False),
    "base64_decode": ("decode", True, False),
    "base64_encode_url": ("encodeUrl", False, True),
    "base64_decode_url": ("decodeUrl", True, True),
}
BINDINGS = ("python", "node", "rust", "arrays")
# G6: a round trip of COST_BYTES through the Node binding, against base64-js in the same Node: at most
# this many times its time (encode + decode) + its peak resident set.
COST_BYTES = 16 << 20
COST_TIME, COST_MEMORY = 1.5, 1.5
# per library stem: (request line, the reply the reference expects)
Reqs = dict[str, list[tuple[str, dict[str, object]]]]
failures: list[str] = []


def log(msg: str) -> None:
    print(f"clib: {msg}", flush=True)


def fail(msg: str) -> None:
    failures.append(msg)
    print(f"FAIL {msg}", flush=True)


def run(argv: list[str], cwd: Path, env: dict[str, str] | None = None, check: bool = True,
        timeout: int = 3600, stdin: bytes | None = None) -> subprocess.CompletedProcess[bytes]:
    p = subprocess.run(argv, cwd=cwd, env=env, input=stdin, capture_output=True, timeout=timeout)
    if check and p.returncode != 0:
        sys.stdout.write(p.stdout.decode(errors="replace"))
        sys.stdout.write(p.stderr.decode(errors="replace"))
        raise SystemExit(f"clib: {' '.join(argv)} exited {p.returncode} in {cwd}")
    return p


def git(*args: str, cwd: Path) -> str:
    return run(["git", "-c", "maintenance.auto=false", *args], cwd).stdout.decode().strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# the pinned trees (tools/trees.lock) each binding needs: python = the host's interpreter
TREES = {"python": (), "node": ("node", "pnpm"), "rust": ("rust",),
         "arrays": ("node", "pnpm", "base64-js")}


def trees(bindings: list[str]) -> dict[str, Path]:
    names = list(dict.fromkeys(n for b in bindings for n in TREES[b]))
    if names:
        run(["bash", "tools/fetch-tools.sh", *names], ROOT)
    return {n: ROOT / ".tools" / n for n in names}


def library(base: Path) -> str:
    """The tree's library paths as one commit (its hash = the pin)."""
    lib = base / "library"
    if (lib / ".git").exists():
        return git("rev-parse", "HEAD", cwd=lib)
    names = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", cwd=ROOT).split("\0")
    for name in names:
        if not name or name.split("/", 1)[0] in SKIP or not (ROOT / name).exists():
            continue
        (lib / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, lib / name)
    git("init", "-q", "--initial-branch=main", cwd=lib)
    git("add", "-A", cwd=lib)
    git("-c", "user.name=clib", "-c", "user.email=clib@invalid", "commit", "-qm", "library", cwd=lib)
    return git("rev-parse", "HEAD", cwd=lib)


def fvdep_env(base: Path, path: str | None = None) -> dict[str, str]:
    env = dict(os.environ, FVDEP_LIBRARY_URL=str(base / "library"), FVDEP_CACHE=str(base / "cache"))
    if path is not None:
        env["PATH"] = path
    return env


def build(base: Path, pin: str, example: str, manifest: str) -> dict[str, Path]:
    """G1: `fvdep lock` + one `fvdep build-lib` per operation (one --out each)."""
    out = base / f"out-{example}"
    libs = {f"base64_{op}": out / op / f"libfvdep_base64_{op}.so" for op in OPS}
    if all(p.exists() for p in libs.values()):
        return libs
    proj = base / f"proj-{example}"
    shutil.rmtree(proj, ignore_errors=True)
    shutil.copytree(ROOT / "examples" / example, proj)
    text = (proj / manifest).read_text()
    (proj / manifest).unlink()
    lines = [f'commit = "{pin}"' if ln.startswith("commit = ") else ln for ln in text.splitlines()]
    (proj / "fvdep.toml").write_text("\n".join(lines) + "\n")
    env = fvdep_env(base)
    t0 = time.monotonic()
    run([str(FVDEP), "lock"], proj, env)
    log(f"{example}: lock {time.monotonic() - t0:.0f}s")
    out.mkdir(exist_ok=True)
    for op in OPS:
        t0 = time.monotonic()
        run([str(FVDEP), "build-lib", f"base64.{op}", "--out", str(out / op)], proj, env)
        log(f"{example}: build-lib base64.{op} {time.monotonic() - t0:.0f}s")
    return libs


def runtime() -> Path:
    prefix = run(["lean", "--print-prefix"], ROOT / "tool").stdout.decode().strip()
    return Path(prefix) / "lib/lean/libleanshared.so"


def expected(stem: str, data: bytes) -> bytes | None:
    _, decoder, url = STEMS[stem]
    if not decoder:
        return reference.b64encode(data, url).encode("ascii")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return None
    return reference.b64decode(text, url)


def cases(base: Path) -> Path:
    """Byte-level boundary cases (G2): JSON lines {stem, name, in, out} (hex; out null = rejected)."""
    path = base / "cases.jsonl"
    if path.exists():
        return path
    rng = random.Random(20261208)
    big = rng.randbytes(1 << 20)
    rows: list[tuple[str, str, bytes]] = []
    for stem in ("base64_encode", "base64_encode_url"):
        rows += [(stem, "empty", b""), (stem, "nul", b"\x00"), (stem, "nul-inside", b"a\x00b"),
                 (stem, "nul-end", b"abc\x00"), (stem, "every-byte", bytes(range(256))),
                 (stem, "alphabet-62-63", b"\xfb\xff\xbf"), (stem, "invalid-utf8", b"\xff\xfe\xc3"),
                 (stem, "1MiB", big)]
        rows += [(stem, f"len{n}", rng.randbytes(n)) for n in range(1, 10)]
    for stem, url in (("base64_decode", False), ("base64_decode_url", True)):
        other = not url
        rows += [(stem, "empty", b""), (stem, "pad-only", b"="), (stem, "one-byte", b"QQ=="),
                 (stem, "pad-bits", b"QR=="), (stem, "short", b"QQ="), (stem, "three-pad", b"Q==="),
                 (stem, "space", b"QQ =="), (stem, "nul-inside", b"QQ\x00="), (stem, "nul-end", b"QQ==\x00"),
                 (stem, "invalid-utf8", b"QQ\xff="), (stem, "lone-continuation", b"\x80AAA"),
                 (stem, "non-ascii", "éAAA".encode()), (stem, "own-alphabet",
                                                              reference.b64encode(b"\xfb\xff\xbf", url).encode()),
                 (stem, "other-alphabet", reference.b64encode(b"\xfb\xff\xbf", other).encode()),
                 (stem, "1MiB", reference.b64encode(big, url).encode())]
        rows += [(stem, f"len{n}", reference.b64encode(rng.randbytes(n), url).encode()) for n in range(0, 10)]
    with path.open("w") as f:
        for stem, name, data in rows:
            want = expected(stem, data)
            f.write(json.dumps({"stem": stem, "name": name, "in": data.hex(),
                                "out": None if want is None else want.hex()}) + "\n")
    return path


def protocol_requests(case_file: Path) -> Reqs:
    """Per stem: (request line, the reply the reference expects); within §8's 64 KiB string bound,
    + the malformed requests an adapter must answer `invalid`."""
    out: dict[str, list[tuple[str, dict[str, object]]]] = {s: [] for s in STEMS}
    for line in case_file.read_text().splitlines():
        c = json.loads(line)
        op, decoder, _ = STEMS[c["stem"]]
        data = bytes.fromhex(c["in"])
        if decoder:
            try:
                arg: str = data.decode("utf-8")
            except UnicodeDecodeError:
                continue  # protocol text = Unicode scalar values: no request carries these bytes
        else:
            arg = c["in"]
        if len(arg.encode()) > 65536:
            continue
        want = c["out"]
        if want is None:
            reply: dict[str, object] = {"err": None}
        elif decoder:
            reply = {"ok": want}
        else:
            reply = {"ok": bytes.fromhex(want).decode("ascii")}
        out[c["stem"]].append((json.dumps({"op": op, "args": [arg]}), reply))
    for stem, (op, decoder, _) in STEMS.items():
        bad = ['not json', json.dumps({"op": op}), json.dumps({"op": op, "args": []}),
               json.dumps({"op": "frobnicate", "args": ["00"]}), json.dumps({"op": op, "args": [1]})]
        bad.append('{"op": "%s", "args": ["\\ud800"]}' % op if decoder else json.dumps({"op": op, "args": ["0A"]}))
        bad.append('{"op": "%s", "args": ["\\u+0300"]}' % op)  # a sign is no hex digit
        invalid: dict[str, object] = {"invalid": None}
        out[stem] += [(b, invalid) for b in bad]
    return out


def check_protocol(name: str, stem: str, argv: list[str], cwd: Path, env: dict[str, str],
                   reqs: list[tuple[str, dict[str, object]]]) -> None:
    p = run(argv, cwd, env, check=False, stdin="".join(r + "\n" for r, _ in reqs).encode())
    got = p.stdout.decode(errors="replace").splitlines()
    if p.returncode != 0 or len(got) != len(reqs):
        fail(f"{name} protocol {stem}: exit {p.returncode}, {len(got)} replies for {len(reqs)} requests: "
             f"{p.stderr.decode(errors='replace')[:400]}")
        return
    bad = 0
    for (req, want), line in zip(reqs, got, strict=True):
        reply = json.loads(line)
        key = next(iter(want))
        ok = (set(reply) == {key} and (want[key] is None or reply[key] == want[key])
              and (key != "invalid" or isinstance(reply[key], str)) and (key != "err" or isinstance(reply[key], str)))
        if not ok:
            bad += 1
            if bad <= 5:
                fail(f"{name} protocol {stem}: {req[:120]} -> {line[:200]} (want {key})")
    if bad == 0:
        print(f"PASS {name} protocol {stem} {len(reqs)}", flush=True)


def fixture(base: Path, name: str, libs: dict[str, Path], adapter: dict[str, list[str]],
            stage: list[tuple[Path, str]], pin: str, swap: bool = False) -> Path:
    """G3's project: the four module libraries + one helper + a copy of the pinned runtime in lib/
    (each hashed against its source), the binding's adapter files, four differential entries."""
    fx = base / f"fixture-{name}{'-swap' if swap else ''}"
    shutil.rmtree(fx, ignore_errors=True)
    (fx / "lib").mkdir(parents=True)
    sources = {f"libfvdep_{s}.so": p for s, p in libs.items()}
    if swap:
        sources["libfvdep_base64_encode_url.so"] = libs["base64_encode"]
    sources["libfvdep_shim.so.1"] = libs["base64_encode"].parent / "libfvdep_shim.so.1"
    sources["libleanshared.so"] = runtime()
    for dst, src in sources.items():
        try:
            os.link(src, fx / "lib" / dst)
        except OSError:
            shutil.copy2(src, fx / "lib" / dst)
        if sha256(fx / "lib" / dst) != sha256(src):
            raise SystemExit(f"clib: {fx / 'lib' / dst} differs from {src}")
    for src, dst in stage:
        if src.is_dir():
            shutil.copytree(src, fx / dst, symlinks=True)
        else:
            shutil.copy2(src, fx / dst)
    entries = "".join(
        f'\n[modules."base64.{op}"]\nversion = "1.0.0"\nevidence = "differential"\n'
        f"adapter = {json.dumps(adapter[f'base64_{op}'])}\n" for op in OPS)
    (fx / "fvdep.toml").write_text(
        f'schema = 1\n\n[library]\ncommit = "{pin}"\n\n[policy]\nproof = "development"\n{entries}')
    return fx


def check_differential(base: Path, name: str, fx: Path, path: str, control: bool = False) -> None:
    t0 = time.monotonic()
    p = run([str(FVDEP), "check"], fx, fvdep_env(base, path), check=False)
    out, err = p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")
    secs = time.monotonic() - t0
    matched = sorted(ln.split()[1] for ln in out.splitlines() if ln.startswith("MATCHED "))
    if control:
        if p.returncode == 0 or "base64.encode_url@1.0.0" in matched:
            fail(f"{name} control: exit {p.returncode}, MATCHED {matched}: the swapped library passed")
        else:
            print(f"PASS {name} control exit {p.returncode} {secs:.0f}s", flush=True)
        return
    want = sorted(f"base64.{op}@1.0.0" for op in OPS)
    if p.returncode != 0 or matched != want or "MISMATCH" in out:
        fail(f"{name} differential: exit {p.returncode}, MATCHED {matched}\n{out}{err}")
    else:
        print(f"PASS {name} differential 4 MATCHED {secs:.0f}s", flush=True)


def boundary(name: str, argv: list[str], cwd: Path, env: dict[str, str]) -> None:
    """G2: the binding's own test program; every mode passes."""
    t0 = time.monotonic()
    p = run(argv, cwd, env, check=False)
    out = p.stdout.decode(errors="replace")
    modes = sorted(ln.split()[1] for ln in out.splitlines() if ln.startswith("PASS "))
    if p.returncode != 0 or "FAIL " in out or modes != ["offset", "own", "plain", "threads"]:
        fail(f"{name} boundary: exit {p.returncode}, modes {modes}\n{out[-3000:]}"
             f"{p.stderr.decode(errors='replace')[-3000:]}")
    else:
        print(f"PASS {name} boundary {' '.join(modes)} {time.monotonic() - t0:.0f}s", flush=True)


def python_calls(name: str, src: Path, libs: dict[str, Path], case_file: Path, reqs: Reqs) -> None:
    """G2 through the Python binding: its test program + its adapter over the four libraries."""
    env = dict(os.environ, LD_LIBRARY_PATH=str(runtime().parent))
    py = [sys.executable, "-I", "-B"]
    boundary(name, [*py, str(src / "boundary.py"), str(case_file), *(str(libs[s]) for s in STEMS)], src, env)
    for stem in STEMS:
        check_protocol(name, stem, [*py, str(src / "adapter.py"), str(libs[stem])], src, env, reqs[stem])


def python(base: Path, _t: dict[str, Path], libs: dict[str, Path], pin: str, case_file: Path,
           reqs: Reqs, _unfrozen: bool) -> None:
    src = ROOT / "examples/bindings/python"
    python_calls("python", src, libs, case_file, reqs)
    adapter = {s: ["python3", "-I", "-B", "adapter.py", f"lib/libfvdep_{s}.so"] for s in STEMS}
    stage = [(src / f, f) for f in ("adapter.py", "fvdep_base64.py")]
    path = os.environ["PATH"]
    check_differential(base, "python", fixture(base, "python", libs, adapter, stage, pin), path)
    check_differential(base, "python", fixture(base, "python", libs, adapter, stage, pin, swap=True), path,
                       control=True)


def rust(base: Path, t: dict[str, Path], libs: dict[str, Path], pin: str, case_file: Path,
         reqs: Reqs, unfrozen: bool) -> None:
    work, target = base / "rust", base / "rust-target"
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(ROOT / "examples/bindings/rust", work)
    rt = runtime().parent
    dirs = [str(libs[s].parent) for s in STEMS]
    env = dict(os.environ, PATH=f"{t['rust'] / 'bin'}:{os.environ['PATH']}", CARGO_HOME=str(base / "cargo-home"),
               CARGO_TARGET_DIR=str(target), FVDEP_LIB_DIRS=":".join(dirs), FVDEP_RUNTIME_DIR=str(rt))
    run(["cargo", "build", "--release", "--offline", *([] if unfrozen else ["--locked"])], work, env)
    adapter = target / "release/adapter"
    if adapter.stat().st_size > 1 << 20:
        fail(f"rust adapter: {adapter.stat().st_size} bytes, past a named file's 1 MiB (docs/interface.md §8)")
    env = dict(os.environ, LD_LIBRARY_PATH=":".join([*dirs, str(rt)]))
    boundary("rust", [str(target / "release/boundary"), str(case_file)], work, env)
    for stem in STEMS:
        check_protocol("rust", stem, [str(adapter), str(libs[stem])], work, env, reqs[stem])
    # the adapter links its libraries: a copy elsewhere is another file, never the code that runs ⇒
    # refused (the receipt's named file = the mapped one)
    copy = base / "rust-unlinked" / libs["base64_encode"].name
    copy.parent.mkdir(exist_ok=True)
    shutil.copy2(libs["base64_encode"], copy)
    p = run([str(adapter), str(copy)], work, env, check=False, stdin=b"")
    if p.returncode == 0 or b"not a library this adapter links" not in p.stderr:
        fail(f"rust adapter: ran {copy} without linking it (exit {p.returncode})")
    else:
        print("PASS rust adapter refuses a library it does not link", flush=True)
    argv = {s: ["./adapter", f"lib/libfvdep_{s}.so"] for s in STEMS}
    check_differential(base, "rust", fixture(base, "rust", libs, argv, [(adapter, "adapter")], pin),
                       os.environ["PATH"])


def node_install(base: Path, t: dict[str, Path], unfrozen: bool) -> tuple[Path, dict[str, str]]:
    """The Node binding with its locked packages: its directory + the environment that runs it."""
    work = base / "node"
    work.mkdir(exist_ok=True)
    for f in (ROOT / "examples/bindings/node").iterdir():  # the sources afresh; a kept install stays
        if f.is_file():
            shutil.copy2(f, work / f.name)
    home = base / "pnpm-home"
    env = dict(os.environ, PATH=f"{t['node'] / 'bin'}:{os.environ['PATH']}",
               XDG_CACHE_HOME=str(home / "cache"), XDG_CONFIG_HOME=str(home / "config"),
               XDG_DATA_HOME=str(home / "data"), XDG_STATE_HOME=str(home / "state"))
    frozen = [] if unfrozen else ["--frozen-lockfile"]
    t0 = time.monotonic()
    run([str(t["pnpm"] / "pnpm"), "install", *frozen, "--store-dir", str(home / "store")], work, env)
    log(f"node: pnpm install {time.monotonic() - t0:.0f}s")
    # Node's directory first; the rest = the caller's (fvdep's own tools: elan's lean for T1)
    return work, dict(os.environ, PATH=f"{t['node'] / 'bin'}:{os.environ['PATH']}",
                      LD_LIBRARY_PATH=str(runtime().parent))


def cost(work: Path, env: dict[str, str], *args: str) -> dict[str, float | str]:
    p = run(["node", "cost.mjs", *args, str(COST_BYTES)], work, env)
    return json.loads(p.stdout)


def arrays(base: Path, t: dict[str, Path], libs: dict[str, Path], pin: str, case_file: Path,
           reqs: Reqs, unfrozen: bool) -> None:
    fast = build(base, pin, "arrays", "fvdep.toml")
    python_calls("arrays", ROOT / "examples/bindings/python", fast, case_file, reqs)
    work, env = node_install(base, t, unfrozen)
    shutil.copy2(ROOT / "tests/bindings/cost.mjs", work / "cost.mjs")
    package = cost(work, env, "base64-js", str(t["base64-js"]))
    for name, of in (("arrays", fast), ("launch", libs)):
        got = cost(work, env, "fvdep", str(of["base64_encode"]), str(of["base64_decode"]))
        times = [float(r["encodeMs"]) + float(r["decodeMs"]) for r in (got, package)]
        peaks = [float(r["peakMiB"]) for r in (got, package)]
        within = times[0] <= COST_TIME * times[1] and peaks[0] <= COST_MEMORY * peaks[1]
        line = (f"{COST_BYTES >> 20} MiB: {float(got['encodeMs']):.0f} + {float(got['decodeMs']):.0f} ms, "
                f"{peaks[0]:.0f} MiB; base64-js {float(package['encodeMs']):.0f} + "
                f"{float(package['decodeMs']):.0f} ms, {peaks[1]:.0f} MiB")
        if got["digest"] != package["digest"]:
            fail(f"{name} cost: another result than base64-js's")
        elif within != (name == "arrays"):
            fail(f"{name} cost {'past' if name == 'arrays' else 'control within'} the bound: {line}")
        else:
            print(f"PASS {name} cost{'' if name == 'arrays' else ' control'} {line}", flush=True)


def node(base: Path, t: dict[str, Path], libs: dict[str, Path], pin: str, case_file: Path,
         reqs: Reqs, unfrozen: bool) -> None:
    work, env = node_install(base, t, unfrozen)
    boundary("node", ["node", "--expose-gc", "boundary.mjs", str(case_file), *(str(libs[s]) for s in STEMS)],
             work, env)
    for stem in STEMS:
        check_protocol("node", stem, ["node", "adapter.mjs", str(libs[stem])], work, env, reqs[stem])
    adapter = {s: ["node", "adapter.mjs", f"lib/libfvdep_{s}.so"] for s in STEMS}
    stage = [(work / f, f) for f in ("adapter.mjs", "fvdep_base64.mjs", "package.json", "node_modules")]
    check_differential(base, "node", fixture(base, "node", libs, adapter, stage, pin), env["PATH"])


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--keep")
    ap.add_argument("--bindings", default=",".join(BINDINGS))
    ap.add_argument("--unfrozen", action="store_true")
    a = ap.parse_args()
    base = Path(a.keep).resolve() if a.keep else Path(tempfile.mkdtemp(prefix="clib-", dir=ROOT / ".gate"))
    base.mkdir(parents=True, exist_ok=True)
    bindings = a.bindings.split(",")
    unknown = [b for b in bindings if b not in BINDINGS]
    if unknown:
        raise SystemExit(f"clib: no binding {', '.join(unknown)} (known: {', '.join(BINDINGS)})")
    try:
        t = trees(bindings)
        pin = library(base)
        libs = build(base, pin, "launch", "fvdep-abi.toml")
        case_file = cases(base)
        reqs = protocol_requests(case_file)
        for b in bindings:
            {"python": python, "node": node, "rust": rust, "arrays": arrays}[b](base, t, libs, pin, case_file, reqs, a.unfrozen)
    finally:
        if not a.keep:
            shutil.rmtree(base, ignore_errors=True)
    print(f"clib: {len(failures)} failure(s)", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
