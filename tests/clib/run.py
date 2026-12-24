"""Blind U9 contract probes; the host sees generated headers and ELF, not shim source."""

import argparse
import base64
from collections.abc import Callable, Generator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shlex
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIBRARY = ("lakefile.lean", "lean-toolchain", "index.json", "Fvdep.lean", "FvdepPreview.lean",
           "FvdepProofs.lean", "Fvdep", "FvdepPreview", "FvdepProofs")
LAUNCH = ROOT / "examples/launch"
ENC = "base64.encode"
DEC = "base64.decode"
URL = "base64.encode_url"
VER = "1.0.0"
LOCK = "fvdep.lock"
MANIFEST = "fvdep.toml"
BUILD_RECORD = "fvdep-build.json"
GUARD = ".fvdep-build.lock"
HELPER = "libfvdep_shim.so.1"
SHIM = "fvdep/c-shim/2"
# O5's host line (S1's premises beside the C-ABI claim; contract U9 O5 as amended at U9-D2-fix).
HOSTS = ("Supported hosts: the normal loader only (no dlmopen, no replaced helper or runtime), "
         "exactly that runtime file, and no Lean code in the process except fvdep C libraries")
RUNTIME = "libleanshared.so"
ABI = "Fvdep.Abi.V1_0_0"
SEED = 0xF9C11B
# Harness setup (MAIN, U9-D2; never an expected value): the per-run cache seed (`build_seed`).
CACHE_SEED_ENV = "FVDEP_CLIB_CACHE_SEED"
NO_PROJECT = 'No fvdep.toml found. Run "fvdep init" in your project directory.\n'
# Corrected (MAIN, U11-G2): U11 P1 amends U9 A3 + B1 — `build-lib` takes `--project <dir>`.
USAGE = r"(?im)^usage: fvdep build-lib <id> \[--out <dir>\] \[--project <dir>\]$"
REC_KEYS = {"built", "header", "library", "module", "receipt", "schema", "shape", "shim",
            "verification_profile", "version"}
UTC = r"\d{4}-(0[1-9]|1[0-2])-(0[1-9]|[12]\d|3[01])T([01]\d|2[0-3]):[0-5]\d:([0-5]\d|60)Z"
CASES: dict[str, Callable[["Context"], None]] = {}


def case(name: str) -> Callable[[Callable[["Context"], None]], Callable[["Context"], None]]:
    def register(fn: Callable[["Context"], None]) -> Callable[["Context"], None]:
        assert name not in CASES, name
        CASES[name] = fn
        return fn
    return register


def canon(value: object) -> bytes:
    # Receipt/build fixtures contain no DEL or other non-ASCII escaped characters (U3 J4).
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def leaf_names(module: str) -> tuple[str, str]:
    m = module.replace(".", "_")
    return f"fvdep_{m}.h", f"libfvdep_{m}.so"


def shape(module: str) -> str:
    return "decoder" if module == DEC else "encoder"


def line_text(s: str) -> str:
    common = {"\t": r"\t", "\n": r"\n", "\r": r"\r"}
    return "".join(common.get(c, fr"\u{ord(c):04X}") if ord(c) < 32 or 127 <= ord(c) < 160 else c
                   for c in s)


def binary(key: str, default: str) -> Path:
    path = Path(os.environ.get(key, str(ROOT / "tool/.lake/build/bin" / default))).absolute()
    assert path.is_file() and os.access(path, os.X_OK), f"missing {key}: {path}"
    return path


@dataclass(frozen=True)
class Result:
    command: str
    rc: int
    out: str
    err: str

    def code(self, rc: int) -> "Result":
        assert self.rc == rc, f"{self.command}: exit {self.rc} != {rc}; out={self.out[:600]!r}; err={self.err[:800]!r}"
        return self

    def exact(self, rc: int, *, out: str = "", err: str = "") -> None:
        self.code(rc)
        assert self.out == out, f"stdout {self.out!r} != {out!r}"
        assert self.err == err, f"stderr {self.err!r} != {err!r}"

    def diagnostic(self, code: str, *names: str) -> None:
        self.code(2)
        assert self.out == "", self.out
        assert re.fullmatch(fr"infra {code}: [^\n]+\n", self.err), self.err
        assert all(line_text(s) in self.err for s in names), (names, self.err)


def run(argv: list[str | Path], cwd: Path, env: dict[str, str], *, data: bytes | None = None,
        timeout: int = 1800, stdout: int = subprocess.PIPE) -> Result:
    p = subprocess.run(argv, cwd=cwd, env=env, input=data, stdout=stdout, stderr=subprocess.PIPE,
                       timeout=timeout, check=False)
    # Decode bytes directly: universal newlines would hide a raw CR in a text result.
    return Result(" ".join(str(x) for x in argv[:4]), p.returncode,
                  (p.stdout or b"").decode("utf-8"), p.stderr.decode("utf-8"))


def inventory(root: Path, except_dir: Path | None = None) -> dict[str, tuple[int, bytes | str | None]]:
    nodes = {}
    for p in root.iterdir():
        if p == except_dir:
            continue
        mode = p.lstat().st_mode
        data = p.read_bytes() if stat.S_ISREG(mode) else os.readlink(p) if stat.S_ISLNK(mode) else None
        nodes[p.name] = (mode, data)
        if stat.S_ISDIR(mode):
            nodes.update({f"{p.name}/{k}": v for k, v in inventory(p, except_dir).items()})
    return nodes


@contextmanager
def unchanged(project: Path, except_dir: Path | None = None) -> Generator[None, None, None]:
    before = inventory(project, except_dir)
    try:
        yield
    finally:
        after = inventory(project, except_dir)
        changed = sorted(k for k in before.keys() | after.keys() if before.get(k) != after.get(k))
        assert not changed, f"project changed: {changed}"


def link_seed(seed: Path, cache: Path) -> None:
    """Harness setup (MAIN, U9-D2; never an expected value), as tests/acceptance's `link_seed`: T1's
    toolchain record + the K entries + P2's view of the seed's build. Artifacts, manifests + the view's
    files = hard links (immutable once published: U5 K3, U9 P2), the record + each `used` stamp =
    copies (K5 stamps per cache); lock files stay per cache (a shared inode would share its flock).
    fvdep validates every entry, the view + the record at use (K6, P2, T1): a seed saves work, never
    decides."""
    for part in ("toolchains", "build/v1/entries", "build/v1/views"):
        if not (seed / part).is_dir():
            continue
        for src in sorted((seed / part).rglob("*")):
            if src.is_symlink() or not src.is_file():
                continue
            dst = cache / src.relative_to(seed)
            dst.parent.mkdir(parents=True, exist_ok=True)
            if part == "toolchains" or src.name == "used":
                shutil.copy2(src, dst)
                continue
            try:
                os.link(src, dst)
            except OSError:  # another filesystem
                shutil.copy2(src, dst)


class Context:
    def __init__(self, base: Path, cli: Path, dev: Path, *, seed: int):
        self.base = base
        self.cli = cli
        self.dev = dev
        self.seed = seed
        self.project = base / "project"
        self.project.mkdir()
        self.library = base / "library"
        self.library.mkdir()
        self.cache = base / "cache"
        self.out = base / "output"
        self.log = base / "bwrap.log"
        self.bin = base / "bin"
        self.bin.mkdir()
        self._seeded = False
        self.env = {"HOME": os.environ["HOME"], "PATH": os.environ["PATH"], "LC_ALL": "C",
                    "FVDEP_CACHE": str(self.cache), "FVDEP_LIBRARY_URL": str(self.library),
                    "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_NOSYSTEM": "1",
                    "GIT_TERMINAL_PROMPT": "0"}
        for name in LIBRARY:
            src = ROOT / name
            dst = self.library / name
            if src.is_dir():
                shutil.copytree(src, dst)
            elif name != "FvdepPreview" or src.exists():
                shutil.copyfile(src, dst)
        self.git("init", "--template=", "--initial-branch=main", "--quiet")
        self.pin = self.commit()

    def git(self, *args: str) -> str:
        fixed = {f"GIT_{role}_{key}": value for role in ("AUTHOR", "COMMITTER")
                 for key, value in (("NAME", "C library tests"), ("EMAIL", "clib@example.invalid"),
                                    ("DATE", "2000-01-01T00:00:00Z"))}
        return run(["git", "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgSign=false",
                    "-c", "maintenance.auto=false", *args],
                   self.library, self.env | fixed, timeout=30).code(0).out.strip()

    def commit(self) -> str:
        self.git("add", ".")
        self.git("commit", "--quiet", "-m", "C library test snapshot")
        return self.git("rev-parse", "HEAD")

    def command(self, *args: str, cwd: Path | None = None, env: dict[str, str] | None = None,
                stdout: int = subprocess.PIPE) -> Result:
        return run([self.cli, *args], cwd or self.project, self.env | (env or {}), stdout=stdout)

    def seam(self, *args: str | Path, cwd: Path | None = None) -> Result:
        return run([self.dev, "clib", *args], cwd or self.project, self.env)

    def setup(self, modules: tuple[str, ...] = (ENC,), *, fixture: str = "alias",
              policy: str = "required") -> None:
        """Only the requested entries constitute the lock; source fixtures may share imports."""
        text = f'schema = 1\n\n[library]\ncommit = "{self.pin}"\n\n[policy]\nproof = "{policy}"\n'
        if fixture == "alias":
            src = ROOT / "tests/acceptance/fixtures/consumers/honest-abi"
            for name in ("Impl", "Proof"):
                shutil.copyfile(src / f"{name}.lean.in", self.project / f"{name}.lean")
        elif fixture in {"launch", "renamed"}:
            shutil.copytree(LAUNCH / "Launch", self.project / "Launch")
            if fixture == "renamed":
                shutil.copytree(HERE / "fixtures", self.project, dirs_exist_ok=True)
        for module in modules:
            op = module.split(".")[1]
            spec = {"alias": ("Impl", "Proof", f"Impl.{op}", f"Proof.{op}_eq"),
                    "launch": ("Launch.Base64Abi,Launch.Base64", "Launch.Proof.Base64Abi,Launch.Proof.Base64",
                               f"Launch.Base64Abi.{op}", f"Launch.Proof.Base64Abi.{op}_eq"),
                    "renamed": ("Relocated.Encoder,Launch.Base64", "RelocatedProof,Launch.Proof.Base64",
                                "Alternate.Encoder.transcode_", "RelocatedProof.equal_spec"),
                    "fn": ("Impl", "Proof", "Impl.encode", "Proof.encode_eq")}
            text += f'\n[modules."{module}"]\nversion = "{VER}"\n'
            if fixture == "differential":
                text += 'evidence = "differential"\nadapter = ["python3", "adapter.py"]\n'
                continue
            im, pm, impl, proof = spec[fixture]
            for key, value in (("shape", "fn" if fixture == "fn" else "abi"),
                               ("impl_modules", im.split(",")), ("proof_modules", pm.split(",")),
                               ("impl", impl), ("proof", proof)):
                text += f"{key} = {json.dumps(value)}\n"
        (self.project / MANIFEST).write_text(text, encoding="utf-8")

    def lock(self, *modules: str) -> None:
        self._seed()
        res = self.command("lock", "--json").code(0)
        doc = json.loads(res.out)
        assert sorted(item["module"] for item in doc["result"]["modules"]) == sorted(modules), doc
        assert all(item["verdict"] == "proven" for item in doc["result"]["modules"]), doc
        assert doc["result"]["wrote"] == [LOCK], doc
        assert (self.project / LOCK).is_file()

    def _seed(self) -> None:
        """Harness setup (MAIN, U9-D2): at the case's first lock on its own cache (still absent), the
        per-run seed linked in; a case refused before any lock (the cache-absence checks) gets none."""
        seed = os.environ.get(CACHE_SEED_ENV)
        if self._seeded or not seed or self.cache.exists():
            return
        self._seeded = True
        link_seed(Path(seed), self.cache)

    def receipt(self, module: str) -> dict:
        return next(r for r in json.loads((self.project / LOCK).read_bytes())["modules"]
                    if r["request"]["module"] == module)

    def change_lock(self, change: Callable[[dict], None]) -> None:
        path = self.project / LOCK
        doc = json.loads(path.read_bytes())
        change(doc)
        path.write_bytes(canon(doc) + b"\n")

    def trace(self) -> dict[str, str]:
        self.log.unlink(missing_ok=True)
        bwrap = shutil.which("bwrap", path=self.env["PATH"])
        python = shutil.which("python3", path=self.env["PATH"])
        assert bwrap and python
        wrapper = self.bin / "bwrap"
        # Forward exactly; log the launch vector outside the sandbox, not its child output.
        script = ("#!/bin/sh\nexec " + shlex.quote(python) + " -I -c " + shlex.quote(
            "import json, os, sys\n"
            "with open(sys.argv[1], 'a') as f: f.write(json.dumps(sys.argv[3:]) + '\\n')\n"
            "os.execv(sys.argv[2], sys.argv[2:])\n"
        ) + " " + shlex.quote(str(self.log)) + " " + shlex.quote(bwrap) + ' "$@"\n')
        # A child writes it (ETXTBSY otherwise: `.claude/rules/tests.md`).
        subprocess.run(["tee", str(wrapper)], input=script.encode(), stdout=subprocess.DEVNULL, check=True)
        wrapper.chmod(0o700)
        return {"PATH": str(self.bin) + ":" + self.env["PATH"]}

    def steps(self) -> list[list[str]]:
        if not self.log.exists():
            return []
        return [a for a in map(json.loads, self.log.read_text().splitlines()) if a != ["--version"]]

    def build(self, module: str, out: Path, *, cwd: Path | None = None, operand: str | None = None,
              before: bool = False, default: bool = False, env: dict[str, str] | None = None,
              stderr: str = "") -> Path:
        where = cwd or self.project
        args = [] if default else ["--out", operand if operand is not None else str(out)]
        with unchanged(self.project, out):
            res = self.command("build-lib", *(args + [module] if before else [module, *args]),
                               cwd=where, env=env).code(0)
        assert res.err == stderr, res.err
        return self.built(module, out, where, res.out)

    def record(self, module: str, out: Path) -> dict:
        hdr, lib = leaf_names(module)
        record = (out / BUILD_RECORD).read_bytes()
        doc = json.loads(record)
        assert set(doc) == REC_KEYS and record == canon(doc) + b"\n", doc
        receipt = self.receipt(module)
        assert doc == {"schema": 1, "built": doc["built"], "module": module, "version": VER,
                       "shape": shape(module), "shim": SHIM, "header": digest((out / hdr).read_bytes()),
                       "library": digest((out / lib).read_bytes()), "receipt": digest(canon(receipt)),
                       "verification_profile": receipt["verification_profile"]}, doc
        assert type(doc["schema"]) is int and re.fullmatch(UTC, doc["built"], flags=re.ASCII), doc
        for item in (hdr, lib, HELPER, BUILD_RECORD, GUARD):
            assert stat.S_ISREG((out / item).lstat().st_mode), item
        assert not os.path.lexists(out / RUNTIME), "build copied or linked the Lean runtime"
        assert (out / GUARD).read_bytes() == b""
        return doc

    def built(self, module: str, out: Path, cwd: Path, stdout: str) -> Path:
        _, lib = leaf_names(module)
        lines = stdout.split("\n")
        assert len(lines) == 7 and lines[-1] == "", stdout
        choices = {line_text(str(out / lib)), line_text(os.path.relpath(out / lib, cwd))}
        assert re.fullmatch(r"Built (?:" + "|".join(map(re.escape, sorted(choices))) +
                            fr") for {re.escape(module)}@1\.0\.0 \({shape(module)}\)", lines[0]), stdout
        status = self.command("status").code(0)
        trusted = [s for s in status.out.split("\n") if s.startswith("Trusted base: ")]
        assert trusted == [lines[1]] and "lock-receipts" in lines[1], (stdout, status.out)
        assert "c-shim" not in lines[1] and "c-build" not in lines[1], stdout
        assert lines[2] == f"C-ABI delivery also trusts: c-shim ({SHIM}), c-build, your binding glue", stdout
        found = re.fullmatch(r"Loading needs the Lean runtime (/[^\n]+/lib/lean/libleanshared\.so)"
                             r" beside the library or on the loader path", lines[3])
        assert found, stdout
        root = run(["lean", "--print-prefix"], ROOT, self.env, timeout=30).code(0).out.strip()
        runtime = Path(found[1])
        assert runtime.samefile(Path(root) / "lib/lean" / RUNTIME), lines[3]
        assert lines[4] == HOSTS, stdout
        assert lines[5] == f"Status as of library commit {self.pin} (never fetched)", stdout
        self.record(module, out)
        return runtime


def refusal(module: str, reason: str) -> str:
    return f"NOT BUILT {module}@{VER}: {reason}\n"


def refused(ctx: Context, rc: int, *, module: str = ENC, out: str = "", err: str = "",
            env: dict[str, str] | None = None) -> None:
    with unchanged(ctx.project):
        res = ctx.command("build-lib", module, "--out", str(ctx.out), env=env)
    assert not os.path.lexists(ctx.out), "refusal created --out"
    res.exact(rc, out=out, err=err)


@case("usage.help")
def help_routes(ctx: Context) -> None:
    with unchanged(ctx.base):
        first = ctx.command("build-lib", "--help", cwd=ctx.base).code(0)
        assert re.search(USAGE, first.out) and first.err == "", first
        ctx.command("help", "build-lib", cwd=ctx.base).exact(0, out=first.out)


@case("usage.grammar")
def grammar(ctx: Context) -> None:
    args = [(), ("BASE64.encode",), (f"{ENC}@{VER}",), ("base64.encode__url",),
            ("base64.0encode",), (ENC, DEC), (ENC, "--json"), (ENC, "--out"),
            ("--out", "one"), ("--out", "one", ENC, "--out", "two"),
            (ENC, "--project", str(ctx.project), "--project", str(ctx.project))]
    with unchanged(ctx.base):
        help_text = ctx.command("build-lib", "--help").code(0).out
        assert re.search(USAGE, help_text), help_text
        for argv in args:
            res = ctx.command("build-lib", *argv).code(2)
            assert not res.out and re.search(USAGE, res.err), (argv, res)
            assert res.err.endswith("\n"), (argv, res)
        res = ctx.command("--project", str(ctx.project), "build-lib", ENC,
                          "--project", str(ctx.project)).code(2)
        assert not res.out and re.search(USAGE, res.err), res
    assert not ctx.cache.exists()


@case("usage.no-project")
def no_project(ctx: Context) -> None:
    with unchanged(ctx.base):
        ctx.command("build-lib", ENC, "--out", str(ctx.out), cwd=ctx.base).exact(2, err=NO_PROJECT)


def bad_lock(ctx: Context) -> None:
    (ctx.project / LOCK).write_bytes(b"[unclosed\n")


@case("cross.id-vs-lock")
def id_vs_lock(ctx: Context) -> None:
    ctx.setup()
    bad_lock(ctx)
    absent = "base64.absent"
    refused(ctx, 2, module=absent, err=f"{absent} is not a module of {MANIFEST}\n")
    assert not ctx.cache.exists()


def shape_vs_lock(ctx: Context, entry_kind: str) -> None:
    ctx.setup(fixture=entry_kind, policy="development" if entry_kind == "differential" else "required")
    bad_lock(ctx)
    got = "test evidence" if entry_kind == "differential" else "shape fn"
    refused(ctx, 1, out=refusal(ENC, f"build-lib builds a proof module of shape abi; {MANIFEST} gives {ENC} {got}"))
    assert not ctx.cache.exists()


case("cross.shape-vs-lock")(partial(shape_vs_lock, entry_kind="fn"))
case("cross.differential-vs-lock")(partial(shape_vs_lock, entry_kind="differential"))


@case("cross.lock-vs-cache")
def lock_vs_cache(ctx: Context) -> None:
    ctx.setup()
    bad_lock(ctx)
    control = ctx.command("status", "--json").code(2)
    error = json.loads(control.out)["error"]
    assert error["code"] == "schema" and "malformed" in error["detail"], control
    assert re.fullmatch(r"[^\n]*fvdep\.lock[^\n]*malformed[^\n]*\n", control.err), control
    assert not ctx.cache.exists()
    refused(ctx, 2, err=control.err, env={"FVDEP_CACHE": str(ctx.out / "nested-cache")})


@case("cross.profile-vs-source")
def profile_vs_source(ctx: Context) -> None:
    ctx.setup()
    ctx.lock(ENC)
    ctx.change_lock(lambda d: d["modules"][0].update(verification_profile="fvdep/verification/0"))
    (ctx.project / "Impl.lean").unlink()
    refused(ctx, 1, out=refusal(ENC, "not delivered (the proof was checked under an older verification profile)"),
            env=ctx.trace())
    assert ctx.steps() == [], "older profile started a step"


@case("cross.no-lock")
def no_lock(ctx: Context) -> None:
    ctx.setup()
    (ctx.project / "Impl.lean").unlink()
    refused(ctx, 1, out=refusal(ENC, "not delivered (no lock entry)"), env=ctx.trace())
    assert ctx.steps() == [], "no lock started a step"


def phase1_trace(steps: list[list[str]], *, c_build: bool) -> None:
    args = [a[a.index("--") + 1:] for a in steps]
    assert args and any(Path(x).name == "fvdep-parse" for x in args[0]), steps
    assert any(any(Path(x).name == "leanexport" for x in a) for a in args), steps
    forbidden = {"lake", "leanchecker", "con-leche", "nanoda"}
    assert not any(Path(x).name in forbidden or "Proof.lean" in x or "Launch.Proof" in x
                   for a in args for x in a), steps
    # Ruling (contract U5 R1 + U9 C2): every step binds a toolchain at /fvdep/sysroot; the C step is
    # the one whose recipe runs /fvdep/sysroot/bin/leanc.
    native = [a for a in steps if "/fvdep/sysroot/bin/leanc" in a]
    assert len(native) == int(c_build), steps
    if native:
        a = native[0]
        # Ruling (contract U9 C1): the C step keeps U5 R1's cwd /fvdep/src (every argv path absolute).
        assert a == steps[-1] and a[a.index("--chdir") + 1] == "/fvdep/src", a
        assert any(flag == "--ro-bind" and dest == "/fvdep/sysroot" for flag, _, dest in zip(a, a[1:], a[2:], strict=False)), a
        assert "--clearenv" in a and "LEAN_CC" not in a, a


@case("cross.e1-vs-qc")
def e1_vs_qc(ctx: Context) -> None:
    ctx.setup()
    ctx.lock(ENC)

    def change(doc: dict) -> None:
        digests = doc["modules"][0]["digests"]
        old = digests["phase1_export"]
        digests["phase1_export"] = ("a" if old[0] != "a" else "b") + old[1:]

    ctx.change_lock(change)
    status = ctx.command("status", "--json").code(0)
    assert json.loads(status.out)["result"]["modules"][0]["delivered"] is True, status
    refused(ctx, 1, out=refusal(ENC, "the implementation changed"), env=ctx.trace())
    phase1_trace(ctx.steps(), c_build=False)


@case("gate.status-reasons")
def status_reasons(ctx: Context) -> None:
    ctx.setup()
    ctx.lock(ENC)
    lock_path = ctx.project / LOCK
    locked = lock_path.read_bytes()
    impl_path = ctx.project / "Impl.lean"
    impl = impl_path.read_bytes()
    impl_path.write_bytes(impl + b"\n-- stale inputs\n")
    for start in ("lock entry is stale (", "fvdep.lock and fvdep.toml disagree ("):
        if start.startswith(LOCK):
            ctx.change_lock(lambda d: d.update(modules=[]))
            impl_path.unlink()
        status = ctx.command("status", "--json").code(1)
        reason = json.loads(status.out)["result"]["modules"][0]["reason"]["detail"]
        assert reason.startswith(start) and reason.endswith(")"), status
        refused(ctx, 1, out=refusal(ENC, f"not delivered ({reason})"), env=ctx.trace())
        assert ctx.steps() == [], "not-delivered request started a step"
    lock_path.write_bytes(locked)
    impl_path.write_bytes(impl)
    (ctx.project / "Proof.lean").unlink()
    with unchanged(ctx.project):
        res = ctx.command("build-lib", ENC, "--out", str(ctx.out), env=ctx.trace())
        res.diagnostic("io", "Proof.lean")
    assert not os.path.lexists(ctx.out) and not ctx.steps()


@case("gate.lake-warning")
def lake_warning(ctx: Context) -> None:
    ctx.setup()
    old = ("a" if ctx.pin[0] != "a" else "b") + ctx.pin[1:]
    (ctx.project / "lake-manifest.json").write_bytes(canon({"packages": [{"name": "fvdep", "type": "git", "rev": old}]}))
    refused(ctx, 1, out=refusal(ENC, "not delivered (no lock entry)"),
            err=f"Your Lake package requires fvdep at {old}; fvdep checks {ctx.pin}. Update the requirement to {ctx.pin}.\n")


@case("gate.retracted-development")
def retracted(ctx: Context) -> None:
    reason = "fixture retraction"
    notices = ctx.library / "Fvdep/Registry/Notices.lean"
    notices.write_text(f'''import Fvdep.Registry.Types.V1

namespace Fvdep.Registry

def notices : List Fvdep.Registry.Types.V1.Notice :=
  [{{ id := "{ENC}", version := "{VER}", reason := "{reason}", replacement := none }}]

end Fvdep.Registry
''', encoding="utf-8")
    idx = ctx.library / "index.json"
    doc = json.loads(idx.read_bytes())
    assert doc["notices"] == [], doc["notices"]
    doc["notices"] = [{"id": ENC, "version": VER, "reason": reason, "replacement": None}]
    idx.write_bytes(canon(doc) + b"\n")
    ctx.pin = ctx.commit()
    ctx.setup(policy="development")
    ctx.lock(ENC)
    status = ctx.command("status", "--json").code(0)
    assert json.loads(status.out)["result"]["modules"][0]["delivered"] is False, status
    refused(ctx, 1, out=refusal(ENC, f"not delivered (retracted ({reason}); no replacement)"), env=ctx.trace())
    assert not ctx.steps()


@case("cross.unsupported-shape")
def unsupported_shape(ctx: Context) -> None:
    """Q4 through the shipped CLI (MAIN: tester-12's `plan.unsupported-shape` named an effect the
    plan does not take): the library's `base64.encode@1.0.1` has a third ABI shape — a lock like any
    other (PROVEN), then no C binding. The shape reverses the text: `encoder`'s binding would lie."""
    old = "Fvdep.Base64.Encode.V1_0_0"
    spec, third = old.replace("V1_0_0", "V1_0_1"), "Fvdep.Abi.V1_0_1"
    entry, proofs = "Fvdep.Registry.Base64.Encode.V1_0_1", "FvdepProofs.Registry.Base64.Encode.V1_0_1"
    record = "Fvdep.Registry.Types.V1"
    texts = {
        third: f'''namespace {third}
def reversed : (List UInt8 → List Char) → ByteArray → ByteArray := fun f b =>
  (String.ofList (f b.toList).reverse).toUTF8
end {third}
''',
        spec: f'''import {old}
namespace {spec}
def encode : List UInt8 → List Char := {old}.encode
def total : Prop := True
end {spec}
''',
        entry: f'''import {spec}
import {third}
import {record}
namespace {entry}
def entry : {record}.Module where
  id := "{ENC}"
  version := "1.0.1"
  spec := ``{spec}.encode
  obligations := [``{spec}.total]
  abi := some ``{third}.reversed
  compat := none
end {entry}
''',
        proofs: f'''import {entry}
namespace {proofs}
theorem total : {spec}.total := True.intro
def proofs : {record}.Proofs where
  obligations := [(``{spec}.total, ``{proofs}.total)]
  compat := none
end {proofs}
''',
    }
    for module, text in texts.items():
        path = ctx.library / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    registry = ctx.library / "Fvdep/Registry.lean"
    listed = f"def modules : List {record}.Module :=\n  ["
    text = registry.read_text(encoding="utf-8")
    assert text.count(listed) == 1, "the registry's operation list"
    registry.write_text(f"import {entry}\n" + text.replace(listed, f"{listed}{entry}.entry, "), encoding="utf-8")
    root = ctx.library / "FvdepProofs.lean"
    root.write_text(f"import {proofs}\n" + root.read_text(encoding="utf-8"), encoding="utf-8")
    ctx.command("index", cwd=ctx.library).code(0)
    ctx.pin = ctx.commit()
    ctx.setup()
    for name, text in (("Impl", f"import {spec}\nimport {third}\nnamespace Impl\n"
                                f"def encode := {third}.reversed {spec}.encode\nend Impl\n"),
                       ("Proof", f"import Impl\nnamespace Proof\n"
                                 f"theorem encode_eq : @Impl.encode = {third}.reversed @{spec}.encode := rfl\n"
                                 "end Proof\n")):
        (ctx.project / f"{name}.lean").write_text(text, encoding="utf-8")
    manifest = ctx.project / MANIFEST
    manifest.write_text(manifest.read_text(encoding="utf-8").replace(f'"{VER}"', '"1.0.1"'), encoding="utf-8")
    ctx.lock(ENC)
    with unchanged(ctx.project):
        res = ctx.command("build-lib", ENC, "--out", str(ctx.out), env=ctx.trace())
    res.exact(1, out=f"NOT BUILT {ENC}@1.0.1: build-lib has no C binding for the shape {third}.reversed\n")
    assert not os.path.lexists(ctx.out)
    phase1_trace(ctx.steps(), c_build=False)


@case("output.destinations")
def destinations(ctx: Context) -> None:
    ctx.setup()
    alias = ctx.base / "prefix-link"
    ctx.cache.mkdir()
    alias.symlink_to(ctx.cache, target_is_directory=True)
    for out, cache in ((ctx.cache, ctx.cache), (ctx.cache / "child", ctx.cache),
                       (ctx.out, ctx.out / "child"), (alias / "child", ctx.cache)):
        with unchanged(ctx.base):
            res = ctx.command("build-lib", ENC, "--out", str(out), env={"FVDEP_CACHE": str(cache)})
            res.diagnostic("io", str(cache))
            assert line_text(str(out)) in res.err or line_text(str(out.resolve())) in res.err, res
    for typ in ("file", "link", "fifo"):
        out = ctx.base / typ
        if typ == "file":
            out.write_bytes(b"canary")
        elif typ == "link":
            out.symlink_to(ctx.library, target_is_directory=True)
        else:
            os.mkfifo(out)
        with unchanged(ctx.base):
            ctx.command("build-lib", ENC, "--out", str(out), env={"FVDEP_CACHE": str(ctx.out)}).diagnostic("io", str(out))


def elf(ctx: Context, binary_file: Path, symbols: set[str], needed: set[str]) -> None:
    dyn = run(["readelf", "-W", "--dynamic", binary_file], ctx.base, ctx.env, timeout=10).code(0).out

    def strings(kind: str) -> list[str]:
        return re.findall(fr"\({kind}\)[^\n]*\[([^\]]*)\]", dyn)

    deps = strings("NEEDED")
    assert needed <= set(deps) and (set(deps) & {HELPER, RUNTIME}) == needed, (binary_file.name, deps)
    assert all("/" not in x for x in deps), (binary_file.name, deps)
    assert strings("SONAME") == [binary_file.name], dyn
    assert strings("RUNPATH") == ["$ORIGIN"] and not strings("RPATH"), dyn
    assert re.search(r"\(FLAGS_1\)[^\n]*\bNODELETE\b", dyn), dyn
    tab = run(["readelf", "-W", "--dyn-syms", binary_file], ctx.base, ctx.env, timeout=10).code(0).out
    names = set()
    for line in tab.splitlines():
        fields = line.split()
        if len(fields) >= 8 and fields[0].rstrip(":").isdigit() and fields[4] != "LOCAL" and fields[6] != "UND":
            names.add(fields[7])
    assert names - {"_init", "_fini"} == symbols, (binary_file.name, names)


def elf_pair(ctx: Context, out: Path, module: str) -> None:
    hdr, lib = leaf_names(module)
    roles = ("call", "init", "free")
    elf(ctx, out / lib, {f"fvdep_{r}_{module.replace('.', '_')}" for r in roles}, {HELPER, RUNTIME})
    elf(ctx, out / HELPER, {f"fvdep_shim_{r}" for r in roles}, {RUNTIME})
    text = (out / hdr).read_text()
    guard = re.search(r"(?m)^\s*#\s*ifndef ([A-Za-z_]\w*)\s*\n\s*#\s*define \1\b", text)
    assert guard and "#include <stddef.h>" in text and "#include <stdint.h>" in text, text
    assert "__cplusplus" in text and 'extern "C"' in text, text
    assert all(s in text for s in (module, VER, shape(module), SHIM)), text


def reference_decode(data: bytes) -> bytes | None:
    try:
        raw = base64.b64decode(data, validate=True)
    except ValueError:
        return None
    # validate=True alone accepts noncanonical pad bits and some extra padding.
    return raw if base64.b64encode(raw) == data else None


def corpus(seed: int, *, url: bool = False) -> bytes:
    rng = random.Random(seed)
    chunks = []

    def add(decode: bool, data: bytes, expect: bytes | None) -> None:
        reply = expect if expect is not None else b""
        chunks.extend((struct.pack("=BBII", decode, expect is None, len(data), len(reply)), data, reply))

    encode = base64.urlsafe_b64encode if url else base64.b64encode
    vectors = [b"", b"f", b"fo", b"foo", b"f\x00o\x00", bytes(range(256)), b"\xfb\xff"]
    vectors += [rng.randbytes(n) for n in (*range(32), *[rng.randrange(4096) for _ in range(64)], 1 << 20)]
    for data in vectors:
        encoded = encode(data)
        add(False, data, encoded)
        if not url:
            add(True, encoded, data)
    if not url:
        invalid = [b"A", b"AB==", b"AAB=", b"AAAA=", b"AAAA====", b"AA=A", b"AA", b"AA-_"]
        invalid += [b"YQ==\0", b"Y\0==", b"YQ==\n", b"\xff", b"\xc0\x80", "éAA=".encode()]
        for data in invalid + [rng.randbytes(rng.randrange(32)) for _ in range(256)]:
            add(True, data, reference_decode(data))
    return b"".join(chunks)


def host(ctx: Context, enc: Path, dec: Path | None = None, *, module: str = ENC) -> Path:
    exe = ctx.base / "abi-host"
    flags = ["-I", str(enc), f'-DENC_HEADER="{leaf_names(module)[0]}"',
             f"-DENC_MODULE={module.replace('.', '_')}"]
    flags += ["-I", str(dec)] if dec is not None else ["-DNO_DECODER"]
    run(["gcc", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-O2", *flags,
         HERE / "harness.c", "-o", exe, "-pthread", "-ldl", "-rdynamic"], ctx.base, ctx.env, timeout=30).code(0)
    return exe


def drive(ctx: Context, exe: Path, mode: str, runtime: Path, enc: Path, dec: Path | None = None,
          *, module: str = ENC, helper: Path | None = None, data: bytes | None = None,
          loader_path: bool = True) -> None:
    args = [str(enc / leaf_names(module)[1]), str(dec / leaf_names(DEC)[1]) if dec else "-"]
    env = ctx.env | {"CLIB_TEST_RUNTIME": str(runtime)}
    if loader_path:
        env["LD_LIBRARY_PATH"] = ":".join(str(p) for p in (helper, runtime.parent) if p is not None)
    run([exe, mode, *args, str(helper / HELPER) if helper else "-"], ctx.base, env,
        data=data, timeout=120).exact(0, out=f"OK {mode}\n")


@case("abi.release")
def abi_release(ctx: Context) -> None:
    ctx.setup((ENC, DEC), fixture="launch")
    ctx.lock(ENC, DEC)
    nested = ctx.project / "sub"
    nested.mkdir()
    enc = ctx.project / "fvdep-build"
    dec = nested / "decoder space\t\u0085"
    runtime = ctx.build(ENC, enc, default=True, cwd=nested, env=ctx.trace())
    phase1_trace(ctx.steps(), c_build=True)
    ctx.build(DEC, dec, cwd=nested, operand=dec.name, before=True)
    for folder, module in ((enc, ENC), (dec, DEC)):
        assert set(inventory(folder)) == {*leaf_names(module), HELPER, BUILD_RECORD, GUARD}
        elf_pair(ctx, folder, module)
    exe = host(ctx, enc, dec)
    for mode in ("threads", "late", "fork", "arguments"):
        drive(ctx, exe, mode, runtime, enc, dec)
    drive(ctx, exe, "corpus", runtime, enc, dec, data=corpus(ctx.seed))
    # A fresh K plus the same receipt must reproduce both DSOs and the header.
    old = {n: (enc / n).read_bytes() for n in (*leaf_names(ENC), HELPER)}
    shutil.rmtree(ctx.cache)
    ctx.build(ENC, ctx.out)
    assert {n: (ctx.out / n).read_bytes() for n in old} == old
    # A different module in the same directory supersedes the record, not the old payload.
    ctx.build(DEC, ctx.out)
    assert all((ctx.out / n).read_bytes() == old[n] for n in leaf_names(ENC))
    ctx.record(DEC, ctx.out)


@case("abi.renamed-boxed")
def renamed_boxed(ctx: Context) -> None:
    ctx.setup((URL,), fixture="renamed")
    ctx.lock(URL)
    runtime = ctx.build(URL, ctx.out)
    elf_pair(ctx, ctx.out, URL)
    exe = host(ctx, ctx.out, module=URL)
    drive(ctx, exe, "corpus", runtime, ctx.out, module=URL, data=corpus(ctx.seed, url=True))
    # The consumer, not fvdep, places the very same runtime beside the library.
    (ctx.out / RUNTIME).symlink_to(runtime)
    drive(ctx, exe, "corpus", runtime, ctx.out, module=URL, data=corpus(ctx.seed, url=True), loader_path=False)


@case("abi.controls")
def abi_controls(ctx: Context) -> None:
    normal = ctx.base / "test-helper"
    skewed = ctx.base / "skewed-helper"
    normal.mkdir()
    skewed.mkdir()
    ctx.seam("helper", "--test", normal).code(0)
    ctx.seam("helper", "--test", "--id", "fvdep/c-shim/0", skewed).code(0)
    assert (normal / HELPER).is_file() and (skewed / HELPER).is_file()
    ctx.setup((ENC, DEC), fixture="launch")
    ctx.lock(ENC, DEC)
    enc, dec = ctx.base / "encoder", ctx.base / "decoder"
    runtime = ctx.build(ENC, enc)
    ctx.build(DEC, dec)
    exe = host(ctx, enc, dec)
    for mode in ("counts", "start", "poison", "nomem"):
        drive(ctx, exe, mode, runtime, enc, dec, helper=normal)
    drive(ctx, exe, "skew", runtime, enc, dec, helper=skewed)


@case("output.cuts")
def publication_cuts(ctx: Context) -> None:
    ctx.setup()
    ctx.lock(ENC)
    control = ctx.base / "clean"
    ctx.build(ENC, control)
    hdr, lib = leaf_names(ENC)
    files = (hdr, lib, HELPER)
    new = {name: (control / name).read_bytes() for name in files}
    old = {name: f"previous {name}\n".encode() for name in files}
    old_record = ctx.record(ENC, control) | {"built": "2000-01-01T00:00:00Z",
                                             "header": digest(old[hdr]), "library": digest(old[lib])}
    old[BUILD_RECORD] = canon(old_record) + b"\n"
    fault = ctx.base / "fault.so"
    run(["gcc", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
         HERE / "fault.c", "-o", fault, "-ldl"], ctx.base, ctx.env, timeout=30).code(0)
    events = [f"unlink:{BUILD_RECORD}", f"sync:unlink:{BUILD_RECORD}"]
    for item in (*files, BUILD_RECORD):
        events += [f"rename:{item}", f"sync:rename:{item}"]
    for i, cut in enumerate(["trace", *events]):
        out = ctx.base / f"publication-{i}"
        out.mkdir()
        for name, data in old.items():
            (out / name).write_bytes(data)
        guard = out / GUARD
        guard.touch()
        inode = guard.stat().st_ino
        log = ctx.base / f"publication-{i}.log"
        env = {"LD_PRELOAD": str(fault), "CLIB_FAULT_OUT": str(out), "CLIB_FAULT_LOG": str(log),
               "CLIB_FAULT_CUT": cut, "CLIB_FAULT_HEADER": hdr, "CLIB_FAULT_LIBRARY": lib}
        if cut == "trace":
            ctx.build(ENC, out, env=env)
            assert log.read_text().splitlines() == events, "publication order or lock differs"
            continue
        stop = i - 1
        with unchanged(ctx.project):
            ctx.command("build-lib", ENC, "--out", str(out), env=env).diagnostic("io", cut.split(":")[-1])
        assert log.read_text().splitlines() == [*events[:stop], cut + " EIO"], cut
        for name in files:
            # The injected rename returns before moving anything; an injected post-rename
            # sync leaves those new bytes visible. Later files are still old in both cuts.
            expected = new[name] if f"rename:{name}" in events[:stop] else old[name]
            assert (out / name).read_bytes() == expected, (cut, name)
        record = out / BUILD_RECORD
        if stop == 0:
            assert record.read_bytes() == old[BUILD_RECORD], cut
        elif stop == len(events) - 1:
            assert ctx.record(ENC, out)["built"] != old_record["built"], cut
        else:
            assert not os.path.lexists(record), cut
        assert guard.stat().st_ino == inode and guard.read_bytes() == b"", cut
        assert set(inventory(out)) == ({*files, GUARD, BUILD_RECORD} if record.exists() else {*files, GUARD}), cut
        with guard.open("rb") as held:
            fcntl.flock(held, fcntl.LOCK_SH | fcntl.LOCK_NB)

    with (control / GUARD).open("rb+") as held, unchanged(control), unchanged(ctx.project):
        fcntl.flock(held, fcntl.LOCK_EX | fcntl.LOCK_NB)
        ctx.command("build-lib", ENC, "--out", str(control)).exact(
            2, err=f"Another fvdep build-lib is writing {control}. Wait for it to finish, then run the command again.\n")
    missing = ctx.base / "no-parent" / "out"
    with unchanged(ctx.project):
        ctx.command("build-lib", ENC, "--out", str(missing)).diagnostic("io", str(missing))
    assert not missing.parent.exists()
    guard_out = ctx.base / "guard-kind"
    guard_out.mkdir()
    (guard_out / GUARD).symlink_to(control / GUARD)
    with unchanged(guard_out), unchanged(control), unchanged(ctx.project):
        ctx.command("build-lib", ENC, "--out", str(guard_out)).diagnostic("io", GUARD)

    # After the record commit, stdout failure cannot roll the directory back.
    with Path("/dev/full").open("wb") as full, unchanged(ctx.project):
        res = ctx.command("build-lib", ENC, "--out", str(ctx.out), stdout=full.fileno()).code(2)
    assert re.fullmatch(r"Could not write the output: [^\n]+\.\n", res.err), res
    ctx.record(ENC, ctx.out)
    assert {n: (ctx.out / n).read_bytes() for n in files} == new


Q_IMPL = "Trial.f"
Q_SYMBOL = "l_Trial_f"
Q_DIRECT = f"LEAN_EXPORT lean_object* {Q_SYMBOL}(lean_object* x_1){{"
Q_BOX = f"LEAN_EXPORT lean_object* {Q_SYMBOL}___boxed(lean_object* x_2){{"
Q_INIT = "LEAN_EXPORT lean_object* initialize_Binding(uint8_t builtin) {"


def qualify(ctx: Context, files: dict[str, list[str]], *, impl: str = Q_IMPL,
            expected: tuple[str, str, str] | None = None) -> None:
    for name, lines in files.items():
        path = ctx.base / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    res = ctx.seam("qualify", "--impl", impl, *files, cwd=ctx.base).code(0 if expected else 2)
    assert res.err == "", res.err
    if expected:
        # N does not define delimiters; require exactly one line with the ordered tuple.
        names = r"\W+".join(fr"\b{re.escape(token)}\b" for token in expected)
        assert re.fullmatch(fr"[^\n]*{names}[^\n]*\n", res.out), res.out
    else:
        assert re.fullmatch(r"(?:infra internal: )?the compiled implementation " + re.escape(impl) +
                            r" has no form fvdep can bind: [^\n]+\n", res.out), res.out


case("qualify.direct")(partial(qualify, files={"Binding.c": [Q_DIRECT[:-1] + ";", Q_DIRECT, "}", Q_INIT, "}"]},
                               expected=(Q_SYMBOL, "direct", "initialize_Binding")))
case("qualify.boxed")(partial(qualify, files={"Binding.c": [Q_DIRECT, "}", Q_BOX, "}", Q_INIT, "}"]},
                              expected=(Q_SYMBOL + "___boxed", "boxed", "initialize_Binding")))
case("qualify.boxed-00")(partial(qualify, impl="Trial.f_",
    files={"Nested/Binding.c": ["LEAN_EXPORT lean_object* l_Trial_f__(lean_object* arg){", "}",
                                "LEAN_EXPORT lean_object* l_Trial_f___00__boxed(lean_object* arg){", "}",
                                Q_INIT.replace("initialize_Binding", "initialize_Nested_Binding"), "}"]},
    expected=("l_Trial_f___00__boxed", "boxed", "initialize_Nested_Binding")))
case("qualify.other-file-boxed")(partial(qualify,
    files={"Elsewhere.c": [Q_BOX, "}", Q_INIT.replace("_Binding", "_Elsewhere"), "}"],
           "Binding.c": [Q_DIRECT, "}", Q_INIT, "}"]}, expected=(Q_SYMBOL, "direct", "initialize_Binding")))

for name, texts in {
    "absent": {"Binding.c": [Q_INIT, "}"]},
    "declaration": {"Binding.c": [Q_DIRECT[:-1] + ";", Q_INIT, "}"]},
    "two-files": {"Binding.c": [Q_DIRECT, "}", Q_INIT, "}"], "Twice.c": [Q_DIRECT, "}"]},
    "repeat": {"Binding.c": [Q_DIRECT, "}", Q_DIRECT, "}", Q_INIT, "}"]},
    "arity": {"Binding.c": [Q_DIRECT.replace("x_1)", "x_1, lean_object* x_2)"), "}", Q_INIT, "}"]},
    "parameter": {"Binding.c": [Q_DIRECT.replace("lean_object* x_1", "uint8_t x_1"), "}", Q_INIT, "}"]},
    "return": {"Binding.c": [Q_DIRECT.replace(" lean_object* ", " uint8_t ", 1), "}", Q_INIT, "}"]},
    "identifier": {"Binding.c": [Q_DIRECT.replace("x_1", "3a"), "}", Q_INIT, "}"]},
    "boxed-malformed": {"Binding.c": [Q_DIRECT, "}", Q_BOX.replace("lean_object* x_2", "int x"), "}", Q_INIT, "}"]},
    "boxed-repeat": {"Binding.c": [Q_DIRECT, "}", Q_BOX, "}", Q_BOX, "}", Q_INIT, "}"]},
    "init-absent": {"Binding.c": [Q_DIRECT, "}"], "Elsewhere.c": [Q_INIT, "}"]},
    "init-repeat": {"Binding.c": [Q_DIRECT, "}", Q_INIT, "}", Q_INIT, "}"]},
    "init-parameter": {"Binding.c": [Q_DIRECT, "}", Q_INIT.replace("uint8_t", "int"), "}"]},
}.items():
    case(f"qualify.{name}")(partial(qualify, files=texts))


# N leaves the scripted wire open; see QUESTIONS.md. Input data carries observations,
# never the expected command exit or rendered diagnostic.
PLAN_FAULTS = {
    "fingerprint": ("fingerprint", {"actual": "0" * 64}, "toolchain", (), ()),
    "pin-missing": ("native-pins", {"path": "bin/leanc", "observed": None}, "toolchain", ("bin/leanc",), ()),
    "pin-mismatch": ("native-pins", {"path": "bin/clang", "observed": "0" * 64}, "toolchain", ("bin/clang",), ()),
    "staged-digest": ("stage-c", {"path": "Impl.c", "observed": "0" * 64}, "internal", ("Impl.c",), ()),
    "compile": ("compile-c", {"exit": 1, "stderr": "fixture clang refused\nsecond line\n"}, "internal", (),
                ("  detail: fixture clang refused",)),
    "frame-extra": ("compile-c", {"exit": 0, "paths": [HELPER, leaf_names(ENC)[1], "extra"]}, "internal", (), ()),
    "frame-missing": ("compile-c", {"exit": 0, "paths": [HELPER]}, "internal", (), ()),
    "frame-corrupt": ("compile-c", {"frame": "invalid"}, "io", (), ()),
    "deadline": ("compile-c", {"timed_out": True}, "io", (), ()),
    "sandbox": ("compile-c", {"started": False}, "sandbox_setup", (), ()),
    "unbound": ("qualify", {"files": {"Impl.c": "LEAN_EXPORT int l_Impl_encode(void){\n}\n"}},
                "internal", ("the compiled implementation Impl.encode has no form fvdep can bind:",), ()),
}


def scripted(ctx: Context, name: str) -> None:
    effect, answer, code, names, details = PLAN_FAULTS[name]
    ctx.setup()
    # Ruling (QUESTIONS.md plan.*): the scripted prefix = a delivered abi project (its lock).
    ctx.lock(ENC)
    script = ctx.base / "answers.json"
    script.write_bytes(canon({"effect": effect, "answer": answer}) + b"\n")
    with unchanged(ctx.project):
        res = ctx.seam("plan", ctx.project, ENC, "--answers", script)
    assert not os.path.lexists(ctx.project / "fvdep-build")
    if details:
        res.code(2)
        assert not res.out, res.out
        assert re.fullmatch(fr"infra {code}: [^\n]+\n" + "".join(re.escape(x) + "\n" for x in details), res.err), res.err
    else:
        res.diagnostic(code, *names)


for fault_name in PLAN_FAULTS:
    case(f"plan.{fault_name}")(partial(scripted, name=fault_name))


def run_case(name: str, cli: Path, dev: Path, seed: int) -> bool:
    start = time.monotonic()
    timed = os.environ.get("FVDEP_CLIB_TIMES") == "1"
    try:
        with tempfile.TemporaryDirectory(prefix="fvdep-clib-") as temp:
            CASES[name](Context(Path(temp), cli, dev, seed=seed))
    except (AssertionError, OSError, ValueError, KeyError, StopIteration, subprocess.TimeoutExpired) as exc:
        took = f" ({time.monotonic() - start:.1f} s)" if timed else ""
        print(f"FAIL {name}{took}: {str(exc)!r}", flush=True)
        return False
    took = f" ({time.monotonic() - start:.1f} s)" if timed else ""
    print(f"PASS {name}{took}", flush=True)
    return True


def build_seed(root: Path, cli: Path, dev: Path) -> str | None:
    """Harness setup (MAIN, U9-D2; never an expected value): one warm cache per run — the default
    fixture locked + built once through the public CLI (T1's record, the K entries, P2's view). A
    failure here = a cold run: the cases report what is wrong."""
    start = time.monotonic()
    try:
        (root / "seed").mkdir()
        ctx = Context(root / "seed", cli, dev, seed=SEED)
        ctx.setup()
        ctx.lock(ENC)
        ctx.command("build-lib", ENC, "--out", str(ctx.out)).code(0)
    except (AssertionError, OSError, subprocess.TimeoutExpired) as exc:
        print(f"cache seed: unavailable ({type(exc).__name__}: {exc})", flush=True)
        return None
    print(f"cache seed: {time.monotonic() - start:.1f} s", flush=True)
    return str(ctx.cache)


def worker(name: str, env: dict[str, str]) -> tuple[bool, str]:
    """`--worker --case NAME` in its own process (fvdep's state + temp dirs per case)."""
    proc = subprocess.run([sys.executable, "-I", str(Path(__file__).resolve()), "--worker", "--case", name],
                          env=env, capture_output=True, text=True, encoding="utf-8", errors="replace",
                          check=False)
    out = proc.stdout
    passed = proc.returncode == 0 and out.startswith(f"PASS {name}")
    if not passed and not out.startswith(f"FAIL {name}"):
        out += f"FAIL {name}: the case's process exited with code {proc.returncode}\n"
    return passed, out + proc.stderr


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", action="append", choices=CASES, help="run only this case (repeatable)")
    parser.add_argument("--list", action="store_true", help="list case ids without running fvdep")
    parser.add_argument("--jobs", type=int, metavar="1-8", default=os.environ.get("FVDEP_CLIB_JOBS", "3"),
                        help="cases at once, each in its own process (default FVDEP_CLIB_JOBS, else 3)")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    opts = parser.parse_args()
    if not 1 <= opts.jobs <= 8:
        parser.error("--jobs (FVDEP_CLIB_JOBS) must be 1-8")
    picked = opts.case or list(CASES)
    if opts.list:
        print("\n".join(picked))
        return 0
    subprocess.run(["bash", ROOT / "tools/pidns-check.sh"], cwd=ROOT, check=True)
    cli, dev = binary("FVDEP_BIN", "fvdep"), binary("FVDEP_DEV", "fvdep-dev")
    seed = int(os.environ.get("FVDEP_TEST_SEED", str(SEED)), 0)
    if opts.worker:
        return 0 if all(run_case(name, cli, dev, seed) for name in picked) else 1
    print(f"seed: {seed:#x}", flush=True)
    with tempfile.TemporaryDirectory(prefix="fvdep-clib-seed-") as temp:
        env = dict(os.environ)
        if len(picked) >= 4 and os.environ.get("FVDEP_CLIB_COLD") != "1":
            cache = build_seed(Path(temp), cli, dev)
            if cache is not None:
                env[CACHE_SEED_ENV] = cache
        if opts.jobs == 1:
            os.environ.update(env)
            return sum(not run_case(name, cli, dev, seed) for name in picked)
        with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
            results = list(pool.map(lambda name: worker(name, env), picked))
    for _, out in results:
        print(out, end="", flush=True)
    return sum(not passed for passed, _ in results)


if __name__ == "__main__":
    raise SystemExit(main())
