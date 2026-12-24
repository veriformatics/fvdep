"""U8 CLI residue suite. Test expectations: contract U8 + interface v1 + U3 F/H/T/D."""

import argparse
from collections.abc import Callable, Generator
from contextlib import contextmanager
import ctypes
from dataclasses import dataclass
import errno
import fcntl
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import re
import select
import shlex
import shutil
import socket
import stat
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MIB = 1 << 20
MANIFEST = "fvdep.toml"
LOCK = "fvdep.lock"
GUARD = ".fvdep-writer.lock"
LAKE = "lake-manifest.json"
MODULE = "base64.encode"
REF = MODULE + "@1.0.0"
MISSING = 'No fvdep.toml found. Run "fvdep init" in your project directory.'
BUSY = "Another fvdep command is writing this project. Wait for it to finish, then run the command again."
NO_LAKE_PIN = f"{LAKE} is not a regular file; the Lake pin was not compared."
TOOLS = ("lean", "lake", "bwrap", "leanchecker", "con-leche", "nanoda", "leanexport")
LIBRARY = ("lakefile.lean", "lean-toolchain", "index.json", "Fvdep.lean", "FvdepPreview.lean",
           "FvdepProofs.lean", "Fvdep", "FvdepPreview", "FvdepProofs")
CUTS = ("create", "write", "sync", "close", "rename", "rename-land", "dir-open", "dir-sync", "dir-close")
BEFORE_RENAME = {"create", "write", "sync", "close", "rename"}
PROOF_ENTRY = b'''\n[modules."base64.encode"]
version = "1.0.0"
shape = "fn"
impl_modules = ["Impl"]
proof_modules = ["Proof"]
impl = "Impl.encode"
proof = "Proof.encode_eq"
'''


def json_bytes(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def manifest(pin: str, policy: str = "required") -> bytes:
    return f'schema = 1\n\n[library]\ncommit = "{pin}"\n\n[policy]\nproof = "{policy}"\n'.encode()


def empty_lock(pin: str) -> bytes:
    return json_bytes({"schema": 1, "library": pin, "modules": []})


def alt_pin(pin: str) -> str:
    return ("b" if pin[0] == "a" else "a") + pin[1:]


@dataclass(frozen=True)
class Result:
    argv: tuple[str, ...]
    rc: int
    out: str
    err: str

    def exit(self, expected: int) -> None:
        assert self.rc == expected, f"exit {self.rc}, expected {expected}"

    def line(self, wanted: str, *, error: bool = False) -> None:
        stream = self.err if error else self.out
        assert wanted in stream.split("\n"), f"missing exact {'stderr' if error else 'stdout'} line {wanted!r}"

    def json(self, expected: int, error: str | tuple[str, ...] | None = None) -> dict:
        self.exit(expected)
        try:
            doc = json.loads(self.out)
        except ValueError as exc:
            raise AssertionError("no JSON envelope") from exc
        assert doc["schema"] == 1 and doc["command"] == self.argv[0] and doc["exit"] == self.rc, doc
        if expected == 2:
            codes = error if isinstance(error, tuple) else (error,)
            assert doc["error"]["code"] in codes, doc["error"]
        else:
            assert doc["error"] is None, doc["error"]
        return doc

    def diagnostic(self, pattern: str) -> str:
        matches = [line for line in self.err.split("\n") if re.fullmatch(pattern, line)]
        assert len(matches) == 1, f"expected one stderr line matching {pattern!r}; found {len(matches)}"
        return matches[0]


# lstat inventory: special files are never opened. Permissions, guard inode and symlink targets
# are distinct observations; a symlink's bytes are its text, not its referent's contents.
Node = tuple[int, bytes | str | None]


def tree(root: Path) -> dict[str, Node]:
    seen: dict[str, Node] = {}
    for p in root.iterdir():
        mode = p.lstat().st_mode
        content = p.read_bytes() if stat.S_ISREG(mode) and mode & stat.S_IRUSR else (
            os.readlink(p) if stat.S_ISLNK(mode) else None)
        seen[p.name] = (mode, content)
        if stat.S_ISDIR(mode):
            seen.update({f"{p.name}/{k}": v for k, v in tree(p).items()})
    return seen


@contextmanager
def unchanged(directory: Path) -> Generator[None, None, None]:
    before = tree(directory)
    try:
        yield
    finally:
        after = tree(directory)
        diff = sorted(k for k in before.keys() | after.keys() if before.get(k) != after.get(k))
        assert not diff, f"project changes: {diff}"


def assert_guard(ctx: "Context") -> None:
    guard = ctx.project / GUARD
    assert stat.S_ISREG(guard.lstat().st_mode) and guard.read_bytes() == b"", "writer guard is not empty + regular"
    with guard.open("rb+") as handle:
        # A separate description can acquire only after the command's guard releases.
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)


def writer_delta(ctx: "Context", before: dict[str, Node], target: str, expected: bytes | None) -> None:
    assert_guard(ctx)
    observed = tree(ctx.project)
    observed.pop(GUARD)
    before.pop(GUARD, None)
    if expected is None:
        assert target not in observed, f"{target} written before commit"
    else:
        node = observed.pop(target)
        assert stat.S_ISREG(node[0]) and node[1] == expected, f"wrong {target} bytes"
    before.pop(target, None)
    assert observed == before, "writer changed an unrelated file or left a temp"


class Context:
    def __init__(self, base: Path, binary: Path, fault: Path):
        self.base = base
        self.binary = binary
        self.fault = fault
        self.project = base / "project"
        self.project.mkdir()
        self.source = base / "library"
        self.cache = base / "cache"
        self.bindir = base / "bin"
        self.bindir.mkdir()
        self.trace = base / "build.trace"
        self.tool_log = base / "tools.log"
        self.fault_log = base / "fault.log"
        path = os.environ["PATH"]
        self.env = {"HOME": os.environ["HOME"], "PATH": path, "LC_ALL": "C",
                    "FVDEP_CACHE": str(self.cache), "FVDEP_LIBRARY_URL": str(self.source),
                    "FVDEP_BUILD_TRACE": str(self.trace), "GIT_CONFIG_GLOBAL": "/dev/null",
                    "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0"}
        self.last: Result | None = None

    def git(self, *args: str) -> str:
        dates = "2000-01-01T00:00:00Z"
        env = self.env | {f"GIT_{side}_{k}": v for side in ("AUTHOR", "COMMITTER")
                          for k, v in (("NAME", "Workflow test"), ("EMAIL", "workflow@example.invalid"), ("DATE", dates))}
        run = subprocess.run(["git", "-C", self.source, "-c", "core.hooksPath=/dev/null", "-c", "maintenance.auto=false", *args],
                             env=env, check=True, capture_output=True, timeout=30)
        return run.stdout.decode().strip()

    def library(self, *, wrong_toolchain: bool = False) -> str:
        if not self.source.exists():
            self.source.mkdir()
            for name in LIBRARY:
                src = ROOT / name
                dst = self.source / name
                if src.is_dir():
                    shutil.copytree(src, dst)
                elif src.is_file():
                    shutil.copyfile(src, dst)
            if wrong_toolchain:
                (self.source / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
            self.git("init", "--template=", "--initial-branch=main", "--quiet")
            self.git("add", ".")
            self.git("commit", "--quiet", "-m", "Workflow library fixture")
        return self.git("rev-parse", "HEAD")

    def manifest(self, extra: bytes = b"") -> str:
        pin = self.library()
        (self.project / MANIFEST).write_bytes(manifest(pin) + extra)
        return pin

    def proof(self, *, refused: bool = False) -> str:
        pin = self.manifest(PROOF_ENTRY)
        spec = "Fvdep.Base64.Encode.V1_0_0"
        (self.project / "Impl.lean").write_text(
            f"import {spec}\n" + ("run_cmd pure ()\n" if refused else "") +
            f"def Impl.encode : List UInt8 → List Char := {spec}.encode\n")
        (self.project / "Proof.lean").write_text(
            f"import Impl\ntheorem Proof.encode_eq : @Impl.encode = @{spec}.encode := rfl\n")
        return pin

    def cli(self, *args: str, cwd: Path | None = None, env: dict[str, str] | None = None,
            timeout: float = 1800, stdout: int = subprocess.PIPE, stderr: int = subprocess.PIPE,
            closed: int | None = None, data: bytes | None = None) -> Result:
        # 1,800 s = a hang's bound, never a performance claim (the contract bounds no command total;
        # acceptance's `Context.call` likewise): the earlier 240 s fired on an honest proof under the
        # gate's own load (`status.nobuild.receipts`' `lock --json`, U10-A's full gate run 2).
        argv: list[str | Path] = [self.binary, *args]
        if closed is not None:
            assert closed in (1, 2)
            argv = ["/bin/sh", "-c", f'exec {closed}>&-; exec "$@"', "wf-closed", *argv]
        completed = subprocess.run(argv, cwd=cwd or self.project, env=self.env | (env or {}),
                                   timeout=timeout, check=False, input=data, stdout=stdout, stderr=stderr)
        return self.record(args, completed.returncode, completed.stdout, completed.stderr)

    def record(self, args: tuple[str, ...], rc: int, out: bytes | None, err: bytes | None) -> Result:
        self.last = Result(args, rc, (out or b"").decode("utf-8"), (err or b"").decode("utf-8"))
        return self.last

    def hook(self, mode: str, target: str, **extra: str) -> dict[str, str]:
        self.fault_log.unlink(missing_ok=True)
        return {"LD_PRELOAD": str(self.fault), "WF_TEST_PROJECT": str(self.project),
                "WF_TEST_TARGET": target, "WF_TEST_MODE": mode, "WF_TEST_LOG": str(self.fault_log)} | extra

    def script(self, name: str, src: str) -> Path:
        path = self.bindir / name
        path.write_text("#!/bin/sh\n" + src + "\n")
        path.chmod(0o700)
        return path

    def forbid(self, *names: str) -> dict[str, str]:
        for name in names:
            script = self.script(name, f"printf '%s\\n' {shlex.quote(name)} >> {shlex.quote(str(self.tool_log))}\nexit 77")
            probe = subprocess.run([script], env=self.env, check=False, timeout=5)
            assert probe.returncode == 77, f"tool recorder did not fire for {name}"
        assert self.tool_log.read_text().splitlines() == list(names), "tool recorder control"
        self.tool_log.unlink()
        return {"PATH": str(self.bindir) + ":" + self.env["PATH"]}

    def no_tools(self) -> None:
        assert not self.tool_log.exists(), "unexpected tool invocation"
        assert not self.trace.exists(), "a shipped command used the development build trace"


@contextmanager
def watch_no_open(referent: Path) -> Generator[None, None, None]:
    # Watch the inode, not the symlink path; positive control before the assertion.
    libc = ctypes.CDLL(None, use_errno=True)
    fd = libc.inotify_init1(os.O_NONBLOCK | os.O_CLOEXEC)
    assert fd >= 0, f"inotify_init1: {ctypes.get_errno()}"
    try:
        assert libc.inotify_add_watch(fd, os.fsencode(referent), 0x20) >= 0, "inotify watch failed"
        with referent.open("rb"):
            pass
        event = os.read(fd, 4096)
        assert len(event) == 16 and int.from_bytes(event[4:8], sys.byteorder) == 0x20, "expected one IN_OPEN"
        yield
        with_no_open = not select.select([fd], [], [], 0)[0]
        assert with_no_open, "symlink referent was opened"
    finally:
        os.close(fd)


@contextmanager
def node(path: Path, kind: str, referent: Path | None = None) -> Generator[None, None, None]:
    conn = None
    if kind == "link":
        assert referent is not None
        path.symlink_to(referent)
    elif kind == "fifo":
        os.mkfifo(path)
    elif kind == "dir":
        path.mkdir()
    elif kind == "socket":
        conn = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        conn.bind(str(path))
    else:
        raise AssertionError(f"unknown fixture node {kind}")
    try:
        if referent is not None:
            with watch_no_open(referent):
                yield
        else:
            yield
    finally:
        if conn is not None:
            conn.close()


def opened_errno(path: Path, expected: int) -> None:
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    except OSError as exc:
        assert exc.errno == expected, f"fixture open: {exc}"
    else:
        os.close(fd)
        raise AssertionError(f"fixture did not yield errno {expected}")


Case = Callable[[Context], None]
CASES: dict[str, Case] = {}


def case(id_: str) -> Callable[[Case], Case]:
    def add(fn: Case) -> Case:
        assert id_ not in CASES, id_
        CASES[id_] = fn
        return fn
    return add


def check_early(ctx: Context, code: str, detail: str | None = None, *args: str,
                cwd: Path | None = None) -> Result:
    env = ctx.forbid("git", *TOOLS)
    with unchanged(ctx.base / "project"):
        res = ctx.cli("check", "--json", *args, cwd=cwd, env=env, timeout=15)
    doc = res.json(2, code)
    assert doc["result"] == {"modules": [], "wrote": [], "library": None}, doc
    if detail is not None:
        assert detail in doc["error"]["detail"], doc["error"]
    ctx.no_tools()
    return res


@case("check.no-project.search")
def no_project_search(ctx: Context) -> None:
    assert not any(os.path.lexists(p / MANIFEST) for p in ctx.project.parents), "fixture has an ambient project"
    check_early(ctx, "no_project").line(MISSING, error=True)


@case("check.no-project.explicit")
def no_project_explicit(ctx: Context) -> None:
    ctx.manifest()
    missing = ctx.base / "no-manifest"
    missing.mkdir()
    check_early(ctx, "no_project", None, "--project", str(missing)).line(MISSING, error=True)
    assert not list(missing.iterdir()), "explicit search created project files"


@case("check.lstat-fault")
def lstat_fault(ctx: Context) -> None:
    ctx.manifest()  # A valid cwd is not a fallback when the explicit candidate faults.
    loop = ctx.base / "loop"
    loop.symlink_to(loop.name)
    try:
        (loop / MANIFEST).lstat()
    except OSError as exc:
        assert exc.errno == errno.ELOOP, exc
    else:
        raise AssertionError("fixture lstat did not fault")
    check_early(ctx, "io", MANIFEST, "--project", str(loop))


@case("check.selected-no-fallback")
def no_fallback(ctx: Context) -> None:
    ctx.manifest()
    child = ctx.project / "child"
    child.mkdir()
    (child / MANIFEST).write_bytes(b"schema = 2\n")
    check_early(ctx, "schema", "schema", cwd=child)


def project_node(ctx: Context, filename: str, kind: str) -> None:
    pin = ctx.library()
    if filename != MANIFEST:
        ctx.manifest()
    good = {MANIFEST: manifest(pin), LOCK: empty_lock(pin), LAKE: lake_pin(alt_pin(pin))}
    referent = ctx.base / "referent" if kind == "link" else None
    if referent is not None:
        referent.write_bytes(good[filename])
    with node(ctx.project / filename, kind, referent):
        if filename == LAKE:
            check_lake(ctx, exact=NO_LAKE_PIN)
        else:
            check_early(ctx, "io", filename)
    if referent is not None:
        assert referent.read_bytes() == good[filename], "referent changed"


def file_fault(ctx: Context, filename: str) -> None:
    pin = ctx.manifest()
    path = ctx.project / filename
    if filename != MANIFEST:
        path.write_bytes(empty_lock(pin) if filename == LOCK else lake_pin(alt_pin(pin)))
    before = path.read_bytes()
    path.chmod(0)
    try:
        opened_errno(path, errno.EACCES)
        if filename == LAKE:
            check_lake(ctx, failed_read=True)
        else:
            check_early(ctx, "io", filename)
    finally:
        path.chmod(0o600)
        assert path.read_bytes() == before, "the permission refusal modified the file"


def lexical_limit(ctx: Context, filename: str, over: bool) -> None:
    pin = ctx.manifest()
    canonical = manifest(pin) if filename == MANIFEST else empty_lock(pin)
    cap = 65_536 if filename == MANIFEST else MIB
    (ctx.project / filename).write_bytes(canonical.ljust(cap + over, b" "))
    if over:
        res = check_early(ctx, "schema", filename)
        assert "too_large" in res.json(2, "schema")["error"]["detail"], res.err
    else:
        with unchanged(ctx.project):
            res = ctx.cli("check", "--json", env=ctx.forbid(*TOOLS))
            assert res.json(0)["status"]["commit"] == pin
        ctx.no_tools()


def lake_pin(*revs: str) -> bytes:
    return json_bytes({"packages": [{"name": "fvdep", "type": "git", "rev": rev} for rev in revs]})


def check_lake(ctx: Context, *, exact: str | None = None, failed_read: bool = False) -> None:
    with unchanged(ctx.project):
        res = ctx.cli("check", "--json", env=ctx.forbid(*TOOLS), timeout=30)
        res.json(0)
    if exact is not None:
        assert res.err.split("\n").count(exact) == 1, "expected the warning exactly once"
        assert len([line for line in res.err.split("\n") if "Lake pin was not compared" in line or
                    line.startswith("Your Lake package requires fvdep")]) == 1, "extra Lake pin warning"
    if failed_read:
        res.diagnostic(r"lake-manifest\.json could not be read: .+; the Lake pin was not compared\.")
    ctx.no_tools()


@case("check.lake-pin.first-mismatch")
def first_mismatch(ctx: Context) -> None:
    pin = ctx.manifest()
    rev = alt_pin(pin)
    (ctx.project / LAKE).write_bytes(lake_pin(rev, "c" * 40))
    check_lake(ctx, exact=f"Your Lake package requires fvdep at {rev}; fvdep checks {pin}. Update the requirement to {pin}.")


@case("check.lake-pin.equal")
def equal_pin(ctx: Context) -> None:
    pin = ctx.manifest()
    (ctx.project / LAKE).write_bytes(lake_pin(pin))
    check_lake(ctx)
    assert ctx.last is not None and "Lake pin" not in ctx.last.err and "Your Lake package" not in ctx.last.err


def bad_lake(ctx: Context, over: bool) -> None:
    pin = ctx.manifest()
    (ctx.project / LAKE).write_bytes(lake_pin(pin).ljust(MIB + 1, b" ") if over else b"{")
    check_lake(ctx, failed_read=True)


def named_source(ctx: Context, kind: str) -> None:
    ctx.proof()
    source = ctx.project / "Impl.lean"
    content = source.read_bytes()
    source.unlink()
    referent = ctx.base / "referent" if kind == "link" else None
    if referent is not None:
        referent.write_bytes(content)
    with node(source, kind, referent), unchanged(ctx.project):
        res = ctx.cli("check", "--json", env=ctx.forbid(*TOOLS), timeout=30)
        doc = res.json(2, "io")
        assert "Impl.lean" in doc["error"]["detail"], doc["error"]
        ctx.no_tools()
    if referent is not None:
        assert referent.read_bytes() == content


for label, filename in (("manifest", MANIFEST), ("lock", LOCK), ("lake", LAKE)):
    for shape in ("link", "fifo", "dir", "socket"):
        case(f"check.file-{label}.{shape}")(partial(project_node, filename=filename, kind=shape))
    case(f"check.file-{label}.fault")(partial(file_fault, filename=filename))
    if filename != LAKE:
        case(f"check.file-{label}.cap")(partial(lexical_limit, filename=filename, over=False))
        case(f"check.file-{label}.over-cap")(partial(lexical_limit, filename=filename, over=True))
case("check.lake-pin.malformed")(partial(bad_lake, over=False))
case("check.lake-pin.over-cap")(partial(bad_lake, over=True))
for shape in ("link", "fifo"):
    case(f"check.source.{shape}")(partial(named_source, kind=shape))


@case("lock.usage-no-guard")
def usage_no_guard(ctx: Context) -> None:
    ctx.manifest()
    with unchanged(ctx.project):
        env = ctx.hook("observe", GUARD) | ctx.forbid("git", *TOOLS)
        res = ctx.cli("lock", "--workflow-nonoption", env=env, timeout=15)
        res.exit(2)
        assert re.search(r"\bfvdep lock\b", res.err.split("\n", 1)[0]), "not lock's usage"
        assert not ctx.fault_log.exists(), "usage touched the writer guard"
        ctx.no_tools()


def lock_guard_node(ctx: Context, kind: str) -> None:
    ctx.manifest()
    (ctx.project / LOCK).write_bytes(b"preflight must not parse this lock")
    referent = ctx.base / "referent" if kind == "link" else None
    if referent is not None:
        referent.write_bytes(b"test-owned guard referent")
    with node(ctx.project / GUARD, kind, referent), unchanged(ctx.project):
        env = ctx.hook("observe", GUARD) | ctx.forbid("git", *TOOLS)
        result = ctx.cli("lock", "--json", env=env, timeout=15).json(2, "io")
        assert GUARD in result["error"]["detail"], result["error"]
        assert "flock " not in read_log(ctx), "nonregular guard reached flock"
        # MAIN (reviewer-30 L12): K1's kind check precedes the open, not only flock.
        assert "target-open" not in read_log(ctx), "nonregular guard was opened"
        ctx.no_tools()
    if referent is not None:
        assert referent.read_bytes() == b"test-owned guard referent"


@case("lock.guard.flock-fault")
def flock_fault(ctx: Context) -> None:
    ctx.manifest()
    old = b"unreadable-as-JSON sentinel"
    (ctx.project / LOCK).write_bytes(old)
    before = tree(ctx.project)
    env = ctx.hook("flock", GUARD) | ctx.forbid("git", *TOOLS)
    doc = ctx.cli("lock", "--json", env=env, timeout=15).json(2, "io")
    assert GUARD in doc["error"]["detail"] and doc["result"]["wrote"] == []
    assert read_log(ctx).splitlines().count("flock EIO") == 1, "flock fault did not fire once"
    writer_delta(ctx, before, LOCK, old)
    ctx.no_tools()


@case("lock.refused-schema")
def lock_refused_schema(ctx: Context) -> None:
    (ctx.project / MANIFEST).write_bytes(b"schema = 2\n")
    env = ctx.hook("observe", LOCK) | ctx.forbid("git", *TOOLS)
    before = tree(ctx.project)
    res = ctx.cli("lock", "--json", env=env, timeout=15)
    assert res.json(2, "schema")["result"]["wrote"] == []
    writer_delta(ctx, before, LOCK, None)
    assert not read_log(ctx), "a schema refusal entered the lock file path"
    ctx.no_tools()


@case("lock.refused-proof")
def lock_refused_module(ctx: Context) -> None:
    pin = ctx.proof(refused=True)
    old = b" " + empty_lock(pin)
    (ctx.project / LOCK).write_bytes(old)
    before = tree(ctx.project)
    res = ctx.cli("lock", "--json", env=ctx.hook("observe", LOCK))
    doc = res.json(1)
    [block] = doc["result"]["modules"]
    assert block["module"] == MODULE and block["verdict"] == "not_proven" and not block["policy_met"], block
    assert doc["result"]["wrote"] == [] and not any(line.startswith("Wrote fvdep.lock") for line in res.out.splitlines())
    writer_delta(ctx, before, LOCK, old)
    assert not {"create", "write", "rename"}.intersection(log_ops(ctx)), "a refused proof reached commit"


def read_log(ctx: Context) -> str:
    return ctx.fault_log.read_text() if ctx.fault_log.exists() else ""


def log_ops(ctx: Context) -> list[str]:
    return [line.split()[0] for line in read_log(ctx).splitlines()]


def commit_error(res: Result, filename: str) -> None:
    res.exit(2)
    res.diagnostic(rf'Could not finish writing {re.escape(filename)}: .+\. Run "fvdep status" to see the state\.')


def empty_commit(ctx: Context, command: str, cut: str, *, old_lock: bool = False) -> None:
    pin = ctx.manifest() if command == "lock" else ctx.library()
    filename = LOCK if command == "lock" else MANIFEST
    new = empty_lock(pin) if filename == LOCK else manifest(pin)
    old = b" " + empty_lock(alt_pin(pin)) if old_lock else None
    if old is not None:
        (ctx.project / LOCK).write_bytes(old)
    if command == "init":
        (ctx.project / LOCK).write_bytes(b"unrelated existing lock\n")
    before = tree(ctx.project)
    args = ("lock", "--json") if command == "lock" else ("init",)
    res = ctx.cli(*args, env=ctx.hook(cut, filename), timeout=30)
    if cut == "observe":
        res.exit(0)
        if command == "lock":
            assert res.json(0)["result"] == {"library": None, "modules": [], "wrote": [LOCK]}
        else:
            res.line("Created fvdep.toml (proof required)")
    else:
        commit_error(res, filename)
        assert read_log(ctx).splitlines().count(f"{cut} EIO") == 1, f"fault did not fire once at {cut}"
        if command == "lock":
            assert res.json(2, "commit_io")["result"]["wrote"] == []
    writer_delta(ctx, before, filename, old if cut in BEFORE_RENAME else new)
    ops = [op for op in log_ops(ctx) if op not in {"target-open", "unlink"}]
    if cut == "observe":
        # F3 permits several writes; state ordering independent of their chunk size.
        assert ops[0] == "create" and ops[1] == "write", ops
        assert [op for op in ops if op != "write"] == ["create", "sync", "close", "rename", "rename-land",
                                                       "dir-open", "dir-sync", "dir-close"], ops
    else:
        assert "rename" not in ops if cut in BEFORE_RENAME - {"rename"} else "rename" in ops, ops
        assert "dir-sync" not in ops if cut in BEFORE_RENAME | {"rename-land", "dir-open"} else True, ops


for shape in ("link", "fifo", "dir", "socket"):
    case(f"lock.guard.{shape}")(partial(lock_guard_node, kind=shape))
for variant, old in (("absent", False), ("present", True)):
    for cut in (*CUTS, "observe"):
        case(f"lock.commit.{variant}.{cut}")(partial(empty_commit, command="lock", cut=cut, old_lock=old))
for cut in ("write", "dir-sync"):
    case(f"init.commit.{cut}")(partial(empty_commit, command="init", cut=cut))


def busy_lock(res: Result) -> None:
    assert res.json(2, "busy")["result"]["wrote"] == []
    res.line(BUSY, error=True)
    # MAIN (reviewer-30 L12): K1's busy output = that line alone on stderr, LF-ended (§1).
    assert res.err == BUSY + "\n", res.err


@case("lock.guard.alias-contention")
def real_holder(ctx: Context) -> None:
    pin = ctx.manifest()
    alias = ctx.base / "alias"
    alias.symlink_to(ctx.project, target_is_directory=True)
    args = ("lock", "--json")
    ready_r, ready_w = os.pipe()
    release_r, release_w = os.pipe()
    env = ctx.env | ctx.hook("hold-rename", LOCK, WF_TEST_READY=str(ready_w), WF_TEST_RELEASE=str(release_r))
    before = tree(ctx.project)
    with subprocess.Popen([ctx.binary, *args], cwd=ctx.project, env=env, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, pass_fds=(ready_w, release_r)) as holder:
        try:
            os.close(ready_w)
            os.close(release_r)
            assert select.select([ready_r], [], [], 30)[0], "holder did not reach rename in 30 s"
            if os.read(ready_r, 1) != b"R":
                out, err = holder.communicate(timeout=10)
                ctx.record(args, holder.returncode, out, err)
                raise AssertionError("fvdep holder exited before rename")
            guard_before = (ctx.project / GUARD).stat().st_ino
            with unchanged(ctx.project):
                busy_lock(ctx.cli(*args, "--project", str(alias), timeout=15))
                # A read-only command neither takes the guard nor waits on its owner.
                ctx.cli("check", "--json", "--project", str(alias), timeout=15).json(0)
            os.write(release_w, b"G")
            out, err = holder.communicate(timeout=30)
            ctx.record(args, holder.returncode, out, err).json(0)
        finally:
            os.close(ready_r)
            os.close(release_w)
            if holder.poll() is None:
                holder.kill()
    assert (ctx.project / GUARD).stat().st_ino == guard_before, "guard was replaced or removed"
    writer_delta(ctx, before, LOCK, empty_lock(pin))


@case("init.guard.busy")
def init_busy(ctx: Context) -> None:
    (ctx.project / LOCK).write_bytes(b"sentinel")
    with (ctx.project / GUARD).open("wb+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with unchanged(ctx.project):
            res = ctx.cli("init", timeout=15)
            res.exit(2)
            res.line(BUSY, error=True)
    assert_guard(ctx)


def init_existing(ctx: Context, kind: str) -> None:
    pin = ctx.library()
    (ctx.project / LOCK).write_bytes(b"existing lock")
    referent = ctx.base / "referent" if kind == "link" else None
    if referent is not None:
        referent.write_bytes(manifest(pin))
    if kind == "regular":
        (ctx.project / MANIFEST).write_bytes(manifest(pin))
    before = tree(ctx.project)
    env = ctx.forbid("git", *TOOLS)

    def refuse() -> None:
        res = ctx.cli("init", env=env, timeout=15)
        res.exit(2)
        res.line(f"fvdep.toml already exists in {ctx.project}.", error=True)
        assert not res.out, "init claimed success on an existing manifest"
        ctx.no_tools()

    if kind == "regular":
        refuse()
    else:
        with node(ctx.project / MANIFEST, kind, referent):
            before = tree(ctx.project)
            refuse()
    assert_guard(ctx)
    after = tree(ctx.project)
    after.pop(GUARD)
    assert after == before, "existing init changed a project node"
    if referent is not None:
        assert referent.read_bytes() == manifest(pin)


@case("init.fetch.first-refusal")
def first_refusal(ctx: Context) -> None:
    res = ctx.cli("init", timeout=30)
    res.exit(2)
    res.diagnostic(r"Fetch failed: .+\. Last successful fetch: never\.")
    writer_delta(ctx, {}, MANIFEST, None)


@case("init.fetch.cached-head-refused")
def no_cached_head(ctx: Context) -> None:
    ctx.library()
    warm = ctx.base / "warm"
    warm.mkdir()
    ctx.cli("init", cwd=warm, timeout=30).exit(0)
    ctx.source.rename(ctx.base / "offline-library")
    res = ctx.cli("init", timeout=30)
    res.exit(2)
    res.diagnostic(r"Fetch failed: .+\. Last successful fetch: \d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ\.")
    writer_delta(ctx, {}, MANIFEST, None)


@case("init.wrong-toolchain")
def init_toolchain(ctx: Context) -> None:
    pin = ctx.library(wrong_toolchain=True)
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    before = tree(ctx.project)
    res = ctx.cli("init", timeout=30)
    res.exit(2)
    res.diagnostic(rf"Library commit {pin} uses Lean .+; this fvdep checks Lean .+\. "
                   r"Install the matching fvdep or change the library pin\.")
    assert "4.0.0" in res.err and toolchain.rsplit(":v", 1)[-1] in res.err, res.err
    writer_delta(ctx, before, MANIFEST, None)


for shape in ("regular", "link", "fifo", "dir", "socket"):
    case(f"init.existing.{shape}")(partial(init_existing, kind=shape))


@case("init.created.development")
def init_development(ctx: Context) -> None:
    pin = ctx.library()
    (ctx.project / LOCK).write_bytes(b"existing unrelated lock")
    before = tree(ctx.project)
    res = ctx.cli("init", "--development", timeout=30)
    res.exit(0)
    res.line("Created fvdep.toml (development: test evidence accepted, never delivered)")
    writer_delta(ctx, before, MANIFEST, manifest(pin, "development"))


def full_or_broken(ctx: Context, kind: str) -> None:
    pin = ctx.manifest()
    before = tree(ctx.project)
    if kind == "full":
        sink = os.open("/dev/full", os.O_WRONLY)
    else:
        reader, sink = os.pipe()
        os.close(reader)
    try:
        try:
            os.write(sink, b"control")
        except OSError as exc:
            assert exc.errno == (errno.EPIPE if kind == "broken" else errno.ENOSPC), exc
        else:
            raise AssertionError("output failure control accepted bytes")
        res = ctx.cli("lock", "--json", stdout=sink, timeout=30)
    finally:
        os.close(sink)
    res.exit(2)
    if kind == "broken":
        assert "Could not write the output:" not in res.err, "broken pipe must be quiet"
    else:
        res.diagnostic(r"Could not write the output: .+\.")
    writer_delta(ctx, before, LOCK, empty_lock(pin))


@case("lock.output.stdout-closed")
def stdout_closed(ctx: Context) -> None:
    # §2: a closed stream reads as /dev/null (Lean's runtime opens it before main), so no write fails
    # and no file fvdep opens takes descriptor 1: the lock's bytes stay the lock's.
    pin = ctx.manifest()
    before = tree(ctx.project)
    res = ctx.cli("lock", "--json", closed=1, timeout=30)
    res.exit(0)
    assert not res.out and not res.err, "a closed stdout is no failure"
    writer_delta(ctx, before, LOCK, empty_lock(pin))


def stderr_fault(ctx: Context, kind: str) -> None:
    pin = ctx.manifest()
    rev = alt_pin(pin)
    (ctx.project / LAKE).write_bytes(lake_pin(rev))
    # A positive warning control makes a quiet exit-2 from a different stage insufficient.
    check_lake(ctx, exact=f"Your Lake package requires fvdep at {rev}; fvdep checks {pin}. Update the requirement to {pin}.")
    env = ctx.hook("observe", LAKE)
    with unchanged(ctx.project):
        if kind == "closed":
            res = ctx.cli("check", "--json", env=env, closed=2, timeout=30)
            res.json(0)
            assert not res.err, "a closed stderr is no failure"
        else:
            sink = os.open("/dev/full", os.O_WRONLY)
            try:
                res = ctx.cli("check", "--json", env=env, stderr=sink, timeout=30)
            finally:
                os.close(sink)
            res.exit(2)
            assert not res.out, "an output-write failure has no envelope"
        assert "target-open pass\n" in read_log(ctx), "did not reach the Lake-pin warning read"


for sink_kind in ("full", "broken"):
    case(f"lock.output.stdout-{sink_kind}")(partial(full_or_broken, kind=sink_kind))
for sink_kind in ("full", "closed"):
    case(f"check.output.stderr-{sink_kind}")(partial(stderr_fault, kind=sink_kind))


@case("status.nobuild.absent")
def no_status_build_absent(ctx: Context) -> None:
    pin = ctx.proof()
    env = ctx.forbid(*TOOLS)
    with unchanged(ctx.project):
        res = ctx.cli("status", env=env, timeout=30)
        res.exit(1)
        res.line(f"NOT DELIVERED {REF}: no lock entry")
        res.line(f"Status as of library commit {pin} (never fetched)")
        assert "Trusted base:" not in res.out
    ctx.no_tools()


@case("status.nobuild.receipts")
def no_status_build_receipts(ctx: Context) -> None:
    pin = ctx.proof()
    res = ctx.cli("lock", "--json")
    assert res.json(0)["result"]["wrote"] == [LOCK]
    assert_guard(ctx)
    env = ctx.forbid(*TOOLS)

    def status_check(code: int, *, pattern: str, delivered: bool) -> None:
        with unchanged(ctx.project):
            res = ctx.cli("status", env=env, timeout=30)
            res.exit(code)
            assert re.search(pattern, res.out, flags=re.MULTILINE), pattern
            res.line(f"Status as of library commit {pin} (never fetched)")
            trust = [line for line in res.out.splitlines() if line.startswith("Trusted base: ")]
            assert (len(trust) == 1 and "lock-receipts" in trust[0]) if delivered else not trust, trust
        ctx.no_tools()

    ref = re.escape(REF)
    status_check(0, pattern=rf"^DELIVERED {ref} Impl\.encode$", delivered=True)
    with (ctx.project / "Impl.lean").open("ab") as src:
        src.write(b"\n-- change the compiled closure's source bytes\n")
    status_check(1, pattern=rf"^NOT DELIVERED {ref}: lock entry is stale \([^)]+\)$", delivered=False)
    (ctx.project / MANIFEST).write_bytes(manifest(pin) + PROOF_ENTRY.replace(b"Proof.encode_eq", b"Proof.other"))
    (ctx.project / "Impl.lean").unlink()  # Would be infrastructure if a lower-priority source read won.
    status_check(1, pattern=rf"^NOT DELIVERED {ref}: fvdep\.lock and fvdep\.toml disagree \([^)]+\)$",
                 delivered=False)


def pack(value: bytes) -> bytes:
    return len(value).to_bytes(8, "big") + value


def adapter_digest(argv: list[str], named: dict[str, bytes]) -> str:
    data = {k.encode(): v for k, v in named.items()}
    data[b""] = len(argv).to_bytes(8, "big") + b"".join(pack(arg.encode()) for arg in argv)
    return hashlib.sha256(pack(b"fvdep/adapter/1") + len(data).to_bytes(8, "big") +
                          b"".join(pack(k) + pack(data[k]) for k in sorted(data))).hexdigest()


def adapter_project(ctx: Context, mode: str, *extra: str) -> list[str]:
    pin = ctx.library()
    argv = ["workflow-python", "adapter.py", mode, *extra]
    (ctx.project / MANIFEST).write_bytes(manifest(pin, "development") +
        b'\n[modules."base64.encode"]\nversion = "1.0.0"\nevidence = "differential"\nadapter = ' +
        json.dumps(argv, ensure_ascii=False).encode() + b"\n")
    shutil.copyfile(HERE / "adapter.py", ctx.project / "adapter.py")
    ctx.script("workflow-python", 'exec /usr/bin/python3 -I "$@"')
    bwrap = shutil.which("bwrap", path=ctx.env["PATH"])
    lean = shutil.which("lean", path=ctx.env["PATH"])
    git = shutil.which("git", path=ctx.env["PATH"])
    assert bwrap and lean and git, "adapter fixture needs bwrap, lean, and git"
    observer = shlex.join(["/usr/bin/python3", "-I", str(HERE / "observe_adapter.py"), bwrap, str(ctx.base)])
    ctx.script("bwrap", f'exec {observer} "$@"')
    # C10 rejects linked path components in PATH, including /bin on merged-/usr hosts.
    dirs = dict.fromkeys([ctx.bindir, *(Path(p).parent.resolve(strict=True) for p in (lean, git, bwrap)), Path("/usr/bin")])
    ctx.env["PATH"] = ":".join(map(str, dirs))
    return argv


def batch(ctx: Context) -> list[dict]:
    path = ctx.base / "requests.ndjson"
    assert path.is_file(), "adapter staging observer did not run"
    reqs = [json.loads(line) for line in path.read_bytes().split(b"\n") if line]
    assert reqs and all(x["op"] == "encode" for x in reqs), "no base64.encode batch"
    return reqs


def input_named(detail: str, reqs: list[dict], index: int) -> None:
    value = reqs[index]["args"][0]
    if value:
        wire = rf"(?<![0-9a-f])(?:0x)?{re.escape(value)}(?![0-9a-f])"
    else:
        wire = r'""|\[\]'
    ordinal = rf"\b(?:input|request|reply)\s*(?:number\s*|at\s*)?[:#=]?\s*{index + 1}\b"
    assert re.search(wire + "|" + ordinal, detail, re.IGNORECASE), "did not identify the first affected input"


def adapter_result(ctx: Context, res: Result, mode: str) -> None:
    if mode in {"nonzero", "signal", "deadline", "non-json", "invalid", "fewer", "more", "unsupported-all",
                "line-over", "batch-over", "kept-mismatch"}:
        doc = res.json(2, ("adapter", "io") if mode == "batch-over" else "adapter")
        detail = doc["error"]["detail"]
        if mode != "batch-over":
            assert "workflow-python" in detail, doc["error"]
        reqs = batch(ctx)
        if mode == "more":
            assert f"reply {len(reqs) + 1} answers no request" in detail, detail
        elif mode in {"non-json", "invalid", "fewer", "line-over"}:
            hit = next(i for i, r in enumerate(reqs) if r["args"] == ["a7"])
            input_named(detail, reqs, hit)
        elif mode == "kept-mismatch":
            input_named(detail, reqs, 1)
            [block] = doc["result"]["modules"]
            assert block["module"] == MODULE and block["verdict"] == "mismatch" and not block["policy_met"], block
            [reason] = block["reasons"]
            assert reason["code"] == "mismatch", block
            input_named(reason["detail"], reqs, 0)
        elif mode in {"nonzero", "signal", "deadline"}:
            input_named(detail, reqs, 0)
        assert doc["result"]["wrote"] == []
    else:
        negative = mode in {"long-reply", "err"}
        doc = res.json(1 if negative else 0)
        [block] = doc["result"]["modules"]
        assert block["module"] == MODULE and block["verdict"] == ("mismatch" if negative else "matched"), block
        assert block["policy_met"] is (not negative) and doc["trusted"] == [] and doc["result"]["wrote"] == []
        batch(ctx)
    assert not ctx.trace.exists(), "shipped check emitted the dev build trace"


def adapter_case(ctx: Context, mode: str) -> None:
    adapter_project(ctx, mode)
    with unchanged(ctx.project):
        adapter_result(ctx, ctx.cli("check", "--json"), mode)


@case("adapter.containment")
def adapter_containment(ctx: Context) -> None:
    endpoint = f"fvdep-workflow-{ctx.base.name}"
    outside = ctx.base / "outside"
    ctx.cache.mkdir(exist_ok=True)
    canaries = [outside, ctx.cache / "canary", ctx.project / "canary", ctx.bindir / "canary"]
    for path in canaries:
        path.write_bytes(b"untouched")
    adapter_project(ctx, "containment", str(ctx.project), str(ctx.bindir), str(outside), str(canaries[1]), endpoint)
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
        listener.bind("\0" + endpoint)
        listener.listen(3)
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as control:
            control.settimeout(2)
            control.connect("\0" + endpoint)
            peer, _ = listener.accept()
            peer.close()
        with unchanged(ctx.project):
            adapter_result(ctx, ctx.cli("check", "--json"), "containment")
        assert not select.select([listener], [], [], 0)[0], "adapter connected to a supervisor socket"
    assert all(p.read_bytes() == b"untouched" for p in canaries), "an adapter canary was modified"


@case("adapter.digest")
def adapter_frame(ctx: Context) -> None:
    path = "inputs/é"
    argv = adapter_project(ctx, "digest", path, path, "inputs/./é", "inputs/walk/../é", "inputs/cap", "", "--fixture-option")
    named = {"adapter.py": (ctx.project / "adapter.py").read_bytes(), path: bytes(range(256)),
             "inputs/cap": b"x" * MIB}
    (ctx.project / "inputs/walk").mkdir(parents=True)
    for file in (path, "inputs/cap"):
        (ctx.project / file).write_bytes(named[file])
    with unchanged(ctx.project):
        res = ctx.cli("check", "--json")
        adapter_result(ctx, res, "digest")
        [block] = res.json(0)["result"]["modules"]
        receipt = block["receipt"]
        assert receipt["request"]["adapter"] == argv and receipt["digests"]["adapter"] == adapter_digest(argv, named)


def ineligible_arg(ctx: Context, kind: str) -> None:
    arg = "probe/leaf" if kind == "parent-link" else "probe"
    argv = adapter_project(ctx, "ineligible", arg)
    probe = ctx.project / "probe"
    referent = ctx.base / "referent"
    payload = b"test-owned adapter file"

    def check() -> None:
        with unchanged(ctx.project):
            res = ctx.cli("check", "--json")
            if res.rc == 2:
                # Q2 fixes refusal classes for the reader, not C10's map of an ineligible argv string.
                doc = res.json(2, ("io", "adapter"))
                assert "probe" in doc["error"]["detail"], doc["error"]
            else:
                adapter_result(ctx, res, "ineligible")
                [block] = res.json(0)["result"]["modules"]
                named = {"adapter.py": (ctx.project / "adapter.py").read_bytes()}
                assert block["receipt"]["digests"]["adapter"] == adapter_digest(argv, named)

    if kind == "parent-link":
        referent.mkdir()
        (referent / "leaf").write_bytes(payload)
        probe.symlink_to(referent, target_is_directory=True)
        with watch_no_open(referent / "leaf"):
            check()
        assert (referent / "leaf").read_bytes() == payload
    elif kind == "over-cap":
        probe.write_bytes(b"x" * (MIB + 1))
        check()  # Q2 may open to fstat; the file is ineligible for the frame.
    else:
        if kind == "link":
            referent.write_bytes(payload)
        with node(probe, kind, referent if kind == "link" else None):
            check()
        if kind == "link":
            assert referent.read_bytes() == payload


for shape in ("link", "parent-link", "fifo", "dir", "socket", "over-cap"):
    case(f"adapter.named.{shape}")(partial(ineligible_arg, kind=shape))


@case("adapter.changed")
def adapter_changed(ctx: Context) -> None:
    adapter_project(ctx, "changed", "inputs/probe")
    leaf = ctx.project / "inputs/probe"
    leaf.parent.mkdir()
    leaf.write_bytes(b"original named input")
    before = tree(ctx.project)
    res = ctx.cli("check", "--json")
    doc = res.json(2, "adapter")
    assert "the adapter's files changed during the check" in doc["error"]["detail"]
    batch(ctx)
    assert leaf.read_bytes() == b"changed by the test during the adapter step", "mutation did not fire"
    after = tree(ctx.project)
    before.pop("inputs/probe")
    after.pop("inputs/probe")
    assert before == after, "change detector touched another project node"


for mode in ("stdin-probe", "nonzero", "signal", "deadline", "non-json", "invalid", "fewer", "more",
             "unsupported-all", "unsupported-one", "err", "long-reply", "line-limit", "line-over", "batch-limit",
             "batch-over", "kept-mismatch"):
    case(f"adapter.{mode}")(partial(adapter_case, mode=mode))


def cc_fault(directory: Path) -> Path:
    output = directory / "fault.so"
    subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC", "-shared",
                    HERE / "fault.c", "-ldl", "-o", output], check=True, timeout=30)
    return output


def fault_controls(root: Path, binary: Path, fault: Path) -> None:
    directory = root / "fault-controls"
    directory.mkdir()
    for cut in CUTS:
        base = directory / cut
        base.mkdir()
        ctx = Context(base, binary, fault)
        result = subprocess.run([sys.executable, "-I", HERE / "fault_control.py", ctx.project, cut],
                                env=ctx.env | ctx.hook(cut, LOCK), timeout=10, check=False, capture_output=True)
        assert result.returncode == 0, (cut, result.returncode, result.stderr.decode())
        assert read_log(ctx).splitlines().count(f"{cut} EIO") == 1, f"missing positive fault control for {cut}"
    shutil.rmtree(directory)


def failure_line(exc: Exception) -> str:
    return (str(exc).splitlines() or [type(exc).__name__])[0]


def fixture_seed(pool: Path, binary: Path, fault: Path) -> Path:
    directory = pool / "adapter-seed"
    directory.mkdir()
    ctx = Context(directory, binary, fault)
    ctx.library()
    res = ctx.cli("oracle", REF, data=b'{"op":"encode","args":["a7"]}\n')
    res.exit(0)
    assert json.loads(res.out) == {"ok": "pw=="}, "local library / runner positive control"
    return ctx.cache


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print case IDs without running any")
    parser.add_argument("--evidence", action="store_true", help="print red-credit JSONL on stdout; case lines on stderr")
    parser.add_argument("--fault-controls", action="store_true", help="verify the fault library alone")
    args = parser.parse_args()
    prefix = os.environ.get("FVDEP_WORKFLOW_CASE", "")
    selected = [id_ for id_ in sorted(CASES) if id_.startswith(prefix)]
    if not selected:
        parser.error(f"no case matches {prefix!r}")
    if args.list:
        print("\n".join(selected))
        return 0
    if os.geteuid() == 0:
        parser.error("run as an unprivileged user (the permission control otherwise cannot fire)")
    binary = Path(os.environ["FVDEP_BIN"]).absolute()
    if not binary.is_file() or not os.access(binary, os.X_OK):
        parser.error(f"FVDEP_BIN is not executable: {binary}")
    reporter = sys.stderr if args.evidence else sys.stdout
    failures = 0
    with tempfile.TemporaryDirectory(prefix="fvw-", dir="/tmp") as temp:
        pool = Path(temp).resolve(strict=True)
        fault = cc_fault(pool)
        if args.fault_controls or any(id_.startswith(("lock.commit.", "init.commit.")) for id_ in selected):
            fault_controls(pool, binary, fault)
        if args.fault_controls:
            print(f"{len(CUTS)}/{len(CUTS)} fault controls passed")
            return 0
        seed = fixture_seed(pool, binary, fault) if any(id_.startswith("adapter.") for id_ in selected) else None
        for number, id_ in enumerate(selected):
            base = pool / f"{number:03d}"
            base.mkdir()
            ctx = Context(base, binary, fault)
            try:
                if seed is not None and id_.startswith("adapter."):
                    for name in ("toolchains", "build"):
                        shutil.copytree(seed / name, ctx.cache / name)
                CASES[id_](ctx)
            except Exception as exc:
                failures += 1
                result = ctx.last
                observed = ""
                if result is not None:
                    observed = next(iter(result.err.splitlines() or result.out.splitlines()), "")
                line = f"{failure_line(exc)}; observed {observed!r}" if observed else failure_line(exc)
                line = line.replace(str(pool), "<fixture>").replace(str(ROOT), "<repo>")
                print(f"FAIL {id_}: {line}", file=reporter, flush=True)
                if args.evidence:
                    print(json.dumps({"id": id_, "rc": result.rc if result is not None else None, "line": line}), flush=True)
            else:
                print(f"PASS {id_}", file=reporter, flush=True)
            finally:
                shutil.rmtree(base)
    print(f"{len(selected) - failures}/{len(selected)} passed", file=reporter)
    return failures


if __name__ == "__main__":
    raise SystemExit(main())
