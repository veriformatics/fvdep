"""Process, fixture, and evidence utilities for the U13 black-box suite."""
from __future__ import annotations

from collections.abc import Callable, Generator
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass
from datetime import UTC, datetime
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
from threading import BoundedSemaphore, Lock
import tempfile
import time
from typing import Any, BinaryIO

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
NOW = int(datetime(2026, 7, 19, 8, 30, tzinfo=UTC).timestamp())
MIB = 2 ** 20
MAX_ID = 2 ** 31 - 1
MAX_TIME = 253402300799
FIXTURE_KEY = "npm:fixture-grow@1.2.3"
# Seconds past which a command hangs: no speed limit. An admission takes 40 s on an idle runner, past
# 180 s on a loaded host.
LIGHT, ADMISSION = 120, 1800


def utc(t: int) -> str:
    return datetime.fromtimestamp(t, UTC).isoformat().replace("+00:00", "Z")


def json_bytes(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).replace(
        "\x7f", "\\u007f").encode() + b"\n"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def put(path: Path, value: bytes | str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(value.encode() if isinstance(value, str) else value)
    return path


def short(value: Any) -> str:
    if isinstance(value, bytes) and len(value) > 1800:
        return f"{value[:900]!r}…({len(value)} bytes, sha256={sha(value)})…{value[-900:]!r}"
    text = repr(value)
    return text if len(text) <= 2500 else f"{text[:1400]}…({len(text)} chars)…{text[-1000:]}"


def equal(got: Any, want: Any, label: str = "values") -> None:
    if got != want:
        raise AssertionError(f"{label}: want {short(want)}, got {short(got)}")


def empty_state() -> dict[str, Any]:
    return {"attempts": [], "next": 1, "qnext": 1, "queue": [], "ranking": None, "schema": 1}


def queue(*targets: str, added: int = NOW) -> list[dict[str, Any]]:
    return [{"added": added, "id": i, "target": target} for i, target in enumerate(targets, 1)]


def rec(name: str, data: bytes) -> dict[str, Any]:
    return {"bytes": len(data), "name": name, "sha256": sha(data)}


def attempt(n: int = 1, *, started: int = NOW, reserved: int = 10,
            key: str = FIXTURE_KEY, base: str = "1" * 40, queued: int | None = 1,
            result: str | None = None, at: int | None = None, charged: int | None = None) -> dict[str, Any]:
    lease = started + 60 * reserved
    end = None
    if result is not None:
        at = at if at is not None else lease if result == "superseded" else started
        charged = charged if charged is not None else (at - started + 59) // 60
        judged = result in {"admitted", "refused", "drafted"}
        end = {"admission": rec("admission.txt", b"") if judged else None, "at": at,
               "charged": charged, "reason": "fixture outcome" if result in {"refused", "declined", "abandoned"} else None,
               "result": result, "tip": base if judged else None}
    return {"base": base, "end": end, "files": [], "inputs": [], "lease": lease, "n": n, "queued": queued,
            "ranking": None if queued is not None else "2" * 64, "reserved": reserved,
            "source": "queue" if queued is not None else "ranking", "started": started,
            "stops": [], "target": key}


def tree(path: Path) -> dict[str, str]:
    result = {}
    for p in sorted(path.rglob("*")):
        if p.is_symlink():
            info = "link:" + os.readlink(p)
        elif p.is_file():
            info = sha(p.read_bytes())
        elif p.is_dir():
            info = "dir"
        else:
            info = "special"
        result[p.relative_to(path).as_posix()] = info
    return result


def stuck_after(argv: list[str]) -> int:
    return ADMISSION if "admit" in argv else LIGHT


def system_env() -> dict[str, str]:
    # Do not pass the operator's service credentials or git configuration to test processes.
    env = {k: os.environ[k] for k in ("PATH", "HOME", "ELAN_HOME", "TMPDIR") if k in os.environ}
    return env | {"GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_NOSYSTEM": "1",
                  "GIT_TERMINAL_PROMPT": "0", "LANG": "C.UTF-8"}


def git(cwd: Path, *args: str, fail: bool = False) -> str:
    p = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "-c", "maintenance.auto=false", "-C", str(cwd), *args],
                       env=system_env(), capture_output=True, timeout=LIGHT, check=False)
    if not fail:
        assert p.returncode == 0, f"git {args}: rc={p.returncode}; {p.stderr.decode(errors='replace')}"
    return p.stdout.decode().rstrip("\n")


@dataclass(frozen=True)
class Result:
    code: int
    stdout: bytes
    stderr: bytes

    @property
    def out(self) -> str:
        return self.stdout.decode()

    @property
    def err(self) -> str:
        return self.stderr.decode()

    def expect(self, code: int = 0, *, out: str | None = None, err: str | None = None) -> Result:
        equal(self.code, code, f"rc; stdout={short(self.stdout)}, stderr={short(self.stderr)}")
        if out is not None:
            equal(self.out, out, "stdout")
        if err is not None:
            equal(self.err, err, "stderr")
        return self

    def has(self, text: str, *, stderr: bool = False) -> Result:
        actual = self.err if stderr else self.out
        assert text in actual, f"missing {text!r} in {'stderr' if stderr else 'stdout'}: {short(actual)}"
        return self


@dataclass(frozen=True)
class Case:
    id: str
    clause: str
    expectation: str
    check: Callable[[Context], None]
    admission: bool = False


class Suite:
    def __init__(self, work: Path, bins: dict[str, Path], seed: int, missing: list[str]) -> None:
        self.work, self.bins, self.seed, self.missing = work, bins, seed, missing
        self.admissions = BoundedSemaphore(2)
        self.build_lock = Lock()

    def run(self, i: int, case: Case) -> dict[str, Any]:
        # A wait for a permit measures the cases ahead + the host's load, not this case: it has no
        # deadline + no part in the case's seconds. A case that hangs is ended, and named, by the
        # deadline of the command it waits for.
        with self.admissions if case.admission else nullcontext():
            start = time.monotonic()
            error = ""
            ctx = Context(self, self.work / f"c{i}")
            try:
                if self.missing:
                    raise FileNotFoundError("not executable: " + ", ".join(self.missing))
                case.check(ctx)
            except Exception as exc:
                error = f"{type(exc).__name__}: {exc}".replace("\n", "\\n").replace("\r", "\\r")
            return {"id": case.id, "verdict": "FAIL" if error else "PASS", "error": ctx.scrub(error),
                    "seconds": round(time.monotonic() - start, 3), "calls": ctx.calls}


class Context:
    def __init__(self, suite: Suite, work: Path) -> None:
        self.suite, self.work = suite, work
        self.state = work / "state"
        self.repo = self.state / "repo.git"
        self.doc = self.state / "state.json"
        self.env = system_env() | {"FVDEP_GROWTH_STATE": str(self.state),
                                   "FVDEP_CACHE": str(work / "ordinary-cache"),
                                   "FVDEP_LIBRARY_URL": str(work / "no-origin")}
        self.calls: list[dict[str, Any]] = []
        work.mkdir()

    def scrub(self, text: str) -> str:
        return text.replace(str(self.work), "$CASE").replace(str(ROOT), "$ROOT")

    def argv(self, args: tuple[str, ...], now: int | tuple[int, ...] | None,
             binary: str | None) -> list[str]:
        if binary is not None:
            return [str(self.suite.bins[binary]), *args]
        if now is None:
            return [str(self.suite.bins["grow"]), *args]
        times = (now,) if isinstance(now, int) else now
        return [str(self.suite.bins["dev"]), "grow", "--now", ",".join(map(str, times)), *args]

    def observed(self, argv: list[str], result: Result) -> Result:
        self.calls.append({"argv": [self.scrub(s) for s in argv], "rc": result.code,
                           "stdout": self.scrub(result.stdout[:6000].decode(errors="replace")),
                           "stderr": self.scrub(result.stderr[:6000].decode(errors="replace")),
                           "stdout_bytes": len(result.stdout), "stderr_bytes": len(result.stderr)})
        return result

    @contextmanager
    def process(self, *args: str, now: int | tuple[int, ...] | None = NOW, binary: str | None = None,
                env: dict[str, str] | None = None, full: bool = False) -> Generator[Child]:
        argv = self.argv(args, now, binary)
        # Files, not pipes: a killed parent need not wait for a child holding an inherited fd.
        with (open("/dev/full", "wb") if full else tempfile.TemporaryFile(dir=self.work)) as out, \
                tempfile.TemporaryFile(dir=self.work) as err:
            p = subprocess.Popen(argv, cwd=self.work, env=self.env | (env or {}), stdin=subprocess.DEVNULL,
                                 stdout=out, stderr=err, start_new_session=True)
            try:
                yield Child(self, argv, p, out, err, full)
            finally:
                if p.poll() is None:
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    p.wait(timeout=LIGHT)

    def call(self, *args: str, now: int | tuple[int, ...] | None = NOW, binary: str | None = None,
             env: dict[str, str] | None = None, full: bool = False) -> Result:
        with self.process(*args, now=now, binary=binary, env=env, full=full) as child:
            return child.result()

    def config(self, **keys: int) -> Path:
        values = {"schema": 1, "min_free_mib": 0, **keys}
        return put(self.state / "config.toml", "".join(f"{k} = {v}\n" for k, v in values.items()))

    def seed(self, **members: Any) -> bytes:
        data = json_bytes(empty_state() | members)
        put(self.doc, data)
        return data

    def read(self) -> dict[str, Any]:
        raw = self.doc.read_bytes()
        value = json.loads(raw)
        equal(raw, json_bytes(value), "canonical state + LF")
        assert isinstance(value, dict), value
        return value

    def at(self, n: int = 1) -> Path:
        return self.state / "attempts" / str(n)

    def refs(self) -> list[str]:
        return git(self.repo, "for-each-ref", "--format=%(refname) %(objectname)").splitlines() if self.repo.is_dir() else []

    def ref(self, name: str) -> str:
        return git(self.repo, "rev-parse", "--verify", "refs/heads/" + name, fail=True)

    def authoritative(self) -> tuple[bytes | None, dict[str, str], list[str]]:
        files = {f"rankings/{key}": value for key, value in tree(self.state / "rankings").items()}
        for root in (self.state / "attempts").glob("*"):
            for place in ("inputs", "record"):
                for name, value in tree(root / place).items():
                    files[f"attempts/{root.name}/{place}/{name}"] = value
        return self.doc.read_bytes() if self.doc.is_file() else None, files, self.refs()


@dataclass
class Child:
    ctx: Context
    argv: list[str]
    process: subprocess.Popen[bytes]
    out: BinaryIO
    err: BinaryIO
    full: bool

    def result(self) -> Result:
        rc = self.process.wait(timeout=stuck_after(self.argv))
        if not self.full:
            self.out.seek(0)
        self.err.seek(0)
        return self.ctx.observed(self.argv, Result(rc, b"" if self.full else self.out.read(), self.err.read()))


def add(cases: list[Case], id: str, clause: str, expectation: str,
        check: Callable[[Context], None], *, admission: bool = False) -> None:
    cases.append(Case(id, clause, expectation, check, admission))