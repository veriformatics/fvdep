"""Isolated CLI cases, with only the fixture source shared read-only."""

from collections.abc import Callable
from contextlib import ExitStack
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any

from tests.baseline import first_versions

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
LOCK = dict(pnpm="pnpm-lock.yaml", npm="package-lock.json", cargo="Cargo.lock",
            uv="uv.lock", lake="lake-manifest.json")
NULL_STATUS = dict(commit=None, fetched=None, fetch_error=None)
FEED = "lifecycle-v1.json"


def canon(value: Any) -> bytes:
    # U3 J4 differs from Python's non-ASCII JSON printer on DEL alone.
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).replace(
        "\x7f", "\\u007f"
    ).encode()


def git(root: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", "-c", "core.hooksPath=/dev/null", "-c", "gc.auto=0", "-c", "maintenance.auto=false",
         "-C", str(root), *args],
        env={"PATH": os.environ["PATH"], "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
             "GIT_CONFIG_GLOBAL": os.devnull, "GIT_TERMINAL_PROMPT": "0",
             "GIT_AUTHOR_NAME": "scan fixture", "GIT_COMMITTER_NAME": "scan fixture",
             "GIT_AUTHOR_EMAIL": "scan@example.invalid", "GIT_COMMITTER_EMAIL": "scan@example.invalid"},
        check=True, capture_output=True, text=True, timeout=60,
    )
    return result.stdout.strip()


def commit(root: Path, label: str) -> str:
    git(root, "add", "--all")
    git(root, "commit", "--quiet", "-m", label)
    return git(root, "rev-parse", "HEAD")


def seed_library(root: Path) -> str:
    root.mkdir()
    for folder in ("Fvdep", "FvdepPreview", "FvdepProofs"):
        shutil.copytree(ROOT / folder, root / folder)
    for name in ("Fvdep.lean", "FvdepPreview.lean", "FvdepProofs.lean", "lakefile.lean",
                 "lean-toolchain", "index.json", FEED):
        shutil.copyfile(ROOT / name, root / name)
    first_versions(root)
    git(root, "init", "--quiet", "--template=", "--initial-branch=main")
    return commit(root, "launch library")


@dataclass(frozen=True)
class Result:
    exit: int
    out: bytes
    err: bytes

    def code(self, expected: int) -> None:
        assert self.exit == expected, f"exit {self.exit}, expected {expected}: {self.err[:800]!r}"

    def text(self) -> str:
        return self.out.decode()

    def stderr(self) -> str:
        return self.err.decode()

    def envelope(self, expected_exit: int, *, canonical: bool = True) -> dict[str, Any]:
        self.code(expected_exit)
        assert self.out, f"missing JSON envelope: {self.err[:800]!r}"
        obj = json.loads(self.out)
        if canonical:
            assert self.out == canon(obj) + b"\n", "stdout is not one canonical JSON envelope + LF"
        assert set(obj) == {"schema", "command", "exit", "error", "result", "trusted", "status"}, obj.keys()
        assert (obj["schema"], obj["command"], obj["exit"], obj["trusted"]) == (1, "scan", expected_exit, [])
        assert set(obj["result"]) == {"dependencies"}, obj["result"].keys()
        assert set(obj["status"]) == set(NULL_STATUS), obj["status"]
        assert obj["status"]["fetch_error"] is None, obj["status"]
        if expected_exit == 0:
            assert obj["error"] is None, obj["error"]
            assert re.fullmatch(r"[0-9a-f]{40}", obj["status"]["commit"]), obj["status"]
            for row in obj["result"]["dependencies"]:
                assert set(row) == set(row_of("", "", None, "")), row.keys()
        else:
            assert obj["status"] == NULL_STATUS, obj["status"]
            assert obj["result"]["dependencies"] == [], "a stop reported partial rows"
            assert set(obj["error"]) == {"code", "detail"}, obj["error"]
            assert obj["error"]["detail"], obj["error"]
            assert not any(line.startswith("Status as of ") for line in self.stderr().splitlines()), self.err[:800]
        return obj

    def stopped(self, code: str, *terms: str) -> dict[str, Any]:
        obj = self.envelope(2)
        err = obj["error"]
        assert err["code"] == code, err
        # Free wording varies; each term pins the cause or the path, not a broad rc=2 test.
        for term in terms:
            assert term.lower() in err["detail"].lower(), (term, err["detail"][:650])
        if code == "lockfile":
            assert " is outside the supported format: " in self.stderr(), self.err[:800]
        return err

    def rows(self) -> list[dict[str, Any]]:
        return self.envelope(0)["result"]["dependencies"]


def row_of(eco: str, pkg: str, version: str | None, filename: str, *, scope: str = "direct",
           coverage: str = "not_covered", count: tuple[int, int] | None = None,
           assumes: tuple[str, ...] = (), suggestions: tuple[str, ...] = (),
           range_: str | None = None) -> dict[str, Any]:
    return dict(ecosystem=eco, package=pkg, resolved=version, range=range_, scope=scope,
                coverage=coverage, operations=None if count is None else dict(proven=count[0], total=count[1]),
                assumes=list(assumes), suggestions=list(suggestions), lockfile=filename)


def projection(index: dict[str, Any]) -> dict[str, Any]:
    # U11 A2; synthetic fixtures do not add compat edges or removed entries.
    assert not index["removed"] and all(r["compat"] is None for r in index["operations"])
    return dict(schema=1, toolchain=index["toolchain"], notices=index["notices"],
                operations=[{k: r[k] for k in ("id", "version", "compat")} for r in index["operations"]],
                profiles=[{k: r[k] for k in ("area", "id", "version")} for r in index.get("profiles", [])],
                removed=[])


class Context:
    def __init__(self, work: Path, bin_path: Path, seed: Path, pin: str):
        self.work = work
        self.project = work / "consumer"
        self.project.mkdir()
        self.source = seed
        self.pin = pin
        self.bin = bin_path
        self.cache = work / "cache"
        self.calls: list[dict[str, Any]] = []

    def set_lock(self, fmt: str, value: bytes | str | dict[str, Any], *, directory: Path | None = None) -> Path:
        path = (directory or self.project) / LOCK[fmt]
        path.write_bytes((canon(value) + b"\n") if isinstance(value, dict)
                         else value.encode() if isinstance(value, str) else value)
        return path

    def call(self, *args: str, cwd: Path | None = None, env: dict[str, str] | None = None,
             timeout: float = 105, sink: Path | None = None, stderr_sink: Path | None = None) -> Result:
        e = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR") if k in os.environ}
        e.update({"FVDEP_LIBRARY_URL": str(self.source), "FVDEP_CACHE": str(self.cache), "LC_ALL": "C.UTF-8"})
        e.update(env or {})
        shown = [arg.replace(str(self.work), "$CASE") if len(arg) <= 256 else
                 f"<argument: {len(arg.encode())} bytes; SHA-256 {sha256(arg.encode()).hexdigest()}>" for arg in args]
        observation: dict[str, Any] = dict(argv=["fvdep", *shown], exit=None, stderr=None)
        self.calls.append(observation)
        with ExitStack() as stack:
            out_stream = subprocess.PIPE if sink is None else stack.enter_context(sink.open("wb"))
            err_stream = subprocess.PIPE if stderr_sink is None else stack.enter_context(stderr_sink.open("wb"))
            proc = subprocess.run([str(self.bin), *args], cwd=cwd or self.project, env=e,
                                  stdin=subprocess.DEVNULL, stdout=out_stream, stderr=err_stream,
                                  check=False, timeout=timeout)
        err = (proc.stderr or b"").decode("utf-8", errors="replace").split("\n", 1)[0]
        observation.update(exit=proc.returncode, stderr=err.replace(str(self.work), "$CASE"))
        return Result(proc.returncode, proc.stdout or b"", proc.stderr or b"")

    def scan(self, *args: str, **kwargs: Any) -> Result:
        return self.call("scan", "--json", *args, **kwargs)

    def index(self) -> dict[str, Any]:
        return json.loads((self.source / "index.json").read_bytes())

    def private_library(self) -> None:
        target = self.work / "library"
        shutil.copytree(self.source, target)
        self.source = target

    def metadata(self, index: dict[str, Any], *, rewrite_feed: bool = True) -> str:
        assert self.source == self.work / "library", "mutate only a private fixture library"
        (self.source / "index.json").write_bytes(canon(index) + b"\n")
        if rewrite_feed:
            (self.source / FEED).write_bytes(canon(projection(index)) + b"\n")
        self.pin = commit(self.source, "hand-written scan index metadata")
        return self.pin

    def init(self, directory: Path) -> None:
        directory.mkdir(exist_ok=True)
        self.call("init", cwd=directory).code(0)

    def record(self) -> Path:
        [path] = list(self.cache.glob("library/v2/*/lifecycle.json"))
        return path


@dataclass(frozen=True)
class Case:
    id: str
    clause: str
    expects: str
    fn: Callable[[Context], None]
    heavy: bool = False


CASES: list[Case] = []


def case(id_: str, clause: str, expects: str, *, heavy: bool = False) -> Callable:
    def register(fn: Callable[[Context], None]) -> Callable[[Context], None]:
        CASES.append(Case(id_, clause, expects, fn, heavy))
        return fn
    return register
