"""Black-box calls + evidence; expectations belong to the frozen U11 contract."""
from __future__ import annotations

import copy
import json
import os
import shutil
import shlex
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
CASES: dict[str, Case] = {}
SEED = 0xF4DE_0011


@dataclass(frozen=True)
class Case:
    id: str
    clause: str
    expectation: str
    run: Callable[[Context], None]
    setup: str


def case(name: str, clauses: str, expectation: str, *, setup: str = "light"):
    def register(fn: Callable[[Context], None]):
        assert name not in CASES, name
        CASES[name] = Case(name, clauses, expectation, fn, setup)
        return fn
    return register


def canon(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def read_json(path: Path) -> Any:
    return json.loads(path.read_bytes())


def put_json(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canon(value))


def clone(value: Any) -> Any:
    return copy.deepcopy(value)


@dataclass(frozen=True)
class Result:
    rc: int
    out: str
    err: str

    def code(self, expected: int) -> Result:
        assert self.rc == expected, f"exit {self.rc}, expected {expected}; stdout={self.out[:800]!r}; stderr={self.err[-1200:]!r}"
        return self

    def stdout(self, *texts: str) -> Result:
        for text in texts:
            assert text in self.out, f"stdout missing {text!r}: {self.out[:2000]!r}"
        return self

    def stderr(self, *texts: str) -> Result:
        for text in texts:
            assert text in self.err, f"stderr missing {text!r}: {self.err[-2000:]!r}"
        return self

    def envelope(self, command: str) -> dict[str, Any]:
        def object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
            result = dict(pairs)
            assert len(result) == len(pairs), "duplicate JSON key"
            assert list(result) == sorted(result), "JSON keys not sorted"
            return result
        try:
            doc = json.loads(self.out, object_pairs_hook=object_pairs)
        except ValueError as exc:
            raise AssertionError(f"stdout not one JSON document: {self.out[:800]!r}") from exc
        assert set(doc) == {"schema", "command", "exit", "error", "result", "trusted", "status"}, doc
        assert doc["schema"] == 1 and doc["command"] == command and doc["exit"] == self.rc, doc
        assert set(doc["status"]) == {"commit", "fetched", "fetch_error"}
        if self.rc == 2:
            assert set(doc["error"]) == {"code", "detail"}, doc
        else:
            assert doc["error"] is None, doc
        return doc

    def error(self, command: str, code: str) -> dict[str, Any]:
        doc = self.code(2).envelope(command)
        assert doc["error"]["code"] == code, doc["error"]
        return doc


def project_bytes(project: Path) -> tuple[bytes | None, bytes | None]:
    def maybe(name: str) -> bytes | None:
        path = project / name
        return path.read_bytes() if path.is_file() else None
    return maybe("fvdep.toml"), maybe("fvdep.lock")


def unchanged(project: Path, before: tuple[bytes | None, bytes | None]) -> None:
    assert project_bytes(project) == before, "fvdep.toml or fvdep.lock changed"


def executable(path: Path, text: str) -> None:
    """A program a case runs: a child writes it (ETXTBSY otherwise: `.claude/rules/tests.md`)."""
    subprocess.run(["tee", str(path)], input=text.encode(), stdout=subprocess.DEVNULL, check=True)
    path.chmod(0o755)


def raw(argv: list[str | Path], *, cwd: Path, env: dict[str, str], data: str | None = None,
        timeout: float = 900) -> Result:
    proc = subprocess.run([str(x) for x in argv], cwd=cwd, env=env, input=data, text=True,
                          encoding="utf-8", errors="replace", capture_output=True, timeout=timeout, check=False)
    return Result(proc.returncode, proc.stdout, proc.stderr)


def link_seed(seed: Path, cache: Path) -> None:
    # Artifacts immutable at use; each record/stamp and lock is private. fvdep verifies every seeded entry.
    for part in ("toolchains", "build/v1/entries"):
        for src in (seed / part).rglob("*"):
            if not src.is_file() or src.is_symlink() or src.name == "lock" or src.name.endswith(".lock"):
                continue
            dst = cache / src.relative_to(seed)
            dst.parent.mkdir(parents=True, exist_ok=True)
            if part == "toolchains" or src.name == "used":
                shutil.copy2(src, dst)
            else:
                try:
                    os.link(src, dst)
                except OSError:
                    shutil.copy2(src, dst)


class Context:
    def __init__(self, fvdep: Path, dev: Path, workspace: Path, *, seed: Path | None = None,
                 variants: Path | None = None, small: Path | None = None):
        self.fvdep, self.dev = fvdep, dev
        self.temp = tempfile.TemporaryDirectory(prefix="case-", dir=workspace)
        self.base = Path(self.temp.name)
        self.cache = self.base / "cache"
        self.variants = variants
        self.small = small
        self.seed = seed
        self.seeded = False
        self.env = dict(os.environ)
        self.env.update(FVDEP_CACHE=str(self.cache), FVDEP_LIBRARY_URL=str(self.base / "library"))
        self.observations: list[dict[str, Any]] = []
        self.serial = 0

    def close(self) -> None:
        self.temp.cleanup()

    def path(self, label: str) -> Path:
        self.serial += 1
        return self.base / f"{label}-{self.serial}"

    def call(self, *args: str | Path, cwd: Path | None = None, dev: bool = False,
             env: dict[str, str] | None = None, data: str | None = None, timeout: float = 900) -> Result:
        full = self.env | (env or {})
        if self.seed is not None and not self.seeded and full["FVDEP_CACHE"] == str(self.cache):
            link_seed(self.seed, self.cache)
            self.seeded = True
        result = raw([self.dev if dev else self.fvdep, *args], cwd=cwd or self.base, env=full, data=data, timeout=timeout)
        errors = result.err.splitlines()
        self.observations.append({"argv": ["fvdep-dev" if dev else "fvdep", *(str(x) for x in args)],
                                  "exit": result.rc, "stderr": errors[0][:512] if errors else "",
                                  "stderr_last": errors[-1][:512] if errors else "", "stdout": result.out[:240]})
        return result

    def git(self, directory: Path, *args: str | Path) -> str:
        env = self.env | {
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_AUTHOR_NAME": "fvdep update fixture", "GIT_AUTHOR_EMAIL": "fixture@example.invalid",
            "GIT_COMMITTER_NAME": "fvdep update fixture", "GIT_COMMITTER_EMAIL": "fixture@example.invalid",
        }
        return raw(["git", "-c", "maintenance.auto=false", "-C", directory, *args], cwd=self.base, env=env, timeout=60).code(0).out.strip()

    def init_git(self, directory: Path) -> None:
        directory.mkdir(parents=True, exist_ok=True)
        self.git(directory, "init", "--quiet", "--initial-branch=main")

    def commit(self, directory: Path, message: str = "fixture") -> str:
        self.git(directory, "add", "--all")
        self.git(directory, "-c", "core.hooksPath=/dev/null", "commit", "--quiet", "--allow-empty", "-m", message)
        return self.git(directory, "rev-parse", "HEAD")

    def source(self, path: Path) -> None:
        self.env["FVDEP_LIBRARY_URL"] = str(path)

    def store(self) -> Path:
        # Observe the source key produced by the real CLI; key derivation is inherited from U5b,
        # not reimplemented here. Test data lives only in the case's own cache.
        paths = [p for p in (self.cache / "library/v2").glob("*") if p.is_dir()]
        assert len(paths) == 1, f"one v2 source directory expected, got {paths!r}"
        return paths[0]

    def manifest(self, pin: str, entries: dict[str, dict[str, Any]], *, policy: str = "required",
                 project: Path | None = None) -> Path:
        target = project or self.path("project")
        target.mkdir(parents=True, exist_ok=True)
        lines = ["schema = 1", "", "[library]", f'commit = "{pin}"', "", "[policy]", f'proof = "{policy}"']
        for module, values in entries.items():
            lines.extend(["", f"[modules.{json.dumps(module)}]"])
            lines.extend(f"{key} = {json.dumps(value, ensure_ascii=False)}" for key, value in values.items())
        (target / "fvdep.toml").write_text("\n".join(lines) + "\n")
        return target

    def bwrap_log(self) -> tuple[dict[str, str], Path]:
        # Observe launches only; invoke the real bwrap unchanged. No build output is substituted.
        actual = shutil.which("bwrap", path=self.env["PATH"])
        assert actual, "bwrap missing"
        directory = self.path("trace-bin")
        directory.mkdir()
        log = self.path("bwrap-log")
        script = directory / "bwrap"
        # T1's `bwrap --version` probe (U5: bwrap >= 0.8.0) runs before any module of `check` or
        # `lock`; it launches no sandbox (MAIN's tests/workflow `launches` skips it the same way).
        executable(script, "#!/bin/sh\n[ \"$*\" = --version ] || printf 'launch\\n' >> " +
                   shlex.quote(str(log)) + "\nexec " + shlex.quote(actual) + ' "$@"\n')
        # Controls: the probe alone goes unlogged, any other call is logged (`--help` starts no
        # sandbox) ⇒ a "no launch" assertion can fail.
        subprocess.run([str(script), "--version"], capture_output=True, check=False)
        assert not log.exists(), "bwrap logger: the --version probe was logged"
        subprocess.run([str(script), "--help"], capture_output=True, check=False)
        assert log.exists(), "bwrap logger: a call went unlogged"
        log.unlink()
        return {"PATH": f"{directory}:{self.env['PATH']}"}, log
