"""Shared public surfaces: the index, a local library checkout, a consumer and its CLI."""

import json
import os
import random
import re
import shutil
import subprocess
from collections.abc import Callable
from functools import cached_property
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
STEPS = ROOT / "steps"
RECORDS = STEPS / "records"
CLI = Path(os.environ.get("FVDEP_BIN", ROOT / "tool/.lake/build/bin/fvdep")).resolve()
SEED = os.environ.get("FVDEP_TEST_SEED", "1814151617")
OLD, NEW = "1.0.0", "1.1.0"
OPS = ("base64.encode", "base64.decode", "base64.encode_url", "base64.decode_url",
       "semver.parse", "semver.compare", "regexp.escape")
LIBRARY = ("lakefile.lean", "lean-toolchain", "index.json", "lifecycle-v1.json", "Fvdep.lean",
           "FvdepPreview.lean", "FvdepProofs.lean", "Fvdep", "FvdepPreview", "FvdepProofs")


def name(op: str) -> str:
    first, *others = op.split(".")[1].split("_")
    return first + "".join(p.capitalize() for p in others)


def module(op: str, version: str) -> str:
    return f"Fvdep.{op.split('.')[0].capitalize()}.{name(op)[0].upper() + name(op)[1:]}.V{version.replace('.', '_')}"


def lean(mod: str, base: Path = ROOT) -> Path:
    return base.joinpath(*mod.split(".")).with_suffix(".lean")


def must(path: Path) -> Path:
    assert path.is_file(), f"missing {path.relative_to(ROOT) if path.is_relative_to(ROOT) else path.name}"
    return path


def read(path: Path) -> str:
    return must(path).read_text(encoding="utf-8")


def document(path: Path) -> Any:
    return json.loads(read(path))


def index() -> dict[str, dict]:
    entries = document(ROOT / "index.json")["operations"]
    result = {f"{e['id']}@{e['version']}": e for e in entries}
    assert len(entries) == len(result), "duplicate operation"
    return result


def current() -> dict[str, dict]:
    rows = index()
    missing = [f"{op}@{NEW}" for op in OPS if f"{op}@{NEW}" not in rows]
    assert not missing, f"index.json lacks {', '.join(missing)}"
    return {key: row for key, row in rows.items() if not (row["id"] in OPS and row["version"] == OLD)}


def run(*args: str | Path, cwd: Path = ROOT, env: dict[str, str] | None = None,
        data: bytes = b"", rc: int = 0) -> bytes:
    reply = subprocess.run(args, cwd=cwd, env=env, input=data, capture_output=True)
    got = reply.returncode
    if got != rc:
        detail = (reply.stdout + b"\n" + reply.stderr).decode(errors="replace").strip()
        cmd = " ".join(str(a).removeprefix(str(ROOT) + "/") for a in args)
        raise AssertionError(f"{cmd}: expected exit {rc}, got {got}: {detail[-700:]}")
    return reply.stdout


class Consumer:
    """Fresh project per scenario, one immutable snapshot + CLI cache per run."""

    def __init__(self, base: Path):
        self.base = base
        self.source = base / "library"
        self.env = {"PATH": os.environ["PATH"], "HOME": os.environ["HOME"], "LC_ALL": "C",
                    "FVDEP_LIBRARY_URL": str(self.source), "FVDEP_CACHE": str(base / "cache"),
                    "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0",
                    "GIT_AUTHOR_DATE": "2000-01-01T00:00:00Z", "GIT_COMMITTER_DATE": "2000-01-01T00:00:00Z"}

    @cached_property
    def pin(self) -> str:
        run("bash", "tools/pidns-check.sh")
        self.source.mkdir()
        for item in LIBRARY:
            path = ROOT / item
            if path.is_dir():
                shutil.copytree(path, self.source / item)
            else:
                shutil.copyfile(path, self.source / item)

        def git(*args: str) -> str:
            return run("git", "-c", "maintenance.auto=false", "-c", "core.hooksPath=/dev/null",
                       "-c", "user.name=fvdep", "-c", "user.email=fvdep@invalid", *args,
                       cwd=self.source, env=self.env).decode().strip()

        git("init", "--template=", "--initial-branch=main", "-q")
        git("add", ".")
        git("commit", "-qm", "Statement acceptance library")
        return git("rev-parse", "HEAD")

    def cli(self, *args: str, cwd: Path | None = None, data: bytes = b"", rc: int = 0) -> bytes:
        assert self.pin, "unresolved test library"
        return run(CLI, *args, data=data, cwd=cwd or self.base, env=self.env, rc=rc)

    def result(self, cmd: str, *args: str, cwd: Path | None = None, rc: int = 0) -> dict:
        reply = json.loads(self.cli(cmd, *args, "--json", cwd=cwd, rc=rc))
        assert reply["command"] == cmd and reply["exit"] == rc and reply["error"] is None, reply
        return reply["result"]

    def project(self, label: str, entries: dict[str, dict]) -> Path:
        path = self.base / label
        path.mkdir()
        doc = f'schema = 1\n[library]\ncommit = "{self.pin}"\n[policy]\nproof = "required"\n'
        for op, fields in entries.items():
            doc += f'\n[modules."{op}"]\n'
            for key, value in fields.items():
                doc += f"{key} = {json.dumps(value)}\n"
        (path / "fvdep.toml").write_text(doc)
        return path


class Context:
    def __init__(self, case: str, client: Consumer):
        self.client = client
        self.tmp = client.base / case
        self.tmp.mkdir()
        self.rng = random.Random(f"{SEED}:{case}")


Case = Callable[[Context], None]
CASES: dict[str, Case] = {}


def case(label: str) -> Callable[[Case], Case]:
    def register(fn: Case) -> Case:
        assert re.fullmatch(r"[a-z0-9_.-]+", label) and label not in CASES, label
        CASES[label] = fn
        return fn
    return register
