"""Synthetic HTTP answers and small git libraries for U13's public seams."""
from __future__ import annotations

import base64
from dataclasses import dataclass
import gzip
import hashlib
import importlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time
from typing import Any

from .harness import HERE, LIGHT, NOW, ROOT, Child, Context, equal, git, json_bytes, put, sha, stuck_after

PKG = "fixture-grow"
VERSION = "1.2.3"
REGISTRY = "https://registry.npmjs.org/"
DOWNLOADS = "https://api.npmjs.org/downloads/point/"
WINDOW = DOWNLOADS + "last-week"
START_DATE, END_DATE = "2026-07-08", "2026-07-14"
GIT_HEAD = "42" * 20
SOURCE = "https://codeload.github.com/fixtures/growth/tar.gz/" + GIT_HEAD
STANDARD = "https://standards.example.invalid/v1/standard.txt"


def archive() -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tar:
        for name, data in (("package/package.json", json_bytes({"name": PKG, "version": VERSION})),
                           ("package/index.js", b"exports.step = x => x;\n")):
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))
    return gzip.compress(buf.getvalue(), mtime=0)


PACKAGE = archive()
SOURCE_BYTES = gzip.compress(b"synthetic upstream source\n", mtime=0)
SHA512 = hashlib.sha512(PACKAGE).digest()
ARTIFACT = "sha512:" + SHA512.hex()
SRI = "sha512-" + base64.b64encode(SHA512).decode()


def api(candidate_count: int = 200) -> str:
    return ("https://packages.ecosyste.ms/api/v1/registries/npmjs.org/package_names"
            f"?sort=downloads&order=desc&per_page={candidate_count}")


def transport(name: str) -> str:
    return name.replace("/", "%2f")


def registry(name: str = PKG, tag: str = "latest") -> str:
    return REGISTRY + transport(name) + "/" + tag


def tarball(name: str = PKG, version: str = VERSION) -> str:
    return f"{REGISTRY}{name}/-/{name.rsplit('/', 1)[-1]}-{version}.tgz"


def metadata(name: str = PKG, version: str = VERSION, **extra: Any) -> dict[str, Any]:
    return {"name": name, "version": version, "dist": {"tarball": tarball(name, version), "integrity": SRI},
            "gitHead": GIT_HEAD, "repository": {"url": "git+https://github.com/fixtures/growth.git",
                                                     "directory": "packages/one"}} | extra


def count(name: str, downloads: int, *, start: str = START_DATE, end: str = END_DATE) -> dict[str, Any]:
    return {"downloads": downloads, "package": name, "start": start, "end": end}


def counts_url(*names: str, start: str = START_DATE, end: str = END_DATE) -> str:
    return f"{DOWNLOADS}{start}:{end}/" + ",".join(map(transport, names))


def ranking(entries: list[tuple[str, int]], *, fetched: int = NOW, source: str = "ecosyste.ms npmjs.org package_names downloads 200") -> dict[str, Any]:
    return {"entries": [{"pkg": name, "downloads": n} for name, n in entries], "fetched": fetched,
            "period": {"start": START_DATE, "end": END_DATE}, "schema": 1, "source": source}


def snapshot(ctx: Context, entries: list[tuple[str, int]], **fields: Any) -> str:
    data = json_bytes(ranking(entries) | fields)
    digest = sha(data)
    put(ctx.state / "rankings" / (digest + ".json"), data)
    return digest


@dataclass(frozen=True)
class Gate:
    path: Path

    def wait(self, child: Child) -> None:
        bound = stuck_after(child.argv)
        deadline = time.monotonic() + bound
        while not self.path.with_suffix(".ready").exists():
            code = child.process.poll()
            assert code is None, f"process exited {code} before {self.path.name} rendezvous"
            assert time.monotonic() < deadline, f"no {self.path.name} rendezvous in {bound}s"
            time.sleep(0.01)

    def release(self) -> None:
        self.path.with_suffix(".release").touch()

    def cancel(self) -> None:
        self.path.with_suffix(".cancel").touch()
        if self.path.with_suffix(".ready").exists():
            deadline = time.monotonic() + LIGHT
            while not self.path.with_suffix(".done").exists():
                assert time.monotonic() < deadline, f"fixture did not leave {self.path.name}"
                time.sleep(0.01)


def log_rows(path: Path) -> list[dict[str, Any]]:
    return [json.loads(line) for line in path.read_bytes().splitlines()] if path.is_file() else []


def shim(bindir: Path, name: str) -> None:
    """A program a case runs: a child writes it (ETXTBSY otherwise: `.claude/rules/tests.md`)."""
    path = bindir / name
    path.parent.mkdir(parents=True, exist_ok=True)
    data = f"#!{sys.executable} -I\n".encode() + (HERE / "shim.py").read_bytes()
    subprocess.run(["tee", str(path)], input=data, stdout=subprocess.DEVNULL, check=True)
    path.chmod(0o755)


class Http:
    def __init__(self, ctx: Context, name: str = "http", *, activate: bool = True) -> None:
        self.ctx, self.path = ctx, ctx.work / name
        self.env = {"PATH": str(self.path) + os.pathsep + ctx.env["PATH"]}
        self.routes: dict[str, Any] = {}
        shim(self.path, "curl")
        put(self.path / "routes.json", b"{}\n")
        if activate:
            ctx.env.update(self.env)

    def answer(self, url: str, data: Any = b"", *, status: int | str = 200, rc: int = 0, err: str = "",
               gate: Gate | None = None, size: int | None = None) -> None:
        name = "answer-" + sha(url.encode())
        put(self.path / name, data if isinstance(data, bytes) else json_bytes(data))
        self.routes[url] = {"file": name, "status": status, "rc": rc, "err": err,
                            "gate": gate.path.name if gate else None, "size": size}
        put(self.path / "routes.json", json_bytes(self.routes))

    def package(self, name: str = PKG, version: str = VERSION, *, tag: str = "latest",
                archive_gate: Gate | None = None, document: dict[str, Any] | None = None,
                source: bool = True) -> bytes:
        body = json_bytes(metadata(name, version) if document is None else document)
        self.answer(registry(name, tag), body)
        self.answer(tarball(name, version), PACKAGE, gate=archive_gate)
        if source:
            self.answer(SOURCE, SOURCE_BYTES)
        return body

    def gate(self, name: str = "wait") -> Gate:
        return Gate(self.path / name)

    def count_answers(self, values: dict[str, int | None]) -> None:
        # Canned observations per name; accept any requested partition so the test can grade its width.
        rows = {transport(name): count(name, n) if n is not None else None for name, n in values.items()}
        put(self.path / "counts.json", json_bytes({"prefix": counts_url(), "counts": rows}))

    def calls(self) -> list[dict[str, Any]]:
        return log_rows(self.path / "calls.jsonl")

    def expect(self, *urls: str) -> None:
        calls = self.calls()
        equal([row["url"] for row in calls], list(urls), "HTTP calls, in order")
        assert all(row["mapped"] for row in calls), calls

    def argv(self, i: int, url: str, cap: int, deadline: int) -> None:
        row = self.calls()[i]
        args = row["args"]
        expect = ["-q", "--silent", "--show-error", "--globoff", "--proto", "=https", "--tlsv1.2",
                  "--max-redirs", "0", "--max-filesize", str(cap), "--max-time", str(deadline),
                  "--user-agent", "package-growth-client/1", "--output"]
        equal(args[:len(expect)], expect, "curl flags")
        dest = Path(args[len(expect)])
        assert dest.is_absolute() and dest.is_relative_to(self.ctx.state / "stage"), dest
        equal(args[len(expect) + 1:], ["--write-out", "%{http_code}", url], "curl output and URL")
        equal(row["env_keys"], ["LANG", "PATH"], "curl environment keys")
        equal(row["lang"], "C", "curl locale")
        assert row["own_group"], row


def watch_tool(ctx: Context, name: str, match: list[str], *, nth: int = 1, rc: int | None = None,
               block: bool = False, label: str = "shim") -> tuple[dict[str, str], Path, Gate | None]:
    bindir = ctx.work / label
    real = shutil.which(name, path=ctx.env["PATH"])
    assert real, f"cannot find {name} for fixture observer"
    shim(bindir, name)
    gate = Gate(bindir / "wait") if block else None
    put(bindir / (name + ".json"), json_bytes({"match": match, "nth": nth, "rc": rc,
                                              "gate": gate.path.name if gate else None, "real": real}))
    return {"PATH": str(bindir) + os.pathsep + ctx.env["PATH"]}, bindir / (name + ".jsonl"), gate


def profile_fixture() -> Any:
    # Reuse only tester-13's public library fixture generator, not a shipped implementation.
    name = "growth_profile_fixture"
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, ROOT / "tests/profiles/fixtures.py")
        assert spec is not None and spec.loader is not None
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
    return importlib.import_module(name)


fx = profile_fixture()


def bare(ctx: Context, source: Path | None = None) -> str:
    ctx.state.mkdir(exist_ok=True)
    git(ctx.state, "init", "--quiet", "--bare", "--initial-branch=main", "--object-format=sha1", str(ctx.repo))
    if source is None:
        return ""
    git(source, "push", "--quiet", str(ctx.repo), "HEAD:refs/heads/main")
    return ctx.ref("main")


def index_repo(ctx: Context, document: dict[str, Any] | None = None, *, mode: str = "regular",
               schema: int = 2) -> tuple[Path, str]:
    source = ctx.work / "base"
    source.mkdir()
    fx.init_git(source)
    path = source / "index.json"
    if mode == "link":
        put(source / "data", json_bytes(fx.index([], operations=[], schema=schema)))
        path.symlink_to("data")
    elif mode != "absent":
        data = json_bytes(document if document is not None else fx.index([], operations=[], schema=schema))
        if mode == "invalid":
            data = b"{bad\n"
        elif mode == "large":
            data += b" " * (2 ** 20)
        put(path, data)
        if mode == "executable":
            path.chmod(0o755)
    fx.commit(source)
    return source, bare(ctx, source)


def library(ctx: Context, *, keys: tuple[str, ...] = ("step",)) -> Any:
    return fx.Library(ctx.work / "library", ROOT, ROOT, keys=keys)


def profile(lib: Any, *, id: str = "npm:fixture-grow@1.2.3", pname: str = "Npm.GrowthFixture",
            **fields: Any) -> Any:
    return lib.add(fx.Profile(id=id, pname=pname, **({"artifact": ARTIFACT, "runtime": "node 26.14.0"} | fields)))


def public_admit(ctx: Context, source: Path, base: str, *, env: dict[str, str] | None = None) -> Any:
    return ctx.call("admit", str(source), "--base", base, binary="fvdep", env=env)