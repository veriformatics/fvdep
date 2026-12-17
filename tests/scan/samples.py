"""Writer-form vocabulary for small, independent lock re-creations."""

import base64
from collections.abc import Callable
from typing import Any

from tests.scan.harness import Context, HERE, LOCK, case, row_of

ECO = dict(pnpm="npm", npm="npm", cargo="crates", uv="pypi", lake="lake")
WRITERS = dict(pnpm="pnpm-v9", npm="npm-v2", cargo="cargo-v4", uv="uv-r5", lake="lake-v1_3")
EMPTY_PNPM = "lockfileVersion: '9.0'\n"
REGISTRY_CARGO = "registry+https://github.com/rust-lang/crates.io-index"
REGISTRY_UV = '{ registry = "https://pypi.org/simple" }'
ROOT_UV = '{ virtual = "." }'
REV = "0123456789" * 4


def writer(fmt: str) -> bytes:
    return (HERE / "fixtures" / (WRITERS[fmt] + ".lock")).read_bytes()


def npm(entries: dict[str, Any], *, version: int = 3, **other: Any) -> dict[str, Any]:
    return dict(lockfileVersion=version, packages=entries, **other)


def registry(pkg: str = "base64-js", version: str = "1.5.1", **fields: Any) -> dict[str, Any]:
    return npm({"": {"dependencies": {pkg: "*"}}, f"node_modules/{pkg}": {"version": version, **fields}})


def lake(*entries: dict[str, Any], version: str = "1.3.0", **other: Any) -> dict[str, Any]:
    return dict(version=version, name="ScanConsumer", lakeDir=".lake", packages=list(entries), **other)


def git_package(name: str, *, inherited: bool = False, **fields: Any) -> dict[str, Any]:
    return dict({"type": "git", "url": "https://example.invalid/repo", "rev": REV,
                 "name": name, "inherited": inherited}, **fields)


def uv(*packages: str, revision: int = 5, manifest: str = "") -> str:
    return f'version = 1\nrevision = {revision}\nrequires-python = ">=3.11"\n{manifest}\n' + "\n".join(packages)


def py_package(name: str, source: str, *extra: str, version: str | None = "1") -> str:
    v = "" if version is None else f'version = "{version}"\n'
    return f'[[package]]\nname = "{name}"\n{v}source = {source}\n' + "\n".join(extra) + "\n"


def crate(name: str, *extra: str, version: str = "1.0.0", source: str | None = None) -> str:
    s = "" if source is None else f'source = "{source}"\n'
    return f'[[package]]\nname = "{name}"\nversion = "{version}"\n{s}' + "\n".join(extra) + "\n"


def artifact(ctx: Context, id_: str, entry: str = "1.0.0") -> str:
    [r] = [r for r in ctx.index()["profiles"] if r["id"] == id_ and r["version"] == entry]
    return r["artifact"]


def sri(value: str) -> str:
    alg, digest = value.split(":", 1)
    return f"{alg}-{base64.b64encode(bytes.fromhex(digest)).decode('ascii')}"


def row(fmt: str, name: str, version: str | None, **kwargs: Any) -> dict[str, Any]:
    return row_of(ECO[fmt], name, version, LOCK[fmt], **kwargs)


def writer_rows(fmt: str) -> list[dict[str, Any]]:
    a, b = ("9876543210" * 4, REV) if fmt == "lake" else ("1.0.0", "2.0.0")
    return [row(fmt, "scan-parent", a), row(fmt, "scan-child", b, scope="indirect")]


LockValue = bytes | str | dict[str, Any]
LockInput = LockValue | Callable[[], LockValue]


def accepted(id_: str, clause: str, fmt: str, value: LockInput,
             *, rows: list[dict[str, Any]] | None = None, expects: str = "Accepted; empty dependency report") -> None:
    @case(id_, clause, expects)
    def check(ctx: Context) -> None:
        ctx.set_lock(fmt, value() if callable(value) else value)
        result = ctx.scan()
        assert result.rows() == (rows or []), result.out[:900]
        assert result.stderr() == f"Status as of library commit {ctx.pin} (never fetched)\n", result.err[:600]


def refused(id_: str, clause: str, fmt: str, value: LockInput, *terms: str) -> None:
    expected = "; ".join(terms) or "its syntax or layout cause"

    @case(id_, clause, f"Exit 2 lockfile naming {LOCK[fmt]} and {expected}; no report")
    def check(ctx: Context) -> None:
        ctx.set_lock(fmt, value() if callable(value) else value)
        ctx.scan().stopped("lockfile", LOCK[fmt], *terms)


for format_ in LOCK:
    accepted(f"writer.{format_}", f"Q1.writers.{format_},L7", format_, writer(format_),
             rows=writer_rows(format_), expects="Writer-form re-creation: one direct and one indirect dependency")
