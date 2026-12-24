"""A, E, O and X: command selection, effects, stops and stream grammar."""

import os
from pathlib import Path
import re
import shlex
import socket
import stat
import subprocess

from tests.scan.harness import Context, LOCK, case, commit
from tests.scan.samples import artifact, npm, registry, row, sri, writer, writer_rows


@case("cli.relative-spelling", "A1,O2,X.§1", "Dash-led directory via ./; retain operand spelling in JSON")
def relative(ctx: Context) -> None:
    leaf = ctx.project / "-x"
    leaf.mkdir()
    ctx.set_lock("npm", registry("scan-dep", "dev"), directory=leaf)
    result = ctx.call("scan", "./-x", "--json")
    want = row("npm", "scan-dep", "dev") | {"lockfile": "./-x/package-lock.json"}
    assert result.rows() == [want], result.out


for args, label in ((["scan", "--help"], "command"), (["help", "scan"], "verb"),
                    (["--project", "absent", "scan", "--help"], "leading")):
    @case(f"cli.help-{label}", "A1,X.§1", "Scan help on stdout, exit 0, no directory or cache needed")
    def help_(ctx: Context, argv: list[str] = args) -> None:
        result = ctx.call(*argv)
        result.code(0)
        assert "fvdep scan" in result.text() and "--json" in result.text(), result.out[:700]
        assert not result.err and not ctx.cache.exists(), result.err


for args, label in ((["a", "b"], "two-dirs"), (["--json", "--json"], "two-json"),
                    (["--project"], "missing-project"), (["--"], "delimiter"), (["-x"], "dash"),
                    (["--project", "a", "--project", "b"], "two-local-projects"),
                    (["--other"], "unexpected-option")):
    @case(f"cli.usage-{label}", "A1,A3,X.§1", "Command-specific usage on stderr, exit 2, no envelope or cache")
    def usage_(ctx: Context, argv: list[str] = args) -> None:
        result = ctx.call("scan", *argv)
        result.code(2)
        assert not result.out and not ctx.cache.exists(), result.out
        assert re.search(r"(?im)^usage:[^\n]*\bfvdep scan\b", result.stderr()), result.err


@case("cli.duplicate-placements", "A1,A3,X.§1", "Leading plus command-local --project refused as scan usage")
def duplicate(ctx: Context) -> None:
    result = ctx.call("--project", "p", "scan", "--project", "q", "--json")
    result.code(2)
    assert not result.out and not ctx.cache.exists(), result.out
    assert re.search(r"(?im)^usage:[^\n]*\bfvdep scan\b", result.stderr()), result.err


@case("cli.pin-vs-head", "A1,A3,E2,Q1.R1.pin,X.§1", "Cwd's nearest pin and both explicit project placements select it; operand does not")
def pin_versus_head(ctx: Context) -> None:
    ctx.private_library()
    pin = ctx.pin
    selection = ctx.work / "selection"
    ctx.init(selection)
    nested = selection / "nested"
    nested.mkdir()
    index = ctx.index()
    digest = artifact(ctx, "npm:base64-js@1.5.1")
    index["profiles"] = []
    head = ctx.metadata(index)
    ctx.init(ctx.project)
    ctx.set_lock("npm", registry(integrity=sri(digest)))
    operand = "../consumer"
    expected = row("npm", "base64-js", "1.5.1", coverage="conditional", count=(2, 3),
                   assumes=("runtime node 26.14.0",)) | {"lockfile": operand + "/package-lock.json"}
    # An unpinned directory that is not the operand selects the head even if the operand is pinned.
    cwd = ctx.work / "outside"
    cwd.mkdir()
    on_head = ctx.scan(operand, cwd=cwd).envelope(0)
    assert on_head["status"]["commit"] == head
    assert on_head["result"]["dependencies"] == [row("npm", "base64-js", "1.5.1") | {"lockfile": expected["lockfile"]}]
    for res, written in ((ctx.scan("../../consumer", cwd=nested), "../../consumer"),
                         (ctx.call("scan", operand, "--project", "../selection", "--json", cwd=cwd), operand),
                         (ctx.call("--project", "../selection", "scan", "--json", operand, cwd=cwd), operand)):
        doc = res.envelope(0)
        assert doc["status"]["commit"] == pin, doc["status"]
        assert doc["result"]["dependencies"] == [expected | {"lockfile": written + "/package-lock.json"}], doc


@case("cli.explicit-missing-manifest", "A1,A3,E2", "Explicit project with no manifest is no_project despite valid lock")
def explicit_missing(ctx: Context) -> None:
    ctx.set_lock("npm", npm({}))
    ctx.scan("--project", ".").stopped("no_project", "fvdep.toml")
    assert not ctx.cache.exists()


@case("cli.nearest-invalid-manifest", "A1,A3", "Nearest invalid selected manifest never falls back to a valid ancestor")
def nearest_invalid(ctx: Context) -> None:
    ctx.init(ctx.project)
    nested = ctx.project / "nested"
    nested.mkdir()
    (nested / "fvdep.toml").write_text('schema = 9\n', encoding="utf-8")
    ctx.set_lock("npm", npm({}), directory=nested)
    ctx.scan(cwd=nested).stopped("schema", "schema")


@case("effects.inventory", "A2,A5,L3", "Completed scan writes no project files and runs no build or package tools")
def effects(ctx: Context) -> None:
    ctx.set_lock("npm", registry("scan-dep", "dev"))
    (ctx.project / "package.json").write_bytes(b"not a package manifest\n")
    (ctx.project / "fvdep.lock").write_bytes(b"not an fvdep lock\n")
    (ctx.project / "lakefile.lean").write_bytes(b"not Lean\n")
    markers = ctx.work / "tool-calls"
    bindir = ctx.work / "bin"
    bindir.mkdir()
    for name in ("lake", "lean", "bwrap", "fvdep-step", "fvdep-parse", "pnpm", "npm", "cargo", "uv", "node"):
        p = bindir / name
        script = f"#!/bin/sh\nprintf '%s\\n' {name} >> {shlex.quote(str(markers))}\nexit 77\n"
        # A child writes it (ETXTBSY otherwise: `.claude/rules/tests.md`).
        subprocess.run(["tee", str(p)], input=script.encode(), stdout=subprocess.DEVNULL, check=True)
        p.chmod(0o700)
    trap_env = {"PATH": str(bindir) + os.pathsep + os.environ["PATH"]}
    # Positive control on the same tripwire, before fs and subprocess observations.
    canary = subprocess.run([str(bindir / "lake")], cwd=ctx.project, env=trap_env, check=False, timeout=5)
    assert canary.returncode == 77 and markers.read_bytes() == b"lake\n"
    markers.unlink()
    before = {p.name: p.read_bytes() for p in ctx.project.iterdir()}
    result = ctx.scan(env=trap_env)
    assert result.rows() == [row("npm", "scan-dep", "dev")], result.out
    assert not markers.exists(), markers.read_bytes() if markers.exists() else b""
    assert {p.name: p.read_bytes() for p in ctx.project.iterdir()} == before


@case("environment.missing-dir-before-fetch", "A3,E1,Q1.E1.places", "A missing operand fails io even when the source is missing")
def missing_dir(ctx: Context) -> None:
    ctx.source = ctx.work / "no-library"
    ctx.scan("missing-dir").stopped("io", "missing-dir")
    assert not ctx.cache.exists()


@case("environment.file-not-dir", "E1,Q1.E1.places", "A regular file operand is not a directory")
def file_dir(ctx: Context) -> None:
    (ctx.project / "not-directory").touch()
    ctx.scan("not-directory").stopped("io", "not-directory")


@case("environment.unsearchable-dir", "E1,Q1.E1.places", "Unsearchable directory is io before fetch")
def unsearchable_dir(ctx: Context) -> None:
    path = ctx.project / "unsearchable"
    path.mkdir()
    ctx.set_lock("npm", npm({}), directory=path)
    path.chmod(0o600)
    try:
        assert not os.access(path, os.X_OK), "fixture requires an unprivileged user"
        ctx.scan("unsearchable").stopped("io", "unsearchable")
        assert not ctx.cache.exists()
    finally:
        path.chmod(0o700)


@case("environment.cache-below-leaf", "E1,A3,Q1.E1.places", "Resolve a cache alias before refusing a descendant of a lock path")
def below_leaf(ctx: Context) -> None:
    symlink = ctx.work / "alias"
    symlink.symlink_to(ctx.project, target_is_directory=True)
    ctx.cache = symlink / LOCK["uv"] / "cache"
    ctx.scan().stopped("io", "lies at or below", LOCK["uv"])
    assert not (ctx.project / LOCK["uv"]).exists()


@case("environment.dir-inside-cache", "E1,A3,Q1.E1.places", "Resolve a directory alias to the cache or a descendant")
def inside_cache(ctx: Context) -> None:
    ctx.cache = ctx.work / "store"
    inside = ctx.cache / "data"
    inside.mkdir(parents=True)
    symlink = ctx.project / "alias"
    symlink.symlink_to(inside, target_is_directory=True)
    ctx.set_lock("npm", npm({}), directory=inside)
    ctx.scan("alias").stopped("io", "lies inside the fvdep cache")
    assert not (ctx.cache / "library").exists()


@case("environment.cache-inside-allowed", "E1,A2,Q1.E1.places", "A cache in the scanned tree beside all lock paths is allowed")
def inside_allowed(ctx: Context) -> None:
    ctx.cache = ctx.project / "store"
    ctx.set_lock("npm", npm({}))
    assert ctx.scan().rows() == []
    assert sorted(p.name for p in ctx.project.iterdir()) == [LOCK["npm"], "store"]


@case("environment.dir-symlink", "E1,O2", "Directory symlink followed; filename label retains the symlink spelling")
def followed(ctx: Context) -> None:
    target = ctx.work / "data"
    target.mkdir()
    (ctx.project / "alias").symlink_to(target, target_is_directory=True)
    ctx.set_lock("npm", registry("scan-dep", "1"), directory=target)
    assert ctx.scan("alias").rows() == [row("npm", "scan-dep", "1") | {"lockfile": "alias/package-lock.json"}]


for kind in ("symlink", "dangling-symlink", "fifo", "directory", "socket"):
    @case(f"environment.leaf-{kind}", "A3,E1,X.§3", f"{kind} in a lock-file slot is io, not absent or followed")
    def special(ctx: Context, kind_: str = kind) -> None:
        path = ctx.project / LOCK["npm"]
        with socket.socket(socket.AF_UNIX) as sock:
            if kind_ == "socket":
                # AF_UNIX pathname limit: bind a short relative name in this case's directory using /proc/self/fd.
                fd = os.open(ctx.project, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    sock.bind(f"/proc/self/fd/{fd}/{path.name}")
                finally:
                    os.close(fd)
                assert stat.S_ISSOCK(path.lstat().st_mode)
            elif kind_ == "fifo":
                os.mkfifo(path)
            elif kind_ == "directory":
                path.mkdir()
            else:
                target = ctx.work / "target"
                if kind_ == "symlink":
                    target.write_bytes(writer("npm"))
                path.symlink_to(target)
            ctx.scan(timeout=30).stopped("io", LOCK["npm"])


@case("errors.no-lockfile", "A3,A4,O4,X.§6", "All five absent: exact no_lockfile line on stderr, no rows")
def no_lock(ctx: Context) -> None:
    source = ctx.project / "empty"
    source.mkdir()
    err = ctx.scan("empty")
    detail = err.stopped("no_lockfile")["detail"]
    tail = "scan reads pnpm-lock.yaml, package-lock.json, Cargo.lock, uv.lock or lake-manifest.json."
    assert detail.startswith("No lock file in ") and detail.endswith(tail), detail
    text = ctx.call("scan", "empty")
    text.code(2)
    assert text.err == err.err and not text.out, text


for earlier, later in zip(tuple(LOCK), tuple(LOCK)[1:], strict=False):
    @case(f"order.{earlier}-before-{later}", "A3,A4,Q1.order,X.§3", "Earlier reader refusal precedes a later special file")
    def order(ctx: Context, first: str = earlier, second: str = later) -> None:
        ctx.set_lock(first, b"\xff\n")
        (ctx.project / LOCK[second]).mkdir()
        r = ctx.scan()
        r.stopped("lockfile", LOCK[first])
        assert LOCK[second] not in r.stderr(), r.err


@case("order.good-before-bad", "A3,A4,O2,O3,X.§3", "Earlier valid rows are never partially reported after a later lock refusal")
def no_partial(ctx: Context) -> None:
    ctx.set_lock("npm", writer("npm"))
    ctx.set_lock("cargo", "version = 1\n")
    ctx.scan().stopped("lockfile", LOCK["cargo"], "version")
    text = ctx.call("scan")
    text.code(2)
    assert not text.out and (LOCK["cargo"] + " is outside the supported format:") in text.stderr(), text


@case("order.all-five", "A3,A4,L8,O2,X.§3", "Cross-file order fixed; same npm occurrence in two locks remains two rows")
def all_five(ctx: Context) -> None:
    for fmt in reversed(LOCK):
        ctx.set_lock(fmt, writer(fmt))
    assert ctx.scan().rows() == [r for fmt in LOCK for r in writer_rows(fmt)]


@case("errors.unreachable-head", "A3,A4,E2", "An unreachable source with no earlier head fails before a malformed lock")
def unreachable(ctx: Context) -> None:
    ctx.source = ctx.work / "unreachable"
    ctx.set_lock("npm", b"bad JSON")
    ctx.scan().stopped("fetch_failed", "Last successful fetch: never.")


@case("errors.no-pin-fallback", "A3,A4,Q1.R1.pin", "An unknown pinned commit never serves a cached head")
def pin_unreachable(ctx: Context) -> None:
    ctx.init(ctx.project)
    manifest = ctx.project / "fvdep.toml"
    original = manifest.read_text(encoding="utf-8")
    manifest.write_text(original.replace(ctx.pin, "0" * 40), encoding="utf-8")
    ctx.set_lock("npm", npm({}))
    ctx.scan().stopped("fetch_failed")


@case("errors.toolchain-before-lock", "A3,E2", "A foreign-toolchain snapshot fails before a malformed lock")
def toolchain(ctx: Context) -> None:
    ctx.private_library()
    (ctx.source / "lean-toolchain").write_text("leanprover/lean4:v4.34.0\n", encoding="utf-8")
    head = commit(ctx.source, "incompatible toolchain fixture")
    ctx.set_lock("npm", b"bad JSON")
    ctx.scan().stopped("toolchain", head, "4.34.0")


@case("errors.bad-index-no-fallback", "A3,E2", "A received bad index cannot serve the previously fetched head")
def bad_index(ctx: Context) -> None:
    ctx.private_library()
    ctx.set_lock("npm", npm({}))
    ctx.call("list").code(0)
    (ctx.source / "index.json").write_bytes(b'{"schema":3}\n')
    commit(ctx.source, "bad index fixture")
    ctx.scan().stopped("schema", "index.json")


@case("output.stdout-write-failure", "A4,O2,X.§3", "A failed stdout write exits 2 and names the output failure")
def output_fault(ctx: Context) -> None:
    ctx.set_lock("npm", npm({}))
    result = ctx.scan(sink=Path("/dev/full"))
    result.code(2)
    assert "Could not write the output:" in result.stderr(), result.err


@case("output.stderr-write-failure", "A4,O2,X.§3", "Failed status-line write prevents JSON envelope")
def error_output_fault(ctx: Context) -> None:
    ctx.set_lock("npm", npm({}))
    result = ctx.scan(stderr_sink=Path("/dev/full"))
    result.code(2)
    assert not result.out, result.out[:200]
    # The base also exits 2 without writing JSON; prove the failing stream alone changed a valid report.
    assert ctx.scan().rows() == []


@case("output.clipped-stop-detail", "O2,O4,F1.N6", "An over-cap refusal detail clips at a whole scalar boundary, not a row")
def clipped_error(ctx: Context) -> None:
    ref = "é" * 32768
    raw = "lockfileVersion: '9.0'\nimporters:\n  .:\n    dependencies:\n      a:\n        specifier: b\n        version: '" + ref + "'\n"
    ctx.set_lock("pnpm", raw)
    err = ctx.scan().stopped("lockfile", LOCK["pnpm"], "dangling reference")
    assert err["detail"].endswith(" [truncated]") and 65530 <= len(err["detail"].encode()) <= 65532


@case("environment.cache-at-leaf", "E1,Q1.E1.places", "The cache equal to a lock-file path is also refused")
def cache_at_leaf(ctx: Context) -> None:
    path = ctx.project / LOCK["cargo"]
    ctx.cache = path
    r = ctx.scan()
    r.stopped("io", f"The fvdep cache {path} lies at or below {path}.")
    assert not path.exists()
