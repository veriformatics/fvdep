"""L + F: per-source lifecycle state, refresh ordering and failure semantics."""
from __future__ import annotations

import datetime
import os
import random
from collections.abc import Callable
from typing import Any

from .fixtures import FEED, document, feed_library, head, library, notice, operation
from .harness import SEED, Context, canon, case, clone, put_json, read_json


def record(c: Context) -> tuple[Any, dict[str, Any]]:
    path = c.store() / "lifecycle.json"
    raw = path.read_bytes()
    data = read_json(path)
    assert raw == canon(data), "lifecycle record not canonical"
    assert set(data) == {"schema", "commit", "document", "fetched", "observed", "source"}, data.keys()
    assert data["schema"] == 1 and data["source"] == path.parent.name
    fetched = data["fetched"]
    assert fetched.endswith("Z") and datetime.datetime.fromisoformat(fetched).utcoffset() == datetime.timedelta(0), fetched
    return path, data


@case("fetch.feed-only", "L1 L2 L5 L6 L7 F1 F2 F4", "fetch needs neither index nor tree/toolchain; writes only lifecycle metadata")
def only(c: Context) -> None:
    doc = document(toolchain="fixture newer Lean")
    _, pin = feed_library(c, doc)
    # fetch is not project-selecting even in a directory with a malformed manifest.
    (c.base / "fvdep.toml").write_text("not TOML")
    r = c.call("fetch").code(0)
    path, got = record(c)
    assert got["document"] == doc and got["commit"] == pin and got["observed"] == []
    assert r.out == f"Fetched library status at {pin} ({got['fetched']})\n"
    assert not list(c.cache.rglob("head.json"))
    assert not (c.base / ".fvdep-writer.lock").exists()
    assert path.is_file()


@case("fetch.no-main", "F1 F3 F4", "source with no main ref fails before any lifecycle record")
def no_main(c: Context) -> None:
    root, _ = feed_library(c, document())
    c.git(root, "branch", "-m", "other")
    c.call("fetch").code(2).stderr("Fetch failed:", "Last successful fetch: never.")
    assert not list(c.cache.rglob("lifecycle.json"))


@case("fetch.no-feed", "F1 F3 F4", "missing named blob has exact commit-specific reason")
def absent(c: Context) -> None:
    _, pin = feed_library(c)
    c.call("fetch").code(2).stderr(f"Fetch failed: library commit {pin} holds no lifecycle-v1.json. Last successful fetch: never.")
    assert not list(c.cache.rglob("lifecycle.json"))


@case("fetch.blob-size-over", "A1 F1 F3", "blob one byte above 1 MiB refused instead of decoded")
def over(c: Context) -> None:
    raw = canon(document())
    padded = raw[:-1] + b" " * ((1 << 20) + 1 - len(raw)) + b"\n"
    assert len(padded) == (1 << 20) + 1
    _, pin = feed_library(c, padded)
    c.call("fetch").code(2).stderr("Fetch failed:", pin, FEED, "Last successful fetch: never.")
    assert not list(c.cache.rglob("lifecycle.json"))


@case("fetch.blob-executable", "F1", "a regular executable-mode lifecycle blob is accepted")
def executable_mode(c: Context) -> None:
    root, _ = feed_library(c, document())
    (root / FEED).chmod(0o755)
    pin = c.commit(root, "regular blob with executable bit")
    c.call("fetch").code(0).stdout(f"Fetched library status at {pin}")


@case("fetch.blob-link", "F1 F3 F4", "symlink at lifecycle filename refused, not dereferenced")
def link(c: Context) -> None:
    root, _ = feed_library(c)
    put_json(root / "plain.json", document())
    (root / FEED).symlink_to("plain.json")
    pin = c.commit(root, "link fixture")
    c.call("fetch").code(2).stderr(f"library commit {pin} holds lifecycle-v1.json as a link")


@case("fetch.blob-tree", "F1 F3 F4", "tree at lifecycle filename refused")
def tree(c: Context) -> None:
    root, _ = feed_library(c)
    put_json(root / FEED / "doc.json", document())
    pin = c.commit(root, "tree fixture")
    c.call("fetch").code(2).stderr(f"library commit {pin} holds lifecycle-v1.json as a tree")


@case("fetch.blob-gitlink", "F1 F3 F4", "gitlink at lifecycle filename refused without reading submodule")
def gitlink(c: Context) -> None:
    root, old = feed_library(c)
    c.git(root, "update-index", "--add", "--cacheinfo", f"160000,{old},{FEED}")
    c.git(root, "-c", "core.hooksPath=/dev/null", "commit", "--quiet", "-m", "gitlink fixture")
    pin = c.git(root, "rev-parse", "HEAD")
    c.call("fetch").code(2).stderr(f"library commit {pin} holds lifecycle-v1.json as a submodule")


for option, argv in (("json", ["fetch", "--json"]), ("project", ["fetch", "--project", "."]),
                     ("leading-project", ["--project", ".", "fetch"]), ("operand", ["fetch", "extra"])):
    def usage_case(name: str, args: list[str]) -> None:
        @case(f"fetch.usage-{name}", "F2 F4 P1", f"fetch {name} outside grammar; no cache/project effects")
        def run(c: Context) -> None:
            c.call(*args).code(2)
            assert not c.cache.exists() and not (c.base / ".fvdep-writer.lock").exists()
    usage_case(option, argv)


@case("fetch.help", "F2 F4", "fetch help exits 0 without source/cache effects")
def help_cmd(c: Context) -> None:
    c.call("fetch", "--help").code(0).stdout("fetch")
    assert not c.cache.exists()


@case("fetch.offline-never", "F3 F4 L6", "unreachable source, no record: failure says never")
def offline_never(c: Context) -> None:
    c.call("fetch").code(2).stderr("Fetch failed:", "Last successful fetch: never.")
    assert not list(c.cache.rglob("lifecycle.json"))


@case("fetch.offline-after", "L4 L5 L6 F3 F4", "failed refresh retains exactly previous record and fetch time")
def offline_after(c: Context) -> None:
    root, pin = feed_library(c, document(notices=[notice()]))
    c.call("fetch").code(0)
    path, old = record(c)
    before = path.read_bytes()
    assert old["commit"] == pin
    root.rename(c.path("offline"))
    r = c.call("fetch").code(2).stderr("Fetch failed:", f"Last successful fetch: {old['fetched']}.")
    assert not r.out and path.read_bytes() == before


@case("fetch.bad-head-after", "A4 L4 F3 F4", "a received malformed head is never fallback success; previous record unchanged")
def bad_head_after(c: Context) -> None:
    root, _ = feed_library(c, document(notices=[notice()]))
    c.call("fetch").code(0)
    path, old = record(c)
    before = path.read_bytes()
    bad = head(c, root, b'{"schema":2}\n')
    c.call("fetch").code(2).stderr(f"library commit {bad} holds a lifecycle-v1.json outside schema 1:",
                                   f"Last successful fetch: {old['fetched']}.")
    assert path.read_bytes() == before


@case("fetch.observed-prefix-property", "L2 L4 L5 L6 L7 F2 F4 S4", "generated feed changes append unique notices in first-observation order, including rollback")
def observed_property(c: Context) -> None:
    rng = random.Random(int(os.environ.get("FVDEP_TEST_SEED", str(SEED)), 0))
    operations = [operation(), operation("1.1.0")]
    pool = [notice(reason=f"notice {i} {rng.randrange(10**6)}", replacement=rng.choice([None, "1.1.0"])) for i in range(8)]
    series = [[pool[0], pool[0], pool[1]], [pool[2], pool[1]], [], [pool[0], pool[3]]]
    series.extend([rng.choices(pool, k=rng.randrange(0, 6)) for _ in range(4)])
    root, pin = feed_library(c, document(operations, notices=series[0]))
    expected: list[dict[str, Any]] = []
    prior: list[dict[str, Any]] = []
    for i, notices in enumerate(series):
        doc = document(operations, notices=notices)
        if i:
            pin = head(c, root, doc)
        c.call("fetch").code(0).stdout(f"Fetched library status at {pin}")
        _, got = record(c)
        for n in notices:
            if n not in expected:
                expected.append(n)
        assert got["document"] == doc and got["commit"] == pin
        assert got["observed"] == expected and got["observed"][:len(prior)] == prior
        prior = clone(expected)


@case("fetch.source-isolation", "L1 L2 L4 L5 L7", "distinct library sources retain separate observed notices")
def isolated(c: Context) -> None:
    first, a = feed_library(c, document(notices=[notice()]))
    c.call("fetch").code(0)
    path, old = record(c)
    second, b = feed_library(c, document())
    c.call("fetch").code(0).stdout(f"Fetched library status at {b}")
    paths = list(c.cache.glob("library/v2/*/lifecycle.json"))
    assert len(paths) == 2
    new = next(p for p in paths if p != path)
    assert old["commit"] == a and read_json(path) == old
    assert read_json(new)["commit"] == b and read_json(new)["observed"] == []
    assert first != second


def bad_record(name: str, mutation: Callable[[dict[str, Any]], None]) -> None:
    @case(f"fetch.record-{name}", "L2 L3 L5 L7 F2 F3", f"damaged lifecycle record ({name}) refused before acquisition, byte-identical")
    def run(c: Context) -> None:
        root, _ = feed_library(c, document(notices=[notice()]))
        c.call("fetch").code(0)
        path, got = record(c)
        mutation(got)
        put_json(path, got)
        before = path.read_bytes()
        root.rename(c.path("offline"))
        r = c.call("fetch").code(2).stderr("infra io: the library store of", "is damaged:")
        assert "Fetch failed:" not in r.err and path.read_bytes() == before


bad_record("schema", lambda d: d.update(schema=2))
bad_record("source", lambda d: d.update(source="not-this-store"))
bad_record("commit", lambda d: d.update(commit="not-a-commit"))
bad_record("utc", lambda d: d.update(fetched="yesterday"))
bad_record("unknown-field", lambda d: d.update(extra=True))
bad_record("observed-duplicate", lambda d: d["observed"].append(clone(d["observed"][0])))
bad_record("observed-missing-current", lambda d: d.update(observed=[]))
bad_record("observed-invalid-notice", lambda d: d["observed"][0].update(reason=""))
bad_record("document-invalid", lambda d: d["document"].update(toolchain=""))


for name in ("noncanonical", "malformed", "oversize", "link", "directory", "fifo"):
    def bad_file_case(kind: str) -> None:
        @case(f"fetch.record-{kind}", "L3 L5 L7 F2 F3", f"a {kind} record is damaged, not never fetched")
        def run(c: Context) -> None:
            root, _ = feed_library(c, document())
            c.call("fetch").code(0)
            path, _ = record(c)
            before = path.read_bytes()
            linked_copy = c.path("ordinary-copy")
            if kind == "link":
                path.rename(linked_copy)
                path.symlink_to(linked_copy)
            elif kind == "directory":
                path.unlink()
                path.mkdir()
            elif kind == "fifo":
                path.unlink()
                os.mkfifo(path)
            elif kind == "noncanonical":
                path.write_bytes(before[:-1] + b" \n")
            elif kind == "malformed":
                path.write_bytes(b"{")
            else:
                path.write_bytes(b" " * ((4 << 20) + 1))
            root.rename(c.path("offline"))
            r = c.call("fetch", timeout=60).code(2).stderr("infra io: the library store of", "is damaged:")
            assert "Fetch failed:" not in r.err
            if kind == "link":
                assert path.is_symlink() and linked_copy.read_bytes() == before
    bad_file_case(name)


@case("fetch.record-cap", "L2 L3 L4 L5 L7 F2 F3", "previous valid record exactly 4 MiB; another notice over cap keeps all previous bytes")
def cap(c: Context) -> None:
    root, _ = feed_library(c, document())
    c.call("fetch").code(0)
    path, got = record(c)
    limit = 4 << 20
    # Observed notices may outlive listing; standalone well-formedness alone governs these rows.
    for i in range(63):
        got["observed"].append(notice(id="test.retired", reason=f"{i}:".ljust(65536, "x")))
    candidate = notice(id="test.retired", reason="last:")
    got["observed"].append(candidate)
    remaining = limit - len(canon(got))
    assert 0 <= remaining <= 65536 - len(candidate["reason"]), remaining
    candidate["reason"] += "z" * remaining
    prior = canon(got)
    assert len(prior) == limit
    path.write_bytes(prior)
    pin = head(c, root, document(notices=[notice()]))
    r = c.call("fetch").code(2).stderr("infra io: the lifecycle record of", "would pass 4 MiB")
    assert pin and not r.out and path.read_bytes() == prior


@case("fetch.store-v1-ignored", "L1 L7", "v1-only cached pin cannot serve offline after store layout migration")
def v1_ignored(c: Context) -> None:
    root, pin = library(c, feed=False)
    project = c.manifest(pin, {})
    c.call("list", cwd=project).code(0)
    v2, v1 = c.cache / "library/v2", c.cache / "library/v1"
    if v2.exists():
        assert not v1.exists()
        v2.rename(v1)
    assert v1.is_dir()
    root.rename(c.path("offline"))
    c.call("list", cwd=project).code(2).stderr("Fetch failed:")
    assert v1.is_dir()


@case("fetch.store-v1-refetch", "L1 L7", "source reachable with only v1 cache materializes fresh v2 pin including feed")
def v1_refetch(c: Context) -> None:
    root, pin = library(c)
    project = c.manifest(pin, {})
    c.call("list", cwd=project).code(0)
    v2, v1 = c.cache / "library/v2", c.cache / "library/v1"
    if v2.exists():
        v2.rename(v1)
    assert v1.is_dir()
    c.call("list", cwd=project).code(0)
    assert v2.is_dir() and v1.is_dir()
    feeds = list(v2.rglob(FEED))
    assert feeds and any(p.read_bytes() == (root / FEED).read_bytes() for p in feeds)
