"""A — generation and wire document predicates; F — named-blob decoder on local git."""
from __future__ import annotations

import json
from collections.abc import Callable
from typing import Any

from .fixtures import FEED, OP, OTHER, PROFILE, V0, append_notice_source, document, feed_library, library, locator, notice, operation, projection, small_library, variant_locators
from .harness import Context, canon, case, clone, read_json

MIB = 1 << 20


@case("feed.generate", "A1 A2 A3 A5 A7", "index generates canonical lifecycle projection with known compat locators and count", setup="variants-index")
def generated(c: Context) -> None:
    root, _ = library(c, versions=True)
    (root / FEED).unlink()
    r = c.call("index", cwd=root).code(0)
    index = read_json(root / "index.json")
    n = len(index["operations"]) + len(index["profiles"])
    assert r.out.strip() == f"Wrote index.json ({n} entries)", r.out
    expected = projection(index, variant_locators())
    assert (root / FEED).read_bytes() == canon(expected), "feed not canonical projection (locator/drop-field error)"
    assert len(canon(expected)) <= MIB


@case("feed.check-current", "A3 A5 A7", "--check compares both documents when current; byte-identical", setup="small-index")
def current(c: Context) -> None:
    root = small_library(c)
    before = ((root / "index.json").read_bytes(), (root / FEED).read_bytes())
    c.call("index", "--check", cwd=root).code(0).stdout("index.json is current")
    assert ((root / "index.json").read_bytes(), (root / FEED).read_bytes()) == before


@case("feed.check-missing", "A3 A5 A7", "missing lifecycle companion exits 1, without creating it", setup="small-index")
def missing(c: Context) -> None:
    root = small_library(c, feed=False)
    before = (root / "index.json").read_bytes()
    c.call("index", "--check", cwd=root).code(1).stdout("lifecycle-v1.json differs from the library")
    assert not (root / FEED).exists() and (root / "index.json").read_bytes() == before


@case("feed.check-drift", "A3 A6 A7", "one extra feed byte fails the lifecycle check; no write", setup="small-index")
def drift(c: Context) -> None:
    root = small_library(c)
    feed = root / FEED
    old = feed.read_bytes() + b" "
    feed.write_bytes(old)
    c.call("index", "--check", cwd=root).code(1).stdout("lifecycle-v1.json differs from the library")
    assert feed.read_bytes() == old


@case("feed.check-order", "A3 A7", "if both drift, check reports index first and leaves both untouched", setup="small-index")
def check_order(c: Context) -> None:
    root = small_library(c)
    (root / "index.json").write_bytes(b"{}\n")
    (root / FEED).write_bytes(b"{}\n")
    r = c.call("index", "--check", cwd=root).code(1).stdout("index.json differs from the library")
    assert "lifecycle-v1.json differs" not in r.out
    assert (root / "index.json").read_bytes() == (root / FEED).read_bytes() == b"{}\n"


@case("feed.check-read-fault", "A3 A7", "existing unreadable companion is I/O failure, not a diff", setup="small-index")
def read_fault(c: Context) -> None:
    root = small_library(c, feed=False)
    (root / FEED).mkdir()
    before = (root / "index.json").read_bytes()
    c.call("index", "--check", cwd=root).code(2).stderr(f"Could not read {FEED}:")
    assert (root / FEED).is_dir() and (root / "index.json").read_bytes() == before


@case("feed.replace-second-fault", "A3 A7", "index replace precedes feed replace; failed second leaves new index, no success line", setup="small-index")
def replace_second(c: Context) -> None:
    root = small_library(c, feed=False)
    (root / FEED).mkdir()  # regular-file replacement cannot replace a directory.
    (root / "index.json").write_bytes(b"{}\n")
    append_notice_source(root, [notice(id="trial.echo")])
    r = c.call("index", cwd=root).code(2).stderr(f"Could not finish writing {FEED}:")
    assert "Wrote index.json" not in r.out
    assert read_json(root / "index.json")["notices"] == [notice(id="trial.echo")]
    assert (root / FEED).is_dir()


def good_document() -> dict[str, Any]:
    return document([operation(), operation("1.1.0", parent=V0, theorem=locator("1.1.0")), operation(V0, OTHER)],
                    profiles=[{"area": "published", "id": PROFILE, "version": V0},
                              {"area": "preview", "id": PROFILE, "version": "1.1.0"}],
                    notices=[notice(replacement="1.1.0")])


@case("fetch.doc-valid", "A1 A4 A7 F1 F2", "valid feed alone with profile areas and proven edge; noncanonical spelling accepted")
def valid(c: Context) -> None:
    value = good_document()
    _, pin = feed_library(c, json.dumps(value, ensure_ascii=False, indent=2).encode() + b"\n")
    c.call("fetch").code(0).stdout(f"Fetched library status at {pin} (")
    stored = read_json(c.store() / "lifecycle.json")
    assert stored["document"] == value and stored["observed"] == value["notices"] and stored["commit"] == pin
    assert (c.store() / "lifecycle.json").read_bytes() == canon(stored)


@case("fetch.doc-reason-limit", "A1 A4 F1", "UTF-8 notice reason exactly 65536 bytes accepted")
def reason_bound(c: Context) -> None:
    value = good_document()
    value["notices"][0]["reason"] = "é" * 32768
    _, pin = feed_library(c, value)
    c.call("fetch").code(0).stdout(f"Fetched library status at {pin}")
    assert read_json(c.store() / "lifecycle.json")["document"] == value


@case("fetch.doc-size-limit", "A1 A4 F1", "feed whose listed byte size is exactly 1 MiB accepted")
def feed_bound(c: Context) -> None:
    raw = canon(good_document())[:-1]
    padded = raw + b" " * (MIB - len(raw) - 1) + b"\n"
    assert len(padded) == MIB
    _, pin = feed_library(c, padded)
    c.call("fetch").code(0).stdout(f"Fetched library status at {pin}")


def set_path(path: tuple[str | int, ...], value: Any) -> Callable[[dict[str, Any]], None]:
    def mutate(doc: dict[str, Any]) -> None:
        obj: Any = doc
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = value
    return mutate


def drop(path: tuple[str | int, ...]) -> Callable[[dict[str, Any]], None]:
    def mutate(doc: dict[str, Any]) -> None:
        obj: Any = doc
        for key in path[:-1]:
            obj = obj[key]
        del obj[path[-1]]
    return mutate


def invalid_doc(name: str, mutation: Callable[[dict[str, Any]], None], extra: str = "", clauses: str = "A1 A4 A7 F1 F3") -> None:
    @case(f"fetch.doc-{name}", clauses, f"feed reader rejects {name}; record absent")
    def run(c: Context) -> None:
        doc = good_document()
        mutation(doc)
        _, pin = feed_library(c, doc)
        result = c.call("fetch").code(2).stderr(f"Fetch failed: library commit {pin} holds a lifecycle-v1.json outside schema 1:",
                                               "Last successful fetch: never.")
        if extra:
            result.stderr(extra)
        assert not list(c.cache.glob("library/v2/*/lifecycle.json")), "invalid feed changed record"


# Rows of good_document sorted by id: decode, encode@1.0.0, encode@1.1.0.
O = ("operations", 2)
N = ("notices", 0)
P = ("profiles", 0)
E = O + ("compat",)
for name, path, value in (
    ("schema", ("schema",), 2), ("schema-type", ("schema",), True),
    ("unknown-field", ("future",), []), ("not-array", ("operations",), {}),
    ("toolchain-empty", ("toolchain",), ""), ("toolchain-control", ("toolchain",), "Lean\u0085old"),
    ("toolchain-over", ("toolchain",), "t" * 1025),
    ("notice-id", N + ("id",), "base64"), ("notice-reason-empty", N + ("reason",), ""),
    ("notice-reason-over", N + ("reason",), "é" * 32768 + "a"),
    ("notice-reason-control", N + ("reason",), "bad\u0085reason"),
    ("notice-version", N + ("version",), "01.0.0"),
    ("notice-replacement-type", N + ("replacement",), []),
    ("notice-replacement-self", N + ("replacement",), V0),
    ("notice-replacement-absent", N + ("replacement",), "4.0.0"),
    ("notice-other-id", N + ("id",), OTHER),  # replacement not listed for this id
    ("notice-absent-version", N + ("version",), "3.0.0"),
    ("operation-id", O + ("id",), "Base64.encode"), ("operation-version", O + ("version",), "1.01.0"),
    ("compat-status", E + ("status",), "passed"), ("compat-name", E + ("theorem",), "not a plain name"),
    ("compat-name-over", E + ("theorem",), "x" * 1025),
    ("compat-target-absent", E + ("version",), "0.1.0"), ("compat-target-self", E + ("version",), "1.1.0"),
    ("compat-target-forward", ("operations", 1, "compat"), {"version": "1.1.0", "status": "proven", "theorem": None}),
    ("profile-area", P + ("area",), "private"), ("profile-id", P + ("id",), OP),
    ("profile-version", P + ("version",), "1.0"),
    ("profile-duplicate", ("profiles", 1, "version"), V0),
):
    invalid_doc(name, set_path(path, value))
invalid_doc("missing-field", drop(("profiles",)))
invalid_doc("compat-missing-locator-field", drop(E + ("theorem",)))
invalid_doc("operation-duplicate", lambda d: d["operations"].insert(2, clone(d["operations"][1])))
invalid_doc("operation-order", lambda d: d["operations"].reverse())
invalid_doc("profile-order", lambda d: d["profiles"].reverse())


def append_removed(doc: dict[str, Any], *, id: str = "pkg.test", kind: str = "operation", version: str = V0,
                   add_notice: bool = True, **overrides: Any) -> None:
    row = {"id": id, "version": version, "kind": kind, "last_commit": "a" * 40, "toolchain": "older Lean"} | overrides
    doc["removed"].append(row)
    if add_notice:
        doc["notices"].append(notice(version, id=id))


invalid_doc("removed-kind", lambda d: append_removed(d, kind="profile"), clauses="A1 A4 B1 B3 F1 F3")
invalid_doc("removed-missing-notice", lambda d: append_removed(d, add_notice=False), clauses="A1 A4 B3 F1 F3")
invalid_doc("removed-listed-operation", lambda d: append_removed(d, id=OTHER), clauses="A1 A4 B3 F1 F3")
invalid_doc("removed-listed-profile", lambda d: append_removed(d, id=PROFILE, kind="profile"), clauses="A1 A4 B3 F1 F3")
def duplicate_removed(d: dict[str, Any]) -> None:
    append_removed(d)
    append_removed(d)


invalid_doc("removed-duplicate", duplicate_removed, clauses="A1 A4 B3 F1 F3")
invalid_doc("removed-digest-field", lambda d: append_removed(d, digest="b" * 64), clauses="A1 A4 B3 F1 F3")
invalid_doc("removed-commit", lambda d: append_removed(d, last_commit="A" * 40), clauses="A1 A4 B3 F1 F3")
invalid_doc("removed-toolchain-empty", lambda d: append_removed(d, toolchain=""), clauses="A1 A4 B3 F1 F3")
def removed_target(d: dict[str, Any]) -> None:
    d["operations"].pop(1)
    append_removed(d, id=OP)


invalid_doc("compat-target-removed", removed_target, clauses="A1 A4 B6 F1 F3")


@case("fetch.doc-removed-valid", "A1 A4 B1 B2 B3 F1", "retired operation/profile both valid with notices; replacement may name removed version")
def removed_valid(c: Context) -> None:
    doc = good_document()
    append_removed(doc, id=PROFILE, kind="profile", version="0.9.0")
    append_removed(doc, id=OP, version="0.9.0")
    doc["notices"][0]["replacement"] = "0.9.0"
    _, pin = feed_library(c, doc)
    c.call("fetch").code(0).stdout(f"Fetched library status at {pin}")
    assert read_json(c.store() / "lifecycle.json")["document"] == doc


@case("fetch.doc-duplicate-key", "A4 A7 F1 F3", "duplicate JSON key refused before schema walk")
def duplicate_key(c: Context) -> None:
    raw = b'{"schema":1,' + canon(good_document())[1:]
    _, pin = feed_library(c, raw)
    c.call("fetch").code(2).stderr(f"library commit {pin} holds a lifecycle-v1.json outside schema 1:", "schema")


@case("fetch.doc-relational-order", "A4 A7 F1 F3", "first relational violation belongs to notices before operation edge")
def relation_order(c: Context) -> None:
    doc = good_document()
    doc["notices"][0]["replacement"] = "9.9.9"
    doc["operations"][2]["compat"]["version"] = "0.9.0"
    _, pin = feed_library(c, doc)
    r = c.call("fetch").code(2).stderr(f"library commit {pin} holds a lifecycle-v1.json outside schema 1:")
    assert "notices" in r.err, r.err


@case("fetch.doc-walk-before-relations", "A4 A7 F1 F3", "schema walk violation precedes relational notice violation")
def walk_order(c: Context) -> None:
    doc = good_document()
    doc["notices"][0]["replacement"] = "9.9.9"
    doc["profiles"][0]["area"] = "other"
    _, pin = feed_library(c, doc)
    c.call("fetch").code(2).stderr(f"library commit {pin} holds a lifecycle-v1.json outside schema 1:", "profiles")


@case("fetch.doc-depth", "A1 A4 A7 F1 F3", "outside JSON depth profile refused")
def depth(c: Context) -> None:
    _, pin = feed_library(c, b"[" * 33 + b"null" + b"]" * 33)
    c.call("fetch").code(2).stderr(f"library commit {pin} holds a lifecycle-v1.json outside schema 1:")
