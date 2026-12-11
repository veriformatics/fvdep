"""O + D: lifecycle-based report classification and independent two-version views."""
from __future__ import annotations

import os
import random
from typing import Any

from .fixtures import FEED, OLD_TOOLCHAIN, OP, OTHER, V0, differential, document, from_index, head, library, notice, operation, pin_index, removed, source_spec
from .harness import SEED, Context, case, project_bytes, put_json, read_json, unchanged


def outdated_rows(c: Context, project, expected_exit: int = 0, *, env=None, args=()):
    report = c.call("outdated", "--json", *args, cwd=project, env=env).code(expected_exit).envelope("outdated")
    assert set(report["result"]) == {"modules"}, report["result"]
    return report, report["result"]["modules"]


def row(id: str, pinned: str, latest: str | None, classification: str, n: dict[str, Any] | None = None) -> dict[str, Any]:
    retract = None if n is None else {k: n[k] for k in ("reason", "replacement")}
    return {"module": id, "pinned": pinned, "latest": latest, "compat": classification, "retracted": retract}


def metadata_project(c: Context, pin: str, versions: dict[str, str]):
    return c.manifest(pin, {id: differential(v) for id, v in versions.items()}, policy="development")


@case("outdated.classification", "O1 O2 O4 O6 T2", "all row classifications; numeric order, siblings via common ancestor, open edge and rollback below pin")
def classes(c: Context) -> None:
    root, _ = library(c)
    versions = {OTHER: V0, "base64.decode_url": V0, OP: "1.1.0", "base64.encode_url": "2.0.0",
                "semver.compare": V0, "semver.parse": V0}
    pin = head(c, root, document([operation(v, id) for id, v in versions.items()]))
    ops = [operation(V0, OTHER), operation("1.2.0", OTHER, V0), operation("1.10.0", OTHER, "1.2.0"),
           operation(V0, "base64.decode_url"), operation("1.10.0", "base64.decode_url", V0, "open"),
           operation(V0), operation("1.1.0", parent=V0), operation("1.2.0", parent=V0),
           operation(V0, "base64.encode_url"), operation(V0, "semver.compare"), operation(V0, "semver.parse")]
    n = notice(id="semver.parse", reason="withdrawn")
    final = head(c, root, document(ops, notices=[n]))
    project = metadata_project(c, pin, versions)
    before = project_bytes(project)
    env, log = c.bwrap_log()
    result, rows = outdated_rows(c, project, env=env)
    expected = [row(OTHER, V0, "1.10.0", "same_behaviour"), row("base64.decode_url", V0, "1.10.0", "not_stated"),
                row(OP, "1.1.0", "1.2.0", "same_behaviour"), row("base64.encode_url", "2.0.0", V0, "major"),
                row("semver.compare", V0, V0, "up_to_date"), row("semver.parse", V0, None, "none", n)]
    assert rows == expected, (rows, expected)
    assert result["status"]["commit"] == final and result["status"]["fetched"]
    assert result["status"]["fetch_error"] is None
    assert not log.exists(), "metadata report ran bwrap"
    unchanged(project, before)


@case("outdated.classification-property", "O2 O6 T2", "generated forests: classification iff endpoints connected by proven edges; latest excludes notices")
def property_classify(c: Context) -> None:
    rng = random.Random(int(os.environ.get("FVDEP_TEST_SEED", str(SEED)), 0))
    root, _ = library(c)
    cases = 16
    versions: dict[str, str] = {}
    ops: list[dict[str, Any]] = []
    notices: list[dict[str, Any]] = []
    expected: list[dict[str, Any]] = []
    for n in range(cases):
        id = f"trial.op{n:02d}"
        names = [V0, "1.2.0", "1.10.0", "2.0.0", "2.1.0"]
        selected = rng.choice(names)
        versions[id] = selected
        # Undirected connectivity reference, independent of a transport's LCA/path algorithm.
        graph: dict[str, set[str]] = {v: set() for v in names}
        for i, v in enumerate(names):
            parent = rng.choice([None, *names[:i]])
            status = rng.choice(["proven", "open", "trusts"])
            ops.append(operation(v, id, parent, status))
            if parent is not None and status == "proven":
                graph[v].add(parent)
                graph[parent].add(v)
        rs = [v for v in names if rng.random() < 0.4]
        ns = {v: notice(v, id=id, reason=f"withdrawn {v}") for v in rs}
        notices.extend(ns.values())
        target = next((v for v in reversed(names) if v not in rs), None)
        visited = {selected}
        frontier = [selected]
        while frontier:
            for neighbor in graph[frontier.pop()]:
                if neighbor not in visited:
                    visited.add(neighbor)
                    frontier.append(neighbor)
        if target is None:
            compat = "none"
        elif target == selected:
            compat = "up_to_date"
        elif target in visited:
            compat = "same_behaviour"
        else:
            compat = "not_stated" if target.split(".")[0] == selected.split(".")[0] else "major"
        expected.append(row(id, selected, target, compat, ns.get(selected)))
    pin = head(c, root, document([operation(v, id) for id, v in versions.items()]))
    head(c, root, document(ops, notices=notices))
    project = metadata_project(c, pin, versions)
    _, rows = outdated_rows(c, project)
    assert rows == expected, (rows, expected)


@case("outdated.text-lines", "O2 O3 O6 L6", "text report distinguishes same behaviour, unproven compatibility, no version, and retraction")
def text_lines(c: Context) -> None:
    root, pin = library(c)
    doc = document([operation(V0, OTHER), operation("1.1.0", OTHER, V0), operation(), operation("1.1.0", parent=V0, status="trusts"),
                    operation(V0, "base64.encode_url"), operation("2.0.0", "base64.encode_url"),
                    operation(V0, "semver.compare"), operation(V0, "semver.parse")],
                   notices=[notice(id="semver.parse", reason="withdrawn")])
    commit = head(c, root, doc)
    project = metadata_project(c, pin, {OTHER: V0, OP: V0, "base64.encode_url": V0, "semver.compare": V0, "semver.parse": V0})
    r = c.call("outdated", cwd=project).code(0)
    got = read_json(c.store() / "lifecycle.json")
    expected = [f"{OTHER}  {V0} → 1.1.0  same behaviour (proven)", f"{OP}  {V0} → 1.1.0  compatibility not stated",
                f"base64.encode_url  {V0} → 2.0.0  major version: prove again", f"semver.compare  {V0}  up to date",
                f"semver.parse  {V0}  no unretracted version", "  not delivered: retracted (withdrawn); no replacement",
                f"Status as of {got['fetched']} ({commit})"]
    assert r.out.splitlines() == expected, (r.out, expected)


@case("outdated.cached-equal", "O1 O2 O3 O4 O5 O6 L6 M1", "failed refresh keeps recorded rows/time; equality is cached_equal, never up to date")
def cached_equal(c: Context) -> None:
    root, pin = library(c)
    project = metadata_project(c, pin, {OTHER: V0, OP: V0})
    n = notice(reason="head retraction")
    latest = head(c, root, document([operation(), operation(V0, OTHER)], notices=[n]))
    first = c.call("outdated", "--json", cwd=project).code(0).envelope("outdated")
    assert first["status"]["commit"] == latest
    raw_record = (c.store() / "lifecycle.json").read_bytes()
    root.rename(c.path("offline"))
    r = c.call("outdated", "--json", cwd=project).code(2).stderr("Fetch failed:", f"Last successful fetch: {first['status']['fetched']}.")
    fallback = r.envelope("outdated")
    assert fallback["error"]["code"] == "fetch_failed"
    assert fallback["result"]["modules"] == [row(OTHER, V0, V0, "cached_equal"), row(OP, V0, None, "none", n)]
    assert fallback["status"] == first["status"] | {"fetch_error": fallback["status"]["fetch_error"]}
    assert fallback["status"]["fetch_error"]
    text = c.call("outdated", cwd=project).code(2).stdout(f"{OTHER}  {V0}  no newer version in the last recorded status (fetch failed)",
                                                        "not delivered: retracted (head retraction); no replacement",
                                                        f"Status as of {first['status']['fetched']} ({latest})")
    assert "up to date" not in text.out and (c.store() / "lifecycle.json").read_bytes() == raw_record


@case("outdated.legacy-pin-fallback", "O1 O2 O4 O5 M1", "no successful refresh; pre-U11 pin without feed uses index projection, reports never fetched")
def legacy_pin(c: Context) -> None:
    root, pin = library(c, feed=False)
    project = metadata_project(c, pin, {OP: V0})
    c.call("list", cwd=project).code(0)  # publish the pin, without reading the lifecycle head
    root.rename(c.path("offline"))
    result, rows = outdated_rows(c, project, 2)
    assert result["error"]["code"] == "fetch_failed" and result["status"]["fetch_error"]
    assert result["status"]["commit"] == pin and result["status"]["fetched"] is None
    assert rows == [row(OP, V0, V0, "cached_equal")]
    c.call("outdated", cwd=project).code(2).stdout(f"Status as of library commit {pin} (never fetched)")


@case("outdated.pin-notices", "S1 S4 O1 O2 O4", "pin-scoped notice survives omission in head; fetched first notice wins for same version")
def pin_notices(c: Context) -> None:
    root, _ = library(c)
    ops = [operation(), operation("1.1.0"), operation("1.2.0")]
    pin = head(c, root, document(ops, notices=[notice("1.2.0", reason="pin-only newer restriction"), notice(reason="pin reason")]))
    project = metadata_project(c, pin, {OP: V0})
    n = notice(reason="first observed head reason", replacement="1.1.0")
    head(c, root, document(ops, notices=[n]))
    result, rows = outdated_rows(c, project)
    assert rows == [row(OP, V0, "1.1.0", "not_stated", n)]
    got = read_json(c.store() / "lifecycle.json")
    assert got["observed"] == [n] and result["status"]["fetched"] == got["fetched"]


@case("outdated.invalid-pin-feed", "O1 O5 O6", "fresh head succeeded, but invalid pinned companion means schema stop, no rows")
def bad_pin(c: Context) -> None:
    root, _ = library(c)
    pin = head(c, root, b'{"schema":2}\n')
    commit = head(c, root, document())
    project = metadata_project(c, pin, {OP: V0})
    r = c.call("outdated", "--json", cwd=project).stderr(FEED).error("outdated", "schema")
    assert r["result"]["modules"] == [] and read_json(c.store() / "lifecycle.json")["commit"] == commit


@case("outdated.double-failure", "O1 O4 O5 O6", "failed refresh then malformed pin: stderr order, earliest JSON error and no fabricated rows")
def double_failure(c: Context) -> None:
    root, _ = library(c)
    pin = head(c, root, b'{"schema":2}\n')
    (root / FEED).unlink()
    commit = c.commit(root, "head missing feed")
    project = metadata_project(c, pin, {OP: V0})
    r = c.call("outdated", "--json", cwd=project)
    got = r.error("outdated", "fetch_failed")
    assert got["result"]["modules"] == []
    first = r.err.index(f"library commit {commit} holds no lifecycle-v1.json")
    assert pin in r.err[first + 1:] and FEED in r.err[first + 1:]
    assert got["status"]["commit"] is None and got["status"]["fetched"] is None and got["status"]["fetch_error"]


@case("outdated.old-client", "O1 O2 O4 O5 M1 F1", "new head's schema-3 index, foreign Lean and missing registry cannot block valid lifecycle feed")
def old_client(c: Context) -> None:
    root, pin = library(c)
    project = metadata_project(c, pin, {OTHER: V0, OP: V0})
    n = notice(reason="retired by newer client")
    (root / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
    (root / "Fvdep/Registry.lean").unlink()
    put_json(root / "index.json", {"schema": 3})
    commit = head(c, root, document([operation(), operation(V0, OTHER)], notices=[n], toolchain=OLD_TOOLCHAIN))
    c.call("fetch").code(0).stdout(f"Fetched library status at {commit}")
    env, log = c.bwrap_log()
    result, rows = outdated_rows(c, project, env=env)
    assert rows == [row(OTHER, V0, V0, "up_to_date"), row(OP, V0, None, "none", n)]
    assert result["status"]["commit"] == commit and not log.exists()


@case("outdated.pin-metadata-only", "O1 O6", "foreign pinned toolchain and unsupported pinned index allowed with valid pinned lifecycle")
def pin_metadata(c: Context) -> None:
    root, _ = library(c)
    (root / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
    put_json(root / "index.json", {"schema": 3})
    pin = head(c, root, document(toolchain=OLD_TOOLCHAIN))
    project = metadata_project(c, pin, {OP: V0})
    env, log = c.bwrap_log()
    _, rows = outdated_rows(c, project, env=env)
    assert rows == [row(OP, V0, V0, "up_to_date")]
    assert not log.exists()


@case("outdated.record-damaged", "L3 O1 O5", "damaged prior record stops before rows and refresh")
def outdated_damaged(c: Context) -> None:
    _, pin = library(c)
    project = metadata_project(c, pin, {OP: V0})
    c.call("fetch").code(0)
    path = c.store() / "lifecycle.json"
    path.write_bytes(b"{}\n")
    got = c.call("outdated", "--json", cwd=project).stderr("is damaged:").error("outdated", "io")
    assert got["result"]["modules"] == [] and path.read_bytes() == b"{}\n"


@case("outdated.cache-inside", "O1 P1", "cache beside manifest under project allowed for metadata-only outdated")
def cache_inside(c: Context) -> None:
    _, pin = library(c)
    project = metadata_project(c, pin, {OP: V0})
    _, rows = outdated_rows(c, project, env={"FVDEP_CACHE": str(project / "cache")})
    assert rows == [row(OP, V0, V0, "up_to_date")]


for target in ("fvdep.toml", "fvdep.lock"):
    def cache_case(name: str) -> None:
        @case(f"outdated.cache-at-{name}", "O1 P1", f"cache below {name} refused without writing project files")
        def run(c: Context) -> None:
            _, pin = library(c)
            project = metadata_project(c, pin, {OP: V0})
            before = project_bytes(project)
            r = c.call("outdated", "--json", cwd=project, env={"FVDEP_CACHE": str(project / name / "cache")}).error("outdated", "io")
            assert r["result"]["modules"] == []
            unchanged(project, before)
            assert not (project / ".fvdep-writer.lock").exists()
    cache_case(target)


@case("project.outdated-options", "O1 P1", "both project placements select same project, duplicates usage with no effect")
def project_outdated(c: Context) -> None:
    _, pin = library(c)
    project = metadata_project(c, pin, {OP: V0})
    first = c.call("--project", project, "outdated", "--json").code(0).envelope("outdated")
    second = c.call("outdated", "--project", project, "--json").code(0).envelope("outdated")
    assert first["result"] == second["result"] == {"modules": [row(OP, V0, V0, "up_to_date")]}
    before = project_bytes(project)
    dup_cache = c.path("uncalled-cache")
    c.call("--project", project, "outdated", "--project", project, env={"FVDEP_CACHE": str(dup_cache)}).code(2)
    assert not dup_cache.exists()
    unchanged(project, before)


@case("diff.same-version", "D1 D3", "same version pair exact usage, no library fetch")
def equal_diff(c: Context) -> None:
    c.call("diff", OP, V0, V0).code(2).stderr("fvdep diff compares two different versions.")
    assert not c.cache.exists()


@case("diff.branch", "D1 D2 D3 T2", "real sibling versions resolve separately; list their own constants/types/obligations", setup="variants")
def branch_diff(c: Context) -> None:
    _, pin = library(c, versions=True)
    project = c.manifest(pin, {})
    r = c.call("diff", OP, "1.1.0", "1.2.0", cwd=project).code(0)
    lines = r.out.splitlines()
    assert lines[0] == f"{OP} 1.1.0 → 1.2.0: same behaviour (proven)", lines
    for v in ("1.1.0", "1.2.0"):
        r.stdout(f"  {v}: {source_spec(v)}.encode : List UInt8 → List Char", f"  {v}: ABI shape Fvdep.Abi.V1_0_0.encoder", f"  {v} obligations: total")
    assert r.out.index(source_spec("1.1.0")) < r.out.index(source_spec("1.2.0"))


@case("diff.removed", "D1 D2 D3 B5", "removed endpoint uses labels and historical metadata, active endpoint its own spec", setup="variants")
def removed_diff(c: Context) -> None:
    root, old = library(c, versions=True)
    index = read_json(root / "index.json")
    entry = from_index(index, OP, "2.0.0")
    index["operations"].remove(entry)
    index["removed"].append(removed(entry, old, OLD_TOOLCHAIN))
    index["notices"].append(notice("2.0.0", reason="retired operation", replacement=V0))
    pin = pin_index(c, root, index)
    project = c.manifest(pin, {})
    c.call("diff", OP, V0, "2.0.0", cwd=project).code(0).stdout(
        f"{OP} {V0} → 2.0.0: major version: prove again", f"{V0}: {source_spec(V0)}.encode : List UInt8 → List Char",
        f"2.0.0: removed (toolchain {OLD_TOOLCHAIN}, last commit {old})", "2.0.0: retracted (retired operation); replacement 1.0.0")


@case("diff.pin-membership-first", "D1 D3", "head has version, project's old pin does not; reject second before resolving first", setup="variants-light")
def pin_diff(c: Context) -> None:
    root, _ = library(c, versions=True)
    pin = c.git(root, "rev-parse", "HEAD^")
    project = c.manifest(pin, {})
    env, log = c.bwrap_log()
    r = c.call("diff", OP, V0, "1.1.0", cwd=project, env=env).code(2)
    r.stderr(f"{OP}@1.1.0")
    assert not r.out and not log.exists()


@case("diff.malformed", "D1 D3", "malformed ids/versions stop before library work")
def malformed_diff(c: Context) -> None:
    for args in (("bad", V0, "1.1.0"), (OP, "01.0.0", "1.1.0"), (OP, V0, "1.1")):
        c.call("diff", *args).code(2)
    assert not c.cache.exists()


@case("outdated.unservable-pin", "O1 O5", "fresh lifecycle from feed-only source cannot substitute for unservable project's code pin")
def no_pin(c: Context) -> None:
    from .fixtures import feed_library
    _, pin = feed_library(c, document())
    project = metadata_project(c, pin, {OP: V0})
    before = project_bytes(project)
    r = c.call("outdated", "--json", cwd=project).code(2).envelope("outdated")
    assert r["result"]["modules"] == [] and read_json(c.store() / "lifecycle.json")["commit"] == pin
    unchanged(project, before)


@case("outdated.profile-notice-isolated", "B1 S1 O2", "profile retraction does not count as operation retraction")
def profile_notice_only(c: Context) -> None:
    from .fixtures import PROFILE
    root, pin = library(c)
    idx = read_json(root / "index.json")
    idx["notices"] = [notice(id=PROFILE)]
    pin_index(c, root, idx)
    project = metadata_project(c, pin, {OP: V0})
    _, rows = outdated_rows(c, project)
    assert rows == [row(OP, V0, V0, "up_to_date")]


@case("outdated.double-failure-record", "O1 O4 O5 L6", "failed refresh plus malformed pin preserves prior recorded commit/time, no rows")
def failed_after_record(c: Context) -> None:
    root, _ = library(c)
    pin = head(c, root, b'{"schema":2}\n')
    project = metadata_project(c, pin, {OP: V0})
    good = head(c, root, document(notices=[notice()]))
    c.call("fetch").code(0)
    old = read_json(c.store() / "lifecycle.json")
    (root / FEED).unlink()
    bad = c.commit(root, "feed missing")
    r = c.call("outdated", "--json", cwd=project)
    doc = r.error("outdated", "fetch_failed")
    assert doc["result"]["modules"] == []
    assert doc["status"]["commit"] == good and doc["status"]["fetched"] == old["fetched"] and doc["status"]["fetch_error"]
    assert r.err.index(bad) < r.err.index(pin)
