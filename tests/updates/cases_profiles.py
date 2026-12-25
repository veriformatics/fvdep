"""B — profile identities, history and show surfaces."""
from __future__ import annotations

from collections.abc import Callable
from typing import Any

from .fixtures import FEED, OLD_TOOLCHAIN, OP, PROFILE, V0, append_notice_source, before_promotion, from_index, library, notice, pin_index, projection, removed, removed_source
from .harness import ROOT, Context, canon, case, clone, put_json, read_json


def base_index() -> dict[str, Any]:
    return read_json(ROOT / "index.json")


def profile_notice() -> dict[str, Any]:
    return notice(id=PROFILE, reason="profile superseded", replacement="1.1.0")


def retirement(index: dict[str, Any], commit: str, *, profile: str = PROFILE, version: str = V0) -> dict[str, Any]:
    entry = from_index(index, profile, version, kind="profiles")
    index["profiles"].remove(entry)
    row = removed(entry, commit, index["toolchain"], kind="profile")
    index["removed"].append(row)
    index["notices"].append(notice(version, id=profile, reason="profile removed at migration"))
    return row


def relist(index: dict[str, Any]) -> None:
    """PROFILE's entry back at its own place in the library's order."""
    listed = base_index()
    entry = from_index(listed, PROFILE, kind="profiles")
    index["profiles"].insert(listed["profiles"].index(entry), entry)


def decode(c: Context, value: dict[str, Any]):
    path = c.path("index.json")
    put_json(path, value)
    return c.call("index", "decode", path, dev=True)


@case("profile.schema2-notice", "B1 B2 B4", "schema 2 permits notices for both profile areas and cross-area replacement")
def schema_notice(c: Context) -> None:
    value = base_index()
    value["notices"] = [profile_notice(), notice("1.1.0", id=PROFILE, replacement=V0)]
    assert decode(c, value).code(0).out.encode() == canon(value)


@case("profile.schema2-removed", "B1 B2 B3 B4", "schema 2 profile removal + operation removal retain typed ids and digests")
def schema_removed(c: Context) -> None:
    value = base_index()
    retirement(value, "a" * 40)
    # A fictitious earlier version removed from the index; this case exercises layout, not history.
    value["removed"].append({"id": "pkg.test", "version": V0, "kind": "operation", "digest": "b" * 64,
                             "last_commit": "c" * 40, "toolchain": OLD_TOOLCHAIN})
    value["notices"].append(notice(id="pkg.test"))
    value["notices"][0]["replacement"] = "1.1.0"
    assert decode(c, value).code(0).out.encode() == canon(value)


@case("profile.schema1-operation-only", "B4", "pre-U11 schema 1 still accepts operation-only shape, rejects profile notice")
def schema1(c: Context) -> None:
    value = base_index()
    value.pop("profiles")
    value["schema"] = 1
    assert decode(c, value).code(0).out.encode() == canon(value)
    value["notices"] = [profile_notice()]
    decode(c, value).code(1).stdout("refused:", "notices")


def bad_profile_doc(name: str, change: Callable[[dict[str, Any]], None], anchor: str, *, removal: bool = False) -> None:
    @case(f"profile.schema-{name}", "B1 B2 B3 B4", f"schema 2 refuses {name} at {anchor}")
    def run(c: Context) -> None:
        value = base_index()
        if removal:
            retirement(value, "a" * 40)
        else:
            value["notices"] = [profile_notice()]
        change(value)
        decode(c, value).code(1).stdout("refused:", anchor)


bad_profile_doc("notice-unlisted", lambda d: d["notices"][0].update(version="9.0.0"), "/notices/0")
bad_profile_doc("notice-replacement-absent", lambda d: d["notices"][0].update(replacement="9.0.0"), "/notices/0")
bad_profile_doc("notice-replacement-self", lambda d: d["notices"][0].update(replacement=V0), "/notices/0")
bad_profile_doc("removed-wrong-kind", lambda d: d["removed"][0].update(kind="operation"), "/removed/0", removal=True)
bad_profile_doc("removed-bad-digest", lambda d: d["removed"][0].update(digest="a" * 63), "/removed/0", removal=True)
bad_profile_doc("removed-bad-commit", lambda d: d["removed"][0].update(last_commit="A" * 40), "/removed/0", removal=True)
bad_profile_doc("removed-toolchain-empty", lambda d: d["removed"][0].update(toolchain=""), "/removed/0", removal=True)
bad_profile_doc("removed-without-notice", lambda d: d.update(notices=[]), "/removed/0", removal=True)
bad_profile_doc("removed-duplicate", lambda d: d["removed"].append(clone(d["removed"][0])), "/removed", removal=True)
bad_profile_doc("removed-historical-listed", relist, "/removed/0", removal=True)


@case("profile.index-notices", "A2 B1 B2 B4", "index reads actual profile notices, retains registry order and preview replacement", setup="index")
def index_notices(c: Context) -> None:
    root, _ = library(c)
    ns = [profile_notice(), notice("1.1.0", id=PROFILE, reason="preview retired", replacement=V0)]
    append_notice_source(root, ns)
    c.call("index", cwd=root).code(0)
    index = read_json(root / "index.json")
    assert index["notices"] == ns
    assert read_json(root / FEED) == projection(index)


@case("profile.index-removed", "A2 B1 B2 B3 B4", "index reads actual removed profile record and notice; feed drops digest", setup="index")
def index_removed(c: Context) -> None:
    root, pin = library(c)
    row = {"id": PROFILE, "version": "0.9.0", "kind": "profile", "digest": "a" * 64,
           "last_commit": pin, "toolchain": OLD_TOOLCHAIN}
    ns = [notice("0.9.0", id=PROFILE, replacement=V0)]
    append_notice_source(root, ns)
    removed_source(root, [row])
    c.call("index", cwd=root).code(0)
    index = read_json(root / "index.json")
    assert index["removed"] == [row] and index["notices"] == ns
    assert read_json(root / FEED) == projection(index)


@case("profile.index-dependent", "B6", "registry cannot keep profile depending on an unlisted removed contract", setup="index")
def dependent(c: Context) -> None:
    root, pin = library(c)
    row = from_index(read_json(root / "index.json"), OP)
    reg = "Fvdep.Registry.Base64.Encode.V1_0_0"
    preg = "FvdepProofs.Registry.Base64.Encode.V1_0_0"
    registry = root / "Fvdep/Registry.lean"
    text = registry.read_text()
    assert f"import {reg}\n" in text and f"{reg}.entry," in text
    registry.write_text(text.replace(f"import {reg}\n", "").replace(f"{reg}.entry,", ""))
    (root / (reg.replace(".", "/") + ".lean")).unlink()
    (root / (preg.replace(".", "/") + ".lean")).unlink()
    proof_root = root / "FvdepProofs.lean"
    proof_root.write_text(proof_root.read_text().replace(f"import {preg}\n", ""))
    removed_source(root, [removed(row, pin, OLD_TOOLCHAIN)])
    append_notice_source(root, [notice()])
    c.call("index", cwd=root).code(2).stderr(OP)


@case("profile.show-notices", "B2 B7", "show both active profile areas: notices after each not-covered line, registry order")
def show_notices(c: Context) -> None:
    root, _ = library(c)
    index = before_promotion(read_json(root / "index.json"))
    index["notices"] = [notice(id=PROFILE, reason="first profile notice", replacement="1.1.0"),
                        notice(id=PROFILE, reason="second profile notice"),
                        notice("1.1.0", id=PROFILE, reason="preview notice")]
    pin = pin_index(c, root, index)
    project = c.manifest(pin, {})
    env, log = c.bwrap_log()
    r = c.call("show", PROFILE, cwd=project, env=env).code(0)
    a = r.out.index("retracted (first profile notice); replacement 1.1.0")
    b = r.out.index("retracted (second profile notice); no replacement")
    z = r.out.index("retracted (preview notice); no replacement")
    assert 0 <= r.out.index("not covered") < a < b < z
    assert "not covered" in r.out[b:z], "preview notice preceded its scope"
    assert not log.exists(), "profile show ran a build"
    c.call("list", "--previews", cwd=project, env=env).code(0).stdout(f"{PROFILE}@{V0}  published", f"{PROFILE}@1.1.0  preview")


@case("profile.show-removed", "B3 B7", "explicit retired profile entry prints its historical record + notices without export")
def show_removed(c: Context) -> None:
    root, old = library(c)
    index = read_json(root / "index.json")
    row = retirement(index, old)
    pin = pin_index(c, root, index)
    project = c.manifest(pin, {})
    env, log = c.bwrap_log()
    c.call("show", f"{PROFILE}@{V0}", cwd=project, env=env).code(0).stdout(row["digest"], row["toolchain"], old,
                                                                      "retracted (profile removed at migration); no replacement")
    assert not log.exists()


@case("profile.show-removed-latest", "B7", "bare profile with every version removed selects numeric latest record, not earlier")
def bare_removed(c: Context) -> None:
    root, old = library(c)
    index = before_promotion(read_json(root / "index.json"))
    older = retirement(index, old)
    latest = retirement(index, old, version="1.1.0")
    pin = pin_index(c, root, index)
    pro = c.manifest(pin, {})
    r = c.call("show", PROFILE, cwd=pro).code(0).stdout(latest["digest"], old,
                                                      "retracted (profile removed at migration); no replacement")
    assert older["digest"] not in r.out


def history_fixture(c: Context) -> tuple[Any, str, dict[str, Any], dict[str, Any]]:
    # Fake old toolchain; only metadata and history are tested, never replayed with a fake compiler.
    root = c.path("history")
    c.init_git(root)
    old = base_index()
    current = old["toolchain"]
    old["toolchain"] = OLD_TOOLCHAIN
    put_json(root / "index.json", old)
    commit = c.commit(root, "simulated earlier toolchain")
    now = clone(old)
    row = retirement(now, commit)
    now["toolchain"] = current
    return root, commit, now, row


@case("history.profile-migration", "B5 M2", "profile removal with exact prior digest, commit, toolchain and notice on toolchain change")
def migration(c: Context) -> None:
    root, _, now, _ = history_fixture(c)
    put_json(root / "index.json", now)
    c.call("index", "history", root, dev=True).code(0)
    c.commit(root, "retired profile at bump")
    c.call("index", "history", root, dev=True).code(0)
    c.commit(root, "unrelated later commit")
    c.call("index", "history", root, dev=True).code(0)


for kind in ("same-toolchain", "last-commit", "old-toolchain", "digest", "notice-prefix", "record-prefix", "no-witness"):
    def history_case(name: str) -> None:
        @case(f"history.profile-{name}", "B5 M2", f"history rejects profile removal with {name}")
        def run(c: Context) -> None:
            root, old, now, row = history_fixture(c)
            label = f"history: {old}: "
            if name == "same-toolchain":
                now["toolchain"] = OLD_TOOLCHAIN
                wanted = label + f"published profile {PROFILE}@{V0} was removed without a toolchain change"
            elif name == "last-commit":
                row["last_commit"] = "d" * 40
                wanted = label + f"published profile {PROFILE}@{V0}: the removal names lastCommit {row['last_commit']}, expected {old}"
            elif name == "old-toolchain":
                row["toolchain"] = "unrelated toolchain"
                wanted = label + f"published profile {PROFILE}@{V0}: the removal names toolchain {row['toolchain']}, expected {OLD_TOOLCHAIN}"
            elif name == "digest":
                row["digest"] = "a" * 64
                wanted = f"profile {PROFILE}@{V0}"
            elif name in {"notice-prefix", "record-prefix"}:
                put_json(root / "index.json", now)
                c.commit(root, "retired profile at bump")
                if name == "notice-prefix":
                    now["notices"][0]["reason"] = "changed historical reason"
                    wanted = "notice"
                else:
                    row["last_commit"] = "d" * 40
                    wanted = "removed"
            else:
                # Ensure an actual first parent exists for B5's no-witness diagnostic.
                c.commit(root, "second old-toolchain baseline")
                row["version"] = "9.9.9"
                now["notices"][0]["version"] = "9.9.9"
                relist(now)
                wanted = label + f"profile {PROFILE}@9.9.9: the removal names no listed entry"
            put_json(root / "index.json", now)
            r = c.call("index", "history", root, dev=True).code(1)
            assert "does not decode" not in (r.out + r.err), "valid amended schema must reach history rule"
            assert wanted in (r.out + r.err), (wanted, r.out, r.err)
        
    history_case(kind)
