"""S + M: effective lifecycle snapshot across real check/lock/status/build-lib."""
from __future__ import annotations

import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from .fixtures import OLD_TOOLCHAIN, OP, OTHER, V0, consumer, differential, differential_project, document, from_index, head, library, notice, operation, pin_index, read_manifest, removed
from .harness import Context, case, clone, project_bytes, put_json, read_json, unchanged


def one(doc: dict[str, Any]) -> dict[str, Any]:
    modules = doc["result"]["modules"]
    assert len(modules) == 1, modules
    return modules[0]


def checked(c: Context, project: Path, *, command: str = "check", rc: int = 0, env=None) -> tuple[dict[str, Any], dict[str, Any]]:
    doc = c.call(command, "--json", cwd=project, env=env).code(rc).envelope(command)
    return doc, one(doc)


def status(c: Context, project: Path, rc: int, *, env=None) -> tuple[dict[str, Any], dict[str, Any]]:
    doc = c.call("status", "--json", cwd=project, env=env).code(rc).envelope("status")
    return doc, one(doc)


def set_pin(c: Context, project: Path, pin: str) -> None:
    manifest = read_manifest(project)
    c.manifest(pin, manifest.get("modules", {}), policy=manifest["policy"]["proof"], project=project)


def retraction(n: dict[str, Any]) -> dict[str, Any]:
    return {"reason": n["reason"], "replacement": n["replacement"]}


def expected_retraction(detail: dict[str, Any]) -> str:
    replacement = ("no replacement" if detail["replacement"] is None else f"replacement {detail['replacement']}")
    return f"retracted ({detail['reason']}); {replacement}"


def lock_receipt(value: Any) -> dict[str, Any]:
    if isinstance(value, dict):
        if "verification_profile" in value and "digests" in value and "request" in value:
            return value
        for v in value.values():
            try:
                return lock_receipt(v)
            except LookupError:
                pass
    elif isinstance(value, list):
        for v in value:
            try:
                return lock_receipt(v)
            except LookupError:
                pass
    raise LookupError("no receipt in lock")


@case("status.fetched-required", "L6 S1 S2 S5 M1 M3", "valid lock + newer head retraction: proof stays PROVEN, status/lock refused, build-lib refuses under required", setup="proof")
def fetched_required(c: Context) -> None:
    root, pin = library(c)
    project = consumer(c, pin, shape="abi")
    initial, m = checked(c, project, command="lock")
    assert m["verdict"] == "proven" and initial["status"] == {"commit": pin, "fetched": None, "fetch_error": None}
    before = project_bytes(project)
    n = notice(reason="withdrawn in new release")
    # M1 newer source: valid feed, incompatible index/toolchain and invalid code root.
    (root / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
    (root / "Fvdep/Registry.lean").unlink()
    put_json(root / "index.json", {"schema": 3})
    commit = head(c, root, document([operation(), operation(V0, OTHER)], notices=[n], toolchain=OLD_TOOLCHAIN))
    c.call("fetch").code(0).stdout(f"Fetched library status at {commit}")
    rec = read_json(c.store() / "lifecycle.json")
    snap = {"commit": commit, "fetched": rec["fetched"], "fetch_error": None}
    env, log = c.bwrap_log()
    doc, m = status(c, project, 1, env=env)
    assert not m["delivered"] and m["reason"] == {"code": "retracted", "detail": expected_retraction(n)}
    assert doc["status"] == snap and not log.exists()
    c.call("status", cwd=project).code(1).stdout(f"NOT DELIVERED {OP}@{V0}: {expected_retraction(n)}", f"Status as of {rec['fetched']} ({commit})")
    r, m = checked(c, project, rc=1)
    assert m["verdict"] == "proven" and m["retracted"] == retraction(n) and not m["policy_met"]
    assert r["status"] == snap and m["receipt"]["library"] == pin
    unchanged(project, before)
    d, m = checked(c, project, command="lock", rc=1)
    assert m["verdict"] == "proven" and not m["policy_met"] and d["result"]["wrote"] == []
    unchanged(project, before)
    c.call("check", cwd=project).code(1).stdout(f"PROVEN {OP}@{V0} Impl.encode", f"  not delivered: {expected_retraction(n)}")
    out = c.path("build-out")
    c.call("build-lib", OP, "--out", out, cwd=project, env=env).code(1).stdout(f"NOT BUILT {OP}@{V0}:", expected_retraction(n))
    assert not out.exists() and not log.exists()
    unchanged(project, before)
    # A head rollback cannot make an observed notice disappear.
    c.git(root, "reset", "--hard", pin)
    c.call("fetch").code(0)
    _, m = status(c, project, 1, env=env)
    assert m["reason"]["code"] == "retracted" and not m["delivered"]
    assert not log.exists()


@case("status.pin-development", "S1 S2 S5 M3 P1", "pinned notice (never fetched) with development receipt: status 0 not delivered, ABI build refusal", setup="proof")
def pinned_development(c: Context) -> None:
    root, _ = library(c)
    index = read_json(root / "index.json")
    n = notice(reason="pin retraction")
    index["notices"] = [n]
    pin = pin_index(c, root, index)
    project = consumer(c, pin, shape="abi", policy="development")
    d, m = checked(c, project, command="lock")
    assert m["verdict"] == "proven" and m["policy_met"] and m["retracted"] == retraction(n)
    assert d["status"] == {"commit": pin, "fetched": None, "fetch_error": None}
    before = project_bytes(project)
    env, log = c.bwrap_log()
    d, m = status(c, project, 0, env=env)
    assert not m["delivered"] and m["reason"]["code"] == "retracted"
    assert d["status"] == {"commit": pin, "fetched": None, "fetch_error": None}
    out = c.path("clib-out")
    c.call("--project", project, "build-lib", OP, "--out", out, env=env).code(1).stdout(f"NOT BUILT {OP}@{V0}:", expected_retraction(n))
    c.call("build-lib", OP, "--project", project, "--out", out, env=env).code(1).stdout(f"NOT BUILT {OP}@{V0}:", expected_retraction(n))
    assert not out.exists() and not log.exists()
    unchanged(project, before)


@case("status.fetched-development", "S1 S2 S5 M3", "fetched notice under development: status and fresh lock accepted but not delivered", setup="proof")
def fetched_development(c: Context) -> None:
    root, pin = library(c)
    project = consumer(c, pin, policy="development")
    checked(c, project, command="lock")
    n = notice(reason="new retraction")
    commit = head(c, root, document(notices=[n]))
    c.call("fetch").code(0)
    d, m = status(c, project, 0)
    assert not m["delivered"] and m["reason"] == {"code": "retracted", "detail": expected_retraction(n)}
    assert d["status"]["commit"] == commit
    d, m = checked(c, project, command="lock")
    assert m["verdict"] == "proven" and m["policy_met"] and m["retracted"] == retraction(n)
    assert d["result"]["wrote"] == ["fvdep.lock"]


@case("status.reason-precedence", "S1 S3 S5 M3", "no-entry, older profile, changed proof and manifest/lock disagreement each outrank retraction without a build", setup="proof")
def reason_order(c: Context) -> None:
    root, pin = library(c)
    project = consumer(c, pin)
    checked(c, project, command="lock")
    old = project_bytes(project)
    assert old[0] is not None and old[1] is not None
    manifest, lock = project / "fvdep.toml", project / "fvdep.lock"
    head(c, root, document(notices=[notice()]))
    c.call("fetch").code(0)
    env, log = c.bwrap_log()
    lock.unlink()
    _, m = status(c, project, 1, env=env)
    assert m["reason"]["detail"] == "no lock entry"
    lock.write_bytes(old[1])
    value = read_json(lock)
    receipt = lock_receipt(value)
    receipt["verification_profile"] = "fvdep/verification/0"
    put_json(lock, value)
    _, m = status(c, project, 1, env=env)
    assert m["reason"]["code"] == "stale_receipt" and m["reason"]["detail"] == "the proof was checked under an older verification profile"
    lock.write_bytes(old[1])
    proof = project / "Proof.lean"
    original = proof.read_bytes()
    proof.write_bytes(original + b"\n-- changed proof source\n")
    _, m = status(c, project, 1, env=env)
    assert m["reason"]["code"] == "stale_receipt" and "the proof sources" in m["reason"]["detail"]
    proof.write_bytes(original)
    manifest.write_bytes(old[0].replace(b'version = "1.0.0"', b'version = "1.1.0"'))
    d, m = status(c, project, 1, env=env)
    assert d["result"]["disagreement"] is not None and not m["delivered"] and "disagree" in m["reason"]["detail"]
    manifest.write_bytes(old[0])
    assert not log.exists()
    unchanged(project, old)


@case("status.test-evidence-before-retraction", "S1 S5 M3", "differential receipt stays test evidence only even when lifecycle retracts it", setup="proof")
def evidence_before(c: Context) -> None:
    root, pin = library(c)
    project = differential_project(c, pin)
    _, m = checked(c, project, command="lock")
    assert m["verdict"] == "matched"
    head(c, root, document(notices=[notice()]))
    c.call("fetch").code(0)
    env, log = c.bwrap_log()
    _, m = status(c, project, 0, env=env)
    assert m["reason"]["detail"] == "test evidence only" and not m["delivered"]
    assert not log.exists()


@case("status.pin-notice-not-durable", "S1 S4 S5 M3", "unfetched notice from a pinned commit is not durable after manual clean pin edit", setup="proof")
def pin_scope(c: Context) -> None:
    root, clean = library(c)
    index = read_json(root / "index.json")
    n = notice(reason="only the selected pin carries this notice")
    index["notices"] = [n]
    pin = pin_index(c, root, index)
    project = differential_project(c, pin)
    d, m = checked(c, project)
    assert m["verdict"] == "matched" and m["retracted"] == retraction(n) and d["status"]["fetched"] is None
    set_pin(c, project, clean)
    d, m = checked(c, project)
    assert m["verdict"] == "matched" and m["retracted"] is None
    assert d["status"] == {"commit": clean, "fetched": None, "fetch_error": None}
    assert not list(c.cache.rglob("lifecycle.json"))


@case("status.record-damaged", "L3 S1 S2 S3 S5", "damaged lifecycle preflight outranks missing source and disagreement for all judging commands")
def damaged(c: Context) -> None:
    _, pin = library(c)
    project = c.manifest(pin, {})
    c.call("lock", "--json", cwd=project).code(0)
    c.manifest(pin, {OP: {"version": V0, "shape": "fn", "impl_modules": ["Missing"], "proof_modules": ["Proof"],
                        "impl": "Missing.encode", "proof": "Proof.encode_eq"}}, project=project)
    c.call("fetch").code(0)
    path = c.store() / "lifecycle.json"
    path.write_bytes(b"{}\n")
    before = project_bytes(project)
    env, log = c.bwrap_log()
    for command in ("status", "check", "lock"):
        d = c.call(command, "--json", cwd=project, env=env).stderr("is damaged:").error(command, "io")
        assert d["result"]["modules"] == [] and d["status"]["commit"] is None
    assert not log.exists() and path.read_bytes() == b"{}\n"
    unchanged(project, before)


@case("status.snapshot-once", "S1 S2 S5", "fetch completed during a running check cannot alter that check's earlier status snapshot", setup="proof")
def snapshot_once(c: Context) -> None:
    root, pin = library(c)
    project = consumer(c, pin)
    c.call("fetch").code(0)
    before = read_json(c.store() / "lifecycle.json")
    env, log = c.bwrap_log()
    with ThreadPoolExecutor(max_workers=1) as pool:
        run = pool.submit(c.call, "check", "--json", cwd=project, env=env)
        deadline = time.monotonic() + 120
        while not log.exists() and not run.done() and time.monotonic() < deadline:
            time.sleep(0.05)
        assert log.exists(), "check did not begin its first build step"
        commit = head(c, root, document(notices=[notice()]))
        c.call("fetch").code(0).stdout(f"Fetched library status at {commit}")
        result = run.result().code(0).envelope("check")
    assert result["status"] == {"commit": pin, "fetched": before["fetched"], "fetch_error": None}
    assert one(result)["verdict"] == "proven" and one(result)["retracted"] is None
    assert read_json(c.store() / "lifecycle.json")["commit"] == commit


@case("status.schema3-pin-refused", "M1 S1 U1", "same-toolchain code pin with unsupported index: check and upgrade schema refusal, no writes")
def schema3(c: Context) -> None:
    root, _ = library(c)
    put_json(root / "index.json", {"schema": 3})
    pin = c.commit(root, "unsupported index fixture")
    project = consumer(c, pin)
    before = project_bytes(project)
    c.call("check", "--json", cwd=project).error("check", "schema")
    c.call("upgrade", OP, "--to", V0, "--json", cwd=project).error("upgrade", "schema")
    unchanged(project, before)


@case("status.simulated-toolchain-migration", "B3 B5 B7 M2 U5", "fake old toolchain pin refused; edited pin reports removed operation; profile history remains visible")
def migrated(c: Context) -> None:
    root, _ = library(c)
    index = read_json(root / "index.json")
    current = index["toolchain"]
    index["toolchain"] = OLD_TOOLCHAIN
    (root / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
    old = pin_index(c, root, index)
    id, profile = "semver.compare", "npm:semver@7.7.3"
    project = c.manifest(old, {id: differential()}, policy="development")
    before = project_bytes(project)
    c.call("check", "--json", cwd=project).stderr(f"Library commit {old} uses Lean").error("check", "toolchain")
    c.call("upgrade", id, "--to", V0, "--json", cwd=project).stderr(f"Library commit {old} uses Lean").error("upgrade", "toolchain")
    unchanged(project, before)
    newer = clone(index)
    op, prof = from_index(newer, id), from_index(newer, profile, kind="profiles")
    # B6: every profile over the removed contract leaves with it, however many the library lists.
    gone = [p for p in newer["profiles"] if any(o["contract"] == f"{id}@{V0}" for o in p["operations"])]
    assert prof in gone
    newer["operations"].remove(op)
    newer["profiles"] = [p for p in newer["profiles"] if p not in gone]
    newer["removed"] = [removed(op, old, OLD_TOOLCHAIN), *(removed(p, old, OLD_TOOLCHAIN, kind="profile") for p in gone)]
    newer["notices"] = [notice(id=id, reason="failed simulated migration"),
                        *(notice(p["version"], id=p["id"], reason="dependent contract removed") for p in gone)]
    newer["toolchain"] = current
    (root / "lean-toolchain").write_text(current + "\n")
    new = pin_index(c, root, newer)
    c.call("index", "history", root, dev=True).code(0)
    set_pin(c, project, new)
    c.call("check", "--json", cwd=project).code(2).stderr(f"{id}@{V0}", "was removed").envelope("check")
    c.call("show", f"{id}@{V0}", cwd=project).code(0).stdout(op["digest"], old, "failed simulated migration")
    for row in gone:
        c.call("show", f"{row['id']}@{row['version']}", cwd=project).code(0).stdout(
            row["digest"], old, "dependent contract removed")
    c.call("outdated", cwd=project).code(0).stdout(f"{id}  {V0}  no unretracted version", "failed simulated migration")
