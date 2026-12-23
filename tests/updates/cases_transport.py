"""T — proof_for manifest, no-build descriptors and real transported proofs."""
from __future__ import annotations

from collections.abc import Callable
from pathlib import Path
from typing import Any

from .fixtures import FEED, OP, V0, consumer, differential, library, proof_entry, proof_registry, read_manifest, set_version
from .harness import Context, case, project_bytes, put_json, read_json, unchanged
from .cases_status import checked, status


for name, value in (("equal", V0), ("malformed", "01.0.0"), ("wrong-type", 1), ("differential", "1.1.0")):
    def invalid_key(label: str, proof_for: Any) -> None:
        @case(f"transport.manifest-{label}", "T1 T10", f"invalid proof_for ({label}) is schema refusal before source capture")
        def run(c: Context) -> None:
            _, pin = library(c)
            entry = differential() if label == "differential" else proof_entry()
            entry["proof_for"] = proof_for
            pro = c.manifest(pin, {OP: entry})
            before = project_bytes(pro)
            env, log = c.bwrap_log()
            res = c.call("check", "--json", cwd=pro, env=env)
            r = res.error("check", "schema")
            assert "proof_for" in r["error"]["detail"]
            if label == "equal":
                # contract U11 T1 (amended prospectively at U11 close-2, consultant-29's ruling): U3 T3's
                # rule (g) = the selected file + the key path + the kind, on stderr + in the envelope
                detail = f'{pro.resolve()}/fvdep.toml: modules."{OP}".proof_for equals_version'
                assert r["error"]["detail"] == detail, r["error"]
                assert res.err == f"infra schema: {detail}\n", res.err
            assert not log.exists()
            unchanged(pro, before)
    invalid_key(name, value)


def descriptor_failure(name: str, version: str, original: str,
                       change: Callable[[Context, Path], str | None], message: Callable[[str], str]) -> None:
    @case(f"transport.descriptor-{name}", "T2 T3 T4 T10", f"{name} descriptor refusal before barrier or any build", setup="variants-light")
    def run(c: Context) -> None:
        root, pin = library(c, versions=True)
        changed = change(c, root)
        pin = changed or pin
        project = consumer(c, pin, version=version, proof_for=original, original=V0)
        before = project_bytes(project)
        env, log = c.bwrap_log()
        expected = message(pin)
        for cmd in ("check", "lock"):
            result = c.call(cmd, "--json", cwd=project, env=env).error(cmd, "schema")
            assert expected in result["error"]["detail"], result["error"]
        assert not log.exists(), "descriptor failure reached build"
        unchanged(project, before)


def no_change(c: Context, root: Path) -> None:
    pass


def no_feed(c: Context, root: Path) -> str:
    (root / FEED).unlink()
    return c.commit(root, "legacy pin no lifecycle")


def incoherent(c: Context, root: Path) -> str:
    d = read_json(root / FEED)
    edge = next(o for o in d["operations"] if o["id"] == OP and o["version"] == "1.1.0")
    edge["compat"]["status"] = "open"
    put_json(root / FEED, d)
    return c.commit(root, "incoherent companion fixture")


def missing_helper(c: Context, root: Path) -> str:
    name = proof_registry("1.1.0") + ".Helper"
    (root / (name.replace(".", "/") + ".lean")).unlink()
    return c.commit(root, "proof dependency omitted")


descriptor_failure("origin-unlisted", "1.1.0", "9.0.0", no_change,
                   lambda pin: f"{OP}@9.0.0 is no operation of library commit {pin}")
descriptor_failure("feed-absent", "1.1.0", V0, no_feed,
                   lambda pin: f"library commit {pin} holds no lifecycle-v1.json: proof_for needs it")
descriptor_failure("incoherent", "1.1.0", V0, incoherent,
                   lambda pin: f"library commit {pin}'s lifecycle-v1.json disagrees with its index.json")
descriptor_failure("no-chain", "2.0.0", V0, no_change,
                   lambda pin: f"{OP}: {V0} and 2.0.0 share no compat chain in library commit {pin}")
descriptor_failure("missing-locator", "1.6.0", V0, no_change,
                   lambda pin: f"{OP}@1.6.0's compat has no usable theorem in library commit {pin}")
descriptor_failure("quoted-locator", "1.5.0", V0, no_change,
                   lambda pin: f"{OP}@1.5.0's compat has no usable theorem in library commit {pin}")
descriptor_failure("missing-proof-import", "1.1.0", V0, missing_helper,
                   lambda pin: f"library commit {pin} lacks {proof_registry('1.1.0')}.Helper")


@case("transport.branch-proof", "T2 T3 T4 T5 T6 T8 T10", "real branch-to-branch proof; original names, no-build status, module set order and descriptor staleness", setup="variants")
def branch(c: Context) -> None:
    root, pin = library(c, versions=True)
    project = consumer(c, pin, version="1.2.0", proof_for="1.1.0")
    manifest = read_manifest(project)
    request = manifest["modules"][OP]
    # Lean 4.35 refuses the module name `Aux` (a reserved file name on some systems): `Extra` keeps
    # the case's intent (a second proof module sorting before `Proof`).
    (project / "Extra.lean").write_text("import Init\n")
    request["proof_modules"] = ["Proof", "Extra"]
    c.manifest(pin, manifest["modules"], project=project)
    d, m = checked(c, project, command="lock")
    receipt = m["receipt"]
    assert m["verdict"] == "proven" and m["policy_met"]
    assert receipt["request"]["proof"] == "Proof.encode_eq" and receipt["request"]["impl"] == "Impl.encode"
    assert receipt["request"]["version"] == "1.2.0" and d["result"]["wrote"] == ["fvdep.lock"]
    source_digest = receipt["digests"]["proof_sources"]
    assert len(source_digest) == 64
    env, log = c.bwrap_log()
    _, m = status(c, project, 0, env=env)
    assert m["delivered"] and not log.exists()
    # T4/T5 depend on the set alone, not the order of its spelling in TOML.
    request["proof_modules"] = ["Extra", "Proof"]
    c.manifest(pin, manifest["modules"], project=project)
    _, m = status(c, project, 0, env=env)
    assert m["delivered"] and not log.exists()
    set_version(c, project, version="1.2.0", proof_for=V0)
    _, m = status(c, project, 1, env=env)
    assert m["reason"] == {"code": "stale_receipt", "detail": "lock entry is stale (the proof sources)"}
    assert not log.exists()
    set_version(c, project, version="1.2.0", proof_for="1.1.0")
    # The selected proof-registry helper's bytes are a receipt input even though the equality stays the same.
    helper = root / ((proof_registry("1.1.0") + ".Helper").replace(".", "/") + ".lean")
    helper.write_bytes(helper.read_bytes() + b"\n-- changed dependency bytes\n")
    new_pin = c.commit(root, "proof-only source update")
    set_version(c, project, version="1.2.0", proof_for="1.1.0", pin=new_pin)
    _, m = checked(c, project)
    assert m["verdict"] == "proven" and m["receipt"]["digests"]["proof_sources"] != source_digest
    for name in ("spec_closure", "impl_sources", "phase1_export"):
        assert m["receipt"]["digests"][name] == receipt["digests"][name], name


for version, form in (("1.3.0", "open"), ("1.4.0", "trusts")):
    def not_proven(v: str, label: str) -> None:
        @case(f"transport.explicit-{label}", "T3 T5 T6 T8", f"explicit proof_for over {label} edge is judged and refused, not accepted by metadata", setup="variants")
        def run(c: Context) -> None:
            _, pin = library(c, versions=True)
            project = consumer(c, pin, version=v, proof_for=V0)
            before = project_bytes(project)
            d, m = checked(c, project, rc=1)
            assert m["verdict"] == "not_proven" and not m["policy_met"] and m["receipt"] is None
            assert any(reason["code"] == "axiom" for reason in m["reasons"]), m["reasons"]
            assert d["result"]["wrote"] == []
            unchanged(project, before)
    not_proven(version, form)


@case("transport.abi-build", "T4 T5 T6 T7 T8 T10", "valid ABI transport locks, no-build status delivered, build-lib rebuilt phase1 equals receipt", setup="variants")
def abi_build(c: Context) -> None:
    _, pin = library(c, versions=True)
    project = consumer(c, pin, version="1.1.0", proof_for=V0, shape="abi")
    _, m = checked(c, project, command="lock")
    receipt = m["receipt"]
    assert m["verdict"] == "proven" and receipt["request"]["shape"] == "abi"
    before = project_bytes(project)
    env, log = c.bwrap_log()
    _, m = status(c, project, 0, env=env)
    assert m["delivered"] and not log.exists()
    dest = c.path("native")
    c.call("build-lib", OP, "--out", dest, cwd=project).code(0).stdout(f"for {OP}@1.1.0", "C-ABI delivery also trusts:")
    for name in ("fvdep_base64_encode.h", "libfvdep_base64_encode.so", "libfvdep_shim.so.1", "fvdep-build.json"):
        assert (dest / name).is_file(), name
    built = read_json(dest / "fvdep-build.json")
    assert built["module"] == OP and built["version"] == "1.1.0"
    unchanged(project, before)


@case("transport.generated-name", "T6 T8", "a consumer theorem under the generated proof's name fails phase 2's build, never a pass", setup="variants")
def taken_name(c: Context) -> None:
    _, pin = library(c, versions=True)
    project = consumer(c, pin, version="1.1.0", proof_for=V0)
    proof = project / "Proof.lean"
    proof.write_text(proof.read_text() + "\ntheorem FvdepTransport.proof : True := trivial\n")
    before = project_bytes(project)
    d, m = checked(c, project, rc=1)
    assert m["verdict"] == "not_proven" and m["receipt"] is None and d["result"]["wrote"] == []
    assert [reason["code"] for reason in m["reasons"]] == ["build_failed"], m["reasons"]
    unchanged(project, before)


@case("transport.descriptor-nonplain-name", "T3 T10", "transport rejects nonplain proof constant before barrier", setup="variants-light")
def nonplain(c: Context) -> None:
    _, pin = library(c, versions=True)
    project = consumer(c, pin, version="1.1.0", proof_for=V0)
    value = read_manifest(project)
    value["modules"][OP]["proof"] = "Proof.«encode eq»"
    c.manifest(pin, value["modules"], project=project)
    before = project_bytes(project)
    env, log = c.bwrap_log()
    doc = c.call("check", "--json", cwd=project, env=env).error("check", "schema")
    # Q9 (ruled at U11-F1): U3 T3's name grammar = P6's plain names, so the manifest refuses first;
    # T3's own stop is covered by lake test over a hand-built entry.
    assert f'modules."{OP}".proof bad_value' in doc["error"]["detail"], doc["error"]
    assert not log.exists()
    unchanged(project, before)


@case("transport.abi-incompatible-proof", "T5 T7 T8", "a function-shaped original proof cannot establish target ABI statement", setup="variants")
def wrong_abi(c: Context) -> None:
    _, pin = library(c, versions=True)
    project = consumer(c, pin, version="1.1.0", proof_for=V0, shape="fn")
    value = read_manifest(project)
    value["modules"][OP]["shape"] = "abi"
    c.manifest(pin, value["modules"], project=project)
    before = project_bytes(project)
    doc, m = checked(c, project, rc=1)
    assert m["verdict"] == "not_proven" and m["receipt"] is None and doc["result"]["wrote"] == []
    unchanged(project, before)


descriptor_failure("origin-before-feed", "1.1.0", "9.0.0", no_feed,
                   lambda pin: f"{OP}@9.0.0 is no operation of library commit {pin}")
descriptor_failure("coherence-before-chain", "2.0.0", V0, incoherent,
                   lambda pin: f"library commit {pin}'s lifecycle-v1.json disagrees with its index.json")
