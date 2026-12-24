"""U + P: target selection, fresh all-module judgment and pair commit."""
from __future__ import annotations

import fcntl
import shutil
from pathlib import Path
from typing import Any

from .fixtures import (OLD_TOOLCHAIN, OP, OTHER, V0, add_decode, consumer, differential, differential_project,
                       document, entry_digest, from_index, head, library, notice, operation, pin_index, projection,
                       read_manifest, removed)
from .harness import Context, case, executable, project_bytes, put_json, read_json, unchanged
from .cases_status import checked, status


def upgrade(c: Context, project: Path, *args: str, rc: int = 0, env=None) -> dict[str, Any]:
    result = c.call("upgrade", OP, *args, "--json", cwd=project, env=env).code(rc).envelope("upgrade")
    assert set(result["result"]) == {"modules", "library", "wrote"}, result
    return result


def wrote(result: dict[str, Any], files: list[str], movement: dict[str, str] | None = None) -> None:
    assert result["result"]["wrote"] == files and result["result"]["library"] == movement, result["result"]


def assert_manifest(project: Path, pin: str, version: str, proof_for: str | None) -> None:
    value = read_manifest(project)
    assert value["library"]["commit"] == pin
    row = value["modules"][OP]
    assert row["version"] == version and row.get("proof_for") == proof_for, row
    if proof_for is not None:
        text = (project / "fvdep.toml").read_text().splitlines()
        prove = next(i for i, v in enumerate(text) if v.startswith("proof = ") and "Proof.encode_eq" in v)
        assert text[prove + 1] == f'proof_for = "{proof_for}"', text


@case("upgrade.absent-module", "U1 U2 U3 U4", "target id must be a manifest module, before library read and writes")
def absent_module(c: Context) -> None:
    # No valid source needed: membership is before Q5.
    project = c.manifest("a" * 40, {})
    before = project_bytes(project)
    r = c.call("upgrade", OP, "--json", cwd=project).stderr(f"{OP} is not a module of fvdep.toml").error("upgrade", "usage")
    wrote(r, [])
    unchanged(project, before)
    assert not c.cache.exists()


@case("upgrade.busy", "U1 U2 P1", "guard is acquired before reading manifest/library; an existing writer exits busy")
def busy(c: Context) -> None:
    project = c.manifest("a" * 40, {})
    before = project_bytes(project)
    guard = project / ".fvdep-writer.lock"
    with guard.open("wb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        result = c.call("upgrade", OP, "--json", cwd=project).error("upgrade", "busy")
        wrote(result, [])
    assert not c.cache.exists() and guard.read_bytes() == b""
    unchanged(project, before)


@case("upgrade.explicit-pinned-offline", "T9 U1 U2 U3 U4", "explicit target in pin performs no refresh and works offline through real transport", setup="variants")
def pinned_offline(c: Context) -> None:
    root, pin = library(c, versions=True)
    project = consumer(c, pin)
    c.call("list", cwd=project).code(0)  # materialize the pin while reachable
    root.rename(c.path("offline"))
    before = (project / "Proof.lean").read_bytes()
    result = upgrade(c, project, "--to", "1.1.0")
    wrote(result, ["fvdep.lock", "fvdep.toml"])
    assert_manifest(project, pin, "1.1.0", V0)
    row = result["result"]["modules"][0]
    assert row["verdict"] == "proven" and row["receipt"]["library"] == pin
    assert result["status"] == {"commit": pin, "fetched": None, "fetch_error": None}
    assert not list(c.cache.rglob("lifecycle.json")) and (project / "Proof.lean").read_bytes() == before


@case("upgrade.default-pin-move", "T5 T6 T7 T9 U1 U2 U3 U4", "default picks numeric latest unretracted compat target; moves exactly refreshed pin and rechecks all modules", setup="variants")
def pin_move(c: Context) -> None:
    root, _ = library(c, versions=True)
    old = c.git(root, "rev-parse", "HEAD^")
    index = read_json(root / "index.json")
    index["notices"] = [notice("2.0.0", reason="highest major withdrawn")]
    new = pin_index(c, root, index)
    project = consumer(c, old, shape="abi", both=True)
    # An unrelated Lake dependency ref warns using the FINAL pin; it cannot decide a verdict.
    (project / "lakefile.lean").write_text(f'import Lake\nopen Lake DSL\npackage fixture\nrequire fvdep from git "fixture" @ "{old}"\n')
    # Q6 reads Lake's resolved pin (lake-manifest.json, contract U8 Q6), as Lake writes it beside the requirement.
    put_json(project / "lake-manifest.json", {"version": "1.1.0", "name": "fixture", "lakeDir": ".lake",
                                              "packagesDir": ".lake/packages",
                                              "packages": [{"url": "fixture", "type": "git", "subDir": None,
                                                            "scope": "", "rev": old, "name": "fvdep",
                                                            "manifestFile": "lake-manifest.json",
                                                            "inputRev": old, "inherited": False,
                                                            "configFile": "lakefile.lean"}]})
    original_impl = (project / "Impl.lean").read_bytes()
    original_proof = (project / "Proof.lean").read_bytes()
    r = c.call("upgrade", OP, "--json", cwd=project).code(0)
    result = r.envelope("upgrade")
    wrote(result, ["fvdep.lock", "fvdep.toml"], {"from": old, "to": new})
    assert_manifest(project, new, "1.10.0", V0)
    rows = result["result"]["modules"]
    assert {m["module"]: m["version"] for m in rows} == {OP: "1.10.0", OTHER: V0}
    assert all(m["verdict"] == "proven" and m["policy_met"] and m["receipt"]["library"] == new for m in rows)
    assert len({m["receipt"]["checked"] for m in rows}) == 1, "receipt times were not shared"
    assert result["status"]["commit"] == new
    assert f"fvdep checks {new}" in r.err, r.err[-1000:]
    assert (project / "Impl.lean").read_bytes() == original_impl and (project / "Proof.lean").read_bytes() == original_proof


@case("upgrade.original-pin-retraction", "S1 U1 U2 U3 U4", "original pin's retracted non-target remains a policy refusal after pin move", setup="variants")
def original_pin_notice(c: Context) -> None:
    root, latest = library(c, versions=True)
    base = c.git(root, "rev-parse", "HEAD^")
    c.git(root, "checkout", "--detach", base)
    index = read_json(root / "index.json")
    n = notice(id=OTHER, reason="original pin restriction")
    index["notices"] = [n]
    old = pin_index(c, root, index)
    # A pin is a commit main published (U5b L3): main = base, the noticed pin, then the latest tree again.
    latest = c.git(root, "commit-tree", f"{latest}^{{tree}}", "-p", old, "-m", "the latest tree over the noticed pin")
    c.git(root, "checkout", "main")
    c.git(root, "reset", "--hard", latest)
    project = consumer(c, old, shape="abi", both=True)
    before = project_bytes(project)
    result = upgrade(c, project, "--to", "1.1.0", rc=1)
    wrote(result, [])
    rows = {m["module"]: m for m in result["result"]["modules"]}
    assert rows[OP]["verdict"] == rows[OTHER]["verdict"] == "proven"
    assert rows[OTHER]["retracted"] == {"reason": n["reason"], "replacement": None} and not rows[OTHER]["policy_met"]
    unchanged(project, before)


@case("upgrade.final-pin-notice", "S1 U1 U2 U3 M3", "target listed in head feed but final pin's own notice still bars required policy", setup="variants")
def final_pin_notice(c: Context) -> None:
    root, _ = library(c, versions=True)
    old = c.git(root, "rev-parse", "HEAD^")
    index = read_json(root / "index.json")
    index["notices"] = [notice("1.1.0", reason="pin restriction")]
    # The companion omits the notice; S1 includes every notice from the final pin.
    put_json(root / "index.json", index)
    c.commit(root, "distinct pin notice fixture")
    project = consumer(c, old)
    before = project_bytes(project)
    d = upgrade(c, project, "--to", "1.1.0", rc=1)
    wrote(d, [])
    m = d["result"]["modules"][0]
    assert m["verdict"] == "proven" and m["retracted"] == {"reason": "pin restriction", "replacement": None}
    unchanged(project, before)


@case("upgrade.no-unretracted", "U1 U2 U4 M3", "default target absent after excluding retractions; no build or project writes")
def no_candidate(c: Context) -> None:
    root, pin = library(c)
    commit = head(c, root, document(notices=[notice()]))
    project = consumer(c, pin)
    before = project_bytes(project)
    env, log = c.bwrap_log()
    d = c.call("upgrade", OP, "--json", cwd=project, env=env).stderr(f"{OP} has no unretracted version at library commit {commit}").error("upgrade", "usage")
    wrote(d, [])
    assert not log.exists()
    unchanged(project, before)


@case("upgrade.explicit-unlisted", "U1 U2 U4", "explicit unlisted target names the refreshed commit; no build")
def unlisted(c: Context) -> None:
    root, pin = library(c)
    new = head(c, root, document())
    project = consumer(c, pin)
    before = project_bytes(project)
    env, log = c.bwrap_log()
    d = c.call("upgrade", OP, "--to", "9.9.9", "--json", cwd=project, env=env).stderr(f"{OP}@9.9.9 is no operation of library commit {new}").error("upgrade", "usage")
    wrote(d, [])
    assert not log.exists()
    unchanged(project, before)


@case("upgrade.head-index-disagreement", "U1 U2 U3 U4", "target exists in feed but not head index: schema stop, no build")
def disagree(c: Context) -> None:
    root, pin = library(c)
    new = head(c, root, document([operation(), operation("1.1.0", parent=V0)]))
    project = consumer(c, pin)
    before = project_bytes(project)
    env, log = c.bwrap_log()
    d = c.call("upgrade", OP, "--to", "1.1.0", "--json", cwd=project, env=env).stderr(f"library commit {new}'s lifecycle-v1.json disagrees with its index.json").error("upgrade", "schema")
    wrote(d, [])
    assert not log.exists()
    unchanged(project, before)


@case("upgrade.head-toolchain", "U1 U2 U5 M2", "new target moves to a foreign toolchain head only to refuse before building")
def head_toolchain(c: Context) -> None:
    root, pin = library(c)
    (root / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
    idx = read_json(root / "index.json")
    idx["toolchain"] = OLD_TOOLCHAIN
    put_json(root / "index.json", idx)
    new = head(c, root, document([operation(), operation("1.1.0")], toolchain=OLD_TOOLCHAIN))
    project = consumer(c, pin)
    before = project_bytes(project)
    d = c.call("upgrade", OP, "--to", "1.1.0", "--json", cwd=project).stderr(f"Library commit {new} uses Lean").error("upgrade", "toolchain")
    wrote(d, [])
    unchanged(project, before)


@case("upgrade.toolchain-migration", "U1 U2 U3 M2", "a pin on another toolchain moves to this toolchain's head in one command, over two ids whose pinned versions the head removed", setup="variants")
def toolchain_migration(c: Context) -> None:
    root, latest = library(c, versions=True)
    base = c.git(root, "rev-parse", "HEAD^")
    current = (root / "lean-toolchain").read_text()
    c.git(root, "checkout", "--detach", base)
    index = read_json(root / "index.json")
    gone = [from_index(index, OP), from_index(index, OTHER)]
    index["toolchain"] = OLD_TOOLCHAIN
    (root / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
    old = pin_index(c, root, index)
    # A pin is a commit main published (U5b L3): main = base, the old toolchain's pin, then the migration.
    new = c.git(root, "commit-tree", f"{latest}^{{tree}}", "-p", old, "-m", "the latest tree over the old pin")
    c.git(root, "checkout", "main")
    c.git(root, "reset", "--hard", new)
    assert (root / "lean-toolchain").read_text() == current
    add_decode(root, "1.1.0")
    index = read_json(root / "index.json")
    row = {**from_index(index, OTHER), "version": "1.1.0", "digest": entry_digest(root, "Fvdep.Registry.Base64.Decode.V1_1_0"), "compat": None}
    # The surviving `encode` version stands apart: every row whose edge reaches the removed one leaves with it.
    kept = {**from_index(index, OP, "1.1.0"), "compat": None}
    index["operations"] = [o for o in index["operations"] if o["id"] not in (OP, OTHER)] + [row, kept]
    index["operations"].sort(key=lambda o: o["id"])
    index["profiles"] = []
    index["removed"] = [removed(r, old, OLD_TOOLCHAIN) for r in sorted(gone, key=lambda r: r["id"])]
    index["notices"] = [notice(id=r["id"], reason="not proven on the new toolchain") for r in index["removed"]]
    new = pin_index(c, root, index)
    project = differential_project(c, old)
    c.manifest(old, {OP: differential(), OTHER: differential()}, policy="development", project=project)
    (project / "adapter.py").write_text('''import base64
import json
import sys
for line in sys.stdin:
    request = json.loads(line)
    value = request["args"][0]
    if request["op"] == "encode":
        reply = {"ok": base64.b64encode(bytes.fromhex(value)).decode("ascii")}
    else:
        try:
            data = base64.b64decode(value.encode("ascii"), validate=True)
            reply = {"ok": data.hex()} if base64.b64encode(data).decode("ascii") == value else {"err": "canonical"}
        except ValueError:
            reply = {"err": "alphabet"}
    print(json.dumps(reply))
''')
    before = project_bytes(project)
    c.call("check", "--json", cwd=project).stderr(f"Library commit {old} uses Lean").error("check", "toolchain")
    c.call("upgrade", OP, cwd=project).code(2).stderr(f"{OTHER}@{V0}", "was removed")
    unchanged(project, before)
    r = c.call("upgrade", OP, OTHER, cwd=project).code(0)
    move = f" (library commit {old[:12]} → {new[:12]})"
    r.stdout(f"Upgraded {OP} from {V0} to 1.1.0{move}\n", f"Upgraded {OTHER} from {V0} to 1.1.0{move}\n")
    manifest = read_manifest(project)
    assert manifest["library"]["commit"] == new, manifest
    assert {k: v["version"] for k, v in manifest["modules"].items()} == {OP: "1.1.0", OTHER: "1.1.0"}, manifest
    c.call("check", cwd=project).code(0)


@case("upgrade.several-ids", "U1 U2 U3 U4", "two ids in one command: the one already at its latest version stays, the pin does not move; --to takes one id", setup="variants")
def several_ids(c: Context) -> None:
    root, _ = library(c, versions=True)
    index = read_json(root / "index.json")
    index["notices"] = [notice("2.0.0", reason="highest major withdrawn")]
    pin = pin_index(c, root, index)
    project = consumer(c, pin, shape="abi", both=True)
    before = project_bytes(project)
    c.call("upgrade", OP, OTHER, "--to", "1.1.0", cwd=project).code(2).stderr("Usage: fvdep upgrade")
    unchanged(project, before)
    c.call("upgrade", OTHER, OP, cwd=project).code(0).stdout(
        f"Upgraded {OP} from {V0} to 1.10.0\n", f"{OTHER} is already at {V0}\n")
    assert_manifest(project, pin, "1.10.0", V0)
    assert read_manifest(project)["modules"][OTHER]["version"] == V0


@case("upgrade.refresh-required", "F3 U1 U2", "default upgrade cannot use cached lifecycle when refresh fails")
def refresh_required(c: Context) -> None:
    root, pin = library(c)
    project = consumer(c, pin)
    c.call("list", cwd=project).code(0)
    c.call("fetch").code(0)
    old = read_json(c.store() / "lifecycle.json")
    root.rename(c.path("offline"))
    before = project_bytes(project)
    d = c.call("upgrade", OP, "--json", cwd=project).stderr(f"Last successful fetch: {old['fetched']}.").error("upgrade", "fetch_failed")
    wrote(d, [])
    unchanged(project, before)


@case("upgrade.current-version", "U1 U2 U3 U4", "default target already in pin; still rechecks adapter and rewrites lock only, never moves pin", setup="proof")
def already(c: Context) -> None:
    root, pin = library(c)
    idx = read_json(root / "index.json")
    new = head(c, root, projection(idx), message="new head same versions")
    project = differential_project(c, pin)
    lock, m = checked(c, project, command="lock")
    assert m["verdict"] == "matched" and lock["result"]["wrote"] == ["fvdep.lock"]
    # Change adapter's captured bytes without changing semantics; a recheck is required.
    adapter = project / "adapter.py"
    adapter.write_bytes(adapter.read_bytes() + b"\n# new bytes\n")
    before = project_bytes(project)
    result = upgrade(c, project)
    wrote(result, ["fvdep.lock"])
    got = result["result"]["modules"][0]
    assert got["verdict"] == "matched" and got["receipt"]["library"] == pin
    assert got["receipt"]["digests"]["adapter"] != m["receipt"]["digests"]["adapter"]
    assert result["status"]["commit"] == new
    assert project_bytes(project)[0] == before[0] and project_bytes(project)[1] != before[1]
    c.call("upgrade", OP, "--to", V0, cwd=project).code(0).stdout(f"{OP} is already at {V0}")


@case("upgrade.current-broken-proof", "U1 U2 U3 M3", "already-at-current version still rechecks broken proof and preserves previous lock bytes", setup="proof")
def already_broken(c: Context) -> None:
    _, pin = library(c)
    pro = consumer(c, pin)
    checked(c, pro, command="lock")
    before = project_bytes(pro)
    (pro / "Proof.lean").write_text("import Impl\nnamespace Proof\ntheorem encode_eq : True := True.intro\nend Proof\n")
    d = upgrade(c, pro, "--to", V0, rc=1)
    wrote(d, [])
    assert d["result"]["modules"][0]["verdict"] == "not_proven"
    unchanged(pro, before)


@case("upgrade.non-target-broken", "U1 U2 U3 U4", "non-target proof failure prevents pair commit despite target PROVEN", setup="variants")
def non_target(c: Context) -> None:
    _, pin = library(c, versions=True)
    pro = consumer(c, pin, shape="abi", both=True)
    p = pro / "Proof.lean"
    text = p.read_text()
    lines = ["theorem decode_eq : True := True.intro" if line.startswith("theorem decode_eq") else line for line in text.splitlines()]
    p.write_text("\n".join(lines) + "\n")
    before = project_bytes(pro)
    result = upgrade(c, pro, "--to", "1.1.0", rc=1)
    wrote(result, [])
    verdicts = {m["module"]: m["verdict"] for m in result["result"]["modules"]}
    assert verdicts == {OP: "proven", OTHER: "not_proven"}, verdicts
    unchanged(pro, before)


@case("upgrade.origin-lineage", "T2 T4 T5 T9 T10 U1 U3", "successive upgrades retain ORIGINAL proof_for, return to original drops it", setup="variants")
def lineage(c: Context) -> None:
    _, pin = library(c, versions=True)
    pro = consumer(c, pin, version="1.1.0", proof_for=V0)
    d = upgrade(c, pro, "--to", "1.10.0")
    wrote(d, ["fvdep.lock", "fvdep.toml"])
    assert_manifest(pro, pin, "1.10.0", V0)
    assert d["result"]["modules"][0]["verdict"] == "proven"
    d = upgrade(c, pro, "--to", V0)
    wrote(d, ["fvdep.lock", "fvdep.toml"])
    assert_manifest(pro, pin, V0, None)
    assert d["result"]["modules"][0]["verdict"] == "proven"


for target, label in (("1.3.0", "open"), ("1.4.0", "trusts"), ("1.5.0", "unrenderable"), ("2.0.0", "no-chain")):
    def direct_check(version: str, kind: str) -> None:
        @case(f"upgrade.no-transport-{kind}", "T9 U1 U2", f"automatic upgrade to {kind} edge/path falls back to direct check, not metadata proof", setup="variants")
        def run(c: Context) -> None:
            _, pin = library(c, versions=True)
            pro = consumer(c, pin)
            before = project_bytes(pro)
            d = upgrade(c, pro, "--to", version, rc=1)
            wrote(d, [])
            m = d["result"]["modules"][0]
            assert m["verdict"] == "not_proven" and m["version"] == version
            assert any(r["code"] == "statement_mismatch" for r in m["reasons"]), m["reasons"]
            unchanged(pro, before)
    direct_check(target, label)


@case("upgrade.explicit-retracted-required", "S1 U1 U2 M3", "explicit retracted target checked but required policy refuses, preserving both files", setup="variants")
def retract_required(c: Context) -> None:
    root, _ = library(c, versions=True)
    idx = read_json(root / "index.json")
    idx["notices"] = [notice("1.1.0", reason="retired target")]
    pin = pin_index(c, root, idx)
    pro = consumer(c, pin)
    before = project_bytes(pro)
    d = upgrade(c, pro, "--to", "1.1.0", rc=1)
    wrote(d, [])
    m = d["result"]["modules"][0]
    assert m["verdict"] == "proven" and not m["policy_met"] and m["retracted"]["reason"] == "retired target"
    unchanged(pro, before)


@case("upgrade.explicit-retracted-development", "S1 U1 U2 U3 M3", "explicit retracted target in development accepts proof but status not delivered", setup="variants")
def retract_development(c: Context) -> None:
    root, _ = library(c, versions=True)
    idx = read_json(root / "index.json")
    idx["notices"] = [notice("1.1.0", reason="retired target")]
    pin = pin_index(c, root, idx)
    pro = consumer(c, pin, policy="development")
    d = upgrade(c, pro, "--to", "1.1.0")
    wrote(d, ["fvdep.lock", "fvdep.toml"])
    m = d["result"]["modules"][0]
    assert m["verdict"] == "proven" and m["policy_met"] and m["retracted"]["reason"] == "retired target"
    assert_manifest(pro, pin, "1.1.0", V0)
    _, s = status(c, pro, 0)
    assert not s["delivered"] and s["reason"]["code"] == "retracted"


@case("upgrade.differential", "T1 T9 U1 U3 U4 P1", "differential upgrade under development uses no proof_for; project options in both placements", setup="variants")
def differential_upgrade(c: Context) -> None:
    _, pin = library(c, versions=True)
    pro = differential_project(c, pin)
    result = c.call("--project", pro, "upgrade", OP, "--to", "1.1.0", "--json").code(0).envelope("upgrade")
    wrote(result, ["fvdep.lock", "fvdep.toml"])
    assert result["result"]["modules"][0]["verdict"] == "matched"
    assert_manifest(pro, pin, "1.1.0", None)
    c.call("upgrade", OP, "--to", V0, "--project", pro).code(0).stdout(f"Upgraded {OP} from 1.1.0 to {V0}")
    assert_manifest(pro, pin, V0, None)


@case("project.upgrade-duplicate", "P1 U1", "two project options => usage before guard/cache")
def duplicate_project(c: Context) -> None:
    pro = c.manifest("a" * 40, {})
    before = project_bytes(pro)
    c.call("--project", pro, "upgrade", OP, "--project", pro).code(2)
    assert not c.cache.exists() and not (pro / ".fvdep-writer.lock").exists()
    unchanged(pro, before)


@case("project.buildlib-duplicate", "P1", "build-lib with two project options is usage before output/cache")
def duplicate_build(c: Context) -> None:
    pro = c.manifest("a" * 40, {})
    out = c.path("out")
    c.call("--project", pro, "build-lib", OP, "--project", pro, "--out", out).code(2)
    assert not c.cache.exists() and not out.exists()


@case("project.buildlib-relative-out", "P1 T6", "caller-relative --out remains caller-relative with --project, real delivered ABI", setup="proof")
def relative_out(c: Context) -> None:
    _, pin = library(c)
    project = consumer(c, pin, shape="abi")
    checked(c, project, command="lock")
    before = project_bytes(project)
    c.call("--project", project, "build-lib", OP, "--out", "native-out").code(0).stdout(f"for {OP}@{V0}")
    assert (c.base / "native-out/fvdep-build.json").is_file() and not (project / "native-out").exists()
    unchanged(project, before)


@case("upgrade.head-race", "F2 U1 U3 U4", "local source head advances after acquired main ref; pin moves to exactly first acquired commit", setup="variants")
def head_race(c: Context) -> None:
    root, acquired = library(c, versions=True)
    old = c.git(root, "rev-parse", "HEAD^")
    # An independent later commit with identical code/metadata, so both are valid candidates.
    later = c.commit(root, "later head while upgrade runs")
    c.git(root, "branch", "later", later)
    c.git(root, "reset", "--hard", acquired)
    real = shutil.which("git", path=c.env["PATH"])
    assert real
    bindir, trace = c.path("trace-bin"), c.path("head-observation")
    bindir.mkdir()
    wrapper = bindir / "git"
    # Run the real git with its normal argv. After its first head fetch completes (a pin's history
    # fetch reads main too: U5b L3), change only the local fixture branch. No git result or blob data
    # is supplied by the observer.
    executable(wrapper, f'''#!/usr/bin/python3 -I
import subprocess
import sys
from pathlib import Path
real = {real!r}
args = sys.argv[1:]
rc = subprocess.run([real, *args], check=False).returncode
if rc == 0 and "+refs/heads/main:refs/fvdep/head" in args:
    trace = Path({str(trace)!r})
    if not trace.exists():
        subprocess.run([real, "-C", {str(root)!r}, "update-ref", "refs/heads/main", {later!r}, {acquired!r}], check=True)
    with trace.open("a") as stream:
        stream.write("fetched main\\n")
sys.exit(rc)
''')
    env = {"PATH": f"{bindir}:{c.env['PATH']}"}
    project = differential_project(c, old)
    d = upgrade(c, project, "--to", "1.1.0", env=env)
    wrote(d, ["fvdep.lock", "fvdep.toml"], {"from": old, "to": acquired})
    assert trace.read_text().splitlines() == ["fetched main"]
    assert c.git(root, "rev-parse", "refs/heads/main") == later
    assert_manifest(project, acquired, "1.1.0", None)
    assert d["status"]["commit"] == acquired
