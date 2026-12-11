"""F, L and U: local filesystem replacement faults; positive control on ordinary rename/fsync."""
from __future__ import annotations

import sys

from .fixtures import OP, differential_project, document, feed_library, head, library, notice, read_manifest
from .harness import HERE, Context, case, project_bytes, raw, read_json, unchanged
from .cases_status import checked
from .cases_upgrade import wrote


def fault_env(c: Context, name: str, mode: str) -> dict[str, str]:
    lib = c.path("io-fault.so")
    raw(["gcc", "-shared", "-fPIC", "-Wall", "-Wextra", HERE / "fault.c", "-o", lib, "-ldl"],
        cwd=c.base, env=c.env).code(0)
    env = {"LD_PRELOAD": str(lib), "FVDEP_UPDATES_FAIL_NAME": name, "FVDEP_UPDATES_FAIL_MODE": mode}
    # Plant must fire independently of fvdep; test only the named temp directory and no real store.
    control = c.path("control")
    control.mkdir()
    (control / name).write_bytes(b"old")
    (control / "tmp").write_bytes(b"new")
    script = '''import errno
import os
import sys
try:
    os.replace("tmp", sys.argv[1])
    fd = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
except OSError as exc:
    assert exc.errno == errno.EIO, exc
    print("EIO")
else:
    raise AssertionError("fault did not fire")
'''
    raw([sys.executable, "-I", "-c", script, name], cwd=control, env=c.env | env).code(0).stdout("EIO")
    assert (control / name).read_bytes() == (b"old" if mode == "before" else b"new")
    return env


for when in ("before", "after"):
    def refresh_fault(mode: str) -> None:
        @case(f"fetch.replace-{mode}-fault", "L4 L5 F2 F3 F4", f"lifecycle {mode}-rename fault exits io, never claims successful fetch")
        def run(c: Context) -> None:
            root, _ = feed_library(c, document())
            c.call("fetch").code(0)
            path = c.store() / "lifecycle.json"
            old = path.read_bytes()
            n = notice()
            new = head(c, root, document(notices=[n]))
            env = fault_env(c, "lifecycle.json", mode)
            r = c.call("fetch", env=env).code(2).stderr("infra io:")
            assert "Fetched library status" not in r.out
            if mode == "before":
                assert path.read_bytes() == old
            elif path.read_bytes() != old:
                current = read_json(path)
                assert current["commit"] == new and current["observed"] == [n]
        
    refresh_fault(when)


for name, mode in (("fvdep.lock", "before"), ("fvdep.toml", "before"), ("fvdep.toml", "after")):
    def upgrade_fault(target: str, timing: str) -> None:
        @case(f"upgrade.commit-{target}-{timing}-fault", "U1 U2 U3 U4", f"{target} {timing} rename: acknowledged wrote/library fields and old/new pair", setup="variants")
        def run(c: Context) -> None:
            root, latest = library(c, versions=True)
            pin = c.git(root, "rev-parse", "HEAD^")
            project = differential_project(c, pin)
            checked(c, project, command="lock")
            before = project_bytes(project)
            env = fault_env(c, target, timing)
            r = c.call("upgrade", OP, "--to", "1.1.0", "--json", cwd=project, env=env)
            doc = r.error("upgrade", "commit_io")
            r.stderr(f"Could not finish writing {target}:")
            assert all(m["policy_met"] for m in doc["result"]["modules"])
            if target == "fvdep.lock":
                wrote(doc, [])
                unchanged(project, before)
            else:
                wrote(doc, ["fvdep.lock"])
                assert project_bytes(project)[1] != before[1]
                manifest = read_manifest(project)
                if timing == "before" or project_bytes(project)[0] == before[0]:
                    assert manifest["library"]["commit"] == pin
                    report = c.call("status", "--json", cwd=project).code(1).envelope("status")
                    assert report["result"]["disagreement"] and not any(m["delivered"] for m in report["result"]["modules"])
                else:
                    assert manifest["library"]["commit"] == latest and manifest["modules"][OP]["version"] == "1.1.0"
    upgrade_fault(name, mode)
