"""F1–F4: effect faults, process cuts, restart, and concurrent commits."""
from __future__ import annotations

from collections.abc import Callable
import errno
import fcntl
import os
from pathlib import Path
import shutil
import signal
import subprocess
from typing import Any

from .fixture import PKG, STANDARD, Http, index_repo, registry, tarball, watch_tool
from .harness import FIXTURE_KEY, HERE, MIB, NOW, ROOT, Case, Context, add, equal, git, put, queue, tree
from .scheduler_cases import started


def shared_so(c: Context, source: Path) -> Path:
    out = c.suite.work / (source.stem + ".so")
    with c.suite.build_lock:
        if not out.exists():
            p = subprocess.run(["gcc", "-std=gnu11", "-O2", "-fPIC", "-shared", "-Wall", "-Wextra", "-Werror", "-pthread",
                                str(source), "-o", str(out), "-ldl"], capture_output=True, timeout=30, check=False)
            assert p.returncode == 0, p.stderr.decode(errors="replace")
    return out


def sys_call(c: Context, *args: str, rule: str = "") -> tuple[Any, list[dict[str, Any]]]:
    so = shared_so(c, ROOT / "tests" / "sys" / "fault.c")
    trace = c.work / "sys.trace"
    trace.unlink(missing_ok=True)
    script = put(c.work / "sys.script", rule + "\n")
    result = c.call(*args, env={"LD_PRELOAD": str(so), "FVDEP_SYS_ROOT": str(c.state),
                               "FVDEP_SYS_TRACE": str(trace), "FVDEP_SYS_SCRIPT": str(script)})
    assert trace.is_file(), "no sys trace; injected effects were not reached"
    events = []
    for line in trace.read_text(encoding="ascii").splitlines():
        seq, op, n, _, _, _, result_code, error, act, path, src = line.split("\t")
        events.append({"seq": int(seq), "op": op, "n": int(n), "rc": int(result_code), "errno": int(error),
                       "action": act, "path": os.fsdecode(bytes.fromhex(path)), "src": os.fsdecode(bytes.fromhex(src))})
    return result, events


def pick(events: list[dict[str, Any]], test: Callable[[dict[str, Any]], bool]) -> dict[str, Any]:
    match = [e for e in events if test(e)]
    assert match, f"fault control didn't reach the requested operation: {events}"
    return match[0]


def assert_hit(events: list[dict[str, Any]], target: dict[str, Any], action: str, code: int = 0) -> None:
    row = pick(events, lambda e: e["action"] == action)
    equal((row["op"], row["n"], row["errno"]), (target["op"], target["n"], code), "fault hit")
    # A replace temp's PID is deliberately not stable across invocations.
    equal(Path(row["path"]).parent, Path(target["path"]).parent, "fault reached the same parent")


def injected(target: dict[str, Any], action: str, value: int = 0) -> str:
    return f"{target['op']} {target['n']} 1 {action} {value}"


def world(c: Context) -> tuple[Http, str]:
    c.config(attempt_minutes=10, daily_minutes=40)
    _, base = index_repo(c)
    c.seed(queue=queue("npm:" + PKG), qnext=2)
    return Http(c), base


def floor(c: Context) -> None:
    h, _ = world(c)
    h.package()
    free = os.statvfs(c.state)
    available = free.f_bavail * free.f_frsize // MIB
    m = min(1048576, available + 1024)
    assert m > available, "case filesystem too large for the configured floor"
    c.config(min_free_mib=m)
    before = c.authoritative()
    for cmd in ("rank", "start"):
        c.call(cmd).expect(2).has(f"MiB free, below the floor of {m} MiB", stderr=True)
    h.expect()
    equal(c.authoritative(), before)
    c.call("queue", "add", "npm:allowed-without-floor").expect(0)


def floor_seam(c: Context) -> None:
    so = shared_so(c, HERE / "floor.c")
    scope = {"LD_PRELOAD": str(so), "GROWTH_TEST_VFS_PATH": str(c.work), "GROWTH_TEST_VFS_AFTER": "0"}
    probe = subprocess.run(["python3", "-I", "-c", "import os, sys; print(os.statvfs(sys.argv[1]).f_bavail)", str(c.work)],
                           env=c.env | scope, capture_output=True, timeout=4, check=True)
    equal(probe.stdout, b"0\n", "positive control: statvfs parent's available blocks planted")
    h = Http(c)
    c.call("rank", env=scope | {"GROWTH_TEST_VFS_ALT": str(c.state)}).expect(2).has("0 MiB free, below the floor of 1024 MiB", stderr=True)
    assert not c.doc.exists() and not (c.state / "rankings").exists()
    h.expect()
    _, base = index_repo(c)
    c.config(min_free_mib=1, attempt_minutes=10)
    h.package()
    old = c.seed(queue=queue("npm:" + PKG), qnext=2)
    scope.update(GROWTH_TEST_VFS_PATH=str(c.state), GROWTH_TEST_VFS_AFTER="1")
    c.call("start", env=scope).expect(2).has("0 MiB free, below the floor of 1 MiB", stderr=True)
    assert tarball() in [call["url"] for call in h.calls()], "initial floor had to pass before staging"
    equal(c.doc.read_bytes(), old)
    equal(c.refs(), [f"refs/heads/main {base}"])
    assert not c.at().exists()


def cut_before(c: Context) -> None:
    h, base = world(c)
    gate = h.gate()
    h.package(archive_gate=gate)
    before = c.authoritative()
    with c.process("start") as run:
        try:
            gate.wait(run.process)
            equal(c.authoritative(), before, "state and refs still unchanged during staging")
            run.process.kill()
            run.result(5).expect(-signal.SIGKILL)
        finally:
            gate.cancel()
    equal(c.authoritative(), before)
    h.package()
    c.call("start").expect(0).has(f"ATTEMPT 1 {FIXTURE_KEY}\n")
    equal(c.ref("attempt/1"), base)


def cut_publish(c: Context) -> None:
    h, base = world(c)
    h.package()
    before = c.doc.read_bytes()
    env, _, gate = watch_tool(c, "git", ["update-ref", "refs/heads/attempt/1"], block=True)
    assert gate is not None
    with c.process("start", env=env) as run:
        try:
            gate.wait(run.process)
            assert (c.at() / "inputs" / "package.tgz").is_file(), "A2 publishes files before the ref write"
            equal(c.doc.read_bytes(), before)
            run.process.kill()
            run.result(5).expect(-signal.SIGKILL)
        finally:
            gate.cancel()
    equal(c.doc.read_bytes(), before, "publish prefix did not replace the state")
    equal(c.ref("attempt/1"), "")
    c.call("status").expect(0).has("orphan")
    orphan = put(c.at() / "inputs" / "old-only", b"aborted staging")
    c.call("start").expect(0).has(f"ATTEMPT 1 {FIXTURE_KEY}\n")
    assert not orphan.exists(), "owning commit discards orphan contents"
    equal(c.ref("attempt/1"), base)


def state_cut_errno(c: Context) -> None:
    old = c.seed()
    put(c.state / ".fvdep-grow.lock", b"")
    args = ("queue", "add", "npm:first")
    result, control = sys_call(c, *args)
    result.expect(0)
    new = c.doc.read_bytes()
    assert old != new
    rename = pick(control, lambda e: e["op"] == "rename" and e["path"] == str(c.doc))
    for action, expected in [("crash", old), ("aftercrash", new)]:
        put(c.doc, old)
        r, events = sys_call(c, *args, rule=injected(rename, action))
        r.expect(99)
        assert_hit(events, rename, action)
        equal(c.doc.read_bytes(), expected, "state old before rename, new after rename")
        c.call("queue", "list").expect(0)
        for p in c.state.glob(".state.json.tmp-*"):
            p.unlink()  # The crashed writer's own temp is not authoritative.
    writer = [pick(control, lambda e, op=op: e["op"] == op and ".state.json.tmp-" in e["path"])
              for op in ("create", "write", "sync")]
    commit_dir = pick(control, lambda e: e["op"] == "syncDir" and e["seq"] > rename["seq"])
    initial_lock = pick(control, lambda e: e["op"] in ("openLock", "openRead")
                        and e["path"] == str(c.state / ".fvdep-grow.lock"))
    for code in (errno.ENOSPC, errno.EDQUOT):
        for target in [initial_lock, *writer, rename, commit_dir]:
            put(c.doc, old)
            r, events = sys_call(c, *args, rule=injected(target, "errno", code))
            r.expect(2).has("io:", stderr=True)
            assert_hit(events, target, "errno", code)
            equal(c.doc.read_bytes(), new if target is commit_dir else old, "exact outcome at each syscall cut")
            for p in c.state.glob(".state.json.tmp-*"):
                p.unlink()
    put(c.doc, old)
    c.call(*args).expect(0)
    equal(c.doc.read_bytes(), new, "restart after all cuts")


def publication_errno(c: Context) -> None:
    h, base = world(c)
    h.package()
    old = c.doc.read_bytes()
    result, events = sys_call(c, "start")
    result.expect(0)
    rename = pick(events, lambda e: e["op"] == "rename" and e["path"] == str(c.doc))
    file_publish = pick(events, lambda e: e["op"] == "rename" and e["seq"] < rename["seq"]
                        and Path(e["path"]).is_relative_to(c.at()))
    for err, target in [(errno.ENOSPC, file_publish), (errno.EDQUOT, file_publish),
                        (errno.ENOSPC, rename), (errno.EDQUOT, rename)]:
        # Restore the same pre-attempt bytes and refs as the healthy trace control.
        put(c.doc, old)
        if c.ref("attempt/1"):
            git(c.repo, "update-ref", "-d", "refs/heads/attempt/1", base)
        if c.at().is_dir():
            shutil.rmtree(c.at())
        r, trace = sys_call(c, "start", rule=injected(target, "errno", err))
        r.expect(2)
        assert_hit(trace, target, "errno", err)
        equal(c.doc.read_bytes(), old, "failed publish/rename kept old authority")
        if target is rename:
            equal(c.ref("attempt/1"), base, "ref before state; orphan remains")
            assert (c.at() / "inputs" / "package.tgz").is_file()
            c.call("status").expect(0).has("orphan")
    c.call("start").expect(0).has("ATTEMPT 1 ")
    equal(c.ref("attempt/1"), base)


def output_fault(c: Context) -> None:
    c.call("queue", "add", "npm:landed", full=True).expect(2).has("Could not write the output:", stderr=True)
    equal(c.read()["queue"], queue("npm:landed"), "full stdout does not roll back commits")
    c.call("status").expect(0).has("queue 1 entries")
    c.call("queue", "add", "npm:landed", now=NOW + 1).expect(0, out="Already queued npm:landed\n")
    equal(c.read()["qnext"], 2)


def orphan_records(c: Context) -> None:
    h, _ = started(c)
    detached = c.state / "stage" / "dead"
    put(detached / ".owner", b"")
    inputs = put(c.at() / "inputs" / "not-in-state", b"orphan input")
    record = put(c.at() / "record" / "files" / "not-in-state", b"orphan record")
    state = tree(c.at())
    r = c.call("status").expect(0).has("orphan")
    r.has("not-in-state")
    equal(tree(c.at()), state, "status does not repair orphans")
    put(c.at() / "drop" / "keep", b"record me")
    c.call("attach", "1").expect(0).has("Attached keep ")
    assert not record.exists(), "owning commit should clean its orphan record"
    h.answer(STANDARD, b"standard")
    c.call("input", "1", STANDARD).expect(0)
    assert not inputs.exists(), "owning commit should remove orphan input"
    lost = c.at() / "record" / "files" / "keep"
    lost.unlink()
    before = c.authoritative()
    state = c.call("status").expect(2)
    assert f"damaged record: {lost}" in state.out + state.err, state
    equal(c.authoritative(), before, "missing named file never silently repaired")


def held_owners(c: Context) -> set[Path]:
    held = set()
    for path in (c.state / "stage").glob("*/.owner"):
        with path.open("rb") as f:
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                held.add(path)
    return held


def two_starts(c: Context) -> None:
    one, _ = world(c)
    two = Http(c, "other-http", activate=False)
    g1, g2 = one.gate(), two.gate()
    one.package(archive_gate=g1)
    two.package(archive_gate=g2)
    with c.process("start", env=one.env) as first, c.process("start", env=two.env) as second:
        try:
            g1.wait(first.process)
            g2.wait(second.process)
            locked = held_owners(c)
            assert len(locked) >= 2, locked
            g1.release()
            first.result().expect(0).has(f"ATTEMPT 1 {FIXTURE_KEY}\n")
            assert locked & held_owners(c), "first commit must not remove the other staging directory"
            g2.release()
            second.result().expect(2).has("busy: attempt 1", stderr=True)
        finally:
            g1.cancel()
            g2.cancel()
    s = c.read()
    equal(([a["n"] for a in s["attempts"]], s["next"]), ([1], 2), "two commits cannot both start")


def queue_during_start(c: Context, *, twice: bool) -> None:
    h, base = world(c)
    c.seed(queue=queue("npm:" + PKG, "npm:replacement"), qnext=3)
    a, b = h.gate("first"), h.gate("redo")
    h.package(archive_gate=a)
    h.package("replacement", archive_gate=b if twice else None)
    with c.process("start") as run:
        try:
            a.wait(run.process)
            if not twice:
                c.call("queue", "add", "npm:added-while-staging").expect(0)
            c.call("queue", "remove", "npm:" + PKG).expect(0)
            a.release()
            if twice:
                b.wait(run.process)
                c.call("queue", "add", "npm:third").expect(0)
                b.release()
            result = run.result()
        finally:
            a.cancel()
            b.cancel()
    if twice:
        result.expect(2).has("busy: the state changed during start", stderr=True)
        equal(c.ref("attempt/1"), "")
        equal(c.read()["attempts"], [])
        equal([q["target"] for q in c.read()["queue"]], ["npm:replacement", "npm:third"])
    else:
        result.expect(0).has("ATTEMPT 1 npm:replacement@1.2.3\n")
        equal(c.read()["attempts"][0]["queued"], 2, "redo uses fresh queue")
        equal(c.ref("attempt/1"), base)
    urls = [item["url"] for item in h.calls()]
    equal(urls.count(registry()), 1)
    equal(urls.count(registry("replacement")), 1, "only one redo")


def register(cases: list[Case]) -> None:
    for name, tags, desc, test in [
        ("floor", "F1 T3.full-floor H2", "real space below configured floor before HTTP; queue exempt", floor),
        ("floor-parent-commit", "F1 A2 T3.full-fresh-root T3.full-floor", "parent floor when absent; commit resamples after staging", floor_seam),
        ("cut-before", "F2 F3 T3.cut-before-commit", "SIGKILL after network handshake before authoritative effects, restart", cut_before),
        ("cut-publish", "A2 A3 F2 F3 T3.cut-publish-prefix", "SIGKILL at ref write: files orphaned, status then next start recovers", cut_publish),
        ("cut-state-errno", "F2 A2 T3.cut-state-replace T3.enospc-edquot", "controlled old/new rename cuts; ENOSPC/EDQUOT at open, write, sync, rename and dir sync", state_cut_errno),
        ("publish-errno", "F2 F3 A2 T3.enospc-edquot", "faults in file publication and state rename; observe reached syscall and retained orphans", publication_errno),
        ("output-after", "F2 C2 T3.cut-after-commit T3.enospc-edquot", "stdout ENOSPC reports failure after authority changed, retry is a new command", output_fault),
        ("orphan-records", "F3 A7 A8 C4", "report then recover unnamed files and dead staging; missing named file stays damaged", orphan_records),
        ("duplicate-start", "S3 A3 F3 F4 T3.duplicate-runs T3.staging-side-by-side", "two owned stages coexist; one start commits and the other becomes busy", two_starts),
        ("queue-redo", "A3 Q2 Q3 T3.queue-during-start", "change queue during preparation; redo once, refuse second change", redo_cases),
    ]:
        add(cases, "fault." + name, tags, desc, test)


def redo_cases(c: Context) -> None:
    for twice in (False, True):
        inner = Context(c.suite, c.work / ("redo-twice" if twice else "redo-once"))
        try:
            queue_during_start(inner, twice=twice)
        finally:
            c.calls.extend(inner.calls)