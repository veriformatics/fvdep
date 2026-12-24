"""C1, S1–S5, S7 and Q1–Q4: the local command/codec surface."""
from __future__ import annotations

from collections.abc import Callable
import json
import os
from pathlib import Path
from random import Random
import re
import stat
from typing import Any

from .harness import (FIXTURE_KEY, MAX_ID, MAX_TIME, MIB, NOW, Case, Context, Result, add,
                     attempt, empty_state, equal, json_bytes, put, queue, rec, tree, utc)


def usage(r: Result) -> None:
    r.expect(2, out="")
    assert "usage" in r.err.lower() and r.err.count("\n") == 1, r.err


def malformed(c: Context, argv: tuple[str, ...]) -> None:
    # With this invalid root, a plan invoked before whole-argv parsing would stop as I/O, not usage.
    put(c.state, "not a directory")
    usage(c.call(*argv, now=None))
    equal(c.state.read_bytes(), b"not a directory", "unused root")


def absent_reads(c: Context) -> None:
    c.call("queue", "list", now=None).expect(0, out="")
    c.call("next", now=None).expect(0, out="NOTHING TO DO: no ranking snapshot and an empty queue\n")
    c.call("status", now=None).expect(0, out=f"no growth state at {c.state}\n")
    assert not c.state.exists(), "read-only commands created absent root"


def document(r: Result, command: str, code: int = 0) -> dict[str, Any]:
    r.expect(code)
    envelope = json.loads(r.out)
    equal(r.out.encode(), json_bytes(envelope), "canonical document + LF")
    equal(sorted(envelope), ["command", "error", "exit", "result", "schema", "status", "trusted"], "envelope")
    equal((envelope["command"], envelope["exit"], envelope["schema"]), (command, code, 1), "envelope head")
    equal(envelope["error"] is None, code != 2, "a cause exactly on exit 2")
    return envelope


def json_reads(c: Context) -> None:
    equal(document(c.call("queue", "list", "--json", now=None), "fvdep-grow queue list")["result"], {"queue": []}, "absent root")
    idle = document(c.call("next", "--json", now=None), "fvdep-grow next")["result"]
    equal(idle, {"expired": [], "next": None, "nothing": "no ranking snapshot and an empty queue", "skipped": []}, "absent root")
    equal(document(c.call("status", "--json", now=None), "fvdep-grow status")["result"],
          {"report": None, "state": str(c.state)}, "absent root")
    assert not c.state.exists(), "read-only commands created absent root"
    c.config()
    live = attempt(3, queued=2)
    ended = [attempt(1, key="npm:prior@1.2.3", started=NOW - 86400, result="abandoned", queued=None),
             attempt(2, key="npm:other@1.0.0", started=NOW - 86400, result="declined", queued=None)]
    before = c.seed(queue=queue("npm:a", FIXTURE_KEY), qnext=3, attempts=[*ended, live], next=4)
    rows = document(c.call("queue", "list", "--json"), "fvdep-grow queue list")["result"]["queue"]
    equal([row["target"] for row in rows], ["npm:a", FIXTURE_KEY], "queue order")
    r = c.call("status", "--json").expect(0)
    result = document(r, "fvdep-grow status")["result"]
    report = result["report"]
    equal([(a["n"], a["target"], a["result"]) for a in report["ended"]],
          [(2, "npm:other@1.0.0", "declined"), (1, "npm:prior@1.2.3", "abandoned")], "ends, newest first")
    equal((report["open"]["n"], report["open"]["target"], report["open"]["cutoff"], report["open"]["live"]),
          (3, live["target"], utc(live["lease"]), True), "open attempt")
    equal((report["queue"], report["repository"], report["snapshot"], result["state"]), (2, None, None, str(c.state)), "facts")
    held = document(c.call("next", "--json"), "fvdep-grow next")["result"]
    assert held["next"] is None and held["nothing"].startswith("attempt 3 ("), held
    equal(c.doc.read_bytes(), before, "reports write nothing")
    put(c.doc, b"{bad")
    for argv, command in ((("queue", "list"), "fvdep-grow queue list"), (("next",), "fvdep-grow next"), (("status",), "fvdep-grow status")):
        bad = document(c.call(*argv, "--json"), command, 2)
        equal(bad["error"]["code"], "io", "damaged state")
        assert "state.json is damaged" in bad["error"]["detail"], bad


def root_kind(c: Context, link: bool) -> None:
    foreign = c.work / "foreign"
    if link:
        foreign.mkdir()
        c.state.symlink_to(foreign, target_is_directory=True)
    else:
        put(c.state, b"not directory")
    for cmd in (("next",), ("queue", "add", "npm:a")):
        c.call(*cmd).expect(2).has(f"io: {c.state} is not a directory", stderr=True)
    if link:
        equal(tree(foreign), {}, "symlink target")
    else:
        equal(c.state.read_bytes(), b"not directory", "root file")


def path_cap(c: Context) -> None:
    # Existing ancestors below NAME_MAX; both probes use nonexistent leaf directories.
    prefix = str(c.work)
    while len(prefix) < 850:
        prefix += "/" + "x" * 150
    Path(prefix).mkdir(parents=True)
    good = prefix + "/" + "p" * (1023 - len(prefix))
    c.call("next", env={"FVDEP_GROWTH_STATE": good}).expect(0).has("an empty queue")
    usage(c.call("next", env={"FVDEP_GROWTH_STATE": good + "y"}))
    assert not Path(good).exists()


def root_create(c: Context) -> None:
    c.call("queue", "add", "npm:a").expect(0, out="Queued npm:a\n")
    equal(stat.S_IMODE(c.state.stat().st_mode), 0o750, "root mode")
    equal(stat.S_IMODE(c.doc.stat().st_mode), 0o644, "state document mode")
    lock = c.state / ".fvdep-grow.lock"
    inode = lock.stat().st_ino
    equal(lock.read_bytes(), b"", "lock bytes")
    c.call("queue", "remove", "npm:a").expect(0)
    equal(lock.stat().st_ino, inode, "unreplaced writer lock")
    equal(c.read(), empty_state() | {"qnext": 2}, "first queue id not reused")


def queue_property(c: Context) -> None:
    rng = Random(c.suite.seed)
    variants = ["", "#v2", "#strict-a"]
    targets = [f"npm:{pkg}{ver}{variant}" for pkg in ("a", "Z", "@s/n._~")
               for ver in ("", "@2.0-rc+abc") for variant in variants]
    wanted: dict[str, tuple[int, int]] = {}
    serial = 1
    # Ordered dict models occurrences, not just membership; each step is a new CLI process.
    for i in range(54):
        target = rng.choice(targets)
        t = NOW + i
        before = c.doc.read_bytes() if c.doc.exists() else None
        if i == 0 or rng.choice((True, True, False)):
            added = target not in wanted
            c.call("queue", "add", target, now=t).expect(
                0, out=f"{'Queued' if added else 'Already queued'} {target}\n")
            if added:
                wanted[target] = (serial, t)
                serial += 1
            else:
                equal(c.doc.read_bytes(), before, "duplicate add bytes")
        elif target in wanted:
            c.call("queue", "remove", target, now=t).expect(0, out=f"Removed {target}\n")
            del wanted[target]
        else:
            c.call("queue", "remove", target, now=t).expect(2).has(f"{target} is not queued", stderr=True)
            equal(c.doc.read_bytes(), before, "absent remove bytes")
        rows = [{"target": key, "id": n, "added": at} for key, (n, at) in wanted.items()]
        equal(c.read(), empty_state() | {"qnext": serial, "queue": rows}, f"queue state after step {i}")
        if i % 5 == 0 or i == 53:
            c.call("queue", "list", now=t).expect(0, out="".join(f"{key}  queued {utc(at)}\n"
                         for key, (_, at) in wanted.items()))
    assert not (c.state / "config.toml").exists()


def queue_while_locked(c: Context) -> None:
    import fcntl

    c.seed(queue=queue("npm:a"), qnext=2)
    path = put(c.state / ".fvdep-grow.lock", b"")
    before = tree(c.state)
    with path.open("rb") as fd:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        c.call("queue", "list").expect(0, out=f"npm:a  queued {utc(NOW)}\n")
        c.call("queue", "add", "npm:b", timeout=4).expect(2).has(f"busy: {path}", stderr=True)
        equal(tree(c.state), before, "busy writer and lockless reader")
    c.call("queue", "add", "npm:b").expect(0, out="Queued npm:b\n")


def target_boundaries(c: Context) -> None:
    name = "p" * 214
    for target in ("npm:" + name, "npm:" + name + "@" + "v" * 37, "npm:@S/n._~@1.2+m#v2-n"):
        c.call("queue", "add", target).expect(0, out=f"Queued {target}\n")
    before = c.doc.read_bytes()
    for target in ("npm:" + name + "@" + "v" * 38, "npm:" + "p" * 215):
        usage(c.call("queue", "add", target))
    equal(c.doc.read_bytes(), before, "invalid target no write")


def state_refusal(c: Context, mutate: Callable[[dict[str, Any]], bytes], *, names: str = "") -> None:
    # No later command action is needed for S4: the lockless list observes codec intake alone.
    obj = empty_state() | {"queue": queue(FIXTURE_KEY), "qnext": 2, "attempts": [attempt()], "next": 2}
    data = mutate(obj)
    put(c.doc, data)
    result = c.call("queue", "list").expect(2, out="").has(f"io: the growth state {c.doc} is damaged:", stderr=True)
    if names:
        result.has(names, stderr=True)
    equal(c.doc.read_bytes(), data, "damaged bytes retained")
    assert not (c.state / ".fvdep-grow.lock").exists()


def changed(obj: dict[str, Any], *steps: Any) -> bytes:
    cursor: Any = obj
    for key in steps[:-2]:
        cursor = cursor[key]
    cursor[steps[-2]] = steps[-1]
    return json_bytes(obj)


def state_order(c: Context) -> None:
    def both(obj: dict[str, Any]) -> bytes:
        return json_bytes(obj | {"schema": 2, "aa-extra": True, "attempts": "wrong"})
    state_refusal(c, both, names="schema")
    found = c.calls[-1]["stderr"]
    assert "aa-extra" not in found, found


def state_nonfile(c: Context, mode: str) -> None:
    c.state.mkdir()
    foreign = c.work / "keep"
    if mode == "link":
        put(foreign, json_bytes(empty_state()))
        c.doc.symlink_to(foreign)
    elif mode == "fifo":
        os.mkfifo(c.doc)
    else:
        c.doc.mkdir()
    c.call("queue", "list", timeout=5).expect(2, out="").has(f"{c.doc} is damaged", stderr=True)
    assert not (c.state / ".fvdep-grow.lock").exists()
    if mode == "link":
        equal(foreign.read_bytes(), json_bytes(empty_state()), "foreign document")


def state_relations(c: Context, name: str) -> None:
    def mutate(s: dict[str, Any]) -> bytes:
        a = s["attempts"][0]
        if name == "two-open":
            s.update(attempts=[a, attempt(2)], next=3)
        elif name == "attempt-order":
            s.update(attempts=[attempt(2, result="declined"), a], next=3)
        elif name == "attempt-counter":
            s["next"] = 1
        elif name == "lease":
            a["lease"] += 1
        elif name == "late-end":
            s["attempts"] = [attempt(result="abandoned", at=a["lease"])]
        elif name == "early-end":
            s["attempts"] = [attempt(result="abandoned", at=NOW - 1, charged=0)]
        elif name == "superseded-charge":
            s["attempts"] = [attempt(result="superseded", charged=9)]
        elif name == "superseded-time":
            s["attempts"] = [attempt(result="superseded", at=a["lease"] - 1, charged=10)]
        elif name == "charged":
            s["attempts"] = [attempt(result="abandoned", charged=11)]
        elif name == "queue-source":
            a["queued"] = None
        elif name == "rank-source":
            a["source"] = "ranking"
        elif name == "judged-tip":
            s["attempts"] = [attempt(result="admitted")]
            s["attempts"][0]["end"]["tip"] = None
        elif name == "judged-record":
            s["attempts"] = [attempt(result="drafted")]
            s["attempts"][0]["end"]["admission"] = None
        elif name == "not-judged-tip":
            s["attempts"] = [attempt(result="abandoned")]
            s["attempts"][0]["end"]["tip"] = a["base"]
        elif name == "reason-missing":
            s["attempts"] = [attempt(result="declined")]
            s["attempts"][0]["end"]["reason"] = None
        elif name == "reason-unexpected":
            s["attempts"] = [attempt(result="superseded")]
            s["attempts"][0]["end"]["reason"] = "unexpected"
        elif name in {"too-many-stops", "too-many-files", "too-many-inputs", "repeat-file", "repeat-input"}:
            if name == "too-many-stops":
                a["stops"] = [{"at": NOW, "kind": "growth", "detail": "test", "tip": a["base"]}] * 65
            elif name == "too-many-files":
                a["files"] = [rec(f"r{i}", b"") for i in range(65)]
            elif name == "too-many-inputs":
                a["inputs"] = [{"absent": "fixture", "at": NOW, "name": f"in{i}", "url": None} for i in range(17)]
            elif name == "repeat-file":
                a["files"] = [rec("repeat", b"first"), rec("repeat", b"second")]
            else:
                a["inputs"] = [{"absent": "fixture", "at": NOW, "name": "same", "url": None}] * 2
        elif name == "queue-order":
            s.update(queue=list(reversed(queue(FIXTURE_KEY, "npm:other"))), qnext=3)
        elif name == "queue-repeat":
            s.update(queue=queue(FIXTURE_KEY, FIXTURE_KEY), qnext=3)
        elif name == "queue-counter":
            s["qnext"] = 1
        elif name == "captured-counter":
            a["queued"] = s["qnext"]
        elif name == "captured-variant":
            s["queue"][0]["target"] += "#other"
        elif name == "captured-version":
            s["queue"][0]["target"] = "npm:fixture-grow@9.0.0"
        else:
            raise AssertionError(name)
        return json_bytes(s)
    state_refusal(c, mutate)


def config_failure(c: Context, doc: bytes | str, key: str, *, io_fault: bool = False) -> None:
    path = put(c.state / "config.toml", doc)
    baseline = tree(c.state)
    c.call("next").expect(2, out="").has("io:" if io_fault else "config:", stderr=True).has(str(path), stderr=True)
    if key:
        assert key in c.calls[-1]["stderr"], c.calls[-1]
    equal(tree(c.state), baseline, "config refusal state")


def config_bounds(c: Context) -> None:
    good = dict(daily_minutes=1440, attempt_minutes=1440, backoff_hours=8760, backoff_max_hours=87600,
                ranking_size=10000, resolve_limit=1000)
    c.config(**good)
    c.call("next", now=NOW - NOW % 86400).expect(0).has("an empty queue")
    c.config(**dict.fromkeys(good, 1))
    c.call("next").expect(0).has("an empty queue")
    upper = good | {"min_free_mib": 1048576}
    for k, v in upper.items():
        config_failure(c, f"schema=1\n{k}={v + 1}\n", k)
        config_failure(c, f"schema=1\n{k}={-1 if k == 'min_free_mib' else 0}\n", k)


def full_state(size: int, *, live: bool) -> dict[str, Any]:
    # Valid S4 history packs bounded stop details; the resulting encoding is exactly size bytes.
    old = NOW - 86400
    s = empty_state()
    records = [attempt(i, started=old, result="abandoned") for i in range(1, 251)]
    for a in records:
        a["stops"] = [{"at": old, "kind": "growth", "detail": "x", "tip": a["base"]} for _ in range(64)]
    if live:
        records.append(attempt(251))
    s.update(attempts=records, next=len(records) + 1, qnext=2)
    remaining = size - len(json_bytes(s))
    assert 0 <= remaining <= 250 * 64 * 1023
    for a in records[:250]:
        for item in a["stops"]:
            take = min(remaining, 1023)
            item["detail"] = "x" * (take + 1)
            remaining -= take
            if remaining == 0:
                return s
    raise AssertionError("state filler capacity")


def capacity(c: Context, live: bool) -> None:
    size = (15 if live else 16) * MIB - 10
    before = json_bytes(full_state(size, live=live))
    equal(len(before), size, "capacity fixture bytes")
    put(c.doc, before)
    result = c.call("queue", "add", "npm:edge", timeout=90).expect(2)
    result.has("keeps 1 MiB for attempt 251's end" if live else "growth state would pass 16 MiB", stderr=True)
    equal(c.doc.read_bytes(), before, "state at capacity")


def end_headroom(c: Context) -> None:
    c.config()
    before = full_state(15 * MIB + 512, live=True)
    put(c.doc, json_bytes(before))
    for name in ("inputs", "drop", "record"):
        (c.at(251) / name).mkdir(parents=True)
    c.call("finish", "251", "--abandon", "reserve was for ending", now=NOW + 1).expect(0)
    after = c.read()
    equal(after["attempts"][:-1], before["attempts"][:-1], "history unmodified")
    equal(after["attempts"][-1]["end"]["charged"], 1, "charge")
    equal(after["attempts"][-1]["end"]["result"], "abandoned", "own end consumes reserved headroom")


def register(cases: list[Case]) -> None:
    def case(id: str, clause: str, desc: str, test: Callable[[Context], None]) -> None:
        add(cases, id, clause, desc, test)

    case("cli.absent-reads", "S1 Q4 E2 C3 C4", "all three read-only commands leave an absent root absent", absent_reads)
    case("cli.json-reports", "C1 C3 C4 Q4", "queue list, next and status --json: one canonical document, the text's facts, a stop's cause", json_reads)
    case("cli.version", "C1", "growth executable labels the same product version as fvdep", version)
    case("cli.help", "C1 C5", "global and command help are successful stdout before state access", help_cases)
    for name, argv in [("empty", ()), ("unrecognized", ("not-a-command",)), ("json", ("start", "--json")),
                       ("mixed-finish", ("finish", "1", "--abandon", "x", "--decline", "y")),
                       ("extra", ("queue", "list", "extra")), ("missing", ("rank", "--candidates")),
                       ("multiple-candidates", ("rank", "--candidates", "a", "--candidates", "b")),
                       ("zero", ("admit", "0")), ("leading-zero", ("attach", "01")),
                       ("signed", ("input", "+1", "https://example.invalid/x")),
                       ("large-attempt", ("admit", "2147483649")),
                       ("empty-reason", ("finish", "1", "--decline", "")),
                       ("long-reason", ("finish", "1", "--decline", "é" * 513)),
                       ("cc-reason", ("finish", "1", "--decline", "test" + chr(0x85)))]:
        case("cli." + name, "C1 C2 C5", "one usage line, no effect before argv validation",
             lambda c, argv=argv: malformed(c, argv))
    case("cli.max-attempt-arg", "C1 A4", "2^31 parses but is not an attempt", max_attempt)
    for mode in ("link", "file"):
        case("root." + mode, "S1", "root lstat rejects non-directory without following it",
             lambda c, mode=mode: root_kind(c, mode == "link"))
    case("root.path-cap", "S1", "1024 bytes accepted; 1025 bytes rejected", path_cap)
    case("root.bad-components", "S1", "empty, relative, dot and dot-dot roots reject", path_grammar)
    case("root.missing-parent", "S1", "root creation requires an existing parent", missing_parent)
    case("root.create-modes", "S1 S2 S3 Q3", "0750 root, 0644 state, permanent empty lock", root_create)
    case("queue.exercise", "Q1 Q2 Q3 Q4 S3 S4 S5 T3.queue-no-config", "seeded ordered occurrence model, 54 command steps", queue_property)
    case("queue.lock", "S3 Q2 Q4", "a flock makes a writer busy but not the list reader", queue_while_locked)
    case("queue.ignores-config", "S5 T3.queue-no-config", "add/list/remove ignore even a damaged config", queue_config)
    case("queue.target-bounds", "Q1 I1", "transport and qualified target byte caps; scoped and variant spellings", target_boundaries)
    case("queue.ecosystems", "Q1 I1", "npm, crates + pypi targets queue + list as written", ecosystems)
    for name, target in [("ecosystem", "gem:a@1"), ("crate-name", "crates:9a"), ("python-name", "pypi:A_b"), ("bad-scope", "npm:@s"), ("more-slashes", "npm:@s/a/b"),
                         ("dot-led", "npm:.a"), ("dot-dot", "npm:a..b"), ("plus-name", "npm:a+b"),
                         ("space", "npm:a b"), ("unicode", "npm:é"), ("empty-version", "npm:a@"),
                         ("dot-version", "npm:a@.2"), ("slash-version", "npm:a@1/2"),
                         ("bad-variant", "npm:a#lo--hi"), ("misordered", "npm:a#v@1")]:
        case("queue." + name, "Q1 I1 C1", "refuses malformed target before state or config access",
             lambda c, target=target: bad_target(c, target))
    case("codec.schema-first", "S4 U3.D5", "bad discriminator outranks unknown field and value faults", state_order)
    case("codec.missing-before-value", "S4 U3.D5", "missing root field precedes bad member value", missing_before_value)
    case("codec.end-at-member", "S4 U3.D5", "opaque nullable union names /attempts/0/end", opaque_layout)
    case("relation.attempt-major", "S4", "earlier attempt's late-clause fault precedes later lease fault", attempt_major)
    for name, mutate in [
        ("noncanonical", lambda s: b" " + json_bytes(s)), ("no-final-lf", lambda s: json_bytes(s)[:-1]),
        ("duplicate", lambda s: json_bytes(s).replace(b'"next":2', b'"next":2,"next":2')),
        ("malformed", lambda s: b"{bad"), ("oversize", lambda s: b" " * (16 * MIB + 1)),
        ("missing", lambda s: json_bytes({k: v for k, v in s.items() if k != "ranking"})),
        ("extra-field", lambda s: json_bytes(s | {"extra": True})),
        ("next-out-of-range", lambda s: changed(s, "next", MAX_ID + 2)),
        ("id-bool", lambda s: changed(s, "queue", 0, "id", True)),
        ("id-out-of-range", lambda s: changed(s, "attempts", 0, "n", MAX_ID + 1)),
        ("time-out-of-range", lambda s: changed(s, "queue", 0, "added", MAX_TIME + 1)),
        ("oid-uppercase", lambda s: changed(s, "attempts", 0, "base", "A" * 40)),
        ("hash-short", lambda s: changed(s, "ranking", "a" * 63)),
        ("pid-unpinned", lambda s: changed(s, "attempts", 0, "target", "npm:a")),
    ]:
        case("codec." + name, "S4 U3.J U3.D5", "damaged state refused without repair or lock",
             lambda c, mutate=mutate: state_refusal(c, mutate))
    for mode in ("link", "fifo", "directory"):
        case("codec." + mode, "S4 U5.S1", "state file must be a regular no-follow read",
             lambda c, mode=mode: state_nonfile(c, mode))
    for name in ("two-open", "attempt-order", "attempt-counter", "lease", "late-end", "early-end",
                 "superseded-charge", "superseded-time", "charged", "queue-source", "rank-source", "judged-tip",
                 "judged-record", "not-judged-tip", "reason-missing", "reason-unexpected", "too-many-stops",
                 "too-many-files", "too-many-inputs", "repeat-file", "repeat-input", "queue-order", "queue-repeat",
                 "queue-counter", "captured-counter", "captured-variant", "captured-version"):
        case("relation." + name, "S4 A9", "layout-valid but relation-invalid document stops at intake",
             lambda c, name=name: state_relations(c, name))
    case("config.bounds", "S5", "each inclusive config bound and adjacent out-of-range value", config_bounds)
    for name, body, key in [("missing-schema", "daily_minutes=2\n", "schema"), ("new-schema", "schema=2\n", "schema"),
                            ("syntax", "schema=1\nline=[\n", "line "),
                            ("type", "schema=1\ndaily_minutes=true\n", "daily_minutes"),
                            ("array", "schema=1\nranking_size=[3]\n", "ranking_size"),
                            ("table", "schema=1\n[resolve_limit]\nx=2\n", "resolve_limit"),
                            ("extra-key", "schema=1\nsomething=3\n", "something"),
                            ("attempt-default", "schema=1\ndaily_minutes=60\n", "attempt_minutes"),
                            ("backoff-default", "schema=1\nbackoff_hours=1000\n", "backoff_max_hours")]:
        case("config." + name, "S5 U12.M", "refuses this config before selection; no write",
             lambda c, body=body, key=key: config_failure(c, body, key))
    case("config.size", "S5 U5.S1", "64 KiB accepted and one extra byte is I/O", config_size)
    case("config.link", "S5 U5.S1", "linked config refuses without following it", config_link)
    case("capacity.global", "S7 A2", "refuses prospective state above 16 MiB before any replace", lambda c: capacity(c, False))
    case("capacity.reserved", "S7 A2", "queue edit cannot consume live attempt's headroom", lambda c: capacity(c, True))
    case("capacity.own-end", "S7 A6", "own end can consume headroom and still stays within 16 MiB", end_headroom)


def version(c: Context) -> None:
    product = c.call("--version", binary="fvdep").expect(0).out
    assert re.fullmatch(r"fvdep \S+\n", product), product
    c.call("--version", now=None).expect(0, out="fvdep-grow " + product.split(" ", 1)[1])
    assert not c.state.exists()


def help_cases(c: Context) -> None:
    put(c.state, b"not a directory")
    for args in [("help",), ("--help",), *( (name, "--help") for name in (
            "queue", "rank", "next", "start", "input", "admit", "finish", "attach", "status"))]:
        out = c.call(*args, now=None).expect(0, err="").out
        assert "usage" in out.lower() or "fvdep-grow" in out, out
    equal(c.state.read_bytes(), b"not a directory")


def max_attempt(c: Context) -> None:
    c.config()
    c.call("admit", str(MAX_ID + 1)).expect(2).has(f"no attempt {MAX_ID + 1}", stderr=True)


def path_grammar(c: Context) -> None:
    for name in ("", "relative", f"{c.work}/./state", f"{c.work}/../state"):
        usage(c.call("queue", "add", "npm:a", env={"FVDEP_GROWTH_STATE": name}))
    assert not c.state.exists()


def missing_parent(c: Context) -> None:
    state = c.work / "missing" / "state"
    c.call("queue", "add", "npm:a", env={"FVDEP_GROWTH_STATE": str(state)}).expect(2).has("io:", stderr=True)
    assert not state.parent.exists()


def queue_config(c: Context) -> None:
    path = put(c.state / "config.toml", "nonsense")
    c.call("queue", "add", "npm:a").expect(0, out="Queued npm:a\n")
    c.call("queue", "list").expect(0, out=f"npm:a  queued {utc(NOW)}\n")
    c.call("queue", "remove", "npm:a").expect(0, out="Removed npm:a\n")
    equal(path.read_bytes(), b"nonsense")


def bad_target(c: Context, target: str) -> None:
    result = c.call("queue", "add", target, now=None)
    usage(result)
    result.has("ecosystems: npm, crates, pypi", stderr=True)
    assert not c.state.exists()


def ecosystems(c: Context) -> None:
    # Each well-formed neighbour of the malformed targets above.
    targets = ["npm:a", "npm:@s/a@1.0.0", "crates:Ab_c-9", "crates:a@1.0.0+b.1", "pypi:a-b", "pypi:a9@1.2.3#lo"]
    for target in targets:
        c.call("queue", "add", target).expect(0, out=f"Queued {target}\n")
    c.call("queue", "list").expect(0, out="".join(f"{target}  queued {utc(NOW)}\n" for target in targets))


def config_size(c: Context) -> None:
    data = b"schema=1\n#"
    data += b"x" * (65536 - len(data) - 1) + b"\n"
    put(c.state / "config.toml", data)
    c.call("next").expect(0).has("an empty queue")
    config_failure(c, data + b"\n", "", io_fault=True)


def config_link(c: Context) -> None:
    other = put(c.work / "elsewhere", "schema=1\n")
    c.state.mkdir()
    (c.state / "config.toml").symlink_to(other)
    c.call("status").expect(2).has("io:", stderr=True).has("config.toml", stderr=True)
    equal(other.read_bytes(), b"schema=1\n")


def missing_before_value(c: Context) -> None:
    def patch(s: dict[str, Any]) -> bytes:
        s.pop("ranking")
        return json_bytes(s | {"attempts": "bad value"})
    state_refusal(c, patch, names="/ranking")


def opaque_layout(c: Context) -> None:
    def end(s: dict[str, Any]) -> bytes:
        s["attempts"][0]["end"] = {"at": NOW}
        return json_bytes(s)
    state_refusal(c, end, names="/attempts/0/end bad_value")
    assert "/attempts/0/end/" not in c.calls[-1]["stderr"]
    state_refusal(c, lambda s: changed(s, "attempts", 0, "inputs", [{"name": "no payload"}]),
                  names="/attempts/0/inputs/0 bad_value")
    assert "/attempts/0/inputs/0/" not in c.calls[-1]["stderr"]


def attempt_major(c: Context) -> None:
    def patch(s: dict[str, Any]) -> bytes:
        a, b = attempt(1, result="abandoned"), attempt(2)
        a["end"]["reason"] = None
        b["lease"] += 1
        return json_bytes(s | {"attempts": [a, b], "next": 3})
    state_refusal(c, patch, names="reason")
    assert "lease" not in c.calls[-1]["stderr"]
