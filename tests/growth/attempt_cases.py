"""Attempt input, finish, attach, and fences outside the judge."""
from __future__ import annotations

from collections.abc import Callable
import os
import stat

from .fixture import STANDARD
from .harness import FIXTURE_KEY, MIB, NOW, Case, Context, add, attempt, equal, json_bytes, put, rec, sha, utc
from .scheduler_cases import started


def settle_occurrence(c: Context) -> None:
    _, base = started(c)
    target = "npm:fixture-grow"
    c.call("queue", "remove", target, now=NOW + 5).expect(0, out=f"Removed {target}\n")
    c.call("queue", "add", target, now=NOW + 6).expect(0, out=f"Queued {target}\n")
    replacement = c.read()["queue"]
    equal(replacement[0]["id"], 2, "fresh occurrence")
    data = b"session notes\n"
    name = "help.md"
    drop = put(c.at() / "drop" / name, data)
    c.call("finish", "1", "--decline", "not in scope", now=(NOW + 60, NOW + 61)).expect(
        0, out=f"ATTEMPT 1 {FIXTURE_KEY} declined: not in scope\n")
    s = c.read()
    equal(s["queue"], replacement, "decline removes captured occurrence, not same-spelled replacement")
    equal(s["attempts"][0]["end"], {"admission": None, "at": NOW + 61, "charged": 2,
          "reason": "not in scope", "result": "declined", "tip": None})
    equal(s["attempts"][0]["files"], [rec(name, data)])
    equal((c.at() / "record" / "files" / name).read_bytes(), data)
    equal(drop.read_bytes(), data, "drop belongs to the session")
    equal(c.ref("attempt/1"), base, "finish leaves the draft branch")
    equal(c.ref("admitted/1"), "")


def decline(c: Context) -> None:
    started(c)
    reason = "é" * 512
    c.call("finish", "1", "--decline", reason, now=NOW).expect(
        0, out=f"ATTEMPT 1 {FIXTURE_KEY} declined: {reason}\n")
    s = c.read()
    equal(s["queue"], [], "captured occurrence removed")
    equal(s["attempts"][0]["end"]["charged"], 0, "no elapsed seconds charges zero")


def abandon(c: Context) -> None:
    _, base = started(c)
    c.call("finish", "1", "--abandon", "continue later", now=NOW + 60).expect(
        0, out=f"ATTEMPT 1 {FIXTURE_KEY} abandoned: continue later\n")
    s = c.read()
    equal(s["attempts"][0]["end"]["charged"], 1, "exact minute not rounded again")
    assert s["queue"] and c.ref("attempt/1") == base
    c.call("start", now=NOW + 61).expect(0).has(f"ATTEMPT 2 {FIXTURE_KEY}\n")
    equal(c.read()["attempts"][0], s["attempts"][0], "ended entry immutable under a new start")


def attach(c: Context) -> None:
    started(c)
    files = {"transcript.jsonl": b'{"role":"tester"}\n', "help.md": b"help\n", "Z" * 128: b"length boundary\n"}
    for name, data in files.items():
        put(c.at() / "drop" / name, data)
    names = sorted(files)
    c.call("attach", "1", now=NOW + 2).expect(0, out="".join(f"Attached {n} sha256 {sha(files[n])}\n" for n in names))
    before = c.read()
    equal(before["attempts"][0]["files"], [rec(n, files[n]) for n in names], "intake sorted by name bytes")
    for n in names:
        p = c.at() / "record" / "files" / n
        equal(p.read_bytes(), files[n])
        equal(stat.S_IMODE(p.stat().st_mode), 0o600)
    inode = c.doc.stat().st_ino
    c.call("attach", "1", now=NOW + 3).expect(0, out="")
    equal((c.doc.stat().st_ino, c.read()), (inode, before), "idempotent attach, no replace")
    c.call("finish", "1", "--abandon", "stopped", now=NOW + 8).expect(0)
    before = c.read()["attempts"][0]
    review = b"fidelity findings\n"
    put(c.at() / "drop" / "review.md", review)
    c.call("attach", "1", now=NOW + 2400).expect(0, out=f"Attached review.md sha256 {sha(review)}\n")
    after = c.read()["attempts"][0]
    equal(after, before | {"files": before["files"] + [rec("review.md", review)]}, "ended attach only appends files")


def drop_changed(c: Context) -> None:
    started(c)
    name = "transcript.jsonl"
    path = put(c.at() / "drop" / name, b"before")
    c.call("attach", "1", now=NOW + 1).expect(0)
    before = c.authoritative()
    put(path, b"after")
    put(c.at() / "drop" / "00-new", b"this also must not be published")
    c.call("attach", "1", now=NOW + 2).expect(2).has(f"io: drop/{name} changed since it was recorded", stderr=True)
    equal(c.authoritative(), before, "a changed drop doesn't publish earlier staged names")
    equal((c.at() / "record" / "files" / name).read_bytes(), b"before")


def bad_drop(c: Context, mode: str) -> None:
    started(c)
    d = c.at() / "drop"
    put(d / "00-good", b"valid but not published")
    path = d / {"reserved": "admission.txt", "dot": ".hidden", "cc": "invalid" + chr(0x85) + "name",
                "name-length": "z" * 129}.get(mode, "zbad")
    if mode == "link":
        path.symlink_to(put(c.work / "outside-drop", b"not read through link"))
    elif mode == "directory":
        path.mkdir()
    elif mode == "fifo":
        os.mkfifo(path)
    elif mode == "count":
        for i in range(64):
            put(d / f"n{i:02d}", b"")
    elif mode in ("file-cap", "batch-cap"):
        for i in range(1 if mode == "file-cap" else 4):
            with (d / f"sparse{i}").open("wb") as f:
                f.truncate(64 * MIB + (1 if mode == "file-cap" else 0))
    else:
        put(path, b"bad name")
    before = c.authoritative()
    r = c.call("attach", "1", now=NOW + 1).expect(2, out="").has("io:", stderr=True)
    if mode in ("reserved", "dot", "name-length", "link", "directory", "fifo"):
        r.has(path.name, stderr=True)
    elif mode == "cc":
        r.has(r"invalid\u0085name", stderr=True)
        assert chr(0x85) not in r.err, r
    equal(c.authoritative(), before, "no partial drop-copy commit")


def recorded_limit(c: Context) -> None:
    started(c)
    a = c.read()["attempts"][0]
    a["files"] = [rec(f"previous-{i}", b"") for i in range(64)]
    for f in a["files"]:
        put(c.at() / "record" / "files" / f["name"], b"")
    put(c.doc, json_bytes(c.read() | {"attempts": [a]}))
    put(c.at() / "drop" / "new", b"one too many")
    before = c.authoritative()
    c.call("attach", "1").expect(2).has("io: attempt 1 holds 64 files", stderr=True)
    equal(c.authoritative(), before)


def add_input(c: Context) -> None:
    h, _ = started(c)
    path = "a:b,c!.txt"
    url = "https://std.example.invalid/path/" + path + "?omit=query"
    data = b"standard\x00\x7f\n"
    h.answer(url, data)
    name = "4-abc.txt"
    c.call("input", "1", url, now=NOW + 1).expect(0, out=f"Input {name} sha256 {sha(data)} ({len(data)} bytes)\n")
    equal((c.at() / "inputs" / name).read_bytes(), data, "verbatim input")
    equal(stat.S_IMODE((c.at() / "inputs" / name).stat().st_mode), 0o600)
    a = c.read()["attempts"][0]
    equal(a["inputs"][-1], rec(name, data) | {"url": url, "at": NOW + 1})
    h.argv(len(h.calls()) - 1, url, 64 * MIB, 300)


def input_names(c: Context) -> None:
    h, _ = started(c)
    urls = ["https://std.example.invalid/x/", "https://std.example.invalid/" + "x" * 101]
    for i, (url, seg) in enumerate(zip(urls, ("input", "x" * 100), strict=True), 4):
        h.answer(url, b"x")
        c.call("input", "1", url).expect(0, out=f"Input {i}-{seg} sha256 {sha(b'x')} (1 bytes)\n")


def input_limit(c: Context) -> None:
    h, _ = started(c)
    h.answer(STANDARD, b"q")
    for i in range(4, 17):
        c.call("input", "1", STANDARD).expect(0).has(f"Input {i}-standard.txt sha256 ")
    before = c.authoritative()
    c.call("input", "1", STANDARD).expect(2, out="")
    equal(c.authoritative(), before, "17th input not published")
    equal(len(c.read()["attempts"][0]["inputs"]), 16)


def input_bad_urls(c: Context) -> None:
    h, _ = started(c)
    before_http = h.calls()
    before = c.authoritative()
    # Build the userinfo example without a credential-shaped literal.
    userinfo = "https://" + "fixture" + ":" + "token" + "@" + "example.invalid/source"
    for url in ("http://example.invalid", userinfo, "https://example.invalid/a b", "https://example.invalid/" + "x" * 2049):
        c.call("input", "1", url).expect(2, out="")
    equal(c.authoritative(), before)
    equal(h.calls(), before_http, "a refused URL never reaches curl")


def input_failure(c: Context, code: int, *, size: int | None = None) -> None:
    h, _ = started(c)
    h.answer(STANDARD, status=code, size=size)
    before = c.authoritative()
    c.call("input", "1", STANDARD, now=NOW + 1).expect(2, out="").has(f"fetch: {STANDARD}:", stderr=True)
    equal(c.authoritative(), before)
    equal([r["url"] for r in h.calls()].count(STANDARD), 1, "one request, never retry or follow")


def expired(c: Context) -> None:
    h, _ = started(c)
    h.answer(STANDARD, b"never requested")
    put(c.at() / "drop" / "transcript.jsonl", b"never ingested")
    before = c.authoritative()
    stop = f"attempt 1 is not live: expired at {utc(NOW + 600)}"
    for argv in (("input", "1", STANDARD), ("admit", "1"), ("finish", "1", "--decline", "late"), ("attach", "1")):
        c.call(*argv, now=NOW + 600).expect(2, out="").has(stop, stderr=True)
        equal(c.authoritative(), before, "past cutoff: byte-identical evidence and refs")
    assert STANDARD not in [r["url"] for r in h.calls()]
    c.call("start", now=NOW + 601).expect(0).has("ATTEMPT 2 ")
    after = c.authoritative()
    c.call("attach", "1", now=NOW + 601).expect(2).has("attempt 1 is not live: superseded", stderr=True)
    equal(c.authoritative(), after)


def crosses_cutoff(c: Context, cmd: str) -> None:
    h, _ = started(c)
    put(c.at() / "drop" / "help.md", b"do not publish")
    h.answer(STANDARD, b"fetched before fence")
    before = c.authoritative()
    args = {"input": ("1", STANDARD), "finish": ("1", "--abandon", "interrupted"), "attach": ("1",)}
    c.call(cmd, *args[cmd], now=(NOW + 599, NOW + 600)).expect(2, out="").has("is not live: expired at", stderr=True)
    equal(c.authoritative(), before, "commit cutoff rolls back every authoritative effect")
    if cmd == "input":
        equal(h.calls()[-1]["url"], STANDARD, "first fence passed and work staged")


def already_ended(c: Context) -> None:
    h, _ = started(c)
    c.call("finish", "1", "--abandon", "once").expect(0)
    before = c.authoritative()
    for args in (("admit", "1"), ("finish", "1", "--decline", "twice"), ("input", "1", STANDARD)):
        c.call(*args, now=NOW + 1).expect(2).has("attempt 1 is not live: ended abandoned", stderr=True)
        equal(c.authoritative(), before)
    assert STANDARD not in [r["url"] for r in h.calls()]


def latest_status(c: Context) -> None:
    c.config()
    ended = [attempt(i, key=f"npm:prior-{i:02d}@1.2.3", started=NOW - 86400, result="abandoned") for i in range(1, 13)]
    before = c.seed(attempts=ended, next=13, qnext=2)
    r = c.call("status").expect(0).has("budget 0/480 minutes today").has("queue 0 entries").has(f"MiB on {c.state}")
    for a in ended[:2]:
        assert a["target"] not in r.out, r.out
    for a in ended[2:]:
        r.has(a["target"])
    equal(c.doc.read_bytes(), before)
    assert not (c.state / ".fvdep-grow.lock").exists()


def register(cases: list[Case]) -> None:
    def case(id: str, clauses: str, desc: str, check: Callable[[Context], None]) -> None:
        add(cases, "attempt." + id, clauses, desc, check)

    case("queue-occurrence", "Q3 Q5 A6 B4 R3", "removal and re-add preserve new occurrence when original attempt declines", settle_occurrence)
    case("decline", "Q5 A6 B4 R1 C1", "decline removes captured queue entry, zero charges zero, 1024-byte reason", decline)
    case("abandon", "A6 A9 E1 B4 R1", "abandon retains queue and branch, no backoff, full minute charged once", abandon)
    case("attach", "S2 A8 A9 R3 R5", "bytes, modes, stable duplicate, ended attach appends review only", attach)
    case("drop-changed", "R3 T3.drop-changed-reserved", "altered recorded name refuses entire new drop batch", drop_changed)
    for mode in ("reserved", "link", "directory", "fifo", "dot", "cc", "name-length", "count", "file-cap", "batch-cap"):
        case("drop-" + mode, "R3 C5 T3.drop-changed-reserved", "invalid drop entry refuses before any copy",
             lambda c, mode=mode: bad_drop(c, mode))
    case("file-limit", "S7 A8 R3", "65th distinct retained name refuses, with prior record untouched", recorded_limit)
    case("input", "A7 I4 I6 I7 S2", "verbatim input and metadata; safe name strips characters and query", add_input)
    case("input-names", "A7", "empty last segment fallback and 100-byte segment cap", input_names)
    case("input-limit", "S4 A7", "16 input slots include start's initial files; 17th refused", input_limit)
    case("input-urls", "I4 I7 S4", "invalid scheme, userinfo, whitespace and length refuse", input_bad_urls)
    case("input-404", "A7 I4 I7 T3.http-faults", "input 404 is not a registry skip; nothing committed", lambda c: input_failure(c, 404))
    case("input-over-cap", "A7 I4 I7", "rejects 64 MiB + 1 even after successful curl", lambda c: input_failure(c, 200, size=64 * MIB + 1))
    case("expired", "A1 A3 A4 F4 T3.interrupted-attempt", "all four fenced at cutoff, later committing start supersedes, no post-fence writes", expired)
    for cmd in ("input", "finish", "attach"):
        case("crosses-" + cmd, "A2 A4 B6 T3.interrupted-attempt", "preflight passes but commit clock expires; state and evidence unchanged",
             lambda c, cmd=cmd: crosses_cutoff(c, cmd))
    case("ended", "A4 A9", "ended attempt refuses input/admit/finish without touching its record", already_ended)
    case("status-last-ten", "C4 S3 B1", "only ten latest ends, no network or writer lock", latest_status)