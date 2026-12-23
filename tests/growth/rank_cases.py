"""K rank fetching, canonical snapshots, and S6 intake."""
from __future__ import annotations

from collections.abc import Callable
import json
import os
from pathlib import Path
from random import Random
import stat
from typing import Any

from .fixture import END_DATE, START_DATE, WINDOW, Http, api, count, counts_url, ranking, snapshot
from .harness import MIB, NOW, Case, Context, add, empty_state, equal, json_bytes, put, sha, tree, utc

WINDOW_DOC = {"start": START_DATE, "end": END_DATE, "downloads": 123}


def verify_rank(c: Context, entries: list[tuple[str, int]], source: str, now: int, *args: str) -> Path:
    expected = json_bytes(ranking(entries, fetched=now, source=source))
    digest = sha(expected)
    path = c.state / "rankings" / (digest + ".json")
    c.call("rank", *args, now=now).expect(0, out=f"Ranked {len(entries)} npm packages by downloads "
                       f"{START_DATE}..{END_DATE} (snapshot {digest[:12]})\n")
    equal(path.read_bytes(), expected, "snapshot exact canonical bytes")
    equal(c.read(), empty_state() | {"ranking": digest}, "state refers to the snapshot hash")
    equal(stat.S_IMODE(path.stat().st_mode), 0o644, "ranking mode")
    return path


def default_rank(c: Context) -> None:
    c.config(ranking_size=2)
    net = Http(c)
    net.answer(api(2), ["u", "bad/name", "z", "@sc/pkg"])
    net.answer(WINDOW, WINDOW_DOC)
    batch, scoped = counts_url("u", "z"), counts_url("@sc/pkg")
    net.answer(batch, {"u": count("u", 30), "z": count("z", 30)})
    net.answer(scoped, count("@sc/pkg", 30))
    path = verify_rank(c, [("@sc/pkg", 30), ("u", 30)], "ecosyste.ms npmjs.org package_names downloads 2", NOW)
    calls = net.calls()
    equal([r["url"] for r in calls[:2]], [api(2), WINDOW], "candidate source, then common window")
    equal(sorted(r["url"] for r in calls[2:]), sorted([batch, scoped]), "batch plus scoped singleton")
    for i, row in enumerate(calls):
        net.argv(i, row["url"], 16 * MIB if i == 0 else MIB, 60)
    first = (path.stat().st_ino, path.stat().st_mtime_ns)
    verify_rank(c, [("@sc/pkg", 30), ("u", 30)], "ecosyste.ms npmjs.org package_names downloads 2", NOW)
    equal((path.stat().st_ino, path.stat().st_mtime_ns), first, "same digest file was kept")
    saved = tree(c.state)
    c.call("status").expect(0).has(f"snapshot {path.stem[:12]}: 2 ranked, {START_DATE}..{END_DATE}, fetched {utc(NOW)}")
    equal(len(net.calls()), 8, "status makes no HTTP request")
    equal(tree(c.state), saved, "status no writer effect")


def file_single(c: Context) -> None:
    c.config()
    data = b"single\n"
    names = put(c.work / "names", data)
    net = Http(c)
    net.answer(WINDOW, WINDOW_DOC)
    url = counts_url("single")
    net.answer(url, count("single", 0))
    verify_rank(c, [("single", 0)], "file " + sha(data), NOW, "--candidates", str(names))
    net.expect(WINDOW, url)
    net.argv(1, url, MIB, 60)


def generated_rank(c: Context) -> None:
    c.config(ranking_size=5)
    rng = Random(c.suite.seed ^ 0x4B)
    names = [f"z{i:03d}" for i in range(129)]
    rng.shuffle(names)
    known = {s: rng.randrange(4) if i not in (2, 8) else None for i, s in enumerate(names)}
    data = "".join(s + "\n" for s in names).encode()
    file = put(c.work / "candidates", data)
    net = Http(c)
    net.answer(WINDOW, WINDOW_DOC)
    net.count_answers(known)
    pairs = [(name, n) for name, n in known.items() if n is not None]
    reference = sorted(pairs, key=lambda p: (-p[1], p[0].encode()))[:5]
    verify_rank(c, reference, "file " + sha(data), NOW, "--candidates", str(file))
    calls = net.calls()
    equal(calls[0]["url"], WINDOW, "window")
    got: list[str] = []
    for row in calls[1:]:
        batch = row["url"].rsplit("/", 1)[-1].split(",")
        assert 1 <= len(batch) <= 128 and row["mapped"], row
        got.extend(batch)
    equal(got, names, "download requests partition candidates only once")


def preserve(c: Context, status: int | str, *, phase: str = "counts", reason: str = "",
             body: Any = None, rc: int = 0, err: str = "", size: int | None = None) -> None:
    c.config()
    old = snapshot(c, [("old", 5)], fetched=NOW - 1)
    before = c.seed(ranking=old)
    files = tree(c.state / "rankings")
    h = Http(c)
    source, fetch = api(), counts_url("good")
    urls = [source, WINDOW, fetch]
    target = {"source": source, "window": WINDOW, "counts": fetch}[phase]
    h.answer(source, ["good"])
    h.answer(WINDOW, WINDOW_DOC)
    h.answer(fetch, count("good", 1))
    h.answer(target, status=status, data=body if body is not None else b"", rc=rc, err=err, size=size)
    run = c.call("rank").expect(2, out="")
    assert run.err.strip(), "rank refusals explain why"
    if err:
        assert "not a result" not in run.err, run.err
    if reason:
        run.has(reason, stderr=True)
    if phase != "source":
        run.has(target, stderr=True)
    h.expect(*urls[:urls.index(target) + 1])
    equal(c.doc.read_bytes(), before, "last successful snapshot pointer")
    equal(tree(c.state / "rankings"), files, "no snapshot on rank failure")


def no_counts(c: Context, scoped: bool) -> None:
    c.config()
    h = Http(c)
    h.answer(WINDOW, WINDOW_DOC)
    names = ["@s/only"] if scoped else ["a", "b"]
    url = counts_url(*names)
    h.answer(url, status=404) if scoped else h.answer(url, {name: None for name in names})
    file = put(c.work / "candidates", "\n".join(names) + "\n")
    c.call("rank", "--candidates", str(file)).expect(2, out="").has("no candidate has a download count", stderr=True)
    h.expect(WINDOW, url)
    assert not c.doc.exists(), "failed rank established a current snapshot"


def candidate_file(c: Context, data: bytes, *, line: int | None = None, node: str = "file") -> None:
    c.config()
    h = Http(c)
    path = c.work / "candidates"
    if node == "link":
        path.symlink_to(put(c.work / "real", b"good\n"))
    elif node == "fifo":
        os.mkfifo(path)
    elif node != "missing":
        put(path, data)
    r = c.call("rank", "--candidates", str(path), timeout=8).expect(2, out="")
    if line is not None:
        r.has(f"line {line}", stderr=True)
    h.expect()
    assert not c.doc.exists()


def damaged_rank(c: Context, name: str) -> None:
    h = Http(c)
    doc = ranking([("two", 4), ("one", 3)])
    if name == "order":
        doc["entries"].reverse()
    elif name == "tie-order":
        doc["entries"][1]["downloads"] = 4
    elif name == "repeat":
        doc["entries"][1]["pkg"] = "two"
    elif name == "nontransport":
        doc["entries"][1]["pkg"] = "@malformed"
    elif name == "window":
        doc["period"]["end"] = "2026-07-15"
    elif name == "empty":
        doc["entries"] = []
    elif name == "count":
        doc["entries"][0]["downloads"] = -1
    elif name == "schema":
        doc["schema"] = 2
    elif name == "fetched":
        doc["fetched"] = -1
    data = json_bytes(doc)
    if name == "noncanonical":
        data = json.dumps(doc).encode() + b"\n"
    elif name == "oversize":
        data += b" " * (16 * MIB)
    digest = "f" * 64 if name == "mismatch" else sha(data)
    path = c.state / "rankings" / (digest + ".json")
    if name == "link":
        path.parent.mkdir(parents=True)
        path.symlink_to(put(c.work / "real-ranking", data))
    elif name != "missing":
        put(path, data)
    old = c.seed(ranking=digest)
    c.call("next").expect(2, out="").has(str(path), stderr=True)
    h.expect()
    equal(c.doc.read_bytes(), old, "damaged ranking not repaired")
    assert not (c.state / ".fvdep-grow.lock").exists()


def register(cases: list[Case]) -> None:
    def case(id: str, clause: str, description: str, f: Callable[[Context], None]) -> None:
        add(cases, "rank." + id, clause, description, f)

    case("default", "K1 K2 K3 S2 S6 I7 C4", "reranks candidate page; exact curl argv, snapshot bytes and immutable reuse", default_rank)
    case("singleton", "K1 K2 K3 T3.singleton-batch", "one count object, including zero downloads", file_single)
    case("order-property", "K2 K3 S6", "129 shuffled candidates: batch cap, ties, skips and independent rank oracle", generated_rank)
    case("all-null", "K2 K3", "bulk null counts excluded; no snapshot", lambda c: no_counts(c, False))
    case("all-404", "K2 K3 T3.http-faults", "single scoped 404 excluded; no snapshot", lambda c: no_counts(c, True))
    for name, data, line in [("no-final-lf", b"one", 1), ("repeat", b"one\none\n", 2),
                             ("empty-line", b"one\n\n", 2), ("bad-name", b"@g/x/y\n", 1),
                             ("crlf", b"one\r\n", 1), ("empty-file", b"", None),
                             ("too-many", b"".join(f"a{i}\n".encode() for i in range(10001)), 10001),
                             ("over-file-cap", b"#" * (MIB + 1), None)]:
        case("candidate-" + name, "K1", "refuses bad candidate-file input before requests",
             lambda c, data=data, line=line: candidate_file(c, data, line=line))
    for node in ("link", "fifo", "missing"):
        case("candidate-" + node, "K1 U5.S1", "candidate file refusal without a fetch",
             lambda c, node=node: candidate_file(c, b"", node=node))
    for name, body in [("non-array", {}), ("non-string", [1, "good"]), ("repeated", ["good", "good"]),
                       ("no-name", ["-bad", "@bad"]), ("fraction", b'["good",1.2]')]:
        case("page-" + name, "K1 K3", "candidate page refused and current ranking preserved",
             lambda c, body=body: preserve(c, 200, phase="source", body=body))
    for name, body in [("date", WINDOW_DOC | {"end": "2026-02-29"}), ("not-week", WINDOW_DOC | {"end": "2026-07-15"}),
                       ("negative", WINDOW_DOC | {"downloads": -1}), ("string", WINDOW_DOC | {"downloads": "5"})]:
        case("window-" + name, "K2 S6", "invalid common window stops before per-package counts",
             lambda c, body=body: preserve(c, 200, phase="window", body=body))
    for name, body in [("wrong-package", count("other", 3)), ("wrong-window", count("good", 3, end="2026-07-15")),
                       ("negative", count("good", -1)), ("too-big-int", count("good", 2**53)),
                       ("bulk-not-singleton", {"good": count("good", 1)})]:
        case("count-" + name, "K2 T3.http-faults", "HTTP 200 with bad count object is a failed rank",
             lambda c, body=body: preserve(c, 200, body=body))
    for code in (302, 429, 503):
        tags = "T3.http-redirect" if code == 302 else "T3.http-faults"
        case(f"http-{code}", f"I7 K2 K3 {tags}", "one HTTP refusal, no follow or retry, prior ranking retained",
             lambda c, code=code: preserve(c, code, reason=f"HTTP {code}"))
    case("curl-timeout", "I7 K2 C5 T3.http-faults", "nonzero curl: first line escaped, no retry",
         lambda c: preserve(c, "000", rc=28, err="timed\t" + chr(27) + "out\nnot a result\n", reason=r"timed\t\u001Bout"))
    case("bad-http-code", "I7 K2 T3.http-faults", "malformed curl status is not parsed as 200",
         lambda c: preserve(c, "200X", body=count("good", 1)))
    case("rechecks-size", "I7 K2", "a curl reporting 200 with 1 MiB + 1 still refuses",
         lambda c: preserve(c, 200, size=MIB + 1))
    for name in ("order", "tie-order", "repeat", "nontransport", "window", "empty", "count", "schema",
                 "fetched", "noncanonical", "oversize", "mismatch", "link", "missing"):
        case("damaged-" + name, "S6 C3", "referenced snapshot rejected without HTTP or repair",
             lambda c, name=name: damaged_rank(c, name))