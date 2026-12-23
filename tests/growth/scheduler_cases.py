"""E/B selection, budget and cutoff, plus I1–I3 start inputs."""
from __future__ import annotations

from collections.abc import Callable
import json
from random import Random
import stat
from typing import Any

from .fixture import (PACKAGE, PKG, SOURCE, SOURCE_BYTES, SRI, VERSION, Http, bare, fx,
                      index_repo, log_rows, metadata, registry, snapshot, tarball, watch_tool)
from .harness import (FIXTURE_KEY, MAX_ID, MIB, NOW, Case, Context, add, attempt, equal, git,
                      json_bytes, queue, rec, tree, utc)


def started(c: Context, *, key: str = FIXTURE_KEY, target: str = "npm:" + PKG) -> tuple[Http, str]:
    c.config(attempt_minutes=10, daily_minutes=50)
    _, base = index_repo(c)
    h = Http(c)
    h.package(tag=VERSION if "@" in target[4:] and not target[4:].startswith("@") else "latest")
    c.seed(queue=queue(target), qnext=2)
    c.call("start").expect(0).has(f"ATTEMPT 1 {key}\n")
    return h, base


def queue_then_rank(c: Context) -> None:
    _, base = index_repo(c)
    c.config(attempt_minutes=10)
    rank = snapshot(c, [("rank-first", 30), (PKG, 20)])
    state = c.seed(queue=queue("npm:gone@2.3", "npm:" + PKG + "#strict"), qnext=3, ranking=rank)
    h = Http(c)
    h.answer(registry("gone", "2.3"), status=404)
    registry_bytes = h.package(document=metadata(extra="L" * (65536 + 1)))
    key = FIXTURE_KEY + "#strict"
    wanted = f"skip npm:gone@2.3: unavailable: no such version\nNEXT {key} (queue, 10 minutes until {utc(NOW + 600)})\n"
    baseline = tree(c.state)
    c.call("next").expect(0, out=wanted)
    equal(tree(c.state), baseline, "next no scratch or authoritative write")
    h.expect(registry("gone", "2.3"), registry())
    run = c.call("start").expect(0)
    for line in [f"ATTEMPT 1 {key}", f"base {base}", f"branch refs/heads/attempt/1 in {c.repo}",
                 f"inputs {c.at() / 'inputs'}", f"drop {c.at() / 'drop'}", f"cutoff {utc(NOW + 600)} (10 minutes)"]:
        assert line in run.out.splitlines(), run.out
    h.expect(registry("gone", "2.3"), registry(), registry("gone", "2.3"), registry(), tarball(), SOURCE)
    h.argv(4, tarball(), 256 * MIB, 300)
    h.argv(5, SOURCE, 256 * MIB, 300)
    old = c.read()
    a = old["attempts"][0]
    equal(old | {"attempts": [], "next": 1}, json.loads(state), "only new attempt and next change")
    expected_inputs = []
    for name, url, data in [("registry.json", registry(), registry_bytes), ("package.tgz", tarball(), PACKAGE),
                            ("source.tar.gz", SOURCE, SOURCE_BYTES)]:
        p = c.at() / "inputs" / name
        equal(p.read_bytes(), data, name)
        equal(stat.S_IMODE(p.stat().st_mode), 0o600, name + " mode")
        expected_inputs.append(rec(name, data) | {"at": NOW, "url": url})
    equal(a, attempt(key=key, base=base, queued=2) | {"inputs": expected_inputs}, "committed attempt")
    equal(c.ref("attempt/1"), base, "branch at main, no new commit")
    for name in ("drop", "record"):
        assert (c.at() / name).is_dir()
    equal([stat.S_IMODE((c.state / d).stat().st_mode) for d in ("attempts", "stage") if (c.state / d).exists()],
          [0o700] * (1 + int((c.state / "stage").exists())), "private directories")
    equal(sorted(p.name for p in (c.at() / "inputs").iterdir()), ["package.tgz", "registry.json", "source.tar.gz"],
          "fvdep-grow stores, never extracts")


def rank_after_queue(c: Context) -> None:
    index_repo(c, schema=1)
    c.seed(queue=queue("npm:q"), qnext=2, ranking=snapshot(c, [(PKG, 30), ("unreached", 1)]))
    h = Http(c)
    h.answer(registry("q"), status=404)
    h.package()
    wanted = ("skip npm:q: unavailable: no such version\n"
              f"NEXT {FIXTURE_KEY} (ranking, 240 minutes until {utc(NOW + 240 * 60)})\n")
    c.call("next").expect(0, out=wanted)
    h.expect(registry("q"), registry())


def deadlines(c: Context) -> None:
    h = Http(c)
    c.seed(attempts=[attempt()], next=2, qnext=2, queue=queue(FIXTURE_KEY))
    busy = f"attempt 1 ({FIXTURE_KEY}) is live until {utc(NOW + 600)}"
    c.call("next", now=NOW + 599).expect(0, out=f"NOTHING TO DO: {busy}\n")
    c.call("start", now=NOW + 599).expect(2).has("busy: " + busy, stderr=True)
    # The same state now asks for the base; absent repo stops before HTTP.
    r = c.call("next", now=NOW + 600).expect(2)
    assert "is live until" not in r.out + r.err, r
    h.expect()


def exhausted(c: Context) -> None:
    h = Http(c)
    before = c.seed(next=MAX_ID + 1, queue=queue("npm:a"), qnext=2)
    c.call("start").expect(2, out="").has("attempt numbers are exhausted", stderr=True)
    h.expect()
    equal(c.doc.read_bytes(), before)
    assert not (c.state / ".fvdep-grow.lock").exists()


def resolve_memo(c: Context) -> None:
    index_repo(c)
    h = Http(c)
    c.config(resolve_limit=1)
    c.seed(queue=queue("npm:x", "npm:x#v", "npm:y"), qnext=4)
    h.answer(registry("x"), status=404)
    before = tree(c.state)
    for cmd in ("next", "start"):
        c.call(cmd).expect(0, out=("skip npm:x: unavailable: no such version\n"
                   "skip npm:x#v: unavailable: no such version\n"
                   "NOTHING TO DO: resolve limit 1 reached (2 candidates walked)\n"))
    h.expect(registry("x"), registry("x"))
    equal(tree(c.state), before, "unavailable skips are not recorded")


def listed(c: Context) -> None:
    pub, removed, preview = "npm:exists@1.2.3", "npm:retired@1.2.3", "npm:preview@1.2.3"
    rows = [fx.Profile(id=pub, pname="Npm.Exists").row(),
            fx.Profile(id=preview, pname="Npm.Preview", area="preview", proofs_mode="none").row()]
    document = fx.index(rows)
    document["removed"] = [{"id": removed, "version": "1.0.0", "kind": "profile", "digest": "a" * 64,
                            "toolchain": fx.TOOLCHAIN, "last_commit": "c" * 40}]
    document["notices"] = [{"id": p, "version": "1.0.0", "reason": "fixture retraction", "replacement": None}
                           for p in (pub, removed)]
    index_repo(c, document)
    c.config()
    q = queue("npm:exists", "npm:retired", "npm:preview", "npm:exists@1.2.4")
    c.seed(queue=q, qnext=5)
    h = Http(c)
    for pkg in ("exists", "retired", "preview"):
        h.package(pkg)
    h.package("exists", "1.2.4", tag="1.2.4")
    r = c.call("next").expect(0)
    equal(r.out.splitlines()[:2], [f"skip npm:exists: listed: the library lists {pub}",
                                  f"skip npm:retired: listed: the library lists {removed}"], "listed skip order")
    r.has(f"NEXT {preview} (queue,")
    c.seed(queue=[q[3]], qnext=5)
    c.call("next").expect(0).has("NEXT npm:exists@1.2.4 (queue,")
    h.expect(registry("exists"), registry("retired"), registry("preview"), registry("exists", "1.2.4"))


def old_results(c: Context) -> None:
    index_repo(c)
    h = Http(c)
    at = NOW - 3600
    a, d = "npm:a@1.2.3", "npm:d@1.2.3"
    records = [attempt(n, key=key, started=at, result=result) for n, key, result in
               ((1, a, "admitted"), (2, d, "declined"), (3, a, "admitted"), (4, d, "declined"))]
    rank = snapshot(c, [("a", 4), ("d", 2)])
    c.seed(attempts=records, ranking=rank, qnext=2, next=5)
    h.package("a")
    h.package("d")
    c.call("next").expect(0, out=("skip npm:a: admitted at attempt 3\nskip npm:d: declined at attempt 4\n"
                                  "NOTHING TO DO: no eligible candidate (0 queued, 2 ranked)\n"))
    c.seed(attempts=records, queue=queue("npm:d"), ranking=rank, qnext=2, next=5)
    c.call("next").expect(0).has(f"NEXT {d} (queue,")
    h.expect(registry("a"), registry("d"), registry("d"))


def backoff(c: Context) -> None:
    index_repo(c)
    h = Http(c)
    h.package()
    c.config(backoff_hours=1, backoff_max_hours=3)
    rng = Random(c.suite.seed ^ 0xB4)
    for k in (1, 2, 3, 12, 64):
        latest = NOW - 2000
        ends = [("refused", "drafted")[rng.randrange(2)] for _ in range(k)]
        old = [attempt(i + 1, started=latest - k + i + 1, result=end) for i, end in enumerate(ends)]
        old.append(attempt(k + 1, started=latest + 1, result="abandoned"))
        old.append(attempt(k + 2, started=latest + 2, result="superseded", reserved=1))
        until = latest + min(2 ** (k - 1), 3) * 3600
        c.seed(attempts=old, next=k + 3, qnext=2, queue=queue("npm:" + PKG, added=latest))
        c.call("next", now=until - 1).expect(0).has(f"in backoff until {utc(until)}\n")
        c.call("next", now=until).expect(0).has(f"NEXT {FIXTURE_KEY} (queue,")
    equal(len(h.calls()), 10, "fresh registry decision per command")


def budget_days(c: Context) -> None:
    h = Http(c)
    midnight = NOW - NOW % 86400 + 86400
    c.config(attempt_minutes=3, daily_minutes=4)
    old = attempt(started=midnight-86400+60, result="abandoned", at=midnight-86400+121)
    c.seed(attempts=[old], next=2, queue=queue(FIXTURE_KEY), qnext=2)
    c.call("next").expect(0, out="NOTHING TO DO: budget (2 of 4 minutes used today)\n")
    c.call("start").expect(0, out="NOTHING TO DO: budget (2 of 4 minutes used today)\n")
    c.call("next", now=midnight - 59).expect(0, out="NOTHING TO DO: the UTC day ends in under a minute\n")
    h.expect()
    index_repo(c)
    h.package(tag=VERSION)
    c.call("next", now=midnight - 120).expect(0).has(f"(queue, 2 minutes until {utc(midnight)})")
    c.call("next", now=midnight).expect(0).has(f"(queue, 3 minutes until {utc(midnight + 180)})")
    h.expect(registry(PKG, VERSION), registry(PKG, VERSION))


def commit_clock(c: Context) -> None:
    h = Http(c)
    c.config(attempt_minutes=10, daily_minutes=10)
    index_repo(c)
    h.package()
    midnight = NOW - NOW % 86400 + 86400
    c.seed(queue=queue("npm:" + PKG), qnext=2)
    c.call("start", now=(midnight - 100, midnight - 60)).expect(0).has(f"cutoff {utc(midnight)} (1 minutes)")
    a = c.read()["attempts"][0]
    equal((a["started"], a["reserved"], a["lease"]), (midnight - 60, 1, midnight))
    c.call("finish", "1", "--abandon", "one second", now=(midnight - 60, midnight - 59)).expect(0)
    equal(c.read()["attempts"][0]["end"]["charged"], 1, "settled at commit, ceil")


def virtual_takeover(c: Context) -> None:
    h, base = started(c)
    c.config(attempt_minutes=10, daily_minutes=40)
    cutoff = NOW + 600
    before = c.authoritative()
    read = c.call("next", now=cutoff).expect(0)
    equal(read.out.splitlines()[0], f"attempt 1 ({FIXTURE_KEY}) passed its cutoff at {utc(cutoff)}: "
          "the next committing start records it superseded", "virtual expiry before selection")
    read.has(f"NEXT {FIXTURE_KEY} (queue,")
    equal(c.authoritative(), before, "next does not settle")
    c.call("start", now=cutoff + 5).expect(0).has(f"ATTEMPT 2 {FIXTURE_KEY}\n")
    a, b = c.read()["attempts"]
    equal(a["end"], {"admission": None, "at": cutoff, "charged": 10, "reason": None,
                     "result": "superseded", "tip": None}, "takeover charges full reservation at lease")
    equal(b["n"], 2)
    assert b["end"] is None and b["started"] == cutoff + 5
    equal(c.ref("attempt/1"), base)
    equal(c.ref("attempt/2"), base)
    c.call("status", now=cutoff + 5).expect(0).has("budget 20/40 minutes today (10 reserved by attempt 2)")
    h.expect(registry(), tarball(), SOURCE, registry(), registry(), tarball(), SOURCE)


def commit_clock_backwards(c: Context) -> None:
    c.config()
    index_repo(c)
    h = Http(c)
    h.package()
    old = c.seed(queue=queue("npm:" + PKG), qnext=2)
    c.call("start", now=(NOW + 5, NOW - 1)).expect(2).has("before the state's latest time", stderr=True)
    equal(c.doc.read_bytes(), old)
    equal(c.ref("attempt/1"), "")
    c.call("next", now=NOW - 1).expect(2).has("before the state's latest time", stderr=True)
    h.expect(registry(), tarball(), SOURCE)


def clock_latest(c: Context) -> None:
    c.config()
    a = attempt()
    a["inputs"] = [{"absent": "no source", "url": None, "at": NOW + 10, "name": "source.tar.gz"}]
    a["stops"] = [{"kind": "growth", "at": NOW + 30, "tip": "3" * 40, "detail": "fixture stop"}]
    before = c.seed(attempts=[a], next=2, qnext=2)
    c.call("next", now=NOW + 29).expect(2).has("before the state's latest time", stderr=True)
    c.call("next", now=NOW + 30).expect(0).has("is live until")
    equal(c.doc.read_bytes(), before, "clock refusal or equality is nonmutating")


def bad_registry(c: Context, name: str) -> None:
    index_repo(c)
    h = Http(c)
    value = metadata()
    if name == "name":
        value["name"] = "other"
    elif name == "version":
        value["version"] = "7.0.0"
    elif name == "version-class":
        value["version"] = ".not-a-version"
    elif name == "key-cap":
        value["version"] = "7" * 250
    elif name == "archive-host":
        value["dist"]["tarball"] = "https://registry.npmjs.org.example.invalid/pkg.tgz"
    elif name == "no-integrity":
        value["dist"].pop("integrity")
    elif name == "multiple-token":
        value["dist"]["integrity"] = SRI + " " + SRI
    elif name == "padding":
        value["dist"]["integrity"] = SRI[:-2]
    elif name == "noncanonical-bits":
        value["dist"]["integrity"] = SRI[:-3] + "B=="
    elif name == "short-hash":
        value["dist"]["integrity"] = "sha512-" + "eA=="
    data = json_bytes(value)
    if name == "duplicate":
        data = data.replace(b'"name":', b'"name":"wrong","name":')
    elif name in ("fraction", "exponent", "int-cap", "depth"):
        bad = {"fraction": b"1.5", "exponent": b"1e1", "int-cap": b"9007199254740992",
               "depth": b"[" * 32 + b"0" + b"]" * 32}[name]
        data = b'{"extra":' + bad + b"," + data[1:]
    tag = VERSION if name == "version" else "latest"
    url = registry(PKG, tag)
    h.answer(url, data)
    target = FIXTURE_KEY if name == "version" else "npm:" + PKG
    old = c.seed(queue=queue(target), qnext=2)
    r = c.call("next").expect(0).has(f"skip {target}: unsupported:").has("no eligible candidate")
    if name in ("duplicate", "fraction", "exponent", "int-cap", "depth"):
        r.has("the registry document is outside fvdep's JSON profile")
    h.expect(url)
    equal(c.doc.read_bytes(), old, "deterministic refusal has no persistent record")


def registry_fault(c: Context) -> None:
    index_repo(c)
    h = Http(c)
    old = c.seed(queue=queue("npm:" + PKG, "npm:later"), qnext=3)
    h.answer(registry(), status=503)
    c.call("next").expect(2, out="").has(f"fetch: {registry()}: HTTP 503", stderr=True)
    h.expect(registry())
    equal(c.doc.read_bytes(), old)


def archive_integrity(c: Context) -> None:
    _, head = index_repo(c)
    h = Http(c)
    h.package()
    h.answer(tarball(), PACKAGE + b"changed")
    old = c.seed(queue=queue("npm:" + PKG), qnext=2)
    c.call("start").expect(2).has("integrity mismatch", stderr=True)
    equal(c.doc.read_bytes(), old)
    equal(c.refs(), [f"refs/heads/main {head}"])
    h.expect(registry(), tarball())
    assert not c.at().exists()


def upstream(c: Context, repository: Any, *, reason: bool = False, status: int = 200) -> None:
    index_repo(c)
    h = Http(c)
    h.package(document=metadata(repository=repository))
    h.answer(SOURCE, SOURCE_BYTES, status=status)
    c.seed(queue=queue("npm:" + PKG), qnext=2)
    c.call("start").expect(0).has("ATTEMPT 1 ")
    a = c.read()["attempts"][0]
    sources = [p for p in a["inputs"] if p["name"] == "source.tar.gz"]
    assert len(sources) == 1, a["inputs"]
    if reason or status != 200:
        assert sources[0]["absent"], sources
        equal(sources[0]["at"], NOW)
        assert not (c.at() / "inputs" / "source.tar.gz").exists()
    else:
        equal(sources[0], rec("source.tar.gz", SOURCE_BYTES) | {"at": NOW, "url": SOURCE})
        equal((c.at() / "inputs" / "source.tar.gz").read_bytes(), SOURCE_BYTES)
    h.expect(registry(), tarball(), *([] if reason else [SOURCE]))


def no_main(c: Context) -> None:
    bare(c)
    h = Http(c)
    c.seed(queue=queue("npm:" + PKG), qnext=2)
    c.call("next").expect(2, out="").has("the growth repository has no main: push main first", stderr=True)
    h.expect()


def base_index_fault(c: Context, mode: str) -> None:
    index_repo(c, mode=mode)
    h = Http(c)
    c.seed(queue=queue("npm:" + PKG), qnext=2)
    c.call("next").expect(2, out="").has("index.json", stderr=True)
    h.expect()


def git_settings(c: Context) -> None:
    base_repo, base = index_repo(c)
    h = Http(c)
    h.package()
    c.seed(queue=queue("npm:" + PKG), qnext=2)
    env, log, _ = watch_tool(c, "git", ["update-ref"])
    c.call("start", env=env | {"GIT_WORK_TREE": str(base_repo)}).expect(0).has(f"base {base}\n")
    rows = log_rows(log)
    assert rows, log
    for row in rows:
        equal((row["global"], row["nosystem"], row["selector"], row["own_group"]), ("/dev/null", "1", False, True))
        assert "core.hooksPath=/dev/null" in row["args"], row
    update = [row["args"] for row in rows if row["matches"]]
    equal(len(update), 1, "one draft ref write")
    assert update[0][-3:] in (["refs/heads/attempt/1", base, "0" * 40], ["refs/heads/attempt/1", base, ""]), update
    equal(git(c.repo, "rev-list", "--all", "--count"), "1", "growth wrote no commit")


def register(cases: list[Case]) -> None:
    def case(id: str, tags: str, desc: str, f: Callable[[Context], None]) -> None:
        add(cases, "select." + id, tags, desc, f)

    case("next-start-agree", "E2 E5 E6 A2 A3 S2 I2 I3 I5 I6 I7 G1 C3", "queue before rank, same pick, exact staged bytes and hashes", queue_then_rank)
    case("rank-after-queue", "E2 E4 E5 E6 S5 G2", "walk reaches ranked candidate after a queue skip; defaults and schema 1", rank_after_queue)
    case("live", "E5 B3 A1 A4", "lease exclusive; live next/start stop before repo or HTTP", deadlines)
    case("exhausted", "A3 S4", "next=2^31 refuses start before preparation", exhausted)
    case("memo-limit", "E2 E4 T3.http-faults", "memoized candidates count as walked, 404 never persisted, one request", resolve_memo)
    case("listed", "E3 E4 R1 G2", "published + removed counted, preview alone not counted, new version distinct", listed)
    case("end-reasons", "E1 E4 R1", "latest admission/decline skipped on ranking; manual queue overrides decline", old_results)
    case("backoff-property", "E1 E4", "exponential/backoff cap and exclusive endpoint against independent formula", backoff)
    case("budget-days", "B1 B2 B5 E5", "UTC days, reservation must fully fit, old charge released at midnight", budget_days)
    case("commit-clock", "B2 B3 B4 B6 A2 A6", "start and finish use the second decision time; partial minute rounded up", commit_clock)
    case("virtual-takeover", "A1 A3 A9 B1 B4 B5 C3 C4", "read-only virtual expiry; later start settles and opens once", virtual_takeover)
    case("clock-backwards", "A2 B6 T3.clock-backwards", "backwards phase clock fails before files/refs/state", commit_clock_backwards)
    case("clock-latest", "S4 B6 T3.clock-backwards", "latest input/stop evidence counts, equality permitted", clock_latest)
    for name in ("name", "version", "version-class", "key-cap", "archive-host", "no-integrity", "multiple-token",
                 "padding", "noncanonical-bits", "short-hash", "duplicate", "fraction", "exponent", "int-cap", "depth"):
        case("registry-" + name, "I1 I2 I5 E2 T3.http-faults", "deterministically unsupported registry document skipped, never recorded",
             lambda c, name=name: bad_registry(c, name))
    case("registry-http", "E2 I5 I7 T3.http-faults", "first transport fault stops, later candidate not tried", registry_fault)
    case("package-integrity", "I3 A2", "SHA-512 mismatch prevents files, refs and state writes", archive_integrity)
    for name, url in [("https", "https://github.com/fixtures/growth"), ("git-plus", "git+https://github.com/fixtures/growth.git"),
                      ("git", "git://github.com/fixtures/growth.git"), ("github", "github:fixtures/growth"),
                      ("shorthand", "fixtures/growth")]:
        case("upstream-" + name, "I3 I6", "uses exact commit archive URL and records raw bytes",
             lambda c, url=url: upstream(c, url))
    case("upstream-other-host", "I3 I7", "other host never queried; source absence recorded",
         lambda c: upstream(c, "https://elsewhere.example.invalid/fixtures/growth", reason=True))
    case("upstream-redirect", "I3 I7 T3.http-redirect", "upstream 302 recorded absent; no second request",
         lambda c: upstream(c, "github:fixtures/growth", status=302))
    case("base-no-main", "G1 G2 E3", "main missing stops before first registry query", no_main)
    for mode in ("absent", "invalid", "large", "link", "executable"):
        case("base-" + mode, "G2 E3", "base index blob validated before HTTP, no fallback",
             lambda c, mode=mode: base_index_fault(c, mode))
    case("git-write", "G1 A3 H2", "isolated git options, expected-old ref creation, no added commit", git_settings)