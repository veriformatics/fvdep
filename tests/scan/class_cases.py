"""K and E2: hand-written index/feed metadata, no proof build or replay."""

from copy import deepcopy
import json
from typing import Any

from tests.scan.harness import Context, LOCK, case
from tests.scan.pnpm_cases import one
from tests.scan.samples import REGISTRY_CARGO, REGISTRY_UV, ROOT_UV, artifact, crate, npm, py_package, registry, row, sri
from tests.scan.samples import uv as uv_lock
from tests.scan.uv_cases import dependencies, edge

JS = "npm:base64-js@1.5.1"
RUST = "crates:base64@0.22.1"
RUNTIME = "runtime node 26.14.0"
FAKE = "sha512:" + "34" * 64
PY_ART = "sha256:" + "56" * 32
PY_MISS = "sha256:" + "78" * 32
PY_RUNTIME = "runtime cpython 3.14.10"
PY_OPTIONS = ("option arch=x86-64", "option mode=test")


def profile(ctx: Context, id_: str, *, version: str = "1.0.0", area: str = "published", tag: str = "Demo",
            hash_: str = FAKE, runtime: str = "node 26.14.0", options: tuple[str, ...] = (),
            op_name: str = "apply", uncovered: tuple[str, ...] = ("other", "spare"),
            status: str = "proven", witness: str | None = None, empty: bool = False) -> dict[str, Any]:
    # Only scan-visible index/feed rows are varied; they intentionally are not admitted library sources.
    template = next(r for r in ctx.index()["profiles"] if r["id"] == JS and r["area"] == "published")
    r = deepcopy(template)
    eco = id_.split(":", 1)[0].capitalize()
    m = "Fvdep" if area == "published" else "FvdepPreview"
    r.update(id=id_, area=area, version=version, module=f'{m}.Registry.Profiles.{eco}.{tag}.V{version.replace(".", "_")}',
             artifact=hash_, runtime=runtime, options=list(options), uncovered=list(uncovered))
    op = r["operations"][0]
    op["name"] = op_name
    op["exact"].update(status=status, axioms=["Fixture.Assumption"] if status == "trusts" else [])
    if witness is not None:
        op["deviations"] = [{"name": "variant", "says": "Alternate behavior",
                             "witness": {"axioms": [], "claim": "Fixture.Model.witness", "status": witness}}]
    if empty:
        r["operations"] = []
    return r


def update(ctx: Context, rows: list[dict[str, Any]], notices: list[dict[str, Any]] | None = None) -> str:
    idx = ctx.index()
    idx["profiles"] = sorted(rows, key=lambda p: (p["id"].encode(), tuple(map(int, p["version"].split(".")))))
    if notices is not None:
        idx["notices"] = notices
    return ctx.metadata(idx)


def before_promotion(idx: dict[str, Any]) -> dict[str, Any]:
    """The index while base64-js had one published + one preview entry holding an operation (1.0.0, 1.1.0)."""
    idx["profiles"] = [p for p in idx["profiles"] if p["id"] != JS or p["version"] in ("1.0.0", "1.1.0")]
    return idx


def notice(id_: str, version: str = "1.0.0") -> dict[str, Any]:
    return dict(id=id_, version=version, reason="fixture retraction", replacement=None)


def js(ctx: Context, **fields: Any) -> None:
    ctx.set_lock("npm", registry(**fields))


@case("class.launch-counts", "K3,K4,K5,F2.P6,F3.C7,Q1.launch,K8", "Matching launch archives yield 2/3 and 4/54 conditional, never covered")
def launch(ctx: Context) -> None:
    js(ctx, integrity=sri(artifact(ctx, JS)), resolved="https://registry.npmjs.org/base64-js/-/base64-js-1.5.1.tgz")
    h = artifact(ctx, RUST).split(":", 1)[1]
    ctx.set_lock("cargo", "version = 4\n" + crate("root", 'dependencies = ["base64"]') +
                 crate("base64", f'checksum = "{h}"', version="0.22.1", source="sparse+https://example.invalid/index/"))
    assert ctx.scan().rows() == [row("npm", "base64-js", "1.5.1", coverage="conditional", count=(2, 3), assumes=(RUNTIME,)),
        row("cargo", "base64", "0.22.1", coverage="conditional", count=(4, 54),
            assumes=("runtime rustc 1.100.1", "option features=default"))]


@case("class.no-fact", "K3,K4,K5,Q1.K.nofact", "No integrity means artifact first, runtime second; conditional rather than covered")
def no_fact(ctx: Context) -> None:
    js(ctx)
    result = ctx.scan()
    assert result.rows() == [row("npm", "base64-js", "1.5.1", coverage="conditional", count=(2, 3),
                                 assumes=("artifact " + artifact(ctx, JS), RUNTIME))]


for kind in ("all", "none", "some", "no-sha512"):
    @case(f"class.npm-sri-{kind}", "K3,K4,K5,F2.P6,Q1.K.artifact", "Only comparable SHA-512 digests decide exact archive identity")
    def npm_sri(ctx: Context, k: str = kind) -> None:
        art = artifact(ctx, JS)
        equal, unequal, other = sri(art), sri(FAKE), sri("sha256:" + "ab" * 32)
        entries = {"all": equal + " " + other + " " + equal, "none": unequal + " " + other,
                   "some": unequal + " " + equal, "no-sha512": other}
        js(ctx, integrity=entries[k])
        expected = (row("npm", "base64-js", "1.5.1") if k == "none" else
                    row("npm", "base64-js", "1.5.1", coverage="conditional", count=(2, 3),
                        assumes=(RUNTIME,) if k == "all" else ("artifact " + art, RUNTIME)))
        assert ctx.scan().rows() == [expected]


for target in (None, "tar", "another-representation"):
    @case(f"class.pnpm-sri-{target or 'tarball'}", "K4,K5,F1.N7,F1.N2,Q1.F1.integrityTarget", "pnpm compares only the tarball representation")
    def pnpm_sri(ctx: Context, t: str | None = target) -> None:
        art = artifact(ctx, JS)
        extra = "" if t is None else f"settings: {{integrityTarget: {t}}}\n"
        data = one("base64-js@1.5.1", resolution=f"{{integrity: {sri(art)}}}")
        data = data.replace("importers:\n", extra + "importers:\n", 1)
        ctx.set_lock("pnpm", data)
        assert ctx.scan().rows() == [row("pnpm", "base64-js", "1.5.1", coverage="conditional", count=(2, 3),
                                       assumes=(RUNTIME,) if t is None else ("artifact " + art, RUNTIME))]


for label, mutate in (
    ("short", lambda _: "sha512-AA=="),
    ("wrong-algorithm", lambda s: s.replace("sha512-", "sha1024-")),
    ("missing-pad", lambda s: s.rstrip("=")),
    ("noncanonical-tail", lambda _: sri("sha512:" + "00" * 64)[:-3] + "B=="),
    ("bad-separator", lambda s: s + "\t" + s),
):
    @case(f"class.sri-{label}-unused", "F2.P6,K4,L4,L5", "Malformed SRI in an unreachable npm entry is still a lock refusal")
    def invalid_sri(ctx: Context, edit=mutate) -> None:
        ctx.set_lock("npm", npm({"": {}, "node_modules/unused": {
            "version": "1", "integrity": edit(sri(FAKE)),
        }}))
        ctx.scan().stopped("lockfile", LOCK["npm"], "integrity")


@case("class.pnpm-unreached-bad-sri", "F1.N4,F1.N7,K4", "An unreachable pnpm package still validates SRI grammar")
def pnpm_bad_sri(ctx: Context) -> None:
    raw = "lockfileVersion: '9.0'\npackages:\n  ghost@1.0.0:\n    resolution: {integrity: sha1-QQ==}\nsnapshots: {ghost@1.0.0: {}}\n"
    ctx.set_lock("pnpm", raw)
    ctx.scan().stopped("lockfile", LOCK["pnpm"], "integrity")


for t in ("different", "missing"):
    @case(f"class.cargo-checksum-{t}", "K3,K4,K5,F3.C7,Q1.K.artifact,Q1.K.nofact", "Cargo's single checksum differs, or the missing checksum is assumed")
    def cargo_hash(ctx: Context, mode: str = t) -> None:
        extra = (f'checksum = "{"a8" * 32}"',) if mode == "different" else ()
        ctx.set_lock("cargo", "version = 4\n" + crate("root", 'dependencies = ["base64"]') +
                     crate("base64", *extra, version="0.22.1", source=REGISTRY_CARGO))
        want = (row("cargo", "base64", "0.22.1") if mode == "different" else
                row("cargo", "base64", "0.22.1", coverage="conditional", count=(4, 54),
                    assumes=("artifact " + artifact(ctx, RUST), "runtime rustc 1.100.1", "option features=default")))
        assert ctx.scan().rows() == [want]


def one_python(name: str, *data: str) -> str:
    return uv_lock(py_package("local-root", ROOT_UV, dependencies(edge(name)), version=None), py_package(name, REGISTRY_UV, *data))


for mode, fields in (
    ("all", (f'sdist = {{ hash = "{PY_ART}", size = 0 }}', f'wheels = [{{ hash = "{PY_ART}" }}]')),
    ("all-table", (f'wheels = [{{ hash = "{PY_ART}" }}]', f'[package.sdist]\nhash = "{PY_ART}"\nsize = 0')),
    ("different", (f'sdist = {{ hash = "{PY_MISS}" }}',)),
    ("some", (f'sdist = {{ hash = "{PY_MISS}" }}', f'wheels = [{{ hash = "{PY_ART}" }}]')),
    ("unhashed-one", (f'sdist = {{ hash = "{PY_MISS}" }}', 'wheels = [{ size = 1 }]')),
    ("other-hash-kind", ('sdist = { hash = "md5:' + "01" * 16 + '" }',)),
    ("none", ()),
):
    @case(f"class.uv-artifact-{mode}", "K3,K4,K5,F4.U3,F4.U4,M5,Q1.K.artifact", "uv archive-inventory digest relation and ordered configuration assumptions")
    def py_hash(ctx: Context, variant: str = mode, values: tuple[str, ...] = fields) -> None:
        ctx.private_library()
        update(ctx, [profile(ctx, "pypi:demo@1", hash_=PY_ART, runtime="cpython 3.14.10", options=("arch=x86-64", "mode=test"))])
        ctx.set_lock("uv", one_python("demo", *values))
        maybe = () if variant in {"all", "all-table"} else (f"artifact {PY_ART} (one of the locked archives)",)
        want = (row("uv", "demo", "1") if variant == "different" else
                row("uv", "demo", "1", coverage="conditional", count=(1, 3), assumes=maybe + (PY_RUNTIME,) + PY_OPTIONS))
        assert ctx.scan().rows() == [want]


@case("class.archive-alternative-assumption", "K3,F4.U8,Q1.F4.extras-forks", "Version fork adds the environment assumption after runtime and options")
def env_alternatives(ctx: Context) -> None:
    ctx.private_library()
    update(ctx, [profile(ctx, "pypi:fork@1", hash_=PY_ART, runtime="cpython 3.14.10", options=("mode=test",))])
    a = '{ registry = "https://a.example.invalid/simple" }'
    b = '{ registry = "https://b.example.invalid/simple" }'
    ctx.set_lock("uv", uv_lock(py_package("root", ROOT_UV, dependencies(
        edge("fork", f"source = {a}", 'version = "1"'), edge("fork", f"source = {b}", 'version = "2"'))),
        py_package("fork", a, f'sdist = {{ hash = "{PY_ART}" }}'), py_package("fork", b, version="2")))
    assert ctx.scan().rows() == [row("uv", "fork", "1", coverage="conditional", count=(1, 3),
                                      assumes=(PY_RUNTIME, "option mode=test", "environment selects fork 1")),
                                 row("uv", "fork", "2", suggestions=("pypi:fork@1@1.0.0",))]


@case("class.tie-and-area", "K1,K2,K3,K5,Q1.K.ties", "Published conditional wins over lower-id preview; lowest id among equals")
def ties(ctx: Context) -> None:
    ctx.private_library()
    earlier = profile(ctx, "npm:demo@1#a", area="preview", status="open", tag="A", runtime="node 18.1.0")
    winner = profile(ctx, "npm:demo@1#b", tag="B", runtime="node 20.1.0", options=("arch=x", "mode=y"))
    loser = profile(ctx, "npm:demo@1#z", tag="Z", runtime="node 22.1.0")
    update(ctx, [loser, winner, earlier])
    ctx.set_lock("npm", registry("demo", "1", integrity=sri(FAKE)))
    assert ctx.scan().rows() == [row("npm", "demo", "1", coverage="conditional", count=(1, 3),
                                    assumes=("runtime node 20.1.0", "option arch=x", "option mode=y"))]


for tag, status_, witness_ in (("open", "open", None), ("trusts", "trusts", None), ("witness", "proven", "open")):
    @case(f"class.ineligible-{tag}", "K1,K5,Q1.K.status,Q1.K.preview", "Unproven published row cannot mask the current preview")
    def ineligible(ctx: Context, exact: str = status_, witness: str | None = witness_) -> None:
        ctx.private_library()
        p = profile(ctx, "npm:demo@1", status=exact, witness=witness, op_name="a", uncovered=("b",))
        pre = profile(ctx, "npm:demo@1", version="2.0.0", area="preview", status="open", op_name="b", uncovered=("a",))
        update(ctx, [p, pre])
        ctx.set_lock("npm", registry("demo", "1", integrity=sri(FAKE)))
        assert ctx.scan().rows() == [row("npm", "demo", "1", coverage="preview", assumes=(RUNTIME,))]
        text = ctx.call("scan")
        text.code(0)
        assert text.text() == f"npm:demo@1  direct  preview  assumes: {RUNTIME}\n", text.out


@case("class.emptied-preview", "K1,K5,Q1.K.emptied", "An emptied latest preview suppresses older preview entries")
def emptied(ctx: Context) -> None:
    ctx.private_library()
    pre = profile(ctx, "npm:demo@1", area="preview", status="open")
    end = profile(ctx, "npm:demo@1", version="2.0.0", area="preview", status="open", empty=True,
                  uncovered=("apply", "other", "spare"))
    update(ctx, [pre, end])
    ctx.set_lock("npm", registry("demo", "1", integrity=sri(FAKE)))
    assert ctx.scan().rows() == [row("npm", "demo", "1")]


@case("class.exact-version-and-suggestions", "K1,K2,K4,K6,O1,O2", "Exact opaque version; suggest only eligible current published other versions in byte order")
def suggestions(ctx: Context) -> None:
    ctx.private_library()
    def p(package_version: str, **opts: Any) -> dict[str, Any]:
        return profile(ctx, "npm:demo@" + package_version, **opts)
    update(ctx, [p("1+build", tag="B"), p("1+build", tag="B", version="2.0.0"), p("10", tag="Ten"), p("2", tag="Two"),
                 p("0", area="preview", status="open", tag="Pre"), p("1", tag="Exact", hash_="sha512:" + "99" * 64),
                 p("3", tag="Unproven", status="open"), profile(ctx, "pypi:demo@1", tag="Other")], [notice("npm:demo@2")])
    ctx.set_lock("npm", registry("demo", "1", integrity=sri(FAKE)))
    expect = [row("npm", "demo", "1", suggestions=("npm:demo@1+build@2.0.0", "npm:demo@10@1.0.0"))]
    assert ctx.scan().rows() == expect
    text = ctx.call("scan")
    text.code(0)
    assert text.text() == "npm:demo@1  direct  not covered  suggestion: npm:demo@1+build@2.0.0\n", text.out


@case("class.schema-one", "A3,K1,K6,Q1.schema1", "Schema 1 preserves dependency inventory, yields no candidates or suggestions")
def schema1(ctx: Context) -> None:
    ctx.private_library()
    idx = ctx.index()
    del idx["profiles"]
    idx["schema"] = 1
    ctx.metadata(idx)
    js(ctx)
    assert ctx.scan().rows() == [row("npm", "base64-js", "1.5.1")]


@case("class.registry-vs-explicit", "L2,F2.P4,K2,K6", "Registry is recorded by archive host; file, URL, git and bundle stay ineligible")
def eligibility(ctx: Context) -> None:
    h = sri(artifact(ctx, JS))
    for c, fields in (
        ("registry", dict(resolved="https://registry.npmjs.org/base64-js/-/base64-js-1.5.1.tgz")),
        ("url", dict(resolved="https://other.example.invalid/base64-js-1.5.1.tgz")),
        ("file", dict(resolved="file:../base64-js.tgz")),
        ("git", dict(resolved="git+https://example.invalid/base64-js")),
        ("bundled", dict(inBundle=True, resolved="https://registry.npmjs.org/base64-js/-/base64-js-1.5.1.tgz")),
    ):
        lock = npm({"": {"dependencies": {"base64-js": "https://registry.npmjs.org/base64-js/-/base64-js-1.5.1.tgz"}},
                    "node_modules/base64-js": dict(version="1.5.1", integrity=h, **fields)})
        ctx.set_lock("npm", lock)
        r = ctx.call("scan")
        r.code(0)
        suffix = f"conditional 2/3 operations  assumes: {RUNTIME}" if c == "registry" else f"not covered ({c})"
        assert r.text() == f"npm:base64-js@1.5.1  direct  {suffix}\n", r.out
        if c != "registry":
            assert ctx.scan().rows() == [row("npm", "base64-js", "1.5.1")]


@case("rows.same-class-vs-other-class", "L8,L2,F2.P4,O1,O2,Q1.text-json", "Equal JSON rows of distinct classes survive; same-class duplicate prefers direct")
def row_merge(ctx: Context) -> None:
    f = "file:input.tgz"
    u = "https://example.invalid/input.tgz"
    ctx.set_lock("npm", npm({
        "": {"dependencies": {"file-direct": "*", "url-direct": "*", "parent": "*", "a-miss": "^1"}},
        "node_modules/file-direct": {"version": "1", "name": "same", "resolved": f},
        "node_modules/url-direct": {"version": "1", "name": "same", "resolved": u},
        "node_modules/parent": {"version": "1", "dependencies": {"file-indirect": "*"}},
        "node_modules/file-indirect": {"version": "1", "name": "same", "resolved": f},
    }))
    expect = [row("npm", "a-miss", None, coverage="unresolved", range_="^1"), row("npm", "parent", "1"),
              row("npm", "same", "1"), row("npm", "same", "1")]
    doc = ctx.scan()
    assert doc.rows() == expect, doc.out
    text = ctx.call("scan")
    text.code(0)
    assert text.err == doc.err, (text.err, doc.err)
    assert text.text().splitlines() == ["npm:a-miss ^1  unresolved", "npm:parent@1  direct  not covered",
                                        "npm:same@1  direct  not covered (file)", "npm:same@1  direct  not covered (url)"]


@case("rows.text-controls", "O1,O2,Q1.text-json,X.§3", "Text line escapes C0/C1 and DEL; canonical JSON retains the resolved version exactly")
def text_controls(ctx: Context) -> None:
    opaque = "rc\x85\x7f\x1b\t\nend"
    ctx.set_lock("npm", registry("fixture-dep", opaque))
    assert ctx.scan().rows() == [row("npm", "fixture-dep", opaque)]
    r = ctx.call("scan")
    r.code(0)
    assert r.text() == "npm:fixture-dep@rc\\u0085\\u007F\\u001B\\t\\nend  direct  not covered\n", r.out


for target in (JS, "base64.encode"):
    @case(f"status.pin-retraction-{'profile' if target == JS else 'contract'}", "E2,K1,K5,Q1.E2.retractions,Q1.E2.record", "Pin notice alone excludes published candidate before any lifecycle fetch")
    def pin_notice(ctx: Context, t: str = target) -> None:
        ctx.private_library()
        idx = before_promotion(ctx.index())
        idx["notices"] = [notice(t)]
        pin = ctx.metadata(idx)
        ctx.init(ctx.project)
        js(ctx, integrity=sri(artifact(ctx, JS)))
        r = ctx.scan()
        assert r.rows() == [row("npm", "base64-js", "1.5.1", coverage="preview", assumes=(RUNTIME,))]
        assert r.envelope(0)["status"] == dict(commit=pin, fetched=None, fetch_error=None)
        assert r.stderr() == f"Status as of library commit {pin} (never fetched)\n"


@case("status.observed-retractions", "E2,K1,Q1.E2.retractions,O2,O3", "Observed own and contract retractions survive a later feed without them; pin stays the old one")
def observed(ctx: Context) -> None:
    ctx.private_library()
    pin_dir = ctx.project
    ctx.init(pin_dir)
    idx = before_promotion(ctx.index())
    idx["notices"] = [notice(JS), notice("base64.decode")]
    ctx.metadata(idx)
    ctx.call("fetch").code(0)
    idx["notices"] = []
    head = ctx.metadata(idx)
    ctx.call("fetch").code(0)
    fetched = json.loads(ctx.record().read_bytes())["fetched"]
    js(ctx, integrity=sri(artifact(ctx, JS)))
    r = ctx.scan()
    assert r.rows() == [row("npm", "base64-js", "1.5.1")]
    assert r.envelope(0)["status"] == dict(commit=head, fetched=fetched, fetch_error=None)
    assert r.stderr() == f"Status as of {fetched} ({head})\n"


for bad in ("malformed", "noncanonical", "symlink"):
    @case(f"status.record-{bad}", "E2,A3,O3,Q1.E2.record", "Damaged record is io before any lock read, never treated as absent")
    def damaged(ctx: Context, mode: str = bad) -> None:
        ctx.call("fetch").code(0)
        rec = ctx.record()
        if mode == "malformed":
            rec.write_bytes(b"not JSON\n")
        elif mode == "noncanonical":
            rec.write_bytes(b" " + rec.read_bytes())
        else:
            alt = ctx.work / "record-copy"
            alt.write_bytes(rec.read_bytes())
            rec.unlink()
            rec.symlink_to(alt)
        ctx.set_lock("npm", b"not JSON")
        r = ctx.scan()
        r.stopped("io", "damaged")
        assert LOCK["npm"] not in r.stderr(), r.err


@case("status.served-head-fallback", "E2,A3,O3,Q1.E2.record", "Cached head served after transport failure; notice first, independent lifecycle record second")
def fallback(ctx: Context) -> None:
    ctx.private_library()
    ctx.call("list").code(0)
    ctx.call("fetch").code(0)
    pin = ctx.pin
    fetched = json.loads(ctx.record().read_bytes())["fetched"]
    ctx.source.rename(ctx.work / "offline")
    js(ctx)
    r = ctx.scan()
    assert r.envelope(0)["status"] == dict(commit=pin, fetched=fetched, fetch_error=None)
    assert r.rows() == [row("npm", "base64-js", "1.5.1", coverage="conditional", count=(2, 3),
                                   assumes=("artifact " + artifact_offline(ctx), RUNTIME))]
    first, second = r.stderr().splitlines()
    assert first.startswith("Fetch failed:") and "Last successful fetch:" in first, first
    assert second == f"Status as of {fetched} ({pin})", second


def artifact_offline(ctx: Context) -> str:
    idx = json.loads((ctx.work / "offline" / "index.json").read_bytes())
    return next(r["artifact"] for r in idx["profiles"] if r["id"] == JS and r["area"] == "published")
