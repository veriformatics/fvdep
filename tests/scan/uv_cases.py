"""F4: membership, extras fixpoint, version forks and source classes."""

from tests.scan.harness import Context, LOCK, case
from tests.scan.samples import REGISTRY_UV as REG, ROOT_UV as ROOT, accepted, py_package as pkg, refused, row, uv


def edge(name: str, *fields: str) -> str:
    return '{ name = "' + name + '"' + ''.join(', ' + f for f in fields) + ' }'


def arr(*edges: str) -> str:
    return "[" + ", ".join(edges) + "]"


def dependencies(*edges: str) -> str:
    return "dependencies = " + arr(*edges)


BASE = uv(pkg("local-root", ROOT, version=None))
accepted("uv.r3-implicit-root", "F4.U1,F4.U3,F4.U6,L3,Q1.F4.roots", "uv", uv(
    pkg("local-root", '{ editable = "." }', dependencies(edge("dep")), version=None),
    pkg("dep", REG, version="1.000"), revision=3), rows=[row("uv", "dep", "1.000")],
    expects="Revision 3 implicit editable root and exact opaque dependency version")
accepted("uv.r4-empty-groups", "F4.U1,F4.U3,F4.U7,Q1.F4.roots", "uv", uv(
    pkg("local-root", '{ editable = "." }', dependencies(edge("dep")),
        "[package.optional-dependencies]\nnone = []\n[package.dev-dependencies]\ndev = []", version=None),
    pkg("dep", REG, version="1.000"), revision=4), rows=[row("uv", "dep", "1.000")],
    expects="Revision 4 records an extra + a group without an edge; no metadata table")
accepted("uv.explicit-members", "F4.U2,F4.U6,L3,Q1.F4.roots", "uv", uv(
    pkg("member", '{ editable = "packages/member" }', dependencies(edge("dep")), version=None),
    pkg("outside", '{ directory = "outside" }', dependencies(edge("other")), version=None),
    pkg("dep", REG), pkg("other", REG), manifest='[manifest]\nmembers = ["member"]\nrequirements = []'),
    rows=[row("uv", "dep", "1"), row("uv", "other", "1")],
    expects="Explicit members validate; a local directory outside the membership is also a root")
accepted("uv.valid-unreached", "F4.U5,F4.U6,F4.U7,L4,L5,Q1.F4.unreached", "uv", uv(
    pkg("local-root", ROOT, dependencies(edge("dep")), version=None), pkg("dep", REG),
    pkg("unused", REG, dependencies(edge("other"))), pkg("other", REG)),
    rows=[row("uv", "dep", "1")], expects="Validate the unreachable graph without reporting it")


FORK1 = '{ registry = "https://a.example.invalid/simple" }'
FORK2 = '{ registry = "https://b.example.invalid/simple" }'
FORKS = uv(
    pkg("local-root", ROOT, dependencies(edge("fork", 'version = "1"', f"source = {FORK1}",
         'marker = "sys_platform == \'plan9\'"'), edge("fork", 'version = "2"', f"source = {FORK2}"), edge("bridge")),
        '[package.optional-dependencies]\nroot-extra = ' + arr(edge("root-opt")),
        '[package.dev-dependencies]\nroot-dev = ' + arr(edge("root-dev")), version=None),
    pkg("fork", FORK1, dependencies(edge("target")), version="1"),
    pkg("fork", FORK2, dependencies(edge("target", 'extra = ["absent"]')), version="2"),
    pkg("target", REG, '[package.optional-dependencies]\nchosen = ' + arr(edge("bonus")) + '\nunused = ' + arr(edge("wrong")),
        '[package.dev-dependencies]\nignored = ' + arr(edge("wrong"))),
    pkg("bridge", REG, dependencies(edge("delay"))),
    pkg("delay", REG, dependencies(edge("target", 'extra = ["chosen"]'))),
    pkg("bonus", REG, dependencies(edge("target", 'extra = ["chosen"]'))),
    pkg("wrong", REG), pkg("root-opt", REG), pkg("root-dev", REG),
)
FORK_ROWS = [row("uv", p, v) for p, v in (("bridge", "1"), ("fork", "1"), ("fork", "2"),
             ("root-dev", "1"), ("root-opt", "1"))] + [row("uv", p, "1", scope="indirect") for p in ("bonus", "delay", "target")]


@case("uv.extras-forks", "F4.U5,F4.U7,F4.U8,L5,O3,Q1.F4.extras-forks", "Late extra extends fixpoint; branch markers ignored; one alternatives notice after status")
def extras_forks(ctx: Context) -> None:
    ctx.set_lock("uv", FORKS)
    result = ctx.scan()
    assert result.rows() == FORK_ROWS, result.out
    assert result.stderr().splitlines() == [f"Status as of library commit {ctx.pin} (never fetched)",
        LOCK["uv"] + " locks alternatives of 1 packages; scan lists every locked alternative."], result.err


@case("uv.alternatives-suppressed-on-stop", "F4.U8,A3,O3,X.§3", "No buffered alternatives or status after a later lock fails")
def no_late_notice(ctx: Context) -> None:
    ctx.set_lock("uv", FORKS)
    ctx.set_lock("lake", b"invalid")
    r = ctx.scan()
    r.stopped("lockfile", LOCK["lake"])
    assert "locks alternatives" not in r.stderr(), r.err


DYNAMIC = '{ directory = "member" }'
TWIN = pkg("dep", DYNAMIC, dependencies(edge("child")), version=None) + pkg("dep", REG, version="2") + pkg("child", REG)
accepted("uv.versionless-twin", "F4.U4,F4.U5,L4,Q1.F4.versionless", "uv", uv(
    pkg("local-root", ROOT, dependencies(edge("dep", f"source = {DYNAMIC}")), version=None), TWIN),
    rows=[row("uv", "child", "1")], expects="Explicit source + no version selects only the dynamic local twin")
refused("uv.twin-source-required", "F4.U5,L4,Q1.F4.versionless", "uv", uv(
    pkg("local-root", ROOT, dependencies(edge("dep", 'version = "2"')), version=None), TWIN), "ambiguous", "dep")
refused("uv.same-name-version-mismatch", "F4.U5,L4", "uv", uv(
    pkg("local-root", ROOT, dependencies(edge("dep", 'version = "99"')), version=None), pkg("dep", REG)), "dep")
refused("uv.same-name-source-mismatch", "F4.U5,L4", "uv", uv(
    pkg("local-root", ROOT, dependencies(edge("dep", f"source = {FORK1}")), version=None), pkg("dep", REG)), "dep")


@case("uv.source-classes", "F4.U3,F4.U4,L2,L3,O1,Q1.F4.sources", "Inline source kinds report URL, archive and git but not directory")
def source_classes(ctx: Context) -> None:
    ctx.set_lock("uv", uv(pkg("root", ROOT, dependencies(*(edge(n) for n in ("url-dep", "git-dep", "file-dep", "local")))),
        pkg("url-dep", '{ url = "https://example.invalid/input.whl", subdirectory = "pkg" }'),
        pkg("git-dep", '{ git = "https://example.invalid/repo?branch=main", subdirectory = "src" }'),
        pkg("file-dep", '{ path = "../input.tar.gz" }'), pkg("local", DYNAMIC, version=None)))
    r = ctx.call("scan")
    r.code(0)
    assert r.text().splitlines() == [f"pypi:{p}-dep@1  direct  not covered ({p})" for p in ("file", "git", "url")], r.out


for name, clause, body, terms in (
    ("old-schema", "F4.U1,A6", 'version = 2\nrevision = 4\nfoo = "bad"\n', ("version", "2")),
    ("absent-revision", "F4.U1,A6", BASE.replace("revision = 5\n", ""), ("revision",)),
    ("old-revision", "F4.U1,A6", BASE.replace("revision = 5", "revision = 2"), ("revision",)),
    ("new-revision", "F4.U1,A6", BASE.replace("revision = 5", "revision = 6"), ("revision",)),
    ("missing-python", "F4.U1", BASE.replace('requires-python = ">=3.11"\n', ""), ("requires-python",)),
    ("preview-features", "F4.U1,Q1.F4.preview", BASE.replace("\n[[package]]", '\nrequires-preview-features = ["demo"]\n[[package]]'),
     ("uv preview features",)),
    ("members-type", "F4.U2", uv(pkg("root", ROOT), manifest='[manifest]\nmembers = [1]'), ("members",)),
    ("bad-groups", "F4.U2", uv(pkg("root", ROOT), manifest='[manifest.dependency-groups]\ntest = true'), ("dependency-groups",)),
    ("bad-normalized-name", "F4.U3", uv(pkg("Bad_Name", ROOT)), ("name",)),
    ("empty-version", "F4.U3,L1", uv(pkg("root", ROOT, version="")), ("version",)),
    ("missing-version", "F4.U4", uv(pkg("root", ROOT), pkg("dep", REG, version=None)), ("version",)),
    ("source-mixed-kinds", "F4.U4", uv(pkg("root", '{ virtual = ".", path = "dep.tar.gz" }')), ("source",)),
    ("source-wrong-type", "F4.U4", uv(pkg("root", '{ directory = false }')), ("source",)),
    ("source-extra-field", "F4.U4", uv(pkg("root", '{ virtual = ".", subdirectory = "src" }')), ("source",)),
    ("hash-length", "F4.U3,F4.U4", uv(pkg("root", ROOT), pkg("dep", REG, 'sdist = { hash = "sha256:01" }')), ("hash",)),
    ("hash-case", "F4.U3,F4.U4", uv(pkg("root", ROOT), pkg("dep", REG, f'sdist = {{ hash = "sha256:{"AA" * 32}" }}')), ("hash",)),
    ("bad-wheel-size", "F4.U3", uv(pkg("root", ROOT), pkg("dep", REG, 'wheels = [{ size = -1 }]')), ("size",)),
    ("bad-archive-member", "F4.U3", uv(pkg("root", ROOT), pkg("dep", REG, 'sdist = { filename = "a.tar.gz" }')), ("filename",)),
    ("dupe-identity", "F4.U5,L4", uv(pkg("root", ROOT), pkg("dep", REG), pkg("dep", REG)), ("dep",)),
    ("invalid-extra", "F4.U5", uv(pkg("root", ROOT, dependencies(edge("a", "extra = [true]"))), pkg("a", REG)), ("extra",)),
    ("unreached-dangling", "F4.U5,L4,L5,Q1.F4.unreached", uv(pkg("root", ROOT), pkg("unused", REG, dependencies(edge("missing")))),
     ("dangling", "missing")),
    ("missing-member", "F4.U6,Q1.F4.roots", uv(pkg("root", ROOT), manifest='[manifest]\nmembers = ["missing"]'), ("member missing",)),
    ("member-not-local", "F4.U6,Q1.F4.roots", uv(pkg("dep", REG), manifest='[manifest]\nmembers = ["dep"]'), ("member dep",)),
    ("projectless", "F4.U6,Q1.F4.roots", uv(pkg("dep", REG), manifest='[manifest]\nrequirements = [{ name = "dep" }]'), ("projectless uv.lock",)),
    ("no-root", "F4.U6,Q1.F4.roots", uv(pkg("dep", REG)), ("no project root",)),
    ("two-implicit-roots", "F4.U6,Q1.F4.roots", uv(pkg("a", ROOT), pkg("b", '{ editable = "." }')), ("root",)),
):
    refused(f"uv.{name}", clause, "uv", body, *terms)



@case("uv.source-table-equivalent", "F4.U3,F4.U4,M5", "Dotted source table and inline source are the same typed tree")
def source_table(ctx: Context) -> None:
    root = pkg("local-root", ROOT, dependencies(edge("dep")), version=None)
    inline = uv(root, pkg("dep", REG))
    table = inline.removesuffix(f"source = {REG}\n\n") + '[package.source]\nregistry = "https://pypi.org/simple"\n'
    for text in (inline, table):
        ctx.set_lock("uv", text)
        assert ctx.scan().rows() == [row("uv", "dep", "1")]
