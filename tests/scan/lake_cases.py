"""F5: owned Lean-name subset and flat git/path inventory."""

from tests.scan.harness import Context, case
from tests.scan.samples import REV, accepted, git_package, lake, refused, row

LOCAL = dict(type="path", dir="./lib", name="Local", inherited=False, manifestFile=None)

accepted("lake.v1-1", "F5.V1,F5.V2", "lake", lake(git_package("Main"), version="1.1.0", packagesDir=None),
         rows=[row("lake", "Main", REV)], expects="Old supported Lake version and nullable packages directory")
accepted("lake.v1-2", "F5.V1,F5.V2,Q1.F5.typed", "lake", lake(git_package("Main", inputRev=None, subDir=None, manifestFile=None),
         version="1.2.0", fixedToolchain=True), rows=[row("lake", "Main", REV)],
         expects="v1.2 accepts fixedToolchain and nullable git options")
accepted("lake.flat-inherited", "F5.V1,F5.V2,F5.V4,L3,L5,L7,Q1.F5.inherited,Q1.F5.git-path", "lake", lake(
    git_package("AIndirect", inherited=True), LOCAL | {"copy": True}, git_package("ZDirect")),
    rows=[row("lake", "ZDirect", REV), row("lake", "AIndirect", REV, scope="indirect")],
    expects="No graph; the inherited flag alone decides scope, path omitted, direct sorts before indirect")
accepted("lake.name-components", "F5.V3,F5.V4,L1,L8,Q1.F5.names", "lake", lake(
    git_package("A.B", rev="a" * 40), git_package("«A.B»", rev="b" * 40), git_package("«package-name».X!") ),
    rows=[row("lake", "A.B", "a" * 40), row("lake", "A.B", "b" * 40), row("lake", "package-name.X!", REV)],
    expects="Different component lists with same display are not duplicate identities")


@case("lake.decoded-merge", "F5.V3,L8,O2,Q1.F5.names", "Identities that print the same merged only when their rows agree; direct wins")
def same_display(ctx: Context) -> None:
    ctx.set_lock("lake", lake(git_package("A.B", inherited=True), git_package("«A.B»")))
    assert ctx.scan().rows() == [row("lake", "A.B", REV)]


for name, clause, body, terms in (
    ("before-v1-1", "F5.V1,A6", lake(version="1.0.0", unsupported=True), ("version", "1.0.0")),
    ("after-v1-3", "F5.V1,A6", lake(version="1.4.0"), ("version", "1.4.0")),
    ("required-root-name", "F5.V1,F5.V3", {"version": "1.3.0", "packages": [], "lakeDir": ".lake"}, ("name",)),
    ("fixed-toolchain-old", "F5.V1,Q1.F5.typed", lake(version="1.1.0", fixedToolchain=False), ("fixedToolchain",)),
    ("fixed-toolchain-use-bool", "F5.V1,Q1.F5.typed", lake(fixedToolchain=0), ("fixedToolchain",)),
    ("packages-dir-type", "F5.V1,Q1.F5.typed", lake(packagesDir=[]), ("packagesDir",)),
    ("lake-dir-type", "F5.V1,Q1.F5.typed", lake() | {"lakeDir": None}, ("lakeDir",)),
    ("unexpected-entry-type", "F5.V2", lake(LOCAL | {"type": "archive"}), ("type",)),
    ("path-copy-old", "F5.V2,Q1.F5.typed", lake(LOCAL | {"copy": True}, version="1.2.0"), ("copy",)),
    ("path-copy-type", "F5.V2,Q1.F5.typed", lake(LOCAL | {"copy": "true"}), ("copy",)),
    ("git-null-url", "F5.V2,Q1.F5.typed", lake(git_package("A", url=None)), ("url",)),
    ("git-rev-case", "F5.V2,Q1.F5.typed", lake(git_package("A", rev="A" * 40)), ("rev",)),
    ("git-rev-length", "F5.V2,Q1.F5.typed", lake(git_package("A", rev="a" * 39)), ("rev",)),
    ("inherited-string", "F5.V2,Q1.F5.typed,Q1.F5.inherited", lake(git_package("A") | {"inherited": "true"}), ("inherited",)),
    ("inherited-missing", "F5.V2,Q1.F5.inherited", lake({k: v for k, v in git_package("A").items() if k != "inherited"}), ("inherited",)),
    ("manifest-file-type", "F5.V2,Q1.F5.typed", lake(git_package("A", manifestFile=0)), ("manifestFile",)),
    ("field-wrong-kind", "F5.V2", lake(LOCAL | {"inputRev": None}), ("inputRev",)),
    ("decoded-duplicate", "F5.V3,L4,Q1.F5.names", lake(git_package("A"), LOCAL | {"name": "«A»"}), ("A",)),
    ("bare-hyphen", "F5.V3,Q1.F5.names", lake(git_package("invalid-name")), ("name",)),
    ("numeric-name-component", "F5.V3,Q1.F5.names", lake(git_package("A.0")), ("name",)),
    ("anonymous-name", "F5.V3,Q1.F5.names", lake(git_package("[anonymous]")), ("name",)),
    ("nonascii-bare-name", "F5.V3,Q1.F5.names", lake(git_package("É")), ("name",)),
    ("empty-quoted-name", "F5.V3,Q1.F5.names", lake(git_package("A.«»")), ("name",)),
    ("quoted-name-control", "F5.V3,Q1.F5.names", lake(git_package("A.«x\u0085y»")), ("name",)),
):
    refused(f"lake.{name}", clause, "lake", body, *terms)
