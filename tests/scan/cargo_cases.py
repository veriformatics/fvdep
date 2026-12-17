"""F3: Cargo compact dependency keys, roots, validation and git revisions."""

from tests.scan.harness import Context, case
from tests.scan.samples import REGISTRY_CARGO as REG, accepted, crate, refused, row

HEAD = "version = 3\n"
GIT = "git+https://example.invalid/git?branch=main"

accepted("cargo.c6-local-roots", "F3.C1,F3.C2,F3.C5,F3.C6,L3,L5,Q1.F3.c6", "cargo", HEAD +
         crate("workspace", 'dependencies = ["outside", "member-dep"]') +
         crate("outside", 'dependencies = ["path-dep"]') +
         crate("unlinked-local", 'dependencies = ["unlinked-dep"]') +
         crate("member-dep", 'dependencies = ["child-dep"]', source=REG) + crate("child-dep", source=REG) +
         crate("path-dep", source=REG) + crate("unlinked-dep", source=REG),
         rows=[row("cargo", n, "1.0.0") for n in ("member-dep", "path-dep", "unlinked-dep")] +
              [row("cargo", "child-dep", "1.0.0", scope="indirect")],
         expects="Every source-less record is a root, including a non-workspace or unlinked path crate")

TWINS = crate("twin") + crate("twin", source=REG)
accepted("cargo.c6-bare-prefers-path", "F3.C4,F3.C5,F3.C6,L3,L4,Q1.F3.c6", "cargo", HEAD +
         crate("root", 'dependencies = ["twin"]') + TWINS, expects="A bare edge to a path/archive twin selects the path root")
accepted("cargo.c6-explicit-source", "F3.C3,F3.C4,F3.C5,F3.C6,L4,Q1.F3.c6", "cargo", HEAD +
         crate("root", f'dependencies = ["twin 1.0.0 ({REG})"]') + TWINS,
         rows=[row("cargo", "twin", "1.0.0")], expects="Explicit source selects the archive twin, not the path root")
accepted("cargo.opaque-version", "F3.C2,L1,F3.C5", "cargo", HEAD + crate("root", 'dependencies = ["dep dev-build"]') +
         crate("dep", version="dev-build", source=REG) + crate("dep", version="1.2.3", source=REG),
         rows=[row("cargo", "dep", "dev-build")], expects="An opaque nonempty version selects only exact text")
accepted("cargo.patch-unused", "F3.C1,F3.C2,L5,M4,M5", "cargo", HEAD +
         crate("root", 'dependencies = ["active"]') + crate("active", source=REG) +
         '[[patch.unused]]\nname = "inactive"\nversion = "1"\ndependencies = ["unused-edge"]\n',
         rows=[row("cargo", "active", "1.0.0")], expects="Patch records validate shape but create neither rows nor graph edges")


@case("cargo.git-without-precise", "F3.C3,F3.C5,L2,Q1.F3.git,O1", "An edge spelled without the git commit resolves; class git in text")
def git_ref(ctx: Context) -> None:
    content = HEAD + crate("root", f'dependencies = ["dep 1.0.0 ({GIT})"]')
    ctx.set_lock("cargo", content + crate("dep", source=GIT + "#" + "a1" * 20))
    assert ctx.scan().rows() == [row("cargo", "dep", "1.0.0")]
    text = ctx.call("scan")
    text.code(0)
    assert text.text() == "crates:dep@1.0.0  direct  not covered (git)\n", text.out


for name, clause, body, terms in (
    ("old-implicit", "F3.C1,A6", '[[package]]\nname = "a"\n', ("unsupported Cargo.lock version: v1/v2",)),
    ("new-version", "F3.C1,A6", "version = 5\nunsupported = true\n", ("unsupported version 5",)),
    ("legacy-root", "F3.C1", HEAD + '[root]\nname = "root"\n', ("root",)),
    ("bad-patch", "F3.C1", HEAD + '[patch]\nother = []\n', ("other",)),
    ("bad-metadata", "F3.C1", HEAD + "[metadata]\na = 7\n", ("metadata",)),
    ("missing-name", "F3.C2", HEAD + '[[package]]\nversion = "1.0.0"\n', ("name",)),
    ("missing-version", "F3.C2", HEAD + '[[package]]\nname = "a"\n', ("version",)),
    ("empty-version", "F3.C2,L1", HEAD + crate("a", version=""), ("version",)),
    ("legacy-replace", "F3.C2", HEAD + crate("a", 'replace = "b"'), ("replace",)),
    ("patch-layout", "F3.C1,F3.C2", HEAD + '[[patch.unused]]\nname = "a"\nversion = "1"\nreplace = "b"\n', ("replace",)),
    ("unexpected-source", "F3.C3", HEAD + crate("a", source="path+../a"), ("source",)),
    ("git-no-commit", "F3.C3", HEAD + crate("a", source=GIT), ("source",)),
    ("checksum-case", "F3.C3,F3.C7", HEAD + crate("a", f'checksum = "{"AA" * 32}"', source=REG), ("checksum",)),
    ("checksum-length", "F3.C3,F3.C7", HEAD + crate("a", f'checksum = "{"aa" * 31}"', source=REG), ("checksum",)),
    ("duplicate", "F3.C4,L4", HEAD + crate("a", source=REG) * 2, ("a",)),
    ("two-spaces", "F3.C5", HEAD + crate("a", 'dependencies = ["b  1.0.0"]') + crate("b", source=REG), ("b",)),
    ("unparenthesized-source", "F3.C5", HEAD + crate("a", f'dependencies = ["b 1.0.0 {REG}"]') + crate("b", source=REG), ("b",)),
    ("dangling", "F3.C5,L4", HEAD + crate("a", 'dependencies = ["b"]', source=REG), ("dangling dependency b of a",)),
    ("ambiguous", "F3.C5,L4", HEAD + crate("a", 'dependencies = ["b"]') + crate("b", source=REG) +
     crate("b", source=REG, version="1.1.0"), ("ambiguous dependency b of a",)),
    ("ambiguous-paths", "F3.C5,L4", HEAD + crate("a", 'dependencies = ["b"]') + crate("b") + crate("b", version="1.1.0"),
     ("ambiguous dependency b of a",)),
    ("git-text-not-normalized", "F3.C5,L4,Q1.F3.git", HEAD + crate("a", 'dependencies = ["b 1.0.0 (git+https://EXAMPLE.invalid/git?branch=main)"]') +
     crate("b", source=GIT + "#" + "a1" * 20), ("dangling dependency",)),
):
    refused(f"cargo.{name}", clause, "cargo", body, *terms)
