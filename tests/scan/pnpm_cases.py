"""F1 graph and wire layout; fixture references are never fetched."""

import json
from textwrap import dedent

from tests.scan.harness import Context, case
from tests.scan.samples import EMPTY_PNPM as HEAD, accepted, refused, row, sri


def q(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


INT = sri("sha256:" + "00" * 32)
TARBALL = "{tarball: https://example.invalid/input.tgz}"
GIT = "{type: git, repo: https://example.invalid/input, commit: abc123, path: proj}"
DIRECTORY = "{type: directory, directory: ../local}"
RUNTIME = "{type: variations, variants: [one, two]}"
PATCH = "{tarball: https://example.invalid/input.tgz, revision: 1}"
HOSTED = "{tarball: https://example.invalid/input.tgz, gitHosted: true}"


def one(key: str = "alpha@1.2.3", *, resolution: str = TARBALL, name: str | None = None,
        version: str | None = None, ref: str | None = None, snapshot: str | None = None) -> str:
    snap = snapshot or key
    dep = q(ref or snap)
    pack = f"    resolution: {resolution}\n" if resolution else ""
    if version is not None:
        pack += f"    version: {q(version)}\n"
    if name is not None:
        pack += f"    name: {q(name)}\n"
    return HEAD + (f"importers:\n  .:\n    dependencies:\n      alias:\n        specifier: '*'\n        version: {dep}\n"
                   f"packages:\n  {q(key)}:\n{pack}snapshots:\n  {q(snap)}: {{}}\n")


BOOT = dedent('''\
    lockfileVersion: '9.0'
    importers:
      .:
        configDependencies:
          boot:
            specifier: '1.2.3'
            version: 1.2.3
        packageManagerDependencies: {}
    packages:
      boot@1.2.3:
        resolution: {tarball: https://example.invalid/boot.tgz}
    snapshots:
      boot@1.2.3: {}
    ''')
accepted("pnpm.boot-hidden", "F1.N1,A6,Q1.F1.boot", "pnpm", "---\n" + BOOT + "---\n" + one(),
         rows=[row("pnpm", "alpha", "1.2.3")], expects="Boot graph accepted but only project row is reported")
accepted("pnpm.ignored-metadata", "F1.N2,F1.N3", "pnpm",
         HEAD + "catalogs: []\ntime: {}\nignoredOptionalDependencies: [unused]\nsettings: {autoInstallPeers: true}\n"
         "importers:\n  .: {dependenciesMeta: {}, publishDirectory: dist}\n")

RESOLUTIONS = (
    ("integrity", "{integrity: " + INT + "}", "alpha@1.2.3", None, None, "registry", ""),
    ("with-url", "{integrity: " + INT + ", tarball: https://example.invalid/input.tgz}",
     "alpha@1.2.3", None, None, "registry", ""),
    ("peer", TARBALL, "alpha@1.2.3", None, "alpha@1.2.3(@scope/u@2.0.0(peer@3.0.0))(other@4.0.0)",
     "registry", ",Q1.F1.groups"),
    ("scoped", TARBALL, "@scope/alpha@1.2.3", None, None, "registry", ""),
    ("tarball", TARBALL, "alpha@https://example.invalid/input.tgz", "v opaque", None, "url", ""),
    ("file", TARBALL, "alpha@file:../input.tgz", "v opaque", None, "file", ""),
    ("patched", TARBALL, "alpha@1.2.3", None, "alpha@1.2.3(peer@1.0.0)(patch_hash=demo)", "patched", ",Q1.F1.groups"),
    ("revision", PATCH, "alpha@1.2.3", None, None, "patched", ",Q1.F1.revision"),
    ("git-hosted", HOSTED, "alpha@1.2.3", None, None, "git", ",Q1.F1.gitHosted"),
    ("git", GIT, "alpha@git+https://example.invalid/input", "v opaque", None, "git", ",Q1.F1.git-dir"),
    ("directory", DIRECTORY, "alpha@file:../local", "v opaque", None, "local", ",Q1.F1.git-dir"),
    ("variations", RUNTIME, "alpha@runtime:21.0.0", "21.0.0", None, "runtime", ""),
)
for label, descriptor, key, ver, snap, cls, control in RESOLUTIONS:
    @case(f"pnpm.resolution-{label}", "F1.N4,F1.N5,F1.N6,F1.N7,L1,L2,O1,Q1.F1.resolutions" + control,
          "Recreated resolution preserves class, real name and stripped or recorded version; local never a row")
    def resolution(ctx: Context, k: str = key, d: str = descriptor, v: str | None = ver,
                   s: str | None = snap, c: str = cls) -> None:
        package = k.rsplit("@", 1)[0]
        ctx.set_lock("pnpm", one(k, resolution=d, name=package, version=v, snapshot=s))
        expected_v = v or "1.2.3"
        assert ctx.scan().rows() == ([] if c == "local" else [row("pnpm", package, expected_v)])
        result = ctx.call("scan")
        result.code(0)
        suffix = "" if c == "registry" else f" ({c})"
        assert result.text() == ("" if c == "local" else f"npm:{package}@{expected_v}  direct  not covered{suffix}\n"), result.out


LINKS = dedent('''\
    importers:
      .:
        optionalDependencies:
          inside: {specifier: workspace:*, version: 'link:packages/a'}
      packages/a:
        devDependencies:
          leaf: {specifier: '^1.0.0', version: 1.0.0}
          second: {specifier: workspace:*, version: 'link:../b'}
          terminal: {specifier: 'link:x', version: 'link:../../x'}
          outside: {specifier: 'link:x', version: 'link:../../../x'}
          absolute: {specifier: 'link:x', version: 'link:/outside'}
      packages/b:
        dependencies:
          another: {specifier: '*', version: 2.0.0}
    packages:
      leaf@1.0.0:
        resolution: {tarball: https://example.invalid/leaf.tgz}
      another@2.0.0:
        resolution: {tarball: https://example.invalid/another.tgz}
    snapshots:
      leaf@1.0.0:
        optionalDependencies:
          terminal: 'link:packages/b'
      another@2.0.0: {}
    ''')
accepted("pnpm.importer-links", "F1.N3,F1.N6,L3,L4,L5,Q1.F1.importer-links,Q1.F1.resolutions", "pnpm",
         HEAD + LINKS, rows=[row("pnpm", "another", "2.0.0"), row("pnpm", "leaf", "1.0.0")],
         expects="Both workspace importers are roots; terminal links never become rows")
accepted("pnpm.ref-colon-before-at", "F1.N6,L4", "pnpm", one("alias@https://example.invalid/@asset.tgz",
         version="opaque", ref="https://example.invalid/@asset.tgz"), rows=[row("pnpm", "alias", "opaque")],
         expects="URL with earlier colon is an alias-relative reference, not a full key")

for name, clause, body, terms in (
    ("wire-plain", "F1.N1,Y5,A6", "lockfileVersion: 9.0\nfish: []\n", ("unsupported lockfileVersion", "9.0")),
    ("wire-old", "F1.N1,A6", "lockfileVersion: '6.0'\nfish: []\n", ("unsupported lockfileVersion", "6.0")),
    ("wire-new", "F1.N1,A6", "lockfileVersion: '10.0'\n", ("unsupported lockfileVersion", "10.0")),
    ("wire-absent", "F1.N1,A6", "packages: {}\n", ("lockfileVersion",)),
    ("unexpected-root", "F1.N2", HEAD + "unknownOption: []\n", ("unknown member", "unknownOption")),
    ("typed-setting", "F1.N2", HEAD + "settings: {integrityTarget: true}\n", ("integrityTarget",)),
    ("bad-importers", "F1.N3", HEAD + "importers: {.: {unsupported: []}}\n", ("unsupported",)),
    ("bad-importer-path", "F1.N3", HEAD + "importers: {/abs: {}}\n", ("/abs",)),
    ("missing-specifier", "F1.N3", HEAD + "importers: {.: {dependencies: {alias: {version: x}}}}\n", ("specifier",)),
    ("mistyped-specifier", "F1.N3,Y5", HEAD + "importers: {.: {dependencies: {alias: {specifier: false, version: x}}}}\n", ("specifier",)),
    ("boot-invalid-importer", "F1.N1,Q1.F1.boot", BOOT.replace("  .:", "  sub:") + "---\n" + HEAD, ("importers",)),
    ("boot-invalid-member", "F1.N1,Q1.F1.boot", BOOT.replace("configDependencies", "dependencies") + "---\n" + HEAD, ("dependencies",)),
    ("boot-graph-first", "F1.N1,A6,Q1.F1.boot", BOOT.replace("version: 1.2.3", "version: 2.0.0") + "---\nlockfileVersion: '6.0'\n",
     ("dangling reference", "2.0.0")),
    ("missing-resolution", "F1.N4", one(resolution="", name="alpha"), ("resolution",)),
    ("wrong-name", "F1.N4", one(name="beta"), ("name",)),
    ("absent-opaque-version", "F1.N4", one("alpha@https://example.invalid/a.tgz"), ("version",)),
    ("empty-opaque-version", "F1.N4,L1", one("alpha@file:input.tgz", version=""), ("version",)),
    ("unsupported-crate", "F1.N4", one(resolution="{type: crate}", version="1"), ("unsupported resolution type crate",)),
    ("unsupported-binary", "F1.N4", one(resolution="{type: binary}", version="1"), ("unsupported resolution type binary",)),
    ("unsupported-registry", "F1.N4,Q1.F1.named-registry", one("alpha@private:1.2.3", version="1.2.3"), ("a package from a named registry",)),
    ("untyped-patch-revision", "F1.N4,Y5", one(resolution="{tarball: https://example.invalid/a.tgz, revision: +1}"), ("revision",)),
    ("untyped-git-hosted", "F1.N4,Y5", one(resolution="{tarball: https://example.invalid/a.tgz, gitHosted: True}"), ("gitHosted",)),
    ("snapshot-without-package", "F1.N5,L4", one(snapshot="other@1.2.3"), ("other@1.2.3",)),
    ("package-without-snapshot", "F1.N5,L4", HEAD + "packages:\n  alpha@1.2.3:\n    resolution: " + TARBALL + "\n", ("alpha@1.2.3",)),
    ("unbalanced-groups", "F1.N5", one(snapshot="alpha@1.2.3(peer@2.0.0"), ("alpha@1.2.3",)),
    ("dangling-version", "F1.N6,L4", one(ref="alpha@2.0.0"), ("dangling reference alpha@2.0.0",)),
    ("unreached-dangling-edge", "F1.N6,L4,L5", HEAD + "packages:\n  alpha@1.2.3:\n    resolution: " + TARBALL
     + "\nsnapshots:\n  alpha@1.2.3: {dependencies: {other: 2.0.0}}\n", ("dangling reference", "2.0.0")),
):
    refused(f"pnpm.{name}", clause, "pnpm", body, *terms)
