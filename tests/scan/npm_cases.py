"""F2 location resolution, groups and non-install cases."""

import json
import os
from random import Random
from typing import Any

from tests.scan.harness import Context, case
from tests.scan.samples import accepted, npm, refused, registry, row


def dependency(name: str, spec: str = "*", **fields: object) -> dict[str, object]:
    return dict(dependencies={name: spec}, **fields)


accepted("npm.rootless", "F2.P1,Q1.F2.rootless,A4", "npm", npm({}))
accepted("npm.alias", "F2.P3,F2.P4,Q1.F2.alias,L1", "npm", npm({"": dependency("alias", "npm:@scope/name@1"),
         "node_modules/alias": {"name": "@scope/name", "version": "1"}}), rows=[row("npm", "@scope/name", "1")],
         expects="Registry alias reports the real name, exact opaque version")
accepted("npm.twins", "F2.P2,F2.P5,L5,Q1.F2.twins", "npm", npm({
    "": {"dependencies": {"parent": "*", "twin": "*"}},
    "node_modules/parent": dependency("twin", version="1"),
    "node_modules/twin": {"version": "1"},
    "node_modules/parent/node_modules/twin": {"version": "2"},
}), rows=[row("npm", "parent", "1"), row("npm", "twin", "1"), row("npm", "twin", "2", scope="indirect")],
    expects="Nested twin resolves before a hoisted twin, which is direct from the root")
accepted("npm.missing-ancestor-key", "F2.P2,F2.P5,Q1.F2.ancestor,L4,L5", "npm", npm({
    "": dependency("alias"),
    "node_modules/alias": {"link": True, "resolved": "packages/root"},
    "packages/root": dependency("bridge"),
    "packages/root/node_modules/bridge": dependency("a", version="1"),
    "packages/root/node_modules/a": {"version": "2"},
    "node_modules/a": {"version": "3", "extraneous": True},
    "packages/root/node_modules/ghost/node_modules/detached": dependency("a", version="1"),
}), rows=[row("npm", "bridge", "1"), row("npm", "a", "2", scope="indirect")],
    expects="Near parent installed copy wins over hoisted; unused nested record can walk syntactic parents")
refused("npm.missing-ancestor-no-target", "F2.P5,Q1.F2.ancestor,L4", "npm", npm({
    "": {},
    "packages/root/node_modules/ghost/node_modules/detached": dependency("a", version="1"),
}), "unresolved dependency a", "detached")
accepted("npm.permitted-misses", "F2.P5,Q1.F2.misses", "npm", npm({
    "": {"optionalDependencies": {"opt": "*"}, "peerDependencies": {"peer": "1", "required-peer": "1"},
         "peerDependenciesMeta": {"peer": {"optional": True}}},
}))
accepted("npm.optional-overrides-prod", "F2.P5,L6,Q1.F2.overlap", "npm", npm({
    "": {"dependencies": {"maybe": "^1"}, "optionalDependencies": {"maybe": "^2"}},
    "node_modules/unreached": dependency("missing", version="1", optionalDependencies={"missing": "*"}),
}))
accepted("npm.unused-valid", "F2.P3,F2.P5,L4,L5,Q1.F2.extraneous", "npm", npm({
    "": {}, "node_modules/extra": {"version": "1", "extraneous": True},
    "node_modules/unused": {"version": "1", "devDependencies": {"ignored": "*"}},
}))
accepted("npm.root-workspace", "F2.P4,F2.P5,L3,L5,Q1.F2.workspace", "npm", npm({
    "": dependency("ws"), "node_modules/ws": {"link": True, "resolved": "packages/ws"},
    "packages/ws": {"devDependencies": {"@scope/tool": "*"}},
    "packages/ws/node_modules/@scope/tool": {"version": "1"},
    "outside/extra": dependency("root-other"), "node_modules/root-other": {"version": "2"},
}), rows=[row("npm", "@scope/tool", "1"), row("npm", "root-other", "2")],
    expects="Workspace link uses the local target; all local records are roots, even unreferenced ones")
accepted("npm.local-nearest-prefix", "F2.P2,F2.P5,L3,L5", "npm", npm({
    "": {}, "packages": {}, "packages/x/leaf": dependency("dep"),
    "packages/node_modules/dep": {"version": "1"}, "node_modules/dep": {"version": "2"},
}), rows=[row("npm", "dep", "1")], expects="Local prefix lookup skips absent prefixes before the root")

MISSES = {"a-dist": "next", "b-alias": "npm:@scope/actual@^2", "c-range": "^1 || ^2", "d-empty-dev": "*"}
accepted("npm.unresolved-roots", "F2.P5,L6,K7,O2,Q1.F2.unresolved", "npm", npm({
    "": {"dependencies": {k: s for k, s in MISSES.items() if k != "d-empty-dev"},
         "devDependencies": {"d-empty-dev": "*"}},
}), rows=[row("npm", k, None, coverage="unresolved", range_=spec) for k, spec in MISSES.items()],
    expects="Registry aliases, tags and ranges become direct unresolved occurrences, no guesses")
accepted("npm.unresolved-dedup", "F2.P5,L6,L8,K7", "npm", npm({
    "": dependency("dep", "^1", devDependencies={"dep": "^1"}),
    "packages/ws": dependency("dep", "^1"),
}), rows=[row("npm", "dep", None, coverage="unresolved", range_="^1")],
    expects="Equivalent unresolved occurrences in one file are merged")


for name, clause, data, terms in (
    ("absent-version", "F2.P1,A6", {"packages": {}}, ("lockfileVersion",)),
    ("old-version", "F2.P1,A6", npm({}, version=1, unsupported=True), ("unsupported lockfileVersion 1",)),
    ("new-version", "F2.P1,A6", npm({}, version=4), ("unsupported lockfileVersion 4",)),
    ("v3-legacy-dependencies", "F2.P1", npm({}, dependencies={}), ("dependencies",)),
    ("absent-packages", "F2.P1", {"lockfileVersion": 3}, ("packages",)),
    ("no-root", "F2.P1,Q1.F2.rootless", npm({"node_modules/a": {"version": "1"}}), ("packages",)),
    ("bad-location-dot", "F2.P2", npm({"": {}, "x/../node_modules/a": {"version": "1"}}), ("node_modules",)),
    ("bad-location-empty", "F2.P2", npm({"": {}, "a//node_modules/b": {"version": "1"}}), ("node_modules",)),
    ("bad-location-scope", "F2.P2", npm({"": {}, "node_modules/@scope": {"version": "1"}}), ("@scope",)),
    ("bad-location-trailing", "F2.P2", npm({"": {}, "node_modules/pkg/": {"version": "1"}}), ("node_modules",)),
    ("bad-name-group", "F2.P3", npm({"": dependency("x/y")}), ("x/y",)),
    ("bad-flag", "F2.P3", registry(dev="false"), ("dev",)),
    ("bad-peer-meta", "F2.P3", npm({"": {"peerDependenciesMeta": {"x": {"optional": "false"}}}}), ("optional",)),
    ("unexpected-entry", "F2.P3", registry(unknownMember=4), ("unknownMember",)),
    ("bad-resolved", "F2.P4", registry(resolved="ftp://example.invalid/input.tgz"), ("resolved",)),
    ("missing-version", "F2.P4,L1", npm({"": dependency("a"), "node_modules/a": {}}), ("version",)),
    ("empty-version-root", "F2.P3,L1", npm({"": {"version": ""}}), ("version",)),
    ("empty-version-dep", "F2.P4,L1", registry(version=""), ("version",)),
    ("dangling-workspace", "F2.P4,L4,Q1.F2.workspace", npm({"": {}, "node_modules/a": {"link": True, "resolved": "packages/x"}}), ("packages/x",)),
    ("link-to-nonlocal", "F2.P4,L4", npm({"": {}, "node_modules/a": {"link": True, "resolved": "node_modules/b"},
                                           "node_modules/b": {"version": "1"}}), ("node_modules/b",)),
    ("conflicting-unresolved", "F2.P5,L6", npm({"": dependency("a", "^1", devDependencies={"a": "^2"})}), ("a",)),
    ("missing-non-root-prod", "F2.P5,L4,L5", npm({"": {}, "node_modules/a": dependency("missing", version="1")}),
     ("unresolved dependency missing of node_modules/a",)),
):
    refused(f"npm.{name}", clause, "npm", data, *terms)

for label, spec in (("url", "https://example.invalid/a.tgz"), ("dot", "../a"), ("absolute", "/a"),
                    ("home-relative", "~/a"), ("shorthand", "org/repo"), ("git", "git+https://example.invalid/a")):
    refused(f"npm.non-registry-miss-{label}", "F2.P5,L6,Q1.F2.unresolved", "npm", npm({"": dependency("missing", spec)}), "missing")

refused("npm.layout-decoded-order", "A6,F2.P1", "npm",
        b'{"lockfileVersion":3,"packages":{},"z-first":true,"a-second":true}', "a-second")


def reached(roots: set[str], edges: dict[str, set[str]]) -> set[str]:
    """Finite relation closure by fixed extension rounds (not a path resolver)."""
    answer = roots.copy()
    for _ in edges:
        answer |= {v for u in answer for v in edges[u]}
    return answer - roots


@case("npm.property-scope-and-order", "F2.P5,L4,L5,L8", "Generated cyclic lock graphs agree with closure + scope; record permutations preserve report")
def graph_property(ctx: Context) -> None:
    rng = Random(int(os.environ.get("FVDEP_TEST_SEED", "0xF4DE0012"), 0))
    nodes = [f"pkg-{i}" for i in range(13)]
    roots = {"root"}
    for _ in range(6):
        edges = {"root": set(rng.sample(nodes, 3))}
        edges.update({n: set(rng.sample(nodes, rng.randrange(4))) for n in nodes})
        entries: list[tuple[str, dict[str, Any]]] = [("", {"dependencies": dict.fromkeys(sorted(edges["root"]), "*")})]
        entries.extend((f"node_modules/{n}", {"version": "dev", "dependencies": dict.fromkeys(sorted(edges[n]), "*")})
                       for n in nodes)
        direct = edges["root"]
        closure = reached(roots, edges)
        expected = [row("npm", n, "dev", scope="direct" if n in direct else "indirect")
                    for n in sorted(closure, key=lambda n: (n not in direct, n))]
        for order in (entries, rng.sample(entries, len(entries))):
            ctx.set_lock("npm", json.dumps(npm(dict(order)), separators=(",", ":")))
            assert ctx.scan().rows() == expected, expected
