"""I3–I5 independent schema-2 documents, boundaries + generated round trips; no producer oracle."""
from __future__ import annotations

from copy import deepcopy
import json
import random
from typing import Any


def register(suite: Any) -> None:
    f = suite.fx
    base = f.index([f.Profile().row()])

    def roundtrip(name: str, clauses: str, value: dict[str, Any], *, pretty: bool = False) -> None:
        data = (json.dumps(value, indent=2, ensure_ascii=True).encode() + b"\n") if pretty else f.doc_bytes(value)
        wanted = f.doc_bytes(value)
        suite.add("schema." + name, clauses, "accept; canonical output byte-identical to the document oracle",
                  lambda ctx: ctx.decode(data).expect(0, wanted))

    def refused(ctx: Any, data: bytes, pointer: str, kind: str) -> None:
        result = ctx.decode(data)
        result.expect(1)
        text = result.out.decode()
        assert text.startswith("refused: "), text
        # Relational clauses have a row pointer; the contract does not assign a subfield to each one.
        if pointer.endswith("/*"):
            stem = pointer[:-2]
            assert (text.startswith("refused: " + stem + "/") or text.startswith("refused: " + stem + " ")) and (" " + kind) in text, text
        else:
            prefix = "refused: " + pointer + " " + kind
            assert text == prefix + "\n" or text.startswith(prefix + " "), text
        assert result.err == b"", result.last

    def patch(name: str, clause: str, path: tuple[Any, ...], value: Any, kind: str = "bad_value",
              pointer: str | None = None) -> None:
        doc = deepcopy(base)
        parent = doc
        for item in path[:-1]:
            parent = parent[item]
        parent[path[-1]] = value
        ptr = pointer or ("/" + "/".join(map(str, path)))
        suite.add("schema." + name, clause, f"refuse {kind} at {ptr}",
                  lambda ctx: refused(ctx, f.doc_bytes(doc), ptr, kind))

    def document_refusal(name: str, clause: str, doc: dict[str, Any], pointer: str, kind: str = "bad_value") -> None:
        # Freeze the fixture bytes now; one isolated record per failure.
        data = f.doc_bytes(doc)
        suite.add("schema." + name, clause, f"refuse {kind} at {pointer}",
                  lambda ctx: refused(ctx, data, pointer, kind))

    p = ("profiles", 0)
    o = (*p, "operations", 0)
    roundtrip("v1", "I4", f.index([], schema=1))
    roundtrip("v1-normalize", "I4", f.index([], schema=1), pretty=True)
    roundtrip("v2-empty", "I3 I4", f.index([]))
    roundtrip("v2-full", "R1 I3 I4", base)
    multi = f.Profile(operations=[f.overlap_op(), f.Operation("mix", "mix"), f.native_op()],
                      proof_kinds=["good", "sorry", "trusts", "unmapped", "wrong"], notes=["π 😀"])
    roundtrip("v2-noncanonical", "I2 I3 I4", f.index([multi.row()]), pretty=True)

    duplicate = f.doc_bytes(base).replace(b'"area":"published"', b'"area":"published","area":"preview"', 1)
    suite.add("schema.duplicate-key", "I3 I4 U3 J3", "duplicate_key /profiles/0/area",
              lambda ctx: ctx.decode(duplicate).expect(1, b"refused: duplicate_key /profiles/0/area\n"))
    for name, key, kind, path in (("unknown-field", "unexpected", "unknown_field", (*p,)),
                                  ("missing-field", "runtime", "missing_field", (*p,)),
                                  ("missing-deviations", "deviations", "missing_field", (*o,))):
        doc = deepcopy(base)
        target = doc
        for item in path:
            target = target[item]
        if kind == "unknown_field":
            target[key] = "extra"
        else:
            del target[key]
        document_refusal(name, "I3 I4 U3 D5", doc, "/" + "/".join(map(str, (*path, key))), kind)
    patch("wrong-type", "I3 I4", (*p, "operations"), "not an array", "wrong_type")
    patch("wrong-area", "I3 P1", (*p, "area"), "draft")
    patch("wrong-artifact-type", "I3 P10", (*p, "artifact"), 12, "wrong_type")
    patch("profile-digest-length", "I1 I3", (*p, "digest"), "a" * 63)
    patch("profile-digest-uppercase", "I1 I3", (*p, "digest"), "A" * 64)
    unknown = deepcopy(base)
    unknown["schema"] = 3
    document_refusal("version-unknown", "I4", unknown, "/schema")
    unexpected = f.index([], schema=1)
    unexpected["profiles"] = []
    document_refusal("v1-with-profiles", "I3 I4", unexpected, "/profiles", "unknown_field")

    # P2's exact grammar is independent of the registry reader + Lean elaboration.
    good_ids = ["npm:@scope/pkg@1.2.3#two-segments", "cpython:base64@3.14",
                "crates:base64@0.22.1#std", "npm:Ab9/._~+-@v1+rc.2", "npm:" + "p" * 250 + "@1"]
    assert len(good_ids[-1].encode()) == 256
    for i, id_ in enumerate(good_ids):
        area = "preview" if i == 2 else "published"
        eco = id_.split(":", 1)[0].title()
        roundtrip(f"id.valid-{i}", "P2 C1 I3", f.index([f.Profile(id=id_, pname=eco + ".Fixture", area=area).row()]))
    for label, id_ in (("eco", "Npm:fixture@1"), ("eco-digit", "1npm:fixture@1"), ("empty-pkg", "npm:@1"),
                       ("internal-at", "npm:pkg@x@1"), ("package-char", "npm:pkg?@1"),
                       ("pkgver-slash", "npm:pkg@1/2"), ("empty-version", "npm:pkg@"),
                       ("variant-empty", "npm:pkg@1#"), ("variant-doubled-dash", "npm:pkg@1#a--b"),
                       ("variant-uppercase", "npm:pkg@1#Std"), ("over-256", good_ids[-1] + "x")):
        patch("id." + label, "P2 I3", (*p, "id"), id_)

    patch("module.ecosystem", "R3 P1 I3", (*p, "module"), "Fvdep.Registry.Profiles.Crates.Fixture.V1_0_0", pointer="/profiles/*")
    patch("module.area", "R3 P1 I3", (*p, "module"), "FvdepPreview.Registry.Profiles.Npm.Fixture.V1_0_0", pointer="/profiles/*")
    patch("module.depth", "R3 P1 I3", (*p, "module"), "Fvdep.Registry.Profiles.Npm.V1_0_0")
    patch("module.lowercase", "R3 P1 I3", (*p, "module"), "Fvdep.Registry.Profiles.Npm.fixture.V1_0_0")
    patch("module.version", "R3 P1 I3", (*p, "module"), "Fvdep.Registry.Profiles.Npm.Fixture.V2_0_0", pointer="/profiles/*")
    vbad = deepcopy(base)
    vbad["profiles"][0]["version"] = "01.0.0"
    vbad["profiles"][0]["module"] = "Fvdep.Registry.Profiles.Npm.Fixture.V01_0_0"
    document_refusal("entry-version-canonical", "P3 I3", vbad, "/profiles/*")

    old = f.Profile(version="1.2.0").row()
    new = f.Profile(version="1.10.0").row()
    roundtrip("version-numeric", "P3 I3", f.index([new, old]))
    bad_order = f.index([old, new])
    bad_order["profiles"].reverse()
    document_refusal("version-misordered", "P3 I3", bad_order, "/profiles/*")
    both = f.index([f.Profile().row(), f.Profile(area="preview", operations=[f.Operation("other")],
                                                 uncovered=["step", "unmodelledCall"]).row()])
    document_refusal("version-area-collision", "P3 I3", both, "/profiles/*")

    pub = f.Profile(operations=[f.Operation("send")], uncovered=["receive", "unused"]).row()
    pre = f.Profile(version="1.1.0", area="preview", operations=[f.Operation("receive")],
                    uncovered=["send", "unused"], proofs_mode="none").row()
    areas = f.index([pre, pub])
    roundtrip("current-separate", "P4 I3", areas)
    for name, transform in (
        ("overlap", lambda row: row.update(operations=deepcopy(pub["operations"]), uncovered=["receive", "unused"])),
        ("inventory", lambda row: row.update(uncovered=["send", "different"])),
        ("artifact", lambda row: row.update(artifact="sha512:" + "a" * 128)),
        ("runtime", lambda row: row.update(runtime="python 3.14.1")),
        ("options", lambda row: row.update(options=["mode=other"])),
    ):
        doc = deepcopy(areas)
        transform(doc["profiles"][1])
        document_refusal("current-" + name, "P4 I3", doc, "/profiles/*")
    promoted = f.Profile(version="2.1.0", operations=[f.Operation("send"), f.Operation("receive")],
                         uncovered=["unused"]).row()
    emptied = f.Profile(version="2.2.0", area="preview", operations=[], uncovered=["send", "receive", "unused"]).row()
    roundtrip("promotion-empty", "P4 P5 I3", f.index([pub, pre, promoted, emptied]))
    document_refusal("empty-first-preview", "P5 I3", f.index([emptied]), "/profiles/*")
    document_refusal("empty-published", "P5 I3", f.index([f.Profile(operations=[]).row()]), "/profiles/*")

    for area in ("published", "preview"):
        for count in (64, 65):
            doc = f.index([f.Profile(area=area, operations=[f.Operation(f"call{i}") for i in range(count)]).row()])
            name = f"operations-{area}-{count}"
            if count == 64:
                roundtrip(name, "P5 I3", doc)
            else:
                document_refusal(name, "P5 I3", doc, "/profiles/*")
    roundtrip("op-name-256", "P5 I3", f.index([f.Profile(operations=[f.Operation("_" + "x" * 255)]).row()]))
    patch("op-name-too-long", "P5 I3", (*o, "name"), "_" + "x" * 256)
    patch("op-name-character", "P5 I3", (*o, "name"), "call-name")
    document_refusal("op-name-duplicate", "P5 I3", f.index([f.Profile(operations=[f.Operation(), f.Operation()]).row()]),
                     "/profiles/*")
    patch("contract-absent", "P5 I3", (*o, "contract"), "trial.step@7.0.0", pointer="/profiles/*")
    patch("contract-not-canonical", "P5 I3", (*o, "contract"), "trial.step@01.0.0")
    for count in (31, 32):
        doc = f.index([f.Profile(area="preview", operations=[f.Operation(deviations=f.many(count))]).row()])
        if count == 31:
            roundtrip("deviations-31", "P5 I3", doc)
        else:
            document_refusal("deviations-32", "P5 I3", doc, "/profiles/*")
    devs = f.many(2)
    devs[0].name = "a" * 64
    roundtrip("deviation-name-64", "P5 I3", f.index([f.Profile(operations=[f.Operation(deviations=devs)]).row()]))
    for name, value in (("duplicate", "d1"), ("character", "A-B"), ("over-64", "a" * 65)):
        devs = f.many(2)
        devs[0].name = value
        document_refusal("deviation-name-" + name, "P5 I3", f.index([f.Profile(operations=[f.Operation(deviations=devs)]).row()]),
                         "/profiles/*")
    roundtrip("uncovered-1024", "P5 I3", f.index([f.Profile(uncovered=[f"{i}:" + "é" * 100 for i in range(1024)]).row()]))
    patch("uncovered-1025", "P5 I3", (*p, "uncovered"), [f"item{i}" for i in range(1025)])
    roundtrip("uncovered-name-256", "P5 I3", f.index([f.Profile(uncovered=["é" * 128]).row()]))
    for name, value in (("empty", [""]), ("over-256", ["é" * 129]), ("duplicate", ["same", "same"]),
                        ("op-overlap", ["step"])):
        patch("uncovered-" + name, "P5 I3", (*p, "uncovered"), value, pointer="/profiles/*")

    patch("uncovered-control", "P5 P10 I3", (*p, "uncovered"), ["before\u0085after"], pointer="/profiles/*")
    patch("plain-name-empty", "P6 I3", (*o, "model", "name"), "")
    patch("plain-name-component", "P6 I3", (*o, "adapters", "output"), "Bad..name")
    patch("plain-name-too-long", "P6 I3", (*o, "domain", "name"), "n" * 1025)
    doc = f.index([f.Profile(operations=[f.Operation("first"), f.Operation("second")]).row()])
    ops = doc["profiles"][0]["operations"]
    ops[1]["exact"]["claim"] = ops[0]["exact"]["claim"]
    document_refusal("claim-duplicate", "P6 I3", doc, "/profiles/*")
    doc = f.index([f.Profile(operations=[f.Operation(deviations=f.many(1))]).row()])
    op = doc["profiles"][0]["operations"][0]
    op["deviations"][0]["witness"]["claim"] = op["exact"]["claim"]
    document_refusal("claim-duplicate-witness", "P6 I3", doc, "/profiles/*")

    for label, state, axioms in (("proven-with-axiom", "proven", ["Test.ax"]), ("trusts-empty", "trusts", []),
                                 ("trusts-sorry", "trusts", ["sorryAx"]), ("open-foreign", "open", ["Test.ax"]),
                                 ("axioms-order", "trusts", ["Test.z", "Test.a"]),
                                 ("axioms-duplicate", "trusts", ["Test.ax", "Test.ax"])):
        doc = deepcopy(base)
        doc["profiles"][0]["operations"][0]["exact"].update(status=state, axioms=axioms)
        document_refusal("status-" + label, "I2 I3", doc, "/profiles/0/operations/0/exact/*")
    patch("status-unknown", "I2 I3", (*o, "exact", "status"), "published")
    roundtrip("status-all-valid-forms", "I2 I3", f.index([f.Profile(operations=[f.Operation(str_)
              for str_ in ("a", "b", "c", "d")], proof_kinds=["good", "unmapped", "sorry", "trusts"]).row()]))

    roundtrip("artifact-sha512", "P10 I3", f.index([f.Profile(artifact="sha512:" + "a" * 128).row()]))
    for name, value in (("prefix", "sha1:" + "a" * 40), ("uppercase", "sha256:" + "A" * 64),
                        ("length", "sha256:" + "a" * 63)):
        patch("artifact-" + name, "P10 I3", (*p, "artifact"), value)
    roundtrip("runtime-64", "P10 I3", f.index([f.Profile(runtime="r " + "0" * 62).row()]))
    for name, value in (("missing-space", "python3.14"), ("double-space", "python  3.14"),
                        ("name", "Python 3.14"), ("version", "python #2"), ("over-64", "r " + "0" * 63)):
        patch("runtime-" + name, "P10 I3", (*p, "runtime"), value)
    options = sorted(f"k{i:02}=v" for i in range(31)) + ["z" * 64 + "=" + "é" * 128]
    roundtrip("options-boundary", "P10 I3", f.index([f.Profile(options=options).row()]))
    for name, values in (("over-32", [f"k{i:02}=v" for i in range(33)]), ("key", ["K=v"]),
                         ("key-length", ["k" * 65 + "=v"]), ("empty-value", ["k="]), ("no-equals", ["k"]),
                         ("value-length", ["k=" + "é" * 129]), ("duplicate", ["a=1", "a=2"]),
                         ("order", ["b=1", "a=2"]), ("control", ["k=\u0085"])):
        patch("options-" + name, "P10 I3", (*p, "options"), values, pointer="/profiles/*")
    roundtrip("options-equals-in-value", "P10 I3", f.index([f.Profile(options=["mode=a=b"]).row()]))
    roundtrip("notes-boundary", "P10 I3", f.index([f.Profile(notes=["é" * 512 for _ in range(16)]).row()]))
    patch("notes-over-16", "P10 I3", (*p, "notes"), ["note"] * 17)
    for label, path in (("note", (*p, "notes", 0)), ("api", (*o, "api")), ("model-says", (*o, "model", "says")),
                        ("domain-says", (*o, "domain", "says")), ("adapter-says", (*o, "adapters", "says"))):
        patch(label + "-empty", "P10 I3", path, "")
        patch(label + "-over-1024", "P10 I3", path, "é" * 513)
        patch(label + "-control", "P10 I3", path, "line\u0085end")
    for label, text in (("empty", ""), ("control", "a\u0085b"), ("over-1024", "é" * 513)):
        doc = f.index([f.Profile(operations=[f.Operation(deviations=f.many(1))]).row()])
        doc["profiles"][0]["operations"][0]["deviations"][0]["says"] = text
        document_refusal("deviation-says-" + label, "P10 I3", doc, "/profiles/0/operations/0/deviations/0/says")
    roundtrip("text-1024", "P10 I3", f.index([f.Profile(operations=[f.Operation(api="é" * 512, model_says="é" * 512,
              domain_says="é" * 512, adapter_says="é" * 512)]).row()]))

    def property_roundtrip(ctx: Any) -> None:
        rng = random.Random(ctx.suite.seed)
        for i in range(24):
            rows = []
            for j in range(rng.randrange(1, 5)):
                package = f"@s{j}/pkg{i}" if rng.getrandbits(1) else f"pkg{i}_{j}"
                pkgver = f"v{rng.randrange(20)}.{rng.randrange(20)}+rc"
                id_ = f"npm:{package}@{pkgver}#case-{j}"
                version = f"{rng.randrange(3)}.{rng.randrange(20)}.{rng.randrange(20)}"
                ops = [f.Operation(f"op{k}", kind=rng.choice(["step", "mix", "read"])) for k in range(rng.randrange(1, 5))]
                rows.append(f.Profile(id=id_, version=version, pname=f"Npm.Pkg{j}", operations=ops,
                                      area=rng.choice(["published", "preview"]), options=["k=α", "mode=test"],
                                      uncovered=["space name"], proofs_mode="none").row())
            rng.shuffle(rows)
            value = f.index(rows)
            data = json.dumps(value, indent=rng.randrange(0, 4), ensure_ascii=True).encode()
            ctx.decode(data).expect(0, f.doc_bytes(value))
    suite.add("schema.property.generated-roundtrip", "P2 P3 I3 I4", "24 generated valid documents canonicalize exactly",
              property_roundtrip)

    doc = deepcopy(base)
    doc["notices"] = [{"id": f.ID, "version": f.VERSION, "reason": "fixture", "replacement": None}]
    document_refusal("profile-notice", "I5 U4 V8", doc, "/notices/0/*")
    doc = f.index([])
    doc["removed"] = [{"id": "trial.retired", "version": f.VERSION, "kind": "profile", "digest": "a" * 64,
                       "last_commit": "b" * 40, "toolchain": f.TOOLCHAIN}]
    doc["notices"] = [{"id": "trial.retired", "version": f.VERSION, "reason": "fixture", "replacement": None}]
    document_refusal("profile-removed", "I5 U4 V9", doc, "/removed/0/kind")

    # U4 C7 + I5: history preserves every identity, including parents and area.
    def history(ctx: Any, scenario: str) -> None:
        root = ctx.work / "history"
        root.mkdir()
        f.init_git(root)
        old_doc = f.index([], schema=1)
        f.commit(root, old_doc, "schema one")
        row = f.Profile().row()
        first = f.index([row])
        parent = f.commit(root, first, "schema two")
        if scenario == "migration":
            current = f.index([row, f.Profile(id="npm:other@1", pname="Npm.Other").row()])
            (root / "index.json").write_bytes(f.doc_bytes(current))
            ctx.call(["index", "history", str(root)], dev=True).expect(0, b"")
            return
        if scenario == "migration-operation":
            current = deepcopy(first)
            current["operations"][0]["digest"] = "c" * 64
            (root / "index.json").write_bytes(f.doc_bytes(current))
            result = ctx.call(["index", "history", str(root)], dev=True)
            result.expect(1)
            assert "trial.mix@1.0.0 changed its digest" in result.out.decode(), result.lines
            return
        subject = row["id"] + "@" + row["version"]
        if scenario == "digest":
            current = deepcopy(first)
            current["profiles"][0]["digest"] = "d" * 64
            where = parent
        elif scenario == "area":
            current = f.index([f.Profile(area="preview").row()])
            where = parent
        elif scenario == "parent":
            current = f.index([])
            head = f.commit(root, current, "child omits profile")
            assert head != parent
            where = parent
        elif scenario == "merge-parent":
            # A merge tree retains one parent's state but omits the other parent's profile.
            f.git(root, "branch", "side")
            f.git(root, "checkout", "-q", "side")
            extra = f.Profile(id="npm:side@1", pname="Npm.Side").row()
            side = f.commit(root, f.index([row, extra]), "side adds profile")
            f.git(root, "checkout", "-q", "main")
            main = f.commit(root, first, "main")
            tree = f.git(root, "rev-parse", "HEAD^{tree}")
            merge = f.git(root, "commit-tree", tree, "-p", main, "-p", side, "-m", "merge")
            f.git(root, "reset", "--hard", merge)
            current, where = first, side
            subject = extra["id"] + "@" + extra["version"]
        else:
            current, where = f.index([]), parent
        (root / "index.json").write_bytes(f.doc_bytes(current))
        result = ctx.call(["index", "history", str(root)], dev=True)
        result.expect(1)
        assert any(line.startswith("history: " + where + ": ") and subject in line and
                   ("changed its digest" in line if scenario == "digest" else "vanished" in line)
                   for line in result.lines), result.lines
    for scenario in ("migration", "migration-operation", "digest", "area", "vanished", "parent", "merge-parent"):
        suite.add("history." + scenario, "I5 U4 C7", "schema transition preserves identities; " + scenario,
                  lambda ctx, scenario=scenario: history(ctx, scenario))
