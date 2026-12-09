"""Profile registry, phase-1 rules and index assembly through fvdep index."""
from __future__ import annotations

from typing import Any, Callable


def library(ctx: Any, keys: tuple[str, ...] = ("step",)) -> Any:
    return ctx.fx.Library(ctx.work / "library", ctx.suite.root, ctx.suite.api_root, keys=keys)


def observe(ctx: Any, lib: Any, *, bad_proof: bool = False) -> tuple[Any, bytes, bytes]:
    ctx.qualify(lib, bad_proof=bad_proof)
    path = lib.root / "index.json"
    before = b"index sentinel: no write before a decision\n"
    path.write_bytes(before)
    result = ctx.call(["index"], cwd=lib.root, heavy=True)
    return result, before, path.read_bytes()


def refusal(ctx: Any, lib: Any, wanted: str, *, prefix: bool = False) -> None:
    result, before, after = observe(ctx, lib)
    result.expect(2, b"")
    assert (result.last.startswith(wanted) if prefix else result.last == wanted), (result.last, wanted)
    assert after == before, "refusal changed index.json"


def success(ctx: Any, lib: Any) -> Any:
    result, _, after = observe(ctx, lib)
    wanted = lib.document()
    result.expect(0, f"Wrote index.json ({len(wanted['operations']) + len(wanted['profiles'])} entries)\n".encode())
    assert after == ctx.fx.doc_bytes(wanted), "index bytes differ from independent rows + H3 frame"
    return result


def register(suite: Any) -> None:
    f = suite.fx

    def single(name: str, clause: str, make: Callable[[Any], Any], why: str, *,
               keys: tuple[str, ...] = ("step",), alter: Callable[[Any, Any], None] | None = None,
               prefix: bool = False) -> None:
        def check(ctx: Any) -> None:
            lib = library(ctx, keys)
            p = lib.add(make(f))
            lib.finish()
            if alter:
                alter(lib, p)
            reason = why.format(p=p, model=p.model_module, entry=p.entry)
            wanted = f"Library error: {p.subject}: {reason}" + ("" if prefix else ".")
            refusal(ctx, lib, wanted, prefix=prefix)
        suite.add("index." + name, clause, why, check)

    def positive(fx: Any, **kwargs: Any) -> Any:
        return fx.Profile(proofs_mode="none", **kwargs)

    def mixed(ctx: Any) -> None:
        lib = library(ctx, ("step", "mix", "read"))
        pub = lib.add(f.Profile(operations=[f.Operation("step"), f.Operation("combine", "mix")],
                                uncovered=["read", "missing"]))
        pre = lib.add(f.Profile(area="preview", version="1.1.0", operations=[f.native_op()],
                                uncovered=["step", "combine", "missing"], proofs_mode="none"))
        # Root-local and preview-root-local chunks; let/have and ++ are C2/R4 forms.
        lib.finish(published_helpers=f"def chunk : List {f.TYPES}.Profile := [{pub.entry}.entry]",
                   published_expr="let tail := []; chunk ++ tail",
                   preview_helpers=f"def chunk : List {f.TYPES}.Profile := [{pre.entry}.entry]",
                   preview_expr="let tail := []; chunk ++ tail")
        success(ctx, lib)
    suite.add("index.mixed", "R1 R3 R4 P1–P10 S1 I1 I2 I3 I4", "exact schema-2 rows; helpers in each area's root; preview closure",
              mixed)

    def no_profiles(ctx: Any) -> None:
        lib = f.Library(ctx.work / "library", ctx.suite.root, ctx.suite.root, keys=("step",))
        lib.finish(preview_registry=False)
        success(ctx, lib)
    suite.add("index.no-profiles-schema2", "R4 I4", "schema-2 writer with neither profile area", no_profiles)

    def no_preview_root(ctx: Any) -> None:
        lib = library(ctx)
        lib.add(f.Profile())
        lib.finish(preview_registry=False)
        success(ctx, lib)
    suite.add("index.absent-preview-registry", "R4", "absent preview registry = empty preview list", no_preview_root)

    for area in ("published", "preview"):
        def unreadable(ctx: Any, area: str = area) -> None:
            lib = library(ctx)
            p = lib.add(positive(f, area=area))
            kw = {"published_expr" if area == "published" else "preview_expr": f"List.reverse [{p.entry}.entry]"}
            lib.finish(**kw)
            constant = "Fvdep.Registry.profiles" if area == "published" else "FvdepPreview.Registry.profiles"
            refusal(ctx, lib, f"The registry uses a form fvdep cannot read: {constant}.")
        suite.add("index.registry-" + area, "R4", "computed rather than literal profile list refused", unreadable)

    def wrong_entry_form(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(positive(f))
        lib.finish()
        path = lib.root / f.module_path(p.entry)
        source = path.read_text().replace("def entry :", "def data :", 1)
        path.write_text(source + f"\nnamespace {p.entry}\ndef entry : {f.TYPES}.Profile := {{ data with options := data.options.reverse }}\nend {p.entry}\n")
        refusal(ctx, lib, f"The registry uses a form fvdep cannot read: {p.entry}.entry.")
    suite.add("index.registry-entry-form", "R1 R4", "a computed profile field is not a registry literal", wrong_entry_form)

    def algebra_bytes(ctx: Any) -> None:
        lib = library(ctx)
        lib.add(positive(f))
        lib.finish()
        path = lib.root / f.module_path(f.ALG)
        path.write_bytes(path.read_bytes() + b"\n")  # A one-byte change, not a changed proposition.
        refusal(ctx, lib, f"Library error: {f.ALG}: the profile algebra differs from fvdep's.")
    suite.add("index.algebra-byte", "P0", "one extra source byte changes the algebra pin", algebra_bytes)

    def algebra_origin(ctx: Any) -> None:
        lib = library(ctx)
        alternate = "Fvdep.FixtureAlgebra.V1_0_0"
        # The source remains the public algebra; qualify a harmless relocation to check module provenance.
        original = lib.root / f.module_path(f.ALG)
        f.write(lib.root, alternate, original.read_text())
        lib.add(positive(f, model_imports=[alternate, f.CONTRACTS["step"].spec_module]))
        lib.finish()
        refusal(ctx, lib, f"Library error: {f.ALG}: {f.ALG}.Deviation is not declared in {f.ALG}.")
    suite.add("index.algebra-origin", "P0", "pinned bytes alone do not certify an algebra declaration from another module", algebra_origin)

    single("module-version", "R3 P1", lambda x: positive(x, entry_override="Fvdep.Registry.Profiles.Npm.Fixture.V9_0_0"),
           "its module {entry} is not Fvdep.Registry.Profiles.", prefix=True)
    single("module-ecosystem", "R3 P1", lambda x: positive(x, pname="Crates.Fixture"),
           "its module {entry} is not Fvdep.Registry.Profiles.", prefix=True)
    single("module-area", "R3 P1", lambda x: positive(x, entry_override="FvdepPreview.Registry.Profiles.Npm.Fixture.V1_0_0"),
           "its module {entry} is not Fvdep.Registry.Profiles.", prefix=True)

    def duplicated_module(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(positive(f))
        lib.listed.append(p)
        lib.finish()
        refusal(ctx, lib, f"Library error: {p.subject}: listed twice.")
    suite.add("index.module-twice", "P1", "entry module listed twice", duplicated_module)

    def unlisted(ctx: Any, area: str) -> None:
        lib = library(ctx)
        lib.add(positive(f))
        p = lib.add(positive(f, id="npm:unlisted@1", pname="Npm.Unlisted", area=area), listed=False)
        lib.finish(preview_registry=area != "preview")
        rel = f.module_path(p.entry)
        constant = "Fvdep.Registry.profiles" if area == "published" else "FvdepPreview.Registry.profiles"
        refusal(ctx, lib, f"Library error: {rel}: its entry module {rel} is not listed in {constant}.")
    for area in ("published", "preview"):
        suite.add("index.unlisted-" + area, "R4 P1", "entry file must be listed even if preview registry is absent",
                  lambda ctx, area=area: unlisted(ctx, area))

    def preview_not_entry(ctx: Any) -> None:
        lib = library(ctx)
        lib.add(positive(f))
        module = "FvdepPreview.Registry.Profiles.Npm.Fixture.Helper"
        f.write(lib.root, module, f.namespace(module, "def n : Nat := 1", []))
        lib.extra_roots["FvdepPreview"].append(module)
        lib.finish()
        rel = f.module_path(module)
        refusal(ctx, lib, f"Library error: {rel}: {rel} is not a profile entry module.")
    suite.add("index.preview-not-entry-file", "P1", "non-entry Lean file in preview profile registry refused", preview_not_entry)

    def module_identity(ctx: Any, same_name: bool) -> None:
        lib = library(ctx)
        first = lib.add(positive(f))
        second = lib.add(positive(f, id="npm:other@1" if same_name else first.id, version="1.1.0",
                                  pname=first.pname if same_name else "Npm.Other"))
        lib.finish()
        result, before, after = observe(ctx, lib)
        result.expect(2, b"")
        assert result.last.startswith(f"Library error: {second.subject}: ") and "holds an entry of" in result.last, result.last
        assert before == after
    for same_name in (True, False):
        suite.add("index.module-id-" + ("same-module" if same_name else "same-id"), "P1", "one profile name ↔ one id across versions",
                  lambda ctx, same_name=same_name: module_identity(ctx, same_name))

    def link_entry(lib: Any, p: Any) -> None:
        path = lib.root / f.module_path(p.entry)
        copy = lib.root / "entry-source-copy.txt"
        path.rename(copy)
        path.symlink_to(copy)
    single("entry-not-regular", "P1 I1 U4 C4", lambda x: positive(x),
           "the closure module {entry} is not a regular file at", alter=link_entry, prefix=True)

    single("id", "P2", lambda x: positive(x, id="npm:fixture@1#a--b"), "the id is not canonical")

    def area_collision(ctx: Any) -> None:
        lib = library(ctx)
        first = lib.add(positive(f))
        second = lib.add(positive(f, area="preview", operations=[f.Operation("other")], uncovered=["step", "unmodelledCall"]))
        assert first.subject == second.subject
        lib.finish()
        refusal(ctx, lib, f"Library error: {second.subject}: listed twice.")
    suite.add("index.version-area-collision", "P3", "published and preview cannot share id + entry version", area_collision)

    def current_areas(ctx: Any, scenario: str) -> None:
        lib = library(ctx)
        pub = lib.add(positive(f, operations=[f.Operation("send")], uncovered=["receive", "unused"]))
        op = f.Operation("send" if scenario == "overlap" else "receive")
        unc = ["receive", "unused"] if scenario == "overlap" else ["send", "other" if scenario == "inventory" else "unused"]
        pre = lib.add(positive(f, area="preview", version="1.1.0", operations=[op], uncovered=unc,
                               runtime="python 3.14.1" if scenario == "identity" else pub.runtime))
        lib.finish()
        reason = ("send sits in both current areas" if scenario == "overlap" else
                  f"its inventory differs from {pub.subject}'s" if scenario == "inventory" else f"its identity differs from {pub.subject}'s")
        refusal(ctx, lib, f"Library error: {pre.subject}: {reason}.")
    for scenario in ("overlap", "inventory", "identity"):
        suite.add("index.areas-" + scenario, "P4", f"current areas: refuse {scenario}",
                  lambda ctx, scenario=scenario: current_areas(ctx, scenario))

    single("empty-published", "P5", lambda x: positive(x, operations=[]), "a published entry lists 1 to 64 operations")
    single("empty-first-preview", "P5", lambda x: positive(x, operations=[], area="preview"), "an empty preview needs an earlier preview version")
    single("operation-name", "P5", lambda x: positive(x, operations=[x.Operation("bad-name")]), "the operation name bad-name is not valid")
    single("contract-missing", "P5", lambda x: positive(x, operations=[x.Operation(contract_override="trial.step@7.0.0")]),
           "step: the contract trial.step@7.0.0 is not a listed operation entry")
    single("deviations-32", "P5", lambda x: positive(x, area="preview", operations=[x.Operation(deviations=x.many(32))]),
           "step: more than 31 deviations")

    def narrow(ctx: Any) -> None:
        lib = library(ctx)
        op = f.Operation(domain_body="fun x => x == 0", domain_says="Only zero.", samples_body="[0]",
                         model_body="fun _ => 10", deviations=[f.Deviation("catch-all", "fun _ => true", "fun _ => 10", "0",
                                                     "Every input is in this guard; the claim has a stated domain.")])
        lib.add(positive(f, area="preview", operations=[op]))
        lib.finish()
        success(ctx, lib)
    suite.add("index.narrow-and-catchall", "A3 P6 P7 P8", "stated narrow domain and catch-all guard are accepted, not a hidden fidelity gate", narrow)

    def max_devs(ctx: Any) -> None:
        lib = library(ctx)
        lib.add(positive(f, area="preview", operations=[f.Operation(deviations=f.many(31))]))
        lib.finish()
        success(ctx, lib)
    suite.add("index.deviations-31", "P5 S1", "31 inline deviations accepted, even without proofs in a preview", max_devs)

    # A placeholder printed name is not specified for Lean.Name.anonymous; pin the reason as well as the subject.
    def non_plain(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(positive(f, operations=[f.Operation(refs={"model": "@anonymous"})]))
        lib.finish()
        result, before, after = observe(ctx, lib)
        result.expect(2, b"")
        assert result.last.startswith(f"Library error: {p.subject}: step:") and " is not a plain name." in result.last, result.last
        assert before == after
    suite.add("index.constant-name", "P6", "refuse anonymous name before looking up its declaration", non_plain)
    single("constant-kind", "P6", lambda x: positive(x, operations=[x.Operation(extra="theorem other : True := True.intro\n",
           refs={"model": "other"})]), "step: {model}.other is not a definition in the entry's closure")
    single("constant-level", "P6", lambda x: positive(x, operations=[x.Operation(extra="universe u\ndef other {T : Type u} (x : T) : T := x\n",
           refs={"model": "other"})]), "step: {model}.other has universe parameters")
    single("claim-type", "P6", lambda x: positive(x, operations=[x.Operation(refs={"claim": "o0Model"})]),
           "step: the claim {model}.o0Model is not a Prop")
    single("claim-duplicated", "P6", lambda x: positive(x, operations=[x.Operation("one"), x.Operation("two", refs={"claim": "o0Claim"})]),
           "two: the claim {model}.o0Claim is named twice")
    single("constant-opaque-reachable", "P6", lambda x: positive(x, operations=[x.Operation(extra="opaque hidden : Nat := 3\ndef other (x : Nat) : Nat := hidden + x\n",
           refs={"model": "other"})]), "step: {model}.hidden is opaque")
    single("spec-not-in-closure", "P6", lambda x: positive(x, model_imports=[x.ALG], operations=[x.Operation(claim_form="true")]),
           "step: the contract's spec Fvdep.Trial.Step.V1_0_0.step is not imported by the entry module {entry}")

    single("spec-arity", "P7", lambda x: positive(x, model_imports=[x.ALG, x.CONTRACTS["step"].spec_module,
           x.CONTRACTS["triple"].spec_module], operations=[x.Operation(contract_override="trial.triple@1.0.0")]),
           "step: the spec Fvdep.Trial.Triple.V1_0_0.triple takes neither one nor two arguments", keys=("step", "triple"))
    single("model-arity", "P7", lambda x: positive(x, operations=[x.Operation(extra="def other (a b : Nat) : Nat := a + b\n",
           refs={"model": "other"})]), "step: the model {model}.other takes 2 arguments, its contract 1")
    for role in ("domain", "input", "output", "samples"):
        bad = "o0Domain" if role == "output" else "o0Model"
        single("type-" + role, "P7", lambda x, role=role, bad=bad: positive(x, operations=[x.Operation(refs={role: bad})]),
               f"step: {{model}}.{bad} does not have the type its role needs ({role})")
    for role in ("Guard", "Behaviour", "Witness"):
        def change(lib: Any, p: Any, role: str = role) -> None:
            path = lib.root / f.module_path(p.entry)
            source = path.read_text()
            # Use an ordinary, already declared constant of another type.
            replacement = "o0Domain" if role != "Guard" else "o0Model"
            path.write_text(source.replace(f.QNAME + p.model_module + ".o0D0" + role,
                                           f.QNAME + p.model_module + "." + replacement))
        name = "o0Domain" if role != "Guard" else "o0Model"
        single("type-" + role.lower(), "P7", lambda x: positive(x, operations=[x.Operation(deviations=x.many(1))]),
               f"step: {{model}}.{name} does not have the type its role needs ({role.lower()})", alter=change)
    single("model-unservable", "P7", lambda x: positive(x, operations=[x.Operation(kind="unsupported")]),
           "{model}.o0Model has a type the adapter protocol cannot serve")

    for form in ("holder", "reversed", "let", "alias"):
        single("statement-" + form, "A2 P8 S1", lambda x, form=form: positive(x, operations=[x.Operation(deviations=x.many(2), claim_form=form)]),
               "{model}.o0Claim does not state the exact relation fvdep builds")
    single("statement-wrong-uncurry2", "A2 P8 S1", lambda x: positive(x, operations=[x.Operation(kind="mix", claim_form="wrong-uncurry")]),
           "{model}.o0Claim does not state the exact relation fvdep builds", keys=("mix",))
    single("statement-witness-prefix", "A2 P8 S1", lambda x: positive(x, operations=[x.Operation(deviations=x.many(2), witness_form="omit-earlier")]),
           "{model}.o0D1Claim does not state the witness of d1 fvdep builds")

    single("closure-unversioned", "P9", lambda x: positive(x, model_override="Fvdep.Profiles.Npm.Fixture.Helpers"),
           "its closure holds Fvdep.Profiles.Npm.Fixture.Helpers")
    single("closure-import", "P9", lambda x: positive(x, extra_imports=["Lean"]), "its closure imports Lean")
    single("closure-published-preview", "P9", lambda x: positive(x, model_override="FvdepPreview.Profiles.Npm.Fixture.V1_0_0"),
           "its closure holds FvdepPreview.Profiles.Npm.Fixture.V1_0_0")

    single("artifact", "P10", lambda x: positive(x, artifact="sha256:" + "A" * 64), "the artifact is not sha256:<64 hex> or sha512:<128 hex>")
    single("options-order", "P10", lambda x: positive(x, options=["z=1", "a=2"]), "the options are not in byte order")
    single("text-control", "P10", lambda x: positive(x, operations=[x.Operation(api="line\nnext")]),
           "step: api must be 1 to 1024 bytes without control characters")
    single("first-rule", "P·R", lambda x: positive(x, id="npm:fixture@1#a--b", artifact="bad", operations=[x.Operation("bad-name")]),
           "the id is not canonical")
    single("first-record", "P·R", lambda x: positive(x, operations=[x.Operation("z-bad"), x.Operation("a-bad")]),
           "the operation name z-bad is not valid")

    def statuses(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(f.Profile(area="preview", operations=[f.Operation(name) for name in ("good", "missing", "sorry", "trusted", "wrong")],
                              proof_kinds=["good", "unmapped", "sorry", "trusts", "wrong"]))
        lib.finish()
        result = success(ctx, lib)
        warnings = [line for line in result.err.decode().splitlines() if line.startswith("Warning: " + p.subject)]
        assert any("no theorem is mapped" in line for line in warnings), warnings
        assert any("proves another statement" in line for line in warnings), warnings
    suite.add("index.statuses", "I2 B2", "derive proven/open/trusts per claim; missing + wrong theorem warn as open", statuses)

    def identity(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(f.Profile())
        lib.finish()
        success(ctx, lib)
        path = lib.root / "index.json"
        before = path.read_bytes()
        initial = f.entry_digest(lib.root, p.entry)
        ctx.call(["index", "--check"], cwd=lib.root, heavy=True).expect(0, b"index.json is current\n")
        proof = lib.root / f.module_path(p.proof_module)
        proof.write_bytes(proof.read_bytes() + b"\n")
        ctx.call(["index", "--check"], cwd=lib.root, heavy=True).expect(0, b"index.json is current\n")
        assert path.read_bytes() == before and f.entry_digest(lib.root, p.entry) == initial
        model = lib.root / f.module_path(p.model_module)
        model.write_bytes(model.read_bytes() + b"\n")
        ctx.call(["index", "--check"], cwd=lib.root, heavy=True).expect(1, b"index.json differs from the library\n")
        assert path.read_bytes() == before and f.entry_digest(lib.root, p.entry) != initial
        ctx.call(["index"], cwd=lib.root, heavy=True).expect(0, b"Wrote index.json (2 entries)\n")
        assert path.read_bytes() == f.doc_bytes(lib.document())
    suite.add("index.identity", "I1 I4", "proof edit leaves identity/current bytes; model byte edit changes digest; --check read-only", identity)

    def count_cap(ctx: Any) -> None:
        lib = f.large_library(ctx.work / "library", ctx.suite.root, ctx.suite.api_root)
        result, before, after = observe(ctx, lib)
        expected = len(f.doc_bytes(lib.document()))
        assert expected > 1024 * 1024
        result.expect(2, b"", f"The index would pass 1 MiB ({expected} bytes).")
        assert before == after
    suite.add("index.cap", "I4", "schema-valid but encoded index > 1 MiB refused before replacing index.json", count_cap)
