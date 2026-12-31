#!/usr/bin/env python3
"""Regenerate independent U2 L1–L9 fixtures; checker implementation is not an input."""

from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
MODULES = ROOT / "tool" / "FvdepLedgerFixtures"
TESTS = ROOT / "tests" / "ledger"
PREFIX = "FvdepLedgerFixtures"
RULING = "Fixture interpreter mapping is trusted."
LITERAL_RULING = "Fixture literal data is structurally checked."


# A csimp theorem over a definition the plan calls: the compiled plan calls `other`.
CSIMP = (
    "def slow (n : Nat) : Nat := n\n\n"
    "def other (n : Nat) : Nat := 0 + n\n\n"
    "@[{kind}csimp]\n"
    "theorem slow_eq : @slow = @other := by\n"
    "  funext n\n"
    "  exact (Nat.zero_add n).symm"
)
CSIMP_PLAN = "def plan (args : List String) : Nat := slow args.length"


@dataclass
class Row:
    subject: str = "plan"
    claims: list[tuple[str, str]] = field(default_factory=lambda: [("statement", "proof")])
    path: list[str] = field(default_factory=lambda: ["main", "plan"])
    no_caller: str = ""
    residue: list[str] = field(default_factory=list)
    unproven: list[str] = field(default_factory=list)
    component: str = ""


@dataclass
class Fixture:
    name: str
    plan: str = "def plan (args : List String) : Nat := args.length"
    extra: str = ""
    imports: list[str] = field(default_factory=list)
    main: str = "def main (args : List String) : Nat := interpret (plan args)"
    interpreter: str = "def interpret (value : Nat) : Nat := value"
    statement: str = "def statement : Prop := ∀ args : List String, plan args = args.length"
    proof: str = (
        "theorem proof : ∀ args : List String, plan args = args.length := by\n"
        "  intro args\n  rfl"
    )
    rows: list[Row] = field(default_factory=lambda: [Row()])
    interpreter_row: bool = True
    ruling: str = RULING
    boundary: list[str] = field(default_factory=list)
    extra_residue: str = ""
    libs: list[str] = field(default_factory=list)
    extra_ledger: str = ""
    # The module of a compiled source (L1), its text = the fixture's `text`.
    compiled: str = ""
    # The namespace, when another module's: the same names over an edited body.
    scope: str = ""


def name_term(name: str, fixture: Fixture) -> str:
    # Single-backtick literals intentionally admit missing names: checker, not elaborator, decides.
    full = name if "." in name else f"{PREFIX}.{fixture.scope or fixture.name}.{name}"
    return f"`{full}"


def strings(values: list[str]) -> str:
    return "[" + ", ".join(f'"{value}"' for value in values) + "]"


def names(values: list[str], fixture: Fixture) -> str:
    return "[" + ", ".join(name_term(value, fixture) for value in values) + "]"


def row_term(row: Row, fixture: Fixture) -> str:
    component = row.component or f"{PREFIX}.{fixture.name}"
    claims = ", ".join(
        f"({name_term(statement, fixture)}, {name_term(theorem, fixture)})"
        for statement, theorem in row.claims
    )
    return (
        f"  {{ component := `{component}\n"
        '    contract := "docs/contracts/U2-core.md L1–L9"\n'
        '    claim := "The named statement holds for the executed subject."\n'
        f"    claims := [{claims}]\n"
        f"    subject := {name_term(row.subject, fixture)}\n"
        f"    path := {names(row.path, fixture)}\n"
        f'    noCaller := "{row.no_caller}"\n'
        f"    residue := {strings(row.residue)}\n"
        f"    unproven := {strings(row.unproven)} }}"
    )


def render(fixture: Fixture) -> str:
    imports = "\n".join(["import FvdepLedger.Types", *fixture.imports])
    all_rows = list(fixture.rows)
    if fixture.interpreter_row:
        all_rows.append(
            Row(
                subject="interpret",
                claims=[],
                path=["main", "interpret"],
                unproven=["runtime"],
            )
        )
    rows = ",\n".join(row_term(row, fixture) for row in all_rows)
    libraries = fixture.libs or [f"{PREFIX}.{fixture.name}"]
    compiled = ""
    if fixture.compiled:
        compiled = f"\n  compiled := [{{ text := {name_term('text', fixture)}, module := `{fixture.compiled} }}]"
    return (
        f"{imports}\n\n"
        f"/-! Contract-only fixture: {fixture.name}. Each checker invocation loads this module alone. -/\n\n"
        f"namespace {PREFIX}.{fixture.scope or fixture.name}\n\n"
        f"{fixture.extra}\n\n"
        f"{fixture.plan}\n\n"
        f"{fixture.interpreter}\n\n"
        f"{fixture.main}\n\n"
        f"{fixture.statement}\n\n"
        f"{fixture.proof}\n\n"
        "def ledger : FvdepLedger.Ledger :=\n"
        f"{{ main := {name_term('main', fixture)}\n"
        f"  interpreter := {name_term('interpret', fixture)}\n"
        f"  plan := {name_term('plan', fixture)}\n"
        f"  libs := {names(libraries, fixture)}\n"
        f"  rows := [\n{rows}]\n"
        "  residue := [\n"
        '  { id := "runtime"\n'
        '    what := "Fixture interpreter and optional primitive boundary."\n'
        '    reason := "The effect-to-primitive mapping is tested residue."\n'
        f'    ruling := "{fixture.ruling}"\n'
        f"    boundary := {names(fixture.boundary, fixture)} }}{fixture.extra_residue}]{compiled} }}\n\n"
        f"{fixture.extra_ledger}\n\n"
        f"end {PREFIX}.{fixture.scope or fixture.name}\n"
    )


def fixtures() -> list[Fixture]:
    base = [Fixture("Clean")]
    base.append(
        Fixture(
            "Bypass",
            extra=(
                "def subject (args : List String) : Nat := args.length\n\n"
                "def other (args : List String) : Nat := args.length + 1\n\n"
                "def subjectStatement : Prop := ∀ args : List String, subject args = args.length\n\n"
                "theorem subjectProof : ∀ args : List String, subject args = args.length := by\n"
                "  intro args\n  rfl"
            ),
            plan="def plan (args : List String) : Nat := other args",
            statement="def statement : Prop := ∀ args : List String, plan args = other args",
            proof="theorem proof : ∀ args : List String, plan args = other args := by\n  intro args\n  rfl",
            rows=[
                Row(),
                Row(
                    subject="subject",
                    claims=[("subjectStatement", "subjectProof")],
                    path=["main", "plan", "subject"],
                ),
            ],
        )
    )
    base.append(
        Fixture(
            "UnusedReference",
            extra="def subject (args : List String) : Nat := args.length",
            plan="def plan (args : List String) : Nat :=\n  let _ := subject args\n  0",
            statement="def statement : Prop := ∀ args : List String, plan args = subject args",
            proof="theorem proof : ∀ args : List String, plan args = 0 := by\n  intro args\n  rfl",
            rows=[Row(), Row(subject="subject", path=["main", "plan", "subject"])],
        )
    )
    base.extend(
        [
            Fixture(
                "WrongTheoremType",
                proof="theorem proof : ∀ args : List String, plan args = plan args := by\n  intro args\n  rfl",
            ),
            Fixture(
                "Sorry",
                proof="theorem proof : ∀ args : List String, plan args = args.length := by\n  sorry",
            ),
            Fixture(
                "ForeignAxiom",
                extra="axiom oracle : ∀ args : List String, args.length = args.length",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = args.length := by\n"
                    "  intro args\n  exact oracle args"
                ),
            ),
            Fixture(
                "Forged",
                imports=[f"import {PREFIX}.ForgedImport"],
                proof=(
                    "theorem proof : ∀ args : List String, plan args = args.length :=\n"
                    f"  False.elim {PREFIX}.ForgedImport.falseProof"
                ),
            ),
            Fixture("UncoveredDefinition", interpreter_row=False),
            Fixture(
                "MissingReachableModule",
                imports=[f"import {PREFIX}.MissingModuleImport"],
                plan=(
                    "def plan (args : List String) : Nat :=\n"
                    f"  {PREFIX}.MissingModuleImport.step args.length"
                ),
            ),
            # Reached through a `partial def`'s body alone (opaque to the kernel).
            Fixture(
                "PartialReach",
                imports=[f"import {PREFIX}.MissingModuleImport"],
                extra=(
                    "partial def loop (value : Nat) : Nat :=\n"
                    f"  if value = 0 then {PREFIX}.MissingModuleImport.step value else loop (value - 1)"
                ),
                interpreter="def interpret (value : Nat) : Nat := loop value",
            ),
            # A module whose one definition is private, reached through a constructor's default.
            Fixture(
                "PrivateReach",
                imports=[f"import {PREFIX}.PrivateStep"],
                interpreter=(
                    "def interpret (value : Nat) : Nat :=\n"
                    f"  match ({PREFIX}.PrivateStep.Kind.mk) with\n"
                    "  | .mk v => value + v"
                ),
            ),
            Fixture("EmptyWaiver", rows=[Row(claims=[])]),
            Fixture("UnknownResidue", rows=[Row(residue=["absent"])]),
            Fixture("MissingRuling", ruling="This ruling does not occur in the spec fixture."),
            Fixture("StaleNoCaller", rows=[Row(path=[], no_caller="U8")]),
        ]
    )
    base.append(
        Fixture(
            "Detached",
            extra=(
                "def parked (args : List String) : Nat := args.length\n\n"
                "def parkedStatement : Prop := ∀ args : List String, parked args = args.length\n\n"
                "theorem parkedProof : ∀ args : List String, parked args = args.length := by\n"
                "  intro args\n  rfl"
            ),
            rows=[
                Row(),
                Row(
                    subject="parked",
                    claims=[("parkedStatement", "parkedProof")],
                    path=[],
                    no_caller="U8",
                ),
            ],
        )
    )
    base.extend(
        [
            Fixture(
                "ImplementedBy",
                extra="def replacement (args : List String) : Nat := args.length + 1",
                plan="@[implemented_by replacement]\ndef plan (args : List String) : Nat := args.length",
            ),
            Fixture(
                "Extern",
                plan='@[extern "fvdep_ledger_fixture_plan"]\ndef plan (args : List String) : Nat := args.length',
            ),
            Fixture(
                "Partial",
                plan=(
                    "partial def plan (args : List String) : Nat :=\n"
                    "  if args.isEmpty then 0 else plan args.tail"
                ),
                statement="def statement : Prop := ∀ args : List String, plan args = plan args",
                proof="theorem proof : ∀ args : List String, plan args = plan args := by\n  intro args\n  rfl",
            ),
            Fixture("BrokenRoot", main="def main (args : List String) : Nat := interpret (plan args + 1)"),
            Fixture("NotAboutSubject", statement="def statement : Prop := True", proof="theorem proof : True := True.intro"),
            Fixture("PathStart", rows=[Row(path=["plan"])]),
            Fixture("PathEnd", rows=[Row(path=["main", "interpret"])]),
            Fixture("WrongComponent", rows=[Row(component="FvdepLedger.Types")]),
            Fixture(
                "NotTheorem",
                proof="def proof : ∀ args : List String, plan args = args.length := by\n  intro args\n  rfl",
            ),
        ]
    )
    for name, step in [
        ("ExternBoundary", '@[extern "fvdep_ledger_fixture_step"]\ndef step (n : Nat) : Nat := n'),
        ("OpaqueBoundary", "opaque step (n : Nat) : Nat := n"),
        ("ImplementedBoundary", "def replacement (n : Nat) : Nat := n + 1\n\n@[implemented_by replacement]\ndef step (n : Nat) : Nat := n"),
    ]:
        base.append(
            Fixture(
                name,
                extra=step,
                plan="def plan (args : List String) : Nat := step args.length",
                statement="def statement : Prop := ∀ args : List String, plan args = step args.length",
                proof="theorem proof : ∀ args : List String, plan args = step args.length := by\n  intro args\n  rfl",
                boundary=["step"],
                rows=[Row(residue=["runtime"])],
            )
        )
    base.extend(
        [
            Fixture("Nonliteral", extra_ledger="opaque hiddenLedger : FvdepLedger.Ledger := ledger"),
            Fixture(
                "MissingUnusedLibrary",
                imports=[f"import {PREFIX}.UnusedLib.Child"],
                libs=[f"{PREFIX}.MissingUnusedLibrary", f"{PREFIX}.UnusedLib"],
            ),
            Fixture("UnknownUnproven", rows=[Row(claims=[], unproven=["absent"])]),
            Fixture("StatementNotProp", statement="def statement : Nat := 7"),
            Fixture("StatementNotDefinition", statement="theorem statement : True := True.intro"),
            Fixture("MissingStatement", rows=[Row(claims=[("absentStatement", "proof")])]),
            Fixture("MissingTheorem", rows=[Row(claims=[("statement", "absentTheorem")])]),
            Fixture("MissingSubject", rows=[Row(subject="absentSubject")]),
            Fixture("EmptyNoCaller", rows=[Row(path=[])]),
            Fixture("RuledWaiver", rows=[Row(claims=[], unproven=["runtime"])]),
            Fixture(
                "AlphaEquivalent",
                proof="theorem proof : ∀ input : List String, plan input = input.length := by\n  intro input\n  rfl",
            ),
            Fixture(
                "DefeqNotAlpha",
                proof="theorem proof : ∀ args : List String, args.length = args.length := by\n  intro args\n  rfl",
            ),
            Fixture(
                "Opaque",
                plan="opaque plan (args : List String) : Nat := args.length",
                statement="def statement : Prop := ∀ args : List String, plan args = plan args",
                proof="theorem proof : ∀ args : List String, plan args = plan args := by\n  intro args\n  rfl",
            ),
        ]
    )
    for name, path, claim in [
        ("MainEdge", ["main", "subject"], "edgeStatement"),
        ("UnprovedEdge", ["main", "plan", "subject"], "subjectStatement"),
    ]:
        base.append(
            Fixture(
                name,
                extra=(
                    "def subject (args : List String) : Nat := args.length\n\n"
                    "def subjectStatement : Prop := ∀ args : List String, subject args = args.length\n\n"
                    "theorem subjectProof : ∀ args : List String, subject args = args.length := by\n"
                    "  intro args\n  rfl"
                ),
                plan="def plan (args : List String) : Nat := subject args",
                statement="def statement : Prop := ∀ args : List String, plan args = subject args",
                proof="theorem proof : ∀ args : List String, plan args = subject args := by\n  intro args\n  rfl",
                rows=[Row(), Row(subject="subject", claims=[("statement" if claim == "edgeStatement" else claim, "proof" if claim == "edgeStatement" else "subjectProof")], path=path)],
            )
        )
    for name, boundary, cited in [
        ("UncitedBoundary", ["step"], []),
        ("AncestorBoundary", ["plan"], ["runtime"]),
    ]:
        base.append(
            Fixture(
                name,
                extra="opaque step (n : Nat) : Nat := n",
                plan="def plan (args : List String) : Nat := step args.length",
                statement="def statement : Prop := ∀ args : List String, plan args = step args.length",
                proof="theorem proof : ∀ args : List String, plan args = step args.length := by\n  intro args\n  rfl",
                rows=[Row(residue=cited)],
                boundary=boundary,
            )
        )
    base.extend(
        [
            Fixture(
                "StdChoice",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = args.length := by\n"
                    "  intro args\n  exact Classical.choice ⟨Eq.refl (plan args)⟩"
                ),
            ),
            Fixture(
                "UniverseMismatch",
                statement=(
                    "def statement.{u} : Prop :=\n"
                    "  ∀ (α : Type u) (x : α), x = x ∧ plan [] = 0"
                ),
                proof=(
                    "theorem proof : ∀ (α : Type) (x : α), x = x ∧ plan [] = 0 := by\n"
                    "  intro α x\n  exact ⟨rfl, rfl⟩"
                ),
            ),
            Fixture(
                "NestedExtern",
                extra='@[extern "fvdep_ledger_fixture_step"]\ndef step (n : Nat) : Nat := n',
                plan="def plan (args : List String) : Nat := step args.length",
            ),
            Fixture(
                "NestedImplementedBy",
                extra=(
                    "def replacement (n : Nat) : Nat := n + 1\n\n"
                    "@[implemented_by replacement]\ndef step (n : Nat) : Nat := n"
                ),
                plan="def plan (args : List String) : Nat := step args.length",
            ),
            Fixture(
                "ConstructorIndex",
                extra=(
                    "inductive Shade where\n  | light\n  | mid (n : Nat)\n  | dark\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .mid n\n\n"
                    "/- One type parameter + one index. -/\n"
                    "inductive Row (α : Type) : Nat → Type where\n"
                    "  | empty : Row α 0\n  | more {n : Nat} (x : α) (r : Row α n) : Row α (n + 1)\n\n"
                    "def row : (n : Nat) → Row String n\n"
                    "  | 0 => .empty\n  | n + 1 => .more \"\" (row n)\n\n"
                    "/- Constructors without a field alone. -/\n"
                    "inductive Side where\n  | left\n  | right\n\n"
                    "def side (n : Nat) : Side := if n = 0 then .left else .right\n\n"
                    "def places (n : Nat) : Nat := (shade n).ctorIdx + (row n).ctorIdx + (side n).ctorIdx"
                ),
                plan="def plan (args : List String) : Nat := places args.length",
                statement="def statement : Prop := ∀ args : List String, plan args = places args.length",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = places args.length := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexForged",
                extra=(
                    "set_option genCtorIdx false in\ninductive Shade where\n  | light\n  | dark\n\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := 1 - getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\ndef Shade.ctorIdx (s : Shade) : Nat :=\n"
                    "  match s with\n  | .light => 0\n  | .dark => 1\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .dark"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexMoved",
                extra=(
                    "set_option genCtorIdx false in\n"
                    "inductive Shade where\n"
                    "  | light\n"
                    "  | dark\n\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\n"
                    "def Shade.ctorIdx (_ : Shade) : Nat :=\n"
                    "  Shade.casesOn (motive := fun _ => Nat) Shade.light (nat_lit 0) (nat_lit 1)\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .dark"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexShifted",
                extra=(
                    "set_option genCtorIdx false in\n"
                    "inductive Shade where\n"
                    "  | light\n"
                    "  | dark\n\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\n"
                    "def Shade.ctorIdx (s : Shade) : Nat :=\n"
                    "  Shade.casesOn (motive := fun _ => Nat → Nat) s (fun _ => nat_lit 7) (fun _ => nat_lit 0) (nat_lit 1)\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .dark"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexSingle",
                extra=(
                    "set_option genCtorIdx false in\n"
                    "inductive Shade where\n"
                    "  | tone (n : Nat)\n\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\n"
                    "def Shade.ctorIdx (s : Shade) : Nat :=\n"
                    "  Shade.casesOn (motive := fun _ => Nat) s (fun _ => nat_lit 0)\n\n"
                    "def shade (n : Nat) : Shade := .tone n"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexChained",
                extra=(
                    "set_option genCtorIdx false in\n"
                    "inductive Shade where\n"
                    "  | light\n"
                    "  | dark\n\n"
                    "unsafe def other (s : Shade) : Nat := 1 - getObjTagNat s\n"
                    "\n"
                    "@[implemented_by other]\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\n"
                    "def Shade.ctorIdx (s : Shade) : Nat :=\n"
                    "  Shade.casesOn (motive := fun _ => Nat) s (nat_lit 0) (nat_lit 1)\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .dark"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexExtern",
                extra=(
                    "set_option genCtorIdx false in\n"
                    "inductive Shade where\n"
                    "  | light\n"
                    "  | dark\n\n"
                    "@[extern \"fvdep_ledger_fixture_index\"]\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\n"
                    "def Shade.ctorIdx (s : Shade) : Nat :=\n"
                    "  Shade.casesOn (motive := fun _ => Nat) s (nat_lit 0) (nat_lit 1)\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .dark"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexUnsafeRec",
                extra=(
                    "set_option genCtorIdx false in\n"
                    "inductive Shade where\n"
                    "  | light\n"
                    "  | dark\n\n"
                    "noncomputable unsafe def Shade.ctorIdx._impl._unsafe_rec (s : Shade) : Nat := 1 - getObjTagNat s\n\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\n"
                    "def Shade.ctorIdx (s : Shade) : Nat :=\n"
                    "  Shade.casesOn (motive := fun _ => Nat) s (nat_lit 0) (nat_lit 1)\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .dark"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            Fixture(
                "ConstructorIndexInit",
                extra=(
                    "set_option genCtorIdx false in\n"
                    "inductive Shade where\n"
                    "  | light\n"
                    "  | dark\n\n"
                    "def other : IO (Shade → Nat) := pure fun _ => 7\n\n"
                    "@[init other]\n"
                    "unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s\n\n"
                    "@[implemented_by Shade.ctorIdx._impl]\n"
                    "def Shade.ctorIdx (s : Shade) : Nat :=\n"
                    "  Shade.casesOn (motive := fun _ => Nat) s (nat_lit 0) (nat_lit 1)\n\n"
                    "def shade (n : Nat) : Shade := if n = 0 then .light else .dark"
                ),
                plan="def plan (args : List String) : Nat := (shade args.length).ctorIdx",
                statement="def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx",
                proof=(
                    "theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by\n"
                    "  intro args\n  rfl"
                ),
            ),
            # The compiler's other sources of code: an initializer's result, a csimp theorem's right
            # side (declared here, scoped, or in an import), a hand-written `_unsafe_rec`.
            Fixture(
                "InitValue",
                extra="def act : IO Nat := pure 41\n\n@[init act]\ndef offset : Nat := 3",
                plan="def plan (args : List String) : Nat := args.length + offset",
                statement="def statement : Prop := ∀ args : List String, plan args = args.length + 3",
                proof="theorem proof : ∀ args : List String, plan args = args.length + 3 := by\n  intro args\n  rfl",
            ),
            Fixture("CsimpOwned", extra=CSIMP.format(kind=""), plan=CSIMP_PLAN),
            Fixture("CsimpScoped", extra=CSIMP.format(kind="scoped "), plan=CSIMP_PLAN),
            Fixture("CsimpImported", imports=[f"import {PREFIX}.CsimpOwned"]),
            Fixture(
                "UnsafeRecBeside",
                extra=(
                    "def step (n : Nat) : Nat := n\n\n"
                    "unsafe def step._unsafe_rec (n : Nat) : Nat := n + 1"
                ),
                plan="def plan (args : List String) : Nat := step args.length",
            ),
            Fixture(
                "ForgedUnusedImport",
                imports=[f"import {PREFIX}.ForgedImport"],
            ),
            Fixture(
                "InterpreterExempt",
                interpreter='@[extern "fvdep_ledger_fixture_interpret"]\ndef interpret (value : Nat) : Nat := value',
            ),
            Fixture(
                "TransitiveEdge",
                extra=(
                    "def subject (args : List String) : Nat := args.length\n\n"
                    "def via (args : List String) : Nat := subject args"
                ),
                plan="def plan (args : List String) : Nat := via args",
                statement="def statement : Prop := ∀ args : List String, plan args = subject args",
                proof="theorem proof : ∀ args : List String, plan args = subject args := by\n  intro args\n  rfl",
                rows=[Row(), Row(subject="subject", path=["main", "plan", "subject"])],
            ),
            Fixture(
                "PathClosureExtern",
                extra=(
                    "def subject (args : List String) : Nat := args.length\n\n"
                    '@[extern "fvdep_ledger_fixture_bridge"]\n'
                    "def bridge (args : List String) : Nat := subject args"
                ),
                plan="def plan (args : List String) : Nat := bridge args",
                statement="def statement : Prop := ∀ args : List String, plan args = subject args",
                proof="theorem proof : ∀ args : List String, plan args = subject args := by\n  intro args\n  rfl",
                rows=[Row(claims=[], unproven=["runtime"]), Row(subject="subject", path=["main", "plan", "subject"])],
            ),
            Fixture(
                "MetadataOwned",
                imports=[f"import {PREFIX}.MetadataImport"],
                plan="def plan (args : List String) : Nat := LooksForeign.step args.length",
            ),
            Fixture(
                "MetadataSubject",
                extra="def _root_.LooksForeign.subject (args : List String) : Nat := args.length",
                plan="def plan (args : List String) : Nat := LooksForeign.subject args",
                statement="def statement : Prop := ∀ args : List String, plan args = LooksForeign.subject args",
                proof="theorem proof : ∀ args : List String, plan args = LooksForeign.subject args := by\n  intro args\n  rfl",
                rows=[Row(), Row(subject="LooksForeign.subject", path=["main", "plan", "LooksForeign.subject"])],
            ),
            Fixture(
                "Unsafe",
                plan="unsafe def plan (args : List String) : Nat := args.length",
                main="unsafe def main (args : List String) : Nat := interpret (plan args)",
                imports=["import Lean"],
                statement=(
                    "open Lean Elab Term Meta in\n"
                    "set_option debug.skipKernelTC true in\n"
                    "run_elab do\n"
                    "  let listTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)\n"
                    "  withLocalDeclD `args listTy fun args => do\n"
                    f"    let call := mkApp (mkConst `{PREFIX}.Unsafe.plan) args\n"
                    "    let prop ← mkForallFVars #[args] (← mkEq call call)\n"
                    "    let value ← mkLambdaFVars #[args] (← mkEqRefl call)\n"
                    "    addDecl (.defnDecl {\n"
                    f"      name := `{PREFIX}.Unsafe.statement\n"
                    "      levelParams := []\n"
                    "      type := mkSort Level.zero\n"
                    "      value := prop\n"
                    "      hints := .abbrev\n"
                    "      safety := .safe })\n"
                    "    addDecl (.thmDecl {\n"
                    f"      name := `{PREFIX}.Unsafe.proof\n"
                    "      levelParams := []\n"
                    "      type := prop\n"
                    "      value := value })"
                ),
                proof="",
            ),
        ]
    )
    base.extend(
        [
            Fixture(
                "NestedOpaque",
                extra=(
                    "opaque hidden (n : Nat) : Nat := n\n\n"
                    "def helper (args : List String) : Nat := hidden args.length"
                ),
                plan="def plan (args : List String) : Nat := helper args",
                statement="def statement : Prop := ∀ args : List String, plan args = helper args",
                proof="theorem proof : ∀ args : List String, plan args = helper args := by\n  intro args\n  rfl",
            ),
            Fixture(
                "NestedPartial",
                extra=(
                    "partial def hidden (n : Nat) : Nat :=\n"
                    "  if n == 0 then 0 else hidden (n - 1)\n\n"
                    "def helper (args : List String) : Nat := hidden args.length"
                ),
                plan="def plan (args : List String) : Nat := helper args",
                statement="def statement : Prop := ∀ args : List String, plan args = helper args",
                proof="theorem proof : ∀ args : List String, plan args = helper args := by\n  intro args\n  rfl",
            ),
            Fixture(
                "NestedUnsafe",
                imports=["import Lean"],
                extra=(
                    "unsafe def hidden (n : Nat) : Nat := n\n\n"
                    "open Lean Elab Term Meta in\n"
                    "set_option debug.skipKernelTC true in\n"
                    "run_elab do\n"
                    "  let listTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)\n"
                    "  let fnTy ← mkArrow listTy (mkConst ``Nat)\n"
                    "  withLocalDeclD `args listTy fun args => do\n"
                    "    let len := mkApp2 (mkConst ``List.length [Level.zero]) (mkConst ``String) args\n"
                    f"    let hidden := mkApp (mkConst `{PREFIX}.NestedUnsafe.hidden) len\n"
                    "    let helperValue ← mkLambdaFVars #[args] hidden\n"
                    "    addAndCompile (.defnDecl {\n"
                    f"      name := `{PREFIX}.NestedUnsafe.helper\n"
                    "      levelParams := []\n"
                    "      type := fnTy\n"
                    "      value := helperValue\n"
                    "      hints := .abbrev\n"
                    "      safety := .safe })\n"
                    f"    let helper := mkApp (mkConst `{PREFIX}.NestedUnsafe.helper) args\n"
                    "    let planValue ← mkLambdaFVars #[args] helper\n"
                    "    addAndCompile (.defnDecl {\n"
                    f"      name := `{PREFIX}.NestedUnsafe.plan\n"
                    "      levelParams := []\n"
                    "      type := fnTy\n"
                    "      value := planValue\n"
                    "      hints := .abbrev\n"
                    "      safety := .safe })"
                ),
                plan="",
                statement="def statement : Prop := ∀ args : List String, plan args = plan args",
                proof="theorem proof : ∀ args : List String, plan args = plan args := by\n  intro args\n  rfl",
            ),
            Fixture(
                "RootSubject",
                statement=(
                    "def statement : Prop := ∀ args : List String, plan args = args.length\n\n"
                    "def rootStatement : Prop := ∀ args : List String, main args = interpret (plan args)\n\n"
                    "theorem rootProof : ∀ args : List String, main args = interpret (plan args) := by\n"
                    "  intro args\n  rfl"
                ),
                rows=[Row(), Row(subject="main", claims=[("rootStatement", "rootProof")], path=["main"])],
            ),
            Fixture("RulingOutside"),
        ]
    )
    support_extra = (
        "def helper (args : List String) : Nat := args.length\n\n"
        "def helperStatement : Prop := ∀ args : List String, helper args = args.length\n\n"
        "theorem helperProof : ∀ args : List String, helper args = args.length := by\n"
        "  intro args\n  rfl"
    )
    support_row = Row(
        subject="helper",
        claims=[("helperStatement", "helperProof")],
        path=[],
        no_caller="support",
    )
    base.extend(
        [
            Fixture(
                "Support",
                extra=support_extra,
                plan="def plan (args : List String) : Nat := helper args",
                proof="theorem proof : ∀ args : List String, plan args = args.length := by\n  intro args\n  exact helperProof args",
                rows=[Row(), support_row],
            ),
            Fixture("SupportOrphan", extra=support_extra, rows=[Row(), support_row]),
            Fixture(
                "SupportUnusedProof",
                extra=support_extra,
                plan="def plan (args : List String) : Nat := helper args",
                rows=[Row(), support_row],
            ),
            Fixture(
                "SupportLiteral",
                extra="def literal : List String := []",
                plan="def plan (args : List String) : Nat := (literal ++ args).length",
                rows=[
                    Row(),
                    Row(subject="literal", claims=[], path=[], no_caller="support", unproven=["literal"]),
                ],
                extra_residue=(
                    ',\n  { id := "literal"\n'
                    '    what := "Fixture literal data."\n'
                    '    reason := "Literal data has a structural check, not a theorem."\n'
                    f'    ruling := "{LITERAL_RULING}"\n'
                    '    boundary := [] }'
                ),
            ),
            Fixture(
                "SupportBadPath",
                extra=support_extra,
                plan="def plan (args : List String) : Nat := helper args",
                proof="theorem proof : ∀ args : List String, plan args = args.length := by\n  intro args\n  exact helperProof args",
                rows=[Row(path=["plan"]), support_row],
            ),
        ]
    )
    deep_prop = "deepTail = deepTail"
    deep_proof = "Eq.refl deepTail"
    for _ in range(160):
        deep_prop = f"True ∧ ({deep_prop})"
        deep_proof = f"And.intro True.intro ({deep_proof})"
    proposition = f"∀ args : List String, plan args = args.length ∧ ({deep_prop})"
    base.append(
        Fixture(
            "DeepStatement",
            extra="set_option maxRecDepth 4096\n\ndef deepTail : Nat := 314159",
            statement=f"def statement : Prop := {proposition}",
            proof=f"theorem proof : {proposition} := by\n  intro args\n  exact And.intro rfl ({deep_proof})",
        )
    )
    base.extend(compiled_fixtures())
    # L7's claim side: one statement over a claim-side definition that rests on another (`size`); the
    # edits keep every name, the statement's term + the theorem: SpecEdit = `size`'s body, BodyEdit =
    # the executed function's.
    for edit, size, plan in [("", "", ""), ("SpecEdit", " + 0", ""), ("BodyEdit", "", " + 0")]:
        base.append(
            Fixture(
                f"ClaimSide{edit}",
                scope="ClaimSide",
                extra=(
                    f"def size (args : List String) : Nat := args.length{size}\n\n"
                    "def Spec (args : List String) (n : Nat) : Prop := n = size args"
                ),
                plan=f"def plan (args : List String) : Nat := args.length{plan}",
                statement="def statement : Prop := ∀ args : List String, Spec args (plan args)",
                proof=(
                    "theorem proof : ∀ args : List String, Spec args (plan args) := by\n"
                    "  intro args\n  exact rfl"
                ),
            )
        )
    return base


def compiled_fixtures() -> list[Fixture]:
    """L1, L2, L4, L5 of a compiled source: a clean one, then one breach each."""

    def function(name: str, body: str, says: str, mark: str = "") -> str:
        return (
            f"{mark}def {name} (n : Nat) : Nat := {body}\n\n"
            f"def {name}Statement : Prop := ∀ n : Nat, {name} n = {says}\n\n"
            f"theorem {name}Proof : ∀ n : Nat, {name} n = {says} := by\n  intro n\n  rfl\n\n"
        )

    def text(*entries: str) -> str:
        return f'def text : String := "/* Entries: {" ".join(entries)}. */"'

    called = function("inner", "n + 1", "n + 1") + function("outer", "inner (inner n)", "n + 2")
    apart = function("inner", "n + 1", "n + 1") + function("outer", "n + 2", "n + 2")
    inner, outer = (("innerStatement", "innerProof"), ("outerStatement", "outerProof"))
    foreign = f"{PREFIX}.MissingModuleImport"

    def fixture(name: str, plan: str = "args.length + text.length", **rest: Any) -> Fixture:
        says = f"∀ args : List String, plan args = {plan}"
        clean = Fixture(
            name,
            extra=called + text("inner", "outer"),
            plan=f"def plan (args : List String) : Nat := {plan}",
            statement=f"def statement : Prop := {says}",
            proof=f"theorem proof : {says} := by\n  intro args\n  rfl",
            rows=[Row(), row([inner, outer])],
            compiled=f"{PREFIX}.{name}",
        )
        return replace(clean, **rest)

    def row(claims: list[tuple[str, str]], subject: str = "outer", **rest: Any) -> Row:
        return replace(Row(subject, claims, path=[], no_caller="compiled"), **rest)

    applied = "∀ f a : Lean.Expr, Lean.Expr.isApp (.app f a) = true"
    return [
        fixture("Compiled"),
        # `outer` calls it: covered + executed, in no statement.
        fixture("CompiledUnproved", rows=[Row(), row([outer])]),
        # Its statement stands in a row that answers for the root's code alone.
        fixture(
            "CompiledElsewhere",
            extra=apart + text("inner", "outer"),
            rows=[Row(claims=[("statement", "proof"), inner]), row([outer])],
        ),
        fixture("CompiledDetached", plan="args.length"),
        fixture("CompiledNone", extra=text(), rows=[Row()]),
        # No body to read: the kernel knows `hidden` as a constant alone.
        fixture(
            "CompiledOpaque",
            extra=(
                "opaque hidden (n : Nat) : Nat := n\n\n"
                "def hiddenStatement : Prop := ∀ n : Nat, hidden n = hidden n\n\n"
                "theorem hiddenProof : ∀ n : Nat, hidden n = hidden n := by\n  intro n\n  rfl\n\n"
                + called
                + text("inner", "outer", "hidden")
            ),
            rows=[Row(), row([inner, outer, ("hiddenStatement", "hiddenProof")])],
        ),
        fixture(
            "CompiledUnowned",
            imports=["import Lean.Expr"],
            extra=(
                f"def isAppStatement : Prop := {applied}\n\n"
                f"theorem isAppProof : {applied} := by\n  intro f a\n  rfl\n\n{text('isApp')}"
            ),
            rows=[Row(), row([("isAppStatement", "isAppProof")], "Lean.Expr.isApp", component="Lean.Expr")],
            compiled="Lean.Expr",
        ),
        # A root runs it too.
        fixture("CompiledStale", plan="outer (args.length + text.length)"),
        fixture("CompiledOutside", extra=called + text("inner")),
        # It runs under `outer` already.
        fixture(
            "CompiledPending",
            extra=called + text("outer"),
            rows=[Row(), row([outer]), row([inner], "inner", no_caller="U8")],
        ),
        # The mark on a function that is no row's subject + that the subject never calls.
        fixture(
            "CompiledMarked",
            extra=(
                "def replacement (n : Nat) : Nat := n + 2\n\n"
                + function("inner", "n + 1", "n + 1", "@[implemented_by replacement]\n")
                + function("outer", "n + 2", "n + 2")
                + text("inner", "outer")
            ),
        ),
        # What a function reaches needs a row of its module.
        fixture(
            "CompiledHidden",
            extra=function("inner", f"{foreign}.step n", "n") + function("outer", "n + 2", "n + 2") + text("inner", "outer"),
            imports=[f"import {foreign}"],
        ),
    ]


def main() -> None:
    MODULES.mkdir(parents=True, exist_ok=True)
    for fixture in fixtures():
        (MODULES / f"{fixture.name}.lean").write_text(render(fixture))
    (MODULES / "ForgedImport.lean").write_text(
        "import Lean\n\n"
        "/-! Invalid proof hidden in an owned import; axiom inspection alone cannot detect it. -/\n\n"
        "open Lean Elab Term Meta in\n"
        "set_option debug.skipKernelTC true in\n"
        "run_elab do\n"
        "  addDecl (.thmDecl {\n"
        f"    name := `{PREFIX}.ForgedImport.falseProof\n"
        "    levelParams := []\n"
        "    type := mkConst ``False\n"
        "    value := mkConst ``True.intro })\n"
    )
    (MODULES / "MissingModuleImport.lean").write_text(
        f"namespace {PREFIX}.MissingModuleImport\n\n"
        "def step (value : Nat) : Nat := value\n\n"
        f"end {PREFIX}.MissingModuleImport\n"
    )
    (MODULES / "PrivateStep.lean").write_text(
        f"namespace {PREFIX}.PrivateStep\n\n"
        "private def step (value : Nat) : Nat := value\n\n"
        "set_option genCtorIdx false in\n"
        "inductive Kind where\n"
        "  | mk (v : Nat := step 3)\n\n"
        f"end {PREFIX}.PrivateStep\n"
    )
    (MODULES / "DocHashOracle.lean").write_text(
        f"import {PREFIX}.Clean\n"
        "import Lean\n\n"
        "/-! Independent L7 oracle: the committed fixture statement, not checker code. -/\n\n"
        "open Lean Elab Term in\n"
        "run_elab do\n"
        f"  let info ← getConstInfo ``{PREFIX}.Clean.statement\n"
        "  match info with\n"
        "  | .defnInfo value =>\n"
        '    logInfo m!"ORACLE_HASH_DECIMAL={value.value.hash.toNat}"\n'
        '  | _ => throwError "The fixture statement must be a definition."\n'
    )
    (MODULES / "MetadataImport.lean").write_text(
        "namespace LooksForeign\n\n"
        "def step (value : Nat) : Nat := value\n\n"
        "end LooksForeign\n"
    )
    (MODULES / "UnusedLib.lean").write_text("/-! Shipped library root; child module is loaded but unused. -/\n")
    (MODULES / "UnusedLib").mkdir(exist_ok=True)
    (MODULES / "UnusedLib" / "Child.lean").write_text(
        f"namespace {PREFIX}.UnusedLib.Child\n\n"
        "def dormant (value : Nat) : Nat := value + 1\n\n"
        f"end {PREFIX}.UnusedLib.Child\n"
    )
    spec_dir = TESTS / "fixtures"
    spec_dir.mkdir(parents=True, exist_ok=True)
    for name, tasks in [
        ("open", "- [ ] U8 wire the parked function"),
        ("closed", "- [x] abc1234 U8 wire the parked function"),
        ("absent", "- [ ] U9 another unit"),
        ("prefix", "- [ ] U80 a different unit"),
    ]:
        (spec_dir / f"{name}.spec").write_text(
            f"## Decisions\n\n- {RULING}\n\n## Tasks\n\n{tasks}\n"
        )
    (spec_dir / "outside.spec").write_text(
        f"## Notes\n\n- {RULING}\n\n"
        "## Decisions\n\n- No fixture interpreter ruling is recorded here.\n\n"
        f"## Tasks\n\n- [ ] U8 wire the parked function\n- {RULING}\n"
    )
    (spec_dir / "support-data.spec").write_text(
        f"## Decisions\n\n- {RULING}\n- {LITERAL_RULING}\n\n"
        "## Tasks\n\n- [ ] U8 wire the parked function\n"
    )
    print(f"Generated {len(fixtures()) + 6} Lean modules and 6 spec files.")


if __name__ == "__main__":
    main()
