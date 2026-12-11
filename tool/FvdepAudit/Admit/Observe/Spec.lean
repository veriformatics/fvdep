import FvdepAudit.Judge.Statement.Spec
import FvdepCore.Admit.Observe

/-! Specs: U7 Part B B4a's questions + B5's join (reviewer-26 J8, J10, J11), written apart from
`FvdepCore.Admit.questionsOf` + `observed`: which e1 constants, ABI + compat pairs, certificate
literals + record types the request asks about (each certificate literal inside the node tables'
subset), and the declarations each positional answer makes with its e1 constant. -/

namespace FvdepAudit.Admit.Observe.Spec

open Lean FvdepCore.Admit FvdepCore.Export FvdepCore.Judge FvdepCore.Index FvdepCore.Index.Registry
open FvdepCore.Index.Rules FvdepAudit.Judge.Statement.Spec

/-- `x` is the first element of `l` satisfying `p` (`List.find?`, written apart). -/
def FirstWith {α : Type} (p : α → Prop) (l : List α) (x : α) : Prop :=
  ∃ pre post, l = pre ++ x :: post ∧ p x ∧ ∀ y ∈ pre, ¬p y

/-- B4a (b): an entry's (ABI shape, spec). -/
def AbiAsked (l : Lists) (x : Name × Name) : Prop :=
  ∃ e ∈ l.entries, e.abi = some x.1 ∧ e.spec = x.2

/-- B4a (c): an entry's spec + the spec of the first listed entry of its id at its compat
version. -/
def CompatAsked (l : Lists) (x : Name × Name) : Prop :=
  ∃ e ∈ l.entries,
    ∃ c old,
      e.compat = some c ∧
        FirstWith (fun y : Registry.Entry => y.id = e.id ∧ y.version = c) l.entries old ∧
        x = (e.spec, old.spec)

/-- The node tables' subset: applications, constants at level zero, string literals. -/
inductive InTable : Expr → Prop
  | app {f a : Expr} : InTable f → InTable a → InTable (.app f a)
  | const {c : Name} {us : List Level} : (∀ u ∈ us, u = .zero) → InTable (.const c us)
  | str {s : String} : InTable (.lit (.strVal s))

/-- B4a (e): the six registry record types (U10 R4: the profile, operation + deviation records). -/
def recordTypesS : List Name :=
  [``Fvdep.Registry.Types.V1.Module, ``Fvdep.Registry.ProfileTypes.V1.Profile,
    ``Fvdep.Registry.ProfileTypes.V1.Operation, ``Fvdep.Registry.ProfileTypes.V1.Deviation,
    ``Fvdep.Registry.Types.V1.Notice, ``Fvdep.Registry.Types.V1.Removed]

/-- e1's constants in the reader's order (the request's names + the answers' positions). -/
def constsS (t : Tables) : List (Name × FvdepCore.Judge.Entry) :=
  (t.rawDecls.toList.flatMap entries).filterMap fun e => (t.names[e.name]?).map (·, e)

/-- A record's kind. -/
def kindS : FvdepCore.Judge.Entry → DKind
  | .axiom .. => .axiom
  | .defn .. => .defn
  | .thm .. => .thm
  | .opaque .. => .opaque
  | .quot .. => .quot
  | .induct _ => .induct
  | .ctor _ => .ctor
  | .recursor _ => .recursor

/-- A record's type index. -/
def typeIdxS : FvdepCore.Judge.Entry → Nat
  | .axiom _ _ _ ty | .defn _ _ _ _ _ ty _ | .thm _ _ _ ty _ | .opaque _ _ _ _ ty _ |
    .quot _ _ _ ty => ty
  | .induct x => x.type
  | .ctor c => c.type
  | .recursor r => r.type

/-- A record's universe parameters (name indices). -/
def levelsS : FvdepCore.Judge.Entry → List Nat
  | .axiom _ lps _ _ | .defn _ _ lps _ _ _ _ | .thm _ lps _ _ _ | .opaque _ _ lps _ _ _ |
    .quot _ lps _ _ => lps
  | .induct x => x.levelParams
  | .ctor c => c.levelParams
  | .recursor r => r.levelParams

/-- A record's value index: a definition's, a theorem's or an opaque's. -/
def valueIdxS : FvdepCore.Judge.Entry → Option Nat
  | .defn _ _ _ _ _ _ v | .thm _ _ _ _ v | .opaque _ _ _ _ _ v => some v
  | _ => none

/-- B4a's wire kind as the facts' declaration kind, written apart (reviewer-41 F6a: `DKind.toDecl`
is pinned to this table by claim `kindTable`). -/
def declKindS : DKind → DeclKind
  | .defn => .defn
  | .thm => .thm
  | .axiom => .axiom
  | .opaque => .opaque
  | .quot => .quot
  | .induct => .induct
  | .ctor => .ctor
  | .recursor => .recursor

/-- B4a's wire safety as the facts' safety mark, written apart (claim `safetyTable` pins
`DSafety.toDecl` to it). -/
def safetyS : DSafety → Registry.Safety
  | .safe => .safe
  | .unsafe => .unsafe
  | .partial => .partial

/-- B5: the declaration e1's constant `n` (record `e`, type `ty`, universe parameters `lps`) + its
answer `x` make — the answer's origin, kind, safety + marks with e1's type, value + parameters. -/
def mainS (t : Tables) (n : Name) (e : FvdepCore.Judge.Entry) (x : NameAnswer) (ty : Expr)
    (lps : List Name) : Registry.Decl :=
  { name := n
    module := x.module
    kind := x.kind.toDecl
    value := (valueIdxS e).bind fun i => t.exprs[i]?
    type := ty
    levelParams := lps
    safety := x.safety.toDecl
    implementedBy := x.implementedBy
    isExtern := x.isExtern
    isNoncomputable := x.isNoncomputable }

/-- B5: the partial-safety companion an answer names for `n` — its module, kind + safety (no type
or value observed). -/
def compS (n : Name) (x : NameAnswer) : List Registry.Decl :=
  x.companion.toList.map fun c =>
    { name := .str n "_unsafe_rec"
      module := c.1
      kind := c.2.1.toDecl
      value := none
      type := .sort .zero
      levelParams := []
      safety := c.2.2.toDecl
      implementedBy := false
      isExtern := false
      isNoncomputable := false }

/-- B5 (reviewer-26 J11-2): the real rows first, then each synthetic companion no real row names. -/
def withCompanionsS (mains comps : List Registry.Decl) : List Registry.Decl :=
  mains ++ comps.filter fun c => mains.all fun m => m.name != c.name

/-- B5: e1's constant at position `i` got its own answer, of the record's kind, its type + its
universe parameters' names in e1. -/
def AnsweredAt (t : Tables) (a : Answers) (i : Nat) (n : Name) (e : FvdepCore.Judge.Entry)
    (x : NameAnswer) (ty : Expr) (lps : List Name) : Prop :=
  (constsS t)[i]? = some (n, e) ∧
    a.names[i]? = some (some x) ∧
    x.kind = kindS e ∧
    t.exprs[typeIdxS e]? = some ty ∧ (levelsS e).mapM (fun j => t.names[j]?) = some lps

end FvdepAudit.Admit.Observe.Spec
