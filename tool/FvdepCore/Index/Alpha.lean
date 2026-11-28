import Lean.Expr

/-! Alpha-equivalence over `Expr` (contract `docs/contracts/U4-library.md` C5; V4, V5) + V5's
canonical byte types + V5's class — a module of its own, importing `Lean.Expr` alone: U7's
observation driver embeds its text (contract U7 Part B B4a: V5's class computed by V5's own
criterion; `lake test` checks the embedded text = this file's bytes). -/

namespace FvdepCore.Index.Rules

open Lean

/-- Alpha-equivalence's representative: binder names + annotations erased, metadata dropped,
levels + everything else kept. -/
def erase : Expr → Expr
  | .app f a => .app (erase f) (erase a)
  | .lam _ t b _ => .lam .anonymous (erase t) (erase b) .default
  | .forallE _ t b _ => .forallE .anonymous (erase t) (erase b) .default
  | .letE _ t v b _ => .letE .anonymous (erase t) (erase v) (erase b) false
  | .mdata _ e => erase e
  | .proj s i e => .proj s i (erase e)
  | e => e

def levelEq : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a b, .max c d => levelEq a c && levelEq b d
  | .imax a b, .imax c d => levelEq a c && levelEq b d
  | .param a, .param b => a == b
  | .mvar a, .mvar b => a.name == b.name
  | _, _ => false

def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

def litEq : Literal → Literal → Bool
  | .natVal a, .natVal b => a == b
  | .strVal a, .strVal b => a == b
  | _, _ => false

/-- Structural equality of erased terms (binder names + annotations are erased: not compared;
metadata never occurs). -/
def erasedEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a.name == b.name
  | .mvar a, .mvar b => a.name == b.name
  | .sort u, .sort v => levelEq u v
  | .const c us, .const d vs => c == d && levelsEq us vs
  | .app f a, .app g b => erasedEq f g && erasedEq a b
  | .lam _ t b _, .lam _ t' b' _ => erasedEq t t' && erasedEq b b'
  | .forallE _ t b _, .forallE _ t' b' _ => erasedEq t t' && erasedEq b b'
  | .letE _ t v b _, .letE _ t' v' b' _ => erasedEq t t' && erasedEq v v' && erasedEq b b'
  | .lit l, .lit l' => litEq l l'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && erasedEq e e'
  | _, _ => false

/-- Alpha-equivalence (contract C5: binder names + annotations ignored, metadata transparent,
levels as written). -/
def alphaEq (a b : Expr) : Bool := erasedEq (erase a) (erase b)

/-! ## V5's canonical byte types -/

/-- `ByteArray → ByteArray`. -/
def bytesFn : Expr := .forallE .anonymous (.const ``ByteArray []) (.const ``ByteArray []) .default

/-- `ByteArray → Option ByteArray`. -/
def bytesOptFn : Expr :=
  .forallE .anonymous (.const ``ByteArray [])
    (.app (.const ``Option [.zero]) (.const ``ByteArray [])) .default

/-! ## V5's class of an ABI application type (contract U7 Part B B4a: the observation driver
answers the class, computed by this very function over the kernel's inferred type) -/

/-- V5's class: one of the two canonical byte types, another type, or ill-typed. -/
inductive AbiType where
  | bytes
  | bytesOpt
  | other
  | illTyped
  deriving DecidableEq, Repr

/-- V5's criterion over the kernel's answer (`none` = ill-typed): `alphaEq` against the two
canonical types. -/
def AbiType.classOf : Option Expr → AbiType
  | none => .illTyped
  | some t =>
    if alphaEq t bytesFn then .bytes else if alphaEq t bytesOptFn then .bytesOpt else .other

/-- The class as V5's observation slot (`Facts.abiType`): a canonical type, a witness of another
type (`Sort 0`: neither canonical type), or ill-typed (`none`). -/
def AbiType.toFacts : AbiType → Option Expr
  | .bytes => some bytesFn
  | .bytesOpt => some bytesOptFn
  | .other => some (.sort .zero)
  | .illTyped => none

end FvdepCore.Index.Rules
