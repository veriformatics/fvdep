import FvdepCore.Index.Registry
import FvdepCore.Package.Algebra

/-! U10 S (contract `docs/contracts/U10-profiles.md` A2, P7, S): the statements fvdep builds for a
profile operation — its exact relation + each deviation's witness, as A2's `Expr` forms — from the
registry record + the observed types of the model + its contract's spec. Pure; shared by `fvdep
index` (P7, P8) + admission (B). Claims `PackageStatementClaims`. -/

namespace FvdepCore.Package.Statement

open Lean FvdepCore.Index.Registry FvdepCore.Package.Algebra

/-- No loose bound variable at depth `d` or above, no free variable or expression metavariable
(levels unread: no producer holds a level metavariable). -/
def closedAt : Expr → Nat → Bool
  | .bvar i, d => decide (i < d)
  | .fvar _, _ => false
  | .mvar _, _ => false
  | .app f a, d => closedAt f d && closedAt a d
  | .lam _ t b _, d => closedAt t d && closedAt b (d + 1)
  | .forallE _ t b _, d => closedAt t d && closedAt b (d + 1)
  | .letE _ t v b _, d => closedAt t d && closedAt v d && closedAt b (d + 1)
  | .mdata _ e, d => closedAt e d
  | .proj _ _ e, d => closedAt e d
  | _, _ => true

/-- A type's leading nondependent arrows: their domains + what follows them (metadata transparent;
a dependent binder stops the peel). -/
def arrows : Expr → List Expr × Expr
  | .mdata _ e => arrows e
  | .forallE n t b i =>
    if closedAt b 0 then
      let r := arrows b
      (t :: r.1, r.2)
    else ([], .forallE n t b i)
  | e => ([], e)

/-- A nondependent arrow `a → b`. -/
def arrow (a b : Expr) : Expr := .forallE .anonymous a b .default

/-- A2's `X` (`A`): the one argument type, or `@Prod.{0,0} X1 X2`. -/
def prodOf : List Expr → Expr
  | [x] => x
  | [x1, x2] => .app (.app (.const ``Prod [.zero, .zero]) x1) x2
  | _ => .sort .zero

/-- P7's spec clause: a closed type with one or two leading nondependent arrows. -/
def specArity (st : Expr) : Bool :=
  closedAt st 0 && ((arrows st).1.length == 1 || (arrows st).1.length == 2)

/-- A2's types: the model's argument types + result (`xs`, `y`), the spec's (`as`, `b`). -/
structure Shape where
  xs : List Expr
  y : Expr
  as : List Expr
  b : Expr
  deriving Inhabited

/-- P7's arity clauses (the spec's, then the model's: the same arity): A2's types, else `none`. -/
def shapeOf (mt st : Expr) : Option Shape :=
  if specArity st && (arrows mt).1.length == (arrows st).1.length then
    some ⟨(arrows mt).1, (arrows mt).2, (arrows st).1, (arrows st).2⟩
  else none

/-- A2's `X`. -/
def Shape.x (s : Shape) : Expr := prodOf s.xs

/-- A2's `A`. -/
def Shape.a (s : Shape) : Expr := prodOf s.as

/-! ## P7's role types -/

def boolTy : Expr := .const ``Bool []

/-- `domain : X → Bool`. -/
def domainTy (s : Shape) : Expr := arrow s.x boolTy

/-- `input : X → Option A`. -/
def inputTy (s : Shape) : Expr := arrow s.x (.app (.const ``Option [.zero]) s.a)

/-- `output : B → Y`. -/
def outputTy (s : Shape) : Expr := arrow s.b s.y

/-- `samples : List X`. -/
def samplesTy (s : Shape) : Expr := .app (.const ``List [.zero]) s.x

/-- `guard : X → Bool`. -/
def guardTy (s : Shape) : Expr := arrow s.x boolTy

/-- `behaviour : X → Y`. -/
def behaviourTy (s : Shape) : Expr := arrow s.x s.y

/-- `witness : X`. -/
def witnessTy (s : Shape) : Expr := s.x

/-! ## A2's statement forms -/

/-- A2's `model'` / `contract'`: the constant (one argument) | `@uncurry2 X1 X2 Y f` (two). -/
def curried (xs : List Expr) (y : Expr) (f : Name) : Expr :=
  match xs with
  | [x1, x2] => .app (.app (.app (.app (.const uncurry2Name []) x1) x2) y) (.const f [])
  | _ => .const f []

/-- `@Deviation X Y`. -/
def devTy (x y : Expr) : Expr := .app (.app (.const deviationName []) x) y

/-- `@Deviation.mk X Y g b`. -/
def devMk (x y : Expr) (g b : Name) : Expr :=
  .app (.app (.app (.app (.const deviationMkName []) x) y) (.const g [])) (.const b [])

/-- The list literal of deviations `(guard, behaviour)`, in record order. -/
def devLit (x y : Expr) : List (Name × Name) → Expr
  | [] => .app (.const ``List.nil [.zero]) (devTy x y)
  | d :: ds =>
    .app (.app (.app (.const ``List.cons [.zero]) (devTy x y)) (devMk x y d.1 d.2)) (devLit x y ds)

/-- An operation's deviations as `(guard, behaviour)`, in record order. -/
def devPairs (o : ProfileOp) : List (Name × Name) :=
  o.deviations.map fun d => (d.guard, d.behaviour)

/-- A2's exact claim: `@Exact X Y A B model' domain devs input output contract'`. -/
def exactOf (s : Shape) (o : ProfileOp) (spec : Name) : Expr :=
  .app
    (.app
      (.app
        (.app
          (.app
            (.app (.app (.app (.app (.app (.const exactName []) s.x) s.y) s.a) s.b)
              (curried s.xs s.y o.model))
            (.const o.domain []))
          (devLit s.x s.y (devPairs o)))
        (.const o.input []))
      (.const o.output []))
    (curried s.as s.b spec)

/-- A2's claim of deviation `i` (`d`): `@Witness X Y A B domain before_i (@Deviation.mk X Y g_i b_i)
input output contract' w_i`, `before_i` = the literal of deviations `0 … i − 1`. -/
def witnessOf (s : Shape) (o : ProfileOp) (spec : Name) (i : Nat) (d : ProfileDev) : Expr :=
  .app
    (.app
      (.app
        (.app
          (.app
            (.app
              (.app (.app (.app (.app (.app (.const witnessName []) s.x) s.y) s.a) s.b)
                (.const o.domain []))
              (devLit s.x s.y ((devPairs o).take i)))
            (devMk s.x s.y d.guard d.behaviour))
          (.const o.input []))
        (.const o.output []))
      (curried s.as s.b spec))
    (.const d.witness [])

/-- S1: operation `o`'s exact claim + its deviations' witness claims (record order), built from
its model's type `mt` + its contract's spec `spec : st`; `none` = P7's arity clauses refuse. -/
def build (o : ProfileOp) (spec : Name) (mt st : Expr) : Option (Expr × List Expr) :=
  (shapeOf mt st).map fun s =>
    (exactOf s o spec, o.deviations.zipIdx.map fun p => witnessOf s o spec p.2 p.1)

end FvdepCore.Package.Statement
