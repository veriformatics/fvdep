import FvdepCore.Package.Statement

/-! U10 A2 + P7 + S1 written apart (contract `docs/contracts/U10-profiles.md`): a type's leading
nondependent arrows (`Arrows`), closedness (`Closed`), P7's arity clauses (`ArityOk`) + A2's
statement forms (`ExactS`, `WitnessS`: applications of the algebra's constants, spelled from the
contract). Shared with the code: the record (`ProfileOp`, `ProfileDev`). -/

namespace FvdepAudit.Package.Statement.Spec

open Lean FvdepCore.Index.Registry

/-- No loose bound variable at depth `d` or above, no free or expression metavariable (levels
unread: no producer holds a level metavariable — the export's level records have none, and the
kernel refuses a declaration holding metavariables). -/
def Closed : Expr → Nat → Prop
  | .bvar i, d => i < d
  | .fvar _, _ => False
  | .mvar _, _ => False
  | .app f a, d => Closed f d ∧ Closed a d
  | .lam _ t b _, d => Closed t d ∧ Closed b (d + 1)
  | .forallE _ t b _, d => Closed t d ∧ Closed b (d + 1)
  | .letE _ t v b _, d => Closed t d ∧ Closed v d ∧ Closed b (d + 1)
  | .mdata _ e, d => Closed e d
  | .proj _ _ e, d => Closed e d
  | _, _ => True

/-- `e`'s leading nondependent arrows are `ds` (their domains, in order), `r` what follows them:
metadata read through; a binder whose body uses it (or any loose variable) stops the peel. -/
inductive Arrows : Expr → List Expr → Expr → Prop
  |
  mdata {m : MData} {e : Expr} {ds : List Expr} {r : Expr} :
    Arrows e ds r → Arrows (.mdata m e) ds r
  |
  arrow {n : Name} {t b : Expr} {i : BinderInfo} {ds : List Expr} {r : Expr} :
    Closed b 0 → Arrows b ds r → Arrows (.forallE n t b i) (t :: ds) r
  |
  dep {n : Name} {t b : Expr} {i : BinderInfo} :
    ¬Closed b 0 → Arrows (.forallE n t b i) [] (.forallE n t b i)
  | stop {e : Expr} : (∀ m e', e ≠ .mdata m e') → (∀ n t b i, e ≠ .forallE n t b i) → Arrows e [] e

/-- P7's arity clauses: the spec's type closed with one or two leading nondependent arrows (`as`,
then `b`), the model's with as many (`xs`, then `y`). -/
def ArityOk (mt st : Expr) (xs : List Expr) (y : Expr) (as : List Expr) (b : Expr) : Prop :=
  Arrows st as b ∧
    Closed st 0 ∧ (as.length = 1 ∨ as.length = 2) ∧ Arrows mt xs y ∧ xs.length = as.length

/-- `f a₁ … aₙ`. -/
def appS (f : Expr) (args : List Expr) : Expr := args.foldl Expr.app f

/-- A2's `X` (`A`): the one type, else `@Prod.{0,0} X1 X2`. -/
def prodS (xs : List Expr) : Expr :=
  match xs with
  | [x1, x2] => appS (.const ``Prod [.zero, .zero]) [x1, x2]
  | _ => xs.headD (.sort .zero)

/-- A2's `model'` / `contract'`: `f`, else `@uncurry2 X1 X2 Y f` (two arguments). -/
def curriedS (xs : List Expr) (y : Expr) (f : Name) : Expr :=
  match xs with
  | [x1, x2] => appS (.const ``Fvdep.Profile.V1_0_0.uncurry2 []) [x1, x2, y, .const f []]
  | _ => .const f []

/-- P7's role constants + their required types over A2's types (`X` = `prodS xs`, `A` = `prodS as`),
written apart: domain `X → Bool`, input `X → Option A`, output `B → Y`, samples `List X`; per
deviation (record order) guard `X → Bool`, behaviour `X → Y`, witness `X`. -/
def rolesS (xs : List Expr) (y : Expr) (as : List Expr) (b : Expr) (o : ProfileOp) :
    List (Name × String × Expr) :=
  let X := prodS xs
  let arr (a c : Expr) : Expr := .forallE .anonymous a c .default
  [(o.domain, "domain", arr X (.const ``Bool [])),
      (o.input, "input", arr X (.app (.const ``Option [.zero]) (prodS as))),
      (o.output, "output", arr b y), (o.samples, "samples", .app (.const ``List [.zero]) X)] ++
    o.deviations.flatMap fun d =>
      [(d.guard, "guard", arr X (.const ``Bool [])), (d.behaviour, "behaviour", arr X y),
        (d.witness, "witness", X)]

/-- `@Deviation X Y`. -/
def devTyS (x y : Expr) : Expr := appS (.const ``Fvdep.Profile.V1_0_0.Deviation []) [x, y]

/-- `@Deviation.mk X Y g b`. -/
def devMkS (x y : Expr) (g b : Name) : Expr :=
  appS (.const ``Fvdep.Profile.V1_0_0.Deviation.mk []) [x, y, .const g [], .const b []]

/-- The list literal `@List.cons.{0} (@Deviation X Y) d₀ (… (@List.nil.{0} (@Deviation X Y)))` of
deviations `(guard, behaviour)`, in order. -/
def devsS (x y : Expr) (ds : List (Name × Name)) : Expr :=
  ds.foldr (fun d acc => appS (.const ``List.cons [.zero]) [devTyS x y, devMkS x y d.1 d.2, acc])
    (appS (.const ``List.nil [.zero]) [devTyS x y])

/-- A2's exact claim: `@Exact X Y A B model' domain devs input output contract'`. -/
def ExactS (xs : List Expr) (y : Expr) (as : List Expr) (b : Expr) (o : ProfileOp) (spec : Name) :
    Expr :=
  appS (.const ``Fvdep.Profile.V1_0_0.Exact [])
    [prodS xs, y, prodS as, b, curriedS xs y o.model, .const o.domain [],
      devsS (prodS xs) y (o.deviations.map fun d => (d.guard, d.behaviour)), .const o.input [],
      .const o.output [], curriedS as b spec]

/-- A2's claim of deviation `i` (`d`): `@Witness X Y A B domain before_i (@Deviation.mk X Y g_i b_i)
input output contract' w_i`, `before_i` = deviations `0 … i − 1`. -/
def WitnessS (xs : List Expr) (y : Expr) (as : List Expr) (b : Expr) (o : ProfileOp) (spec : Name)
    (i : Nat) (d : ProfileDev) : Expr :=
  appS (.const ``Fvdep.Profile.V1_0_0.Witness [])
    [prodS xs, y, prodS as, b, .const o.domain [],
      devsS (prodS xs) y ((o.deviations.map fun d => (d.guard, d.behaviour)).take i),
      devMkS (prodS xs) y d.guard d.behaviour, .const o.input [], .const o.output [],
      curriedS as b spec, .const d.witness []]

end FvdepAudit.Package.Statement.Spec
