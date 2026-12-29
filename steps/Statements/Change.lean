import Lean

/-! Changes of a statement. A statement is a definition whose body joins its parts with "for all",
"there is", "and" and "or". For each part this module builds the statement again with that one part
changed:

- a part joined by "and" is made weaker: `x < k` allows `k` as well, two equal lists need the same
  length alone, any other part goes away. More results then meet the statement. (What meets the
  weaker part also meets the statement without it, so one proof covers both changes.)
- a part joined by "or" goes away (`cut`) or always holds (`free`).

`changed% cut 2 R x y` is the proposition that the changed statement and `R` disagree at `x y`. A
proof of it for each part shows that the statement needs every part. -/

namespace Statements

open Lean Meta

inductive Change where
  /-- Joined by "and": more results meet the changed statement. -/
  | weaker
  /-- Joined by "or": the part never holds, so fewer results meet the changed statement. -/
  | cut
  /-- Joined by "or": the part always holds, so more results meet the changed statement. -/
  | free
  deriving BEq, Repr

def Change.name : Change → String
  | .weaker => "weaker"
  | .cut => "cut"
  | .free => "free"

inductive Joint where
  | and
  | or

/-- One changed form: the number of the part in the text, what the part becomes (`le`: `<` allows
equal numbers too; `length`: two equal lists need the same length alone; `true`; `false`), and the
whole changed body. -/
structure Form where
  part : Nat
  change : Change
  becomes : String
  body : Expr

/-- A part under "and" with less to ask for, and what it becomes. -/
def weaker (part : Expr) : MetaM (String × Expr) := do
  match part.getAppFnArgs with
  | (``LT.lt, #[.const ``Nat [], _, a, b]) =>
    return ("le", ← mkAppM ``LE.le #[a, b])
  | (``Eq, #[.app (.const ``List _) _, a, b]) =>
    if b.isAppOf ``List.nil then
      return ("true", .const ``True [])
    else
      return ("length", ← mkEq (← mkAppM ``List.length #[a]) (← mkAppM ``List.length #[b]))
  | _ =>
    return ("true", .const ``True [])

/-- The changed forms of `e`, its first part numbered `next`, and the number after its last part. -/
partial def forms (e : Expr) (joint : Option Joint) (next : Nat) : MetaM (Array Form × Nat) := do
  let two (join : Expr → Expr → Expr) (l r : Expr) (joint : Joint) : MetaM (Array Form × Nat) := do
    let (left, next) ← forms l joint next
    let (right, next) ← forms r joint next
    return (left.map (fun f => { f with body := join f.body r }) ++
          right.map (fun f => { f with body := join l f.body }),
        next)
  match e.getAppFnArgs with
  | (``And, #[l, r]) =>
    two mkAnd l r .and
  | (``Or, #[l, r]) =>
    two mkOr l r .or
  | (``Exists, #[_, p]) =>
    lambdaBoundedTelescope p 1 fun xs body => do
        let (inner, next) ← forms body joint next
        let outer ←
          inner.mapM fun f => do
              return { f with body := ← mkAppM ``Exists #[← mkLambdaFVars xs f.body] }
        return (outer, next)
  | _ =>
    if e.isForall then
      return ←
          forallBoundedTelescope e (some 1) fun xs body => do
              let (inner, next) ← forms body joint next
              let outer ← inner.mapM fun f => return { f with body := ← mkForallFVars xs f.body }
              return (outer, next)
    match joint with
    | none =>
      return (#[], next + 1)
    | some .and =>
      let (becomes, body) ← weaker e
      return (#[⟨next, .weaker, becomes, body⟩], next + 1)
    | some .or =>
      return (#[⟨next, .cut, "false", .const ``False []⟩, ⟨next, .free, "true", .const ``True []⟩],
          next + 1)

/-- Every changed form of the statement `name`, as functions of its arguments. -/
def changedForms (name : Name) : MetaM (Array Form) := do
  let info ← getConstInfoDefn name
  lambdaTelescope info.value fun xs body => do
      let (all, _) ← forms body none 1
      all.mapM fun f => return { f with body := ← mkLambdaFVars xs f.body }

/-- The proposition that a changed form and the statement disagree at `args`: the changed form holds
where the statement does not, or the other way round for a part that was cut. -/
def disagree (name : Name) (args : Array Expr) (form : Form) : Expr :=
  let old := mkAppN (.const name []) args
  let new := form.body.beta args
  match form.change with
  | .cut => mkAnd (mkNot new) old
  | .weaker | .free => mkAnd new (mkNot old)

syntax "changed% " ident ppSpace num (ppSpace colGt term:max)+ : term

open Elab Term in
elab_rules : term
  | `(changed% $kind $part $f $xs*) => do
    let some change := [Change.weaker, .cut, .free].find? (·.name == kind.getId.toString)
      | throwErrorAt kind "weaker, cut or free"
    let whole ← instantiateMVars (← elabTermAndSynthesize (← `($f $xs*)) (some (.sort .zero)))
    let .const name [] := whole.getAppFn | throwErrorAt f "a statement of the library"
    let forms ← changedForms name
    let some form := forms.find? fun x => x.part == part.getNat && x.change == change
      | throwErrorAt part "no such part"
    return disagree name whole.getAppArgs form

end Statements
