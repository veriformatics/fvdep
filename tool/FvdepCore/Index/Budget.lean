import FvdepCore.Index.Registry

/-! U7 Part B B5 (contract `docs/contracts/U7-judge.md`): the per-walk decode budget = U5b E5's
countdown extended with C2's read-through facts. A walk over candidate expressions (a registry
list's C2 decode, an entry's `ProofsAt` decode) runs under its own countdown: every node counted at
every use — a `let` value at each of its variables, an `<M>.entry` value or a registry-module
definition at each reference (once per path, as C2 unfolds: no DAG memo); past the budget the walk
is refused (the candidate's own construction), never a pass. `fvdep index` reads its lists + proof
registries under the same countdown (contract `docs/contracts/U4-library.md` C2 + C5). Pure. -/

namespace FvdepCore.Index.Registry

open Lean

/-- The value the walk unfolds at `c` (C2's read-through facts: `rootDef?` ∪ `entryDef?`): a
definition of the registry module `reg`, or `<M>.entry` declared in `M` — `c` not being unfolded. -/
def unfold? (F : Facts) (reg : Name) (p : List Name) (c : Name) : Option Expr :=
  valueOf? F p c fun d => d.module == reg || c == .str d.module "entry"

theorem unfold_fresh {F : Facts} {reg : Name} {p : List Name} {c : Name} {x : Expr}
    (h : unfold? F reg p c = some x) : fresh F (c :: p) < fresh F p := valueOf_fresh h

/-- B5's countdown: `k` minus the walk's expanded size, or `none` past `k`. -/
def withinF (F : Facts) (reg : Name) (k : Nat) (e : Expr) (env : List Expr) (p : List Name) :
    Option Nat :=
  match k with
  | 0 => none
  | k + 1 =>
    match e with
    | .mdata _ b => withinF F reg k b env p
    | .letE _ _ v b _ => withinF F reg k b (v :: env) p
    | .bvar i =>
      match hv : env[i]? with
      | some v =>
        have := env_le hv
        withinF F reg k v (env.drop (i + 1)) p
      | none => some k
    | .app f a =>
      match withinF F reg k f env p with
      | some k' => withinF F reg k' a env p
      | none => none
    | .const c _ =>
      match hu : unfold? F reg p c with
      | some v =>
        have := unfold_fresh hu
        withinF F reg k v [] (c :: p)
      | none => some k
    | _ => some k
termination_by (fresh F p, sizeOf e + envSize env)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; simp; omega)

/-- The registry lists C2 reads, each with the registry module it reads through, in C2's order (the
preview list when its module is present: U10 R4). -/
def registryLists (F : Facts) : List (Name × Name) :=
  [(modulesName, rootModule), (profilesName, rootModule)] ++
    (if previewPresent F then [(previewProfilesName, previewModule)] else []) ++
    [(noticesName, rootModule), (removedName, rootModule)]

/-- B5's countdown over each registry list's walk (`withinF`: the decode's expanded size): the first
list, in C2's order, past `k` nodes. -/
def largeList (k : Nat) (F : Facts) : Option Name :=
  ((registryLists F).find? fun x =>
        (defValue? F x.1).any fun v => (withinF F x.2 k v [] [x.1]).isNone).map
    (·.1)

/-- `fvdep index`'s budget per walk (admission's `decodeNodes` default). -/
def indexNodes : Nat := 1000000

/-- C5: a proof registry constant whose walk passes the budget. -/
def largeProofs (F : Facts) (c : Name) : Bool :=
  (defValue? F c).any fun v => (withinF F rootModule indexNodes v [] [c]).isNone

end FvdepCore.Index.Registry
