import FvdepCore.Judge.Graph

/-! Work that suffices for the judge's S + G (contract `docs/contracts/U7-judge.md` X10): a bound
over the two exports' table sizes, proven in `FvdepAudit/Judge/Work.lean`. Each unit of the budget
pays for one worklist entry; an entry's follow-ups join once per memo (a pair, an expression or a
name already seen adds none), so the entries over a whole run = the start's + the follow-ups of
every pair the two tables can form, of every expression + of every constant. The pair term is the
product of the two tables: a solution export chosen to repeat its records can reach it; an honest
one stays near its own size (Q1's measured maximum). `fvdep-dev` prints it beside the units a run
took. -/

namespace FvdepDev.Work

open FvdepCore.Export FvdepCore.Judge

/-- The name pairs a name record's comparison adds. -/
def nameKids : Option NameF → Nat
  | none => 0
  | some _ => 1

/-- The pairs a level record's comparison adds. -/
def levelKids : Option LevelF → Nat
  | none => 0
  | some (.succ _) => 1
  | some (.param _) => 1
  | some _ => 2

/-- The pairs an expression record's comparison adds. -/
def exprKids : ExprF → Nat
  | .sort _ => 1
  | .const _ us => us.length + 1
  | .app .. => 2
  | .lam .. => 2
  | .forallE .. => 2
  | .letE .. => 3
  | .proj .. => 2
  | _ => 0

/-- The constants + subexpressions a scan of an expression record adds (`exprStep`). -/
def scanKids : ExprF → Nat
  | .const .. => 1
  | .app .. => 2
  | .lam .. => 2
  | .forallE .. => 2
  | .letE .. => 3
  | .proj .. => 2
  | _ => 0

/-- The pairs a constant's comparison starts with (`pairsOf`'s longest list). -/
def entryPairs : Entry → Nat
  | .axiom _ lps _ _ => lps.length + 2
  | .defn all _ lps _ _ _ _ => all.length + lps.length + 3
  | .thm all lps _ _ _ => all.length + lps.length + 3
  | .opaque all _ lps _ _ _ => all.length + lps.length + 3
  | .quot _ lps _ _ => lps.length + 2
  | .induct x => x.all.length + x.ctors.length + x.levelParams.length + 2
  | .ctor c => c.levelParams.length + 3
  | .recursor r => r.all.length + r.levelParams.length + 2 * r.rules.length + 2

/-- The names + expressions a constant's uses start with (`entryUses`). -/
def entryScan (e : Entry) : Nat := (entryUses e).1.length + (entryUses e).2.length

/-- `f` summed over a table's records. -/
def total {α : Type} (f : α → Nat) (a : Array α) : Nat := (a.toList.map f).sum

/-- `f` summed over an export's constants. -/
def entryTotal (f : Entry → Nat) (v : View) : Nat := (v.byName.toList.map fun x => f x.2).sum

/-- The pairs every pair of records can add: each left record's, once per right record. -/
def pairWork (t1 t2 : Tables) : Nat :=
  total nameKids t1.rawNames * t2.rawNames.size + total levelKids t1.rawLevels * t2.rawLevels.size +
    total exprKids t1.rawExprs * t2.rawExprs.size

/-- S: one comparison (T's), whatever the memo holds. -/
def statementWork (v1 v2 : View) : Nat := 1 + pairWork v1.t v2.t

/-- G: G3's roots, constants, comparisons + scans in e1, then G6's in e2. -/
def graphWork (v1 v2 : View) (r : Request) : Nat :=
  (graphRoots r).length + entryTotal (fun e => entryPairs e + entryScan e) v1 + pairWork v1.t v2.t +
    total scanKids v1.t.rawExprs +
    (1 + entryTotal entryScan v2 + total scanKids v2.t.rawExprs)

/-- S then G on one memo: the pairs count once. -/
def runWork (v1 v2 : View) (r : Request) : Nat := 1 + graphWork v1 v2 r

end FvdepDev.Work
