import Lean
import Fvdep
import FvdepPreview

/-! Stage `profile-check`'s census (contract `docs/contracts/U10-profiles.md` H2): per profile entry
of both registry lists, the inputs `fvdep profile --check` must compare — every operation's
evaluated `samples` length + its deviations' witnesses — with every sample + witness inside its
operation's domain + each operation's sample count within 1–4,096. One line per entry,
`census TAB <id>@<version> TAB <area> TAB <n> TAB <op>,…`; a violation = an error, exit 1. Run from
the tree's root: `lake env lean tests/profile-check/Census.lean` (the library built first). -/

open Lean Meta Elab Command

/-- The element type of a list-typed constant. -/
def elemType (n : Name) : MetaM Expr := do
  let t ← whnf (← getConstInfo n).type
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``List, #[x] => pure x
  | _, _ => throwError "{n} is not a list"

unsafe def check (p : Fvdep.Registry.ProfileTypes.V1.Profile) (area : String) : MetaM String := do
  let mut total := 0
  for op in p.operations do
    let x ← elemType op.samples
    let len := mkApp2 (mkConst ``List.length [levelZero]) x (mkConst op.samples)
    let n ← evalExpr Nat (mkConst ``Nat) len
    unless 1 ≤ n && n ≤ 4096 do
      throwError "{p.id}@{p.version} {op.name}: {n} samples, not 1 to 4096"
    let inside ← evalExpr Bool (mkConst ``Bool)
      (mkApp3 (mkConst ``List.all [levelZero]) x (mkConst op.samples) (mkConst op.domain))
    unless inside do
      throwError "{p.id}@{p.version} {op.name}: a sample lies outside {op.domain}"
    for d in op.deviations do
      let w ← evalExpr Bool (mkConst ``Bool) (mkApp (mkConst op.domain) (mkConst d.witness))
      unless w do
        throwError "{p.id}@{p.version} {op.name}: the witness {d.witness} lies outside {op.domain}"
    total := total + n + op.deviations.length
  let ops := ",".intercalate (p.operations.map (·.name))
  pure s!"census\t{p.id}@{p.version}\t{area}\t{total}\t{ops}"

unsafe def census : CommandElabM Unit := liftTermElabM do
  for p in Fvdep.Registry.profiles do
    IO.println (← check p "published")
  -- A preview row left without an operation (P5) has nothing to measure.
  for p in FvdepPreview.Registry.profiles do
    unless p.operations.isEmpty do
      IO.println (← check p "preview")

#eval census
