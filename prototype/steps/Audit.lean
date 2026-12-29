import Lean
import Steps.Proofs

/-! `lake env lean --run Audit.lean` → one JSON line per theorem that the viewer names: its
statement and the axioms its proof rests on. -/

open Lean Meta

def names : List Name :=
  [`Encode.S1.only, `Decode.S1.only, `Compare.S1.only, `Compare.S1.correct,
    `Library.encode, `Library.decode, `Library.compare] ++
    ((List.range 7).map fun n => .str (.str `Encode s!"S{n + 1}") "correct") ++
    (List.range 5).map fun n => .str (.str `Decode s!"S{n + 1}") "correct"

unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Steps.Proofs }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "audit", fileMap := default }
  for name in names.map (`Steps.Proof ++ ·) do
    let work : MetaM Json := do
      let info ← getConstInfo name
      let text ← ppExpr info.type
      let axioms ← collectAxioms name
      return Json.mkObj [("name", toJson name.toString), ("statement", toJson text.pretty),
        ("axioms", toJson (axioms.map toString))]
    let (json, _) ← (work.run').toIO ctx { env }
    IO.println json.compress
