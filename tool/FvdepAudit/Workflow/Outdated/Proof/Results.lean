import FvdepAudit.Workflow.Outdated.Spec

/-! J2 under `outdated` (contract `docs/contracts/U11-updates.md` O4 + O5): the rows' and a
stop's envelope = its layout written apart whenever that layout is well-formed, else fvdep's
`internal` fault; either way well-formed. -/

namespace FvdepAudit.Workflow.Outdated.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Lifecycle
open FvdepCore.Workflow (Stop)
open FvdepCore.Workflow.Outdated (Kind Row compatWord checked rowsEnvelope stopEnvelope earliest
  recordState)
open FvdepCore.Workflow.Check (StatusHead)
open FvdepAudit.Workflow.Outdated.Spec

theorem compatWord_eq (x : Option (EntryVersion × Kind)) : compatWord x = compatS x := by
  rcases x with _ | ⟨l, k⟩
  · rfl
  · cases k with
    | related r => cases r <;> rfl
    | upToDate => rfl
    | cachedEqual => rfl

theorem optStr_eq (x : Option String) : FvdepCore.Doc.optStr x = optS x := by cases x <;> rfl

theorem rowJson_eq (r : Row) : Row.toJson r = rowJsonS r := by
  rcases r with ⟨m, p, l, _ | x⟩ <;> simp only [Row.toJson, rowJsonS, compatWord_eq, optStr_eq]

theorem rowsEnvelope_eq (rec : Option Record) (why : Option String) (head : StatusHead)
    (rows : List Row) : rowsEnvelope rec why head rows = rowsEnvelopeS rec why head rows := by
  have hm : Row.toJson = rowJsonS := funext rowJson_eq
  unfold rowsEnvelope rowsEnvelopeS
  rw [hm]
  cases why <;> cases head <;> rfl

theorem stopEnvelope_eq (rec : Option Record) (why : Option String) (st : Stop) :
    stopEnvelope rec why st = stopEnvelopeS rec why st := by
  unfold stopEnvelope stopEnvelopeS earliest recordState
  cases why <;> cases rec <;> rfl

theorem modulesFit : FvdepCore.Doc.fits 31 (.obj [("modules", .arr [])]) = true := by decide

/-- J2's fallback at the producer = `CheckedS` for any envelope. -/
theorem checked_spec (e : FvdepCore.Doc.Envelope) : CheckedS e (checked e) := by
  unfold CheckedS checked
  split
  · rename_i hw
    exact ⟨hw, fun _ => rfl, fun h => absurd (hw.symm.trans h) (by decide)⟩
  · rename_i hw
    refine ⟨?_, fun h => absurd h hw, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [FvdepCore.Doc.Envelope.wellFormed, modulesFit]

/-- U11 O4 + O5 `outdatedResults`: the rows' envelope + a stop's = J2's layout written apart
(`rowsEnvelopeS`, `stopEnvelopeS`) whenever that layout is well-formed, else fvdep's `internal`
fault (exit 2, no rows, no trusted base, the status kept); either way well-formed. -/
theorem outdated_results :
    (∀ (rec : Option Record) (why : Option String) (head : StatusHead) (rows : List Row),
        CheckedS (rowsEnvelopeS rec why head rows)
          (FvdepCore.Workflow.Outdated.checked
            (FvdepCore.Workflow.Outdated.rowsEnvelope rec why head rows))) ∧
      ∀ (rec : Option Record) (why : Option String) (st : Stop),
        CheckedS (stopEnvelopeS rec why st)
          (FvdepCore.Workflow.Outdated.checked
            (FvdepCore.Workflow.Outdated.stopEnvelope rec why st)) := by
  refine ⟨fun rec why head rows => ?_, fun rec why st => ?_⟩
  · rw [rowsEnvelope_eq]
    exact checked_spec _
  · rw [stopEnvelope_eq]
    exact checked_spec _

end FvdepAudit.Workflow.Outdated.Proof
