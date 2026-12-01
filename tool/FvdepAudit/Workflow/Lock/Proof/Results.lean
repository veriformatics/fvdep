import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Lock.Proof.Run

/-! `fvdep lock`'s writes against their layouts written apart (contract
`docs/contracts/U8-workflow.md` K1 + K2 + J): the text after the commit step, the report's
envelope, a stop's envelope, the guard's stop. -/

namespace FvdepAudit.Workflow.Lock.Proof

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow FvdepCore.Workflow.Check
open FvdepAudit.Workflow.Check.Spec FvdepAudit.Workflow.Lock.Spec
open FvdepAudit.Workflow.Check.Proof (envelopeOf_eq checked_wf checked_id emptyResult_fits
  moduleJson_eq)

theorem texts_eq (r : Report) (k : FvdepCore.Workflow.Lock.Commit) :
    FvdepCore.Workflow.Lock.texts r k = textsS r k := by cases k <;> rfl

theorem lockEnvelopeOf_eq (r : Report) (k : FvdepCore.Workflow.Lock.Commit) :
    FvdepCore.Workflow.Lock.envelopeOf r k = envelopeLS r k := by
  have hm : ModReport.toJson = moduleS := funext moduleJson_eq
  unfold FvdepCore.Workflow.Lock.envelopeOf envelopeLS
  rw [envelopeOf_eq, hm]
  rcases r with ⟨modules, errs, dis, proven, pin, exit⟩
  cases k <;> cases errs <;> rfl

/-- U8 K1 + K2 + J `lockResults`: `lock`'s text after the commit step = its layout written apart
(`textsS`); its envelope is always well-formed + = J2's layout under `lock` (`envelopeLS`)
whenever that layout is, else fvdep's `internal` fault (`lock`, exit 2, the default `result`, no
trusted base); a stop's envelope = its layout + well-formed; the guard's stop = its table. -/
theorem lock_results :
    (∀ (r : Report) (k : FvdepCore.Workflow.Lock.Commit),
        FvdepCore.Workflow.Lock.texts r k = textsS r k) ∧
      (∀ (r : Report) (k : FvdepCore.Workflow.Lock.Commit),
        (FvdepCore.Workflow.Lock.envelope r k).wellFormed = true ∧
          ((envelopeLS r k).wellFormed = true →
            FvdepCore.Workflow.Lock.envelope r k = envelopeLS r k) ∧
          ((envelopeLS r k).wellFormed = false →
            (FvdepCore.Workflow.Lock.envelope r k).command = .lock ∧
              (FvdepCore.Workflow.Lock.envelope r k).exit = .failure ∧
              (FvdepCore.Workflow.Lock.envelope r k).error.map (·.code) = some .internal ∧
              (FvdepCore.Workflow.Lock.envelope r k).result = emptyResultS ∧
              (FvdepCore.Workflow.Lock.envelope r k).trusted = [])) ∧
      (∀ st : Stop,
        FvdepCore.Workflow.Lock.stopEnvelope st = stopEnvelopeLS st ∧
          (FvdepCore.Workflow.Lock.stopEnvelope st).wellFormed = true) ∧
      ∀ (dir : String) (g : GuardObs),
        FvdepCore.Workflow.Lock.guardStop dir g = guardStopS dir g := by
  refine
    ⟨texts_eq, fun r k => ⟨checked_wf _, fun hw => ?_, fun hw => ?_⟩, fun st => ⟨rfl, ?_⟩,
      guardStop_eq⟩
  · unfold FvdepCore.Workflow.Lock.envelope
    rw [lockEnvelopeOf_eq]
    exact checked_id _ hw
  · unfold FvdepCore.Workflow.Lock.envelope
    rw [lockEnvelopeOf_eq]
    simp only [checked, hw, Bool.false_eq_true, ↓reduceIte]
    simp [envelopeLS, emptyResult, emptyResultS]
  · simp [FvdepCore.Workflow.Lock.stopEnvelope, stopEnvelope, FvdepCore.Doc.Envelope.wellFormed,
      emptyResult_fits]

end FvdepAudit.Workflow.Lock.Proof
