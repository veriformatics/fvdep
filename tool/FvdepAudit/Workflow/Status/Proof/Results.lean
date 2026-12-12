import FvdepAudit.Doc.Proof.Clip
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Status.Spec

/-! J2 under `status` (contract `docs/contracts/U8-workflow.md` J, S2): the envelope = its layout
written apart whenever that layout is well-formed, else fvdep's `internal` fault; a stop's
envelope = its layout. -/

namespace FvdepAudit.Workflow.Status.Proof

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Status
open FvdepAudit.Workflow.Status.Spec
open FvdepAudit.Workflow.Check.Spec (fallbackS)
open FvdepAudit.Workflow.Check.Proof (kept_eq keptState_utc state_eq)

theorem reasonCode_eq (r : StatusReason) : reasonCode r = reasonCodeS r := by cases r <;> rfl

theorem moduleJson_eq (m : ModStatus) : ModStatus.toJson m = moduleStatusS m := by
  rcases m with ⟨⟨module, version, shape, kind, impl, proof, adapter⟩, reason⟩
  unfold ModStatus.toJson moduleStatusS
  cases impl <;> cases reason <;> simp [reasonCode_eq, FvdepAudit.Doc.Proof.clip_exact]

theorem envelopeOf_eq (r : Report) : envelopeOf r = statusEnvelopeS r := by
  rcases r with ⟨modules, errs, dis, delivered, head, exit⟩
  have hm : ModStatus.toJson = moduleStatusS := funext moduleJson_eq
  unfold envelopeOf statusEnvelopeS
  have hc : FvdepCore.Doc.clip = FvdepAudit.Doc.Spec.clipSpec :=
    funext FvdepAudit.Doc.Proof.clip_exact
  rw [hm, hc, state_eq]
  cases errs <;> rfl

theorem emptyResult_fits : FvdepCore.Doc.fits 31 (.obj emptyResult) = true := by decide

/-- U8 J1 + J2 under `status`: the report's envelope is always well-formed + = J2's layout whenever
that layout is, else fvdep's `internal` fault (exit 2, the default `result`, no trusted base, the
head kept: `fallbackS`); a stop's envelope = its layout + well-formed. -/
theorem status_results :
    (∀ r : Report,
        (FvdepCore.Workflow.Status.envelope r).wellFormed = true ∧
          ((statusEnvelopeS r).wellFormed = true →
            FvdepCore.Workflow.Status.envelope r = statusEnvelopeS r) ∧
          ((statusEnvelopeS r).wellFormed = false →
            (FvdepCore.Workflow.Status.envelope r).command = .status ∧
              (FvdepCore.Workflow.Status.envelope r).exit = .failure ∧
              (FvdepCore.Workflow.Status.envelope r).error.map (·.code) = some .internal ∧
              (FvdepCore.Workflow.Status.envelope r).result = statusEmptyS ∧
              (FvdepCore.Workflow.Status.envelope r).trusted = [] ∧
              (FvdepCore.Workflow.Status.envelope r).status = fallbackS r.head)) ∧
      ∀ st : Stop,
        FvdepCore.Workflow.Status.stopEnvelope st = statusStopEnvelopeS st ∧
          (FvdepCore.Workflow.Status.stopEnvelope st).wellFormed = true := by
  refine ⟨fun r => ⟨?_, fun hw => ?_, fun hn => ?_⟩, fun st => ⟨rfl, ?_⟩⟩
  · unfold FvdepCore.Workflow.Status.envelope
    simp only
    split
    · assumption
    · simp [FvdepCore.Doc.Envelope.wellFormed, emptyResult_fits, keptState_utc]
  · unfold FvdepCore.Workflow.Status.envelope
    simp only [envelopeOf_eq, hw, ↓reduceIte]
  · unfold FvdepCore.Workflow.Status.envelope
    simp only [envelopeOf_eq, hn, Bool.false_eq_true, ↓reduceIte]
    simp [statusEnvelopeS, emptyResult, statusEmptyS, kept_eq]
  · simp [FvdepCore.Workflow.Status.stopEnvelope, FvdepCore.Doc.Envelope.wellFormed,
      emptyResult_fits]

end FvdepAudit.Workflow.Status.Proof
