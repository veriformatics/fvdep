import FvdepAudit.Workflow.Report.Spec

/-! J2 under `list` (contract `docs/contracts/U8-workflow.md` J, R2): the envelope = its layout
written apart whenever that layout is well-formed, else fvdep's `internal` fault; a stop's
envelope = its layout. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Report
open FvdepAudit.Workflow.Report.Spec

theorem rowJson_eq (r : Row) : Row.toJson r = rowS r := rfl

theorem envelopeOf_eq (c : Ids.Commit) (rs : List Row) : envelopeOf c rs = listEnvelopeS c rs := by
  have hm : Row.toJson = rowS := funext rowJson_eq
  unfold envelopeOf listEnvelopeS
  rw [hm]

theorem emptyResult_fits : FvdepCore.Doc.fits 31 (.obj emptyResult) = true := by decide

/-- U8 J1 + J2 under `list`: the rows' envelope is always well-formed + = J2's layout whenever that
layout is, else fvdep's `internal` fault (exit 2, the default `result`, no trusted base, the served
commit kept, never fetched); a stop's envelope = its layout + well-formed. -/
theorem list_results :
    (∀ (c : Ids.Commit) (rs : List Row),
        (FvdepCore.Workflow.Report.envelope c rs).wellFormed = true ∧
          ((listEnvelopeS c rs).wellFormed = true →
            FvdepCore.Workflow.Report.envelope c rs = listEnvelopeS c rs) ∧
          ((listEnvelopeS c rs).wellFormed = false →
            (FvdepCore.Workflow.Report.envelope c rs).command = .list ∧
              (FvdepCore.Workflow.Report.envelope c rs).exit = .failure ∧
              (FvdepCore.Workflow.Report.envelope c rs).error.map (·.code) = some .internal ∧
              (FvdepCore.Workflow.Report.envelope c rs).result = listEmptyS ∧
              (FvdepCore.Workflow.Report.envelope c rs).trusted = [] ∧
              (FvdepCore.Workflow.Report.envelope c rs).status = ⟨some c, none, none⟩)) ∧
      ∀ st : Stop,
        FvdepCore.Workflow.Report.stopEnvelope st = listStopEnvelopeS st ∧
          (FvdepCore.Workflow.Report.stopEnvelope st).wellFormed = true := by
  refine ⟨fun c rs => ⟨?_, fun hw => ?_, fun hn => ?_⟩, fun st => ⟨rfl, ?_⟩⟩
  · unfold FvdepCore.Workflow.Report.envelope
    simp only
    split
    · assumption
    · simp [FvdepCore.Doc.Envelope.wellFormed, emptyResult_fits]
  · unfold FvdepCore.Workflow.Report.envelope
    simp only [envelopeOf_eq, hw, ↓reduceIte]
  · unfold FvdepCore.Workflow.Report.envelope
    simp only [envelopeOf_eq, hn, Bool.false_eq_true, ↓reduceIte]
    simp [listEnvelopeS, emptyResult, listEmptyS]
  · simp [FvdepCore.Workflow.Report.stopEnvelope, FvdepCore.Doc.Envelope.wellFormed,
      emptyResult_fits]

end FvdepAudit.Workflow.Report.Proof
