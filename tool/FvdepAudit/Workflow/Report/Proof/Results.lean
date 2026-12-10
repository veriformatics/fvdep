import FvdepAudit.Workflow.Report.Spec

/-! J2 under `list` (contract `docs/contracts/U8-workflow.md` J, R2; U10 C2): the envelope of the
rows + the current profile entries = its layout written apart whenever that layout is well-formed,
else fvdep's `internal` fault; a stop's envelope = its layout. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Report
open FvdepAudit.Workflow.Report.Spec

theorem rowJson_eq (r : Row) : Row.toJson r = rowS r := rfl

theorem areaText_eq (a : FvdepCore.Index.Area) : a.text = areaS a := by cases a <;> rfl

theorem profileJson_eq (r : FvdepCore.Index.ProfileRow) : profileJson r = profileS r := by
  simp only [profileJson, profileS, areaText_eq]
  rfl

theorem envelopeOf_eq (c : Ids.Commit) (rs : List Row) (ps : List FvdepCore.Index.ProfileRow) :
    envelopeOf c rs ps = listEnvelopeS c rs ps := by
  have hm : Row.toJson = rowS := funext rowJson_eq
  have hp : profileJson = profileS := funext profileJson_eq
  unfold envelopeOf listEnvelopeS
  rw [hm, hp]

theorem emptyResult_fits : FvdepCore.Doc.fits 31 (.obj emptyResult) = true := by decide

/-- U8 J1 + J2 under `list`: the envelope of the rows + the current profile entries is always
well-formed + = J2's layout whenever that layout is, else fvdep's `internal` fault (exit 2, the
default `result`, no trusted base, the served commit kept, never fetched); a stop's envelope = its
layout + well-formed. -/
theorem list_results :
    (∀ (c : Ids.Commit) (rs : List Row) (ps : List FvdepCore.Index.ProfileRow),
        (FvdepCore.Workflow.Report.envelope c rs ps).wellFormed = true ∧
          ((listEnvelopeS c rs ps).wellFormed = true →
            FvdepCore.Workflow.Report.envelope c rs ps = listEnvelopeS c rs ps) ∧
          ((listEnvelopeS c rs ps).wellFormed = false →
            (FvdepCore.Workflow.Report.envelope c rs ps).command = .list ∧
              (FvdepCore.Workflow.Report.envelope c rs ps).exit = .failure ∧
              (FvdepCore.Workflow.Report.envelope c rs ps).error.map (·.code) = some .internal ∧
              (FvdepCore.Workflow.Report.envelope c rs ps).result = listEmptyS ∧
              (FvdepCore.Workflow.Report.envelope c rs ps).trusted = [] ∧
              (FvdepCore.Workflow.Report.envelope c rs ps).status = ⟨some c, none, none⟩)) ∧
      ∀ st : Stop,
        FvdepCore.Workflow.Report.stopEnvelope st = listStopEnvelopeS st ∧
          (FvdepCore.Workflow.Report.stopEnvelope st).wellFormed = true := by
  refine ⟨fun c rs ps => ⟨?_, fun hw => ?_, fun hn => ?_⟩, fun st => ⟨rfl, ?_⟩⟩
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
