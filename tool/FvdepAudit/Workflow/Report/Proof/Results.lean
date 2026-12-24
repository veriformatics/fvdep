import FvdepAudit.Doc.Answer.Proof
import FvdepAudit.Workflow.Report.Spec

/-! J2 under `list` (contract `docs/contracts/U8-workflow.md` J, R2; U10 C2): the envelope of the
rows + the current profile entries = its layout written apart whenever that layout is well-formed,
else fvdep's `internal` fault; a stop's envelope = its layout. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Report
open FvdepAudit.Doc.Answer.Proof (sealed_exact stopOf_wellFormed)
open FvdepAudit.Doc.Answer.Spec (SealedS answerS stopS)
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
  rfl

theorem emptyResult_fits : FvdepCore.Doc.fits 31 (.obj emptyResult) = true := by decide

/-- U8 J1 + J2 under `list`: the envelope of the rows + the current profile entries is always
well-formed + = J2's layout whenever that layout is, else fvdep's `internal` fault (exit 2, the
default `result`, no trusted base, the served commit kept, never fetched); a stop's envelope = its
layout + well-formed. -/
theorem list_results :
    (∀ (c : Ids.Commit) (rs : List Row) (ps : List FvdepCore.Index.ProfileRow),
        SealedS listEmptyS (listEnvelopeS c rs ps) (FvdepCore.Workflow.Report.envelope c rs ps)) ∧
      ∀ st : Stop,
        FvdepCore.Workflow.Report.stopEnvelope st = listStopEnvelopeS st ∧
          (FvdepCore.Workflow.Report.stopEnvelope st).wellFormed = true := by
  refine ⟨fun c rs ps => ?_, fun st => ⟨rfl, stopOf_wellFormed emptyResult_fits _ _⟩⟩
  unfold FvdepCore.Workflow.Report.envelope
  rw [envelopeOf_eq]
  exact sealed_exact _ emptyResult_fits _

/-! ## `show` -/

theorem constJson_eq (ds : List FvdepCore.Export.Decl) (n : Lean.Name) :
    constJson ds n = constS ds n := by
  unfold constJson constS
  cases constType ds n <;> rfl

theorem opNotices_eq (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (v : Ids.EntryVersion) :
    opNotices i m v = opNoticesS i m v := by
  unfold opNotices opNoticesS
  refine List.filter_congr fun n _ => ?_
  rw [Bool.eq_iff_iff]
  simp

theorem versionsOf_eq (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) :
    versionsOf i m = versionsS i m := by
  have h1 : ∀ o : FvdepCore.Index.Operation, (o.id == m) = decide (o.id = m) := fun _ => by
    rw [Bool.eq_iff_iff]
    simp
  have h2 : ∀ r : FvdepCore.Index.Removed, (r.id == .operation m) = decide (r.id = .operation m) :=
    fun _ => by
    rw [Bool.eq_iff_iff]
    simp
  unfold versionsOf versionsS
  simp only [h1, h2]

theorem profileNotices_eq (i : FvdepCore.Index.IndexFile) (p : String) (v : Ids.EntryVersion) :
    profileNotices i p v =
      i.notices.filter fun n => decide (n.id = .profile p ∧ n.version = v) := by
  unfold profileNotices
  refine List.filter_congr fun n _ => ?_
  rw [Bool.eq_iff_iff]
  simp

theorem shownDoc_eq (i : FvdepCore.Index.IndexFile) (x : Shown) : shownDoc i x = shownS i x := by
  unfold shownDoc shownS
  simp only [constJson_eq, opNotices_eq, versionsOf_eq]
  cases x.abi <;> rfl

theorem removedDoc_eq (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId)
    (r : FvdepCore.Index.Removed) : removedDoc i m r = removedS i m r := by
  simp only [removedDoc, removedS, opNotices_eq, versionsOf_eq]

theorem profilesDoc_eq (i : FvdepCore.Index.IndexFile) (xs : List FvdepCore.Index.ProfileRow) :
    profilesDoc i xs = profilesS i xs := by simp only [profilesDoc, profilesS, profileNotices_eq]

theorem removedProfileDoc_eq (i : FvdepCore.Index.IndexFile) (p : String)
    (r : FvdepCore.Index.Removed) : removedProfileDoc i p r = removedProfileS i p r := by
  simp only [removedProfileDoc, removedProfileS, profileNotices_eq]

theorem showResult_eq (d : ShowDoc) : d.result = showResultS d := by
  unfold ShowDoc.result showResultS
  cases d.abi <;> cases d.operation <;> cases d.removed <;> cases d.spec <;> rfl

theorem showEmpty_eq : ({} : ShowDoc).result = showEmptyS := rfl

theorem showEmpty_fits : FvdepCore.Doc.fits 31 (.obj showEmptyS) = true := by decide

/-- U8 J1 + J2 under `show`: the envelope of an answer's data is always well-formed + = J2's layout
over the served commit whenever that layout is, else fvdep's `internal` fault; a stop's envelope =
its layout + well-formed. -/
theorem show_results :
    (∀ (c : Ids.Commit) (d : ShowDoc),
        SealedS showEmptyS (answerS .«show» .ok (some c) (showResultS d))
          (FvdepCore.Workflow.Report.showEnvelope c d)) ∧
      ∀ st : Stop,
        FvdepCore.Workflow.Report.showStopEnvelope st = stopS .«show» showEmptyS st.code st.detail ∧
          (FvdepCore.Workflow.Report.showStopEnvelope st).wellFormed = true := by
  refine ⟨fun c d => ?_, fun st => ⟨rfl, stopOf_wellFormed showEmpty_fits _ _⟩⟩
  unfold FvdepCore.Workflow.Report.showEnvelope
  rw [showResult_eq d, showEmpty_eq]
  exact sealed_exact _ showEmpty_fits _

end FvdepAudit.Workflow.Report.Proof
