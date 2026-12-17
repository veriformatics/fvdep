import FvdepAudit.Scan.Model.Proof.Rows
import FvdepAudit.Workflow.Scan.Spec

/-! O2 + B4 under `scan` (contract `docs/contracts/U12-scan.md` O2, B4, L8): the rows' envelope =
its layout written apart whenever that layout is well-formed, else fvdep's `internal` fault; a
stop's envelope = its layout; rows that pass B4 (`budget` = none) = L8 written apart, file by file
(U12-K's bridge: B4's string + integer checks give `rowsExact`'s premise). -/

namespace FvdepAudit.Workflow.Scan.Proof

open FvdepCore FvdepCore.Scan
open FvdepCore.Workflow (Stop)
open FvdepCore.Workflow.Check (StatusHead)
open FvdepAudit.Workflow.Scan.Spec
open FvdepAudit.Scan.Model.Spec (rowJsonS rowOfS RowsS)
open FvdepAudit.Scan.Model.Proof (json_eq twin_mem valid_row_iff valid_scope rows_exact intsFit_row)

theorem state_eq (h : StatusHead) : h.state = stateS h := by cases h <;> rfl

theorem envelopeOf_eq (head : StatusHead) (rs : List Row) :
    FvdepCore.Workflow.Scan.envelopeOf head rs = envelopeS head rs := by
  have hm : Row.json = rowJsonS := funext json_eq
  unfold FvdepCore.Workflow.Scan.envelopeOf envelopeS
  rw [hm, state_eq]

theorem emptyResult_fits :
    FvdepCore.Doc.fits 31 (.obj FvdepCore.Workflow.Scan.emptyResult) = true := by decide

/-- U12 O2 under `scan`: the rows' envelope is always well-formed + = its layout written apart
(`envelopeS`) whenever that layout is, else fvdep's `internal` fault (exit 2, no rows, no trusted
base, the head's commit + a UTC fetch time kept); a stop's envelope = its layout (`stopEnvelopeS`) +
well-formed. -/
theorem scan_results :
    (∀ (head : StatusHead) (rs : List FvdepCore.Scan.Row),
        (FvdepCore.Workflow.Scan.envelope head rs).wellFormed = true ∧
          ((envelopeS head rs).wellFormed = true →
            FvdepCore.Workflow.Scan.envelope head rs = envelopeS head rs) ∧
          ((envelopeS head rs).wellFormed = false →
            (FvdepCore.Workflow.Scan.envelope head rs).command = .scan ∧
              (FvdepCore.Workflow.Scan.envelope head rs).exit = .failure ∧
              (FvdepCore.Workflow.Scan.envelope head rs).error.map (·.code) = some .internal ∧
              (FvdepCore.Workflow.Scan.envelope head rs).result = [("dependencies", .arr [])] ∧
              (FvdepCore.Workflow.Scan.envelope head rs).trusted = [] ∧
              (FvdepCore.Workflow.Scan.envelope head rs).status =
                ⟨(stateS head).commit, (stateS head).fetched.filter FvdepCore.Doc.isUtc, none⟩)) ∧
      ∀ st : Stop,
        FvdepCore.Workflow.Scan.stopEnvelope st = stopEnvelopeS st ∧
          (FvdepCore.Workflow.Scan.stopEnvelope st).wellFormed = true := by
  refine ⟨fun head rs => ⟨?_, fun hw => ?_, fun hn => ?_⟩, fun st => ⟨rfl, ?_⟩⟩
  · unfold FvdepCore.Workflow.Scan.envelope
    simp only
    split
    · assumption
    · simp [FvdepCore.Doc.Envelope.wellFormed, emptyResult_fits, FvdepCore.Workflow.Check.keptState]
  · unfold FvdepCore.Workflow.Scan.envelope
    simp only [envelopeOf_eq, hw, ↓reduceIte]
  · unfold FvdepCore.Workflow.Scan.envelope
    simp only [envelopeOf_eq, hn, Bool.false_eq_true, ↓reduceIte]
    simp [envelopeS, FvdepCore.Workflow.Scan.emptyResult, FvdepCore.Workflow.Check.keptState]
  · simp [FvdepCore.Workflow.Scan.stopEnvelope, FvdepCore.Doc.Envelope.wellFormed, emptyResult_fits]

/-- U12 B4 → L8 (`rowsExact`'s premise from B4): when the report's rows pass B4 (`budget` = none),
each file's rows = L8 written apart (`RowsS`) — B4's string + integer checks make every row's object
J-valid, each occurrence's row has a member of `rows` equal to it but for the scope
(`twin_mem`), validity holds under either scope (`valid_scope`). -/
theorem scan_rows (v : Occurrence → Verdict) (files : List (String × List Occurrence))
    (h : budget (files.flatMap fun x => rows v x.1 x.2) = none) :
    ∀ x ∈ files, RowsS v x.1 x.2 (rows v x.1 x.2) := by
  generalize hrs : (files.flatMap fun x => rows v x.1 x.2) = rs at h
  have hs : (rs.all fun r => FvdepCore.Json.stringsFit r.json) = true := by
    cases hc : (rs.all fun r => FvdepCore.Json.stringsFit r.json)
    · simp [budget, hc] at h
    · rfl
  have hi :
    (rs.all fun r =>
        r.verdict.operations.all fun p =>
          p.1 ≤ FvdepCore.Json.maxInt && p.2 ≤ FvdepCore.Json.maxInt) =
      true := by
    cases hc :
      (rs.all fun r =>
        r.verdict.operations.all fun p =>
          p.1 ≤ FvdepCore.Json.maxInt && p.2 ≤ FvdepCore.Json.maxInt)
    · simp [budget, hs, hc] at h
    · rfl
  have hall : ∀ r ∈ rs, FvdepAudit.Json.Spec.Valid (rowJsonS r) := by
    intro r hr
    rw [valid_row_iff]
    constructor
    · rw [← json_eq, ← FvdepAudit.Json.Proof.stringsFit_eq_spec]
      exact List.all_eq_true.mp hs r hr
    · rw [intsFit_row]
      exact List.all_eq_true.mp hi r hr
  intro x hx
  refine (rows_exact v x.1 x.2 _ fun o ho => ?_).mp rfl
  obtain ⟨r, hr, hn⟩ := twin_mem v x.1 x.2 o ho
  have hv := hall r (hrs ▸ List.mem_flatMap.mpr ⟨x, hx, hr⟩)
  have e1 :
    FvdepAudit.Json.Spec.Valid (rowJsonS r.norm) ↔ FvdepAudit.Json.Spec.Valid (rowJsonS r) :=
    valid_scope r true
  have e2 :
    FvdepAudit.Json.Spec.Valid (rowJsonS (rowOfS v x.1 o).norm) ↔
      FvdepAudit.Json.Spec.Valid (rowJsonS (rowOfS v x.1 o)) :=
    valid_scope _ true
  rw [← e2, ← hn]
  exact e1.mpr hv

end FvdepAudit.Workflow.Scan.Proof
