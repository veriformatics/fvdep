import FvdepAudit.Workflow.Check.Spec

/-! The check report (contract `docs/contracts/U8-workflow.md` C8, C11, J1, J2; reviewer-29 R8): the
plan's typed report = the report written apart (`reportS`), the text path's exit = the report's;
the envelope = J2's layout (`envelopeS`) whenever that layout is well-formed (else fvdep's
`internal` fault: exit 2, the default `result`), and always well-formed; a stop's envelope = its
layout + well-formed; J2's `error` present exactly when the written-apart report's exit is 2. -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec

theorem resultOf_eq (o : ModOut) : resultOf o = resultS o := by cases o <;> rfl

theorem freshOf_eq (c : Ctx) (t : String) (o : ModOut) : freshOf c t o = freshS c t o := by
  cases o <;> rfl

theorem policyReasons_eq (p : Policy) (v : Verdict) (ret : Option Retraction) :
    policyReasons p v ret = policyS p v ret := by
  cases p <;> cases v <;> cases ret <;> simp [policyReasons, policyS]

theorem publicCode_eq (c : Code) : publicCode c = codeS c := by cases c <;> rfl

theorem errOf_eq (e : FvdepCore.Manifest.Entry) (o : ModOut) : errOf e o = errS e o := by
  cases o with
  | stop s => rfl
  | refused r ds => rfl
  | judged k r ds ex =>
    cases r with
    | infra cause ns => simp [errOf, errS, publicCode_eq, subjectOf, subjectS]
    | verdict v rs => rfl

theorem statusOf_eq (i : IndexFile) : Check.statusOf i = statusS i := rfl

theorem modReport_eq (c : Ctx) (t : String) (e : FvdepCore.Manifest.Entry) (o : ModOut) :
    modReport c t e o = modReportS c t e o := by
  unfold modReport modReportS
  simp only [freshOf_eq, resultOf_eq, statusOf_eq]
  cases o with
  | stop s => simp [resultS]
  | refused r ds => simp [resultS, detailsS, policyReasons_eq]
  | judged k r ds ex =>
    cases r with
    | verdict v rs => simp [resultS, detailsS, policyReasons_eq]
    | infra cause ns =>
      cases ns with
      | nil => simp [resultS]
      | cons n ns =>
        cases c.mf.policy <;> cases hk : e.decl.kind <;>
          simp [resultS, detailsS, policyReasons, meets, isProof, hk]

/-- U8 C8 + C11 + J2 (R8): the plan's typed report = the report written apart; the text path's
exit = the report's exit; a verdict meets the saved policy (U2 P1) exactly when it is PROVEN or
MATCHED with no failed §5 clause. -/
theorem check_results :
    (∀ (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)),
        report c t outs = reportS c t outs) ∧
      (∀ r : Report, (present r).2.2 = r.exit.code) ∧
      ∀ (p : Policy) (v : Verdict) (rs : List Reason) (ret : Option Retraction),
        meets p (.verdict v rs) ret = true ↔
          (v = .proven ∨ v = .matched) ∧ policyS p v ret = [] := by
  refine ⟨fun c t outs => ?_, fun _ => rfl, fun p v rs ret => ?_⟩
  · unfold report reportS
    simp only [modReport_eq, errOf_eq, resultOf_eq, statusOf_eq]
    cases c.lock <;> rfl
  · cases p <;> cases v <;> cases ret <;> simp [meets, policyS]

/-! ## J -/

theorem moduleJson_eq (r : ModReport) : r.toJson = moduleS r := by
  have hv : verdictWord = verdictS := by
    funext v
    cases v <;> rfl
  have hl : lockWord = lockS := by
    funext v
    cases v <;> rfl
  have he : evidenceWord = evidenceS := by
    funext v
    cases v <;> rfl
  have ho : FvdepCore.Doc.optStr = optS := by
    funext v
    cases v <;> rfl
  have hp : PolicyReason.toJson = policyJsonS := by
    funext v
    cases v <;> rfl
  have hr : reasonJson = reasonS := rfl
  unfold ModReport.toJson moduleS
  rw [hv, hl, he, ho, hp, hr]
  cases r.receipt <;> cases r.retracted <;> rfl

theorem emptyResult_fits : FvdepCore.Doc.fits 31 (.obj emptyResult) = true := by decide

theorem envelopeOf_eq (r : Report) : envelopeOf r = envelopeS r := by
  rcases r with ⟨modules, errs, dis, proven, pin, exit⟩
  have hm : ModReport.toJson = moduleS := funext moduleJson_eq
  unfold envelopeOf envelopeS
  rw [hm]
  cases errs <;> rfl

theorem checked_wf (e : FvdepCore.Doc.Envelope) : (checked e).wellFormed = true := by
  unfold checked
  split
  · assumption
  · simp [FvdepCore.Doc.Envelope.wellFormed, emptyResult_fits]

theorem checked_id (e : FvdepCore.Doc.Envelope) (h : e.wellFormed = true) : checked e = e := by
  simp [checked, h]

theorem errS_some (e : FvdepCore.Manifest.Entry) (o : ModOut) :
    (errS e o).isSome = true ↔ ∃ c ns, resultS o = .infra c ns := by
  cases o with
  | stop s => simp [errS, resultS]
  | refused r ds => simp [errS, resultS]
  | judged k r ds ex => cases r <;> simp [errS, resultS]

/-- U8 J1 + J2: the report's envelope is always well-formed + = J2's layout whenever that layout
is, else fvdep's `internal` fault (exit 2, the default `result`, no trusted base); a stop's
envelope = its layout + well-formed; the written-apart report's `error` is present exactly when
its exit is 2. -/
theorem json_results :
    (∀ r : Report,
        (envelope r).wellFormed = true ∧
          ((envelopeS r).wellFormed = true → envelope r = envelopeS r) ∧
          ((envelopeS r).wellFormed = false →
            (envelope r).command = .check ∧
              (envelope r).exit = .failure ∧
              (envelope r).error.map (·.code) = some .internal ∧
              (envelope r).result = emptyResultS ∧ (envelope r).trusted = [])) ∧
      (∀ (pin : Option Commit) (st : Stop),
        stopEnvelope pin st = stopEnvelopeS pin st ∧ (stopEnvelope pin st).wellFormed = true) ∧
      ∀ (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)),
        (envelopeS (reportS c t outs)).error.isSome = ((reportS c t outs).exit == .failure) := by
  refine ⟨fun r => ⟨checked_wf _, fun hw => ?_, fun hw => ?_⟩, fun pin st => ⟨rfl, ?_⟩, ?_⟩
  · unfold envelope
    rw [envelopeOf_eq]
    exact checked_id _ hw
  · unfold envelope
    rw [envelopeOf_eq]
    simp only [checked, hw, Bool.false_eq_true, ↓reduceIte]
    simp [envelopeS, emptyResult, emptyResultS]
  · simp [stopEnvelope, FvdepCore.Doc.Envelope.wellFormed, emptyResult_fits]
  · intro c t outs
    have hiff :
      checkExit c.mf.policy
            (outs.map fun x =>
              (resultS x.2, retraction (statusS c.index) x.1.decl.module x.1.decl.version)) =
          .failure ↔
        ∃ x ∈ outs, (errS x.1 x.2).isSome = true := by
      rw [checkExit_failure]
      constructor
      · rintro ⟨y, hy, cause, ns, hr⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact ⟨x, hx, (errS_some x.1 x.2).mpr ⟨cause, ns, hr⟩⟩
      · rintro ⟨x, hx, hs⟩
        obtain ⟨cause, ns, hr⟩ := (errS_some x.1 x.2).mp hs
        exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, cause, ns, hr⟩
    simp only [envelopeS, reportS]
    cases hE : (outs.filterMap fun x => errS x.1 x.2) with
    | nil =>
      have hno : ¬∃ x ∈ outs, (errS x.1 x.2).isSome = true := by
        rintro ⟨x, hx, hs⟩
        obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
        have : s ∈ outs.filterMap fun x => errS x.1 x.2 := List.mem_filterMap.mpr ⟨x, hx, hs'⟩
        rw [hE] at this
        cases this
      simp only [Option.isSome_none]
      symm
      simpa [beq_iff_eq] using fun h => hno (hiff.mp h)
    | cons s
      ss =>
      have hs : s ∈ outs.filterMap fun x => errS x.1 x.2 := by
        rw [hE]
        exact List.mem_cons_self ..
      obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.mp hs
      simp only [Option.isSome_some]
      symm
      simpa [beq_iff_eq] using hiff.mpr ⟨x, hx, by simp [hxs]⟩

end FvdepAudit.Workflow.Check.Proof
