import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Upgrade.Proof.Run

/-! `fvdep upgrade`'s writes against their layouts written apart (contract
`docs/contracts/U11-updates.md` U1 + U3, J1 + J2): the text after the commit step, the report's
envelope, a stop's envelope, J2's layout check before the first replace. -/

namespace FvdepAudit.Workflow.Upgrade.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
  FvdepCore.Workflow.Check
open FvdepCore.Workflow.Upgrade (Outcome)
open FvdepAudit.Workflow.Check.Spec (ReceiptsWF moduleS headStateS emptyResultS fallbackS)
open FvdepAudit.Workflow.Upgrade.Spec
open FvdepAudit.Workflow.Check.Proof (envelopeOf_eq checked_wf checked_id emptyResult_fits
  moduleJson_eq receiptsOk_iff)

theorem texts_eq (r : Report) (k : Outcome) (done : List String) :
    FvdepCore.Workflow.Upgrade.texts r k done = textsUS r k done := by cases k <;> rfl

theorem acked_eq (k : Outcome) : FvdepCore.Workflow.Upgrade.acked k = ackedS k := by cases k <;> rfl

theorem fileName_eq (f : ProjectFile) : fileName f = fileNameS f := by cases f <;> rfl

theorem upgradeEnvelopeOf_eq (r : Report) (k : Outcome) (moved : Option (Commit × Commit)) :
    FvdepCore.Workflow.Upgrade.envelopeOf r k moved = envelopeUS r k moved := by
  have hm : ModReport.toJson = moduleS := funext moduleJson_eq
  have hf : fileName = fileNameS := funext fileName_eq
  unfold FvdepCore.Workflow.Upgrade.envelopeOf envelopeUS FvdepCore.Workflow.Upgrade.libraryJson
  rw [envelopeOf_eq, hm, hf, acked_eq]
  rcases r with ⟨modules, errs, dis, proven, pin, exit⟩
  cases k <;> cases errs <;> rcases moved with _ | ⟨a, z⟩ <;> rfl

/-- A stop inside the commit step: its cause leaves J2's layout check unchanged. -/
theorem wf_cause (r : Report) (a : List ProjectFile) (st st' : Stop)
    (moved : Option (Commit × Commit)) :
    (envelopeUS r (.failed a st) moved).wellFormed =
      (envelopeUS r (.failed a st') moved).wellFormed := by
  rcases r with ⟨modules, errs, dis, proven, pin, exit⟩
  cases errs <;> rfl

theorem layoutOk_iff (r : Report) (moved : Option (Commit × Commit)) (fs : List ProjectFile) :
    FvdepCore.Workflow.Upgrade.layoutOk r moved fs = true ↔
      ReceiptsWF r ∧ ∀ k, ReachableS fs k → (envelopeUS r k moved).wellFormed = true := by
  unfold FvdepCore.Workflow.Upgrade.layoutOk
  rw [Bool.and_eq_true, receiptsOk_iff, List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · rcases hk with ⟨n, st, hn, rfl⟩ | rfl
    · have hk :=
        h (.failed (fs.take n) (.plain .commitIo ""))
          (List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))
      rw [upgradeEnvelopeOf_eq] at hk
      rw [wf_cause r _ st (.plain .commitIo "")]
      exact hk
    · have hk := h (.wrote fs) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rwa [upgradeEnvelopeOf_eq] at hk
  · rw [upgradeEnvelopeOf_eq]
    simp only [FvdepCore.Workflow.Upgrade.reachable, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hk
    rcases hk with ⟨n, hn, rfl⟩ | rfl
    · exact h _ (.inl ⟨n, _, hn, rfl⟩)
    · exact h _ (.inr rfl)

/-- U11 U1 + U3 + J `upgradeResults`: `upgrade`'s text after the commit step = its layout written
apart (`textsUS`); its envelope is always well-formed + = J2's layout under `upgrade` (`envelopeUS`)
whenever that layout is + every receipt it carries is within D2 + D3, else fvdep's `internal` fault
(`upgrade`, exit 2, the default `result`, no trusted base, the status snapshot = the pin, never
fetched); a stop's envelope = its layout + well-formed; J2's check before the first replace =
every receipt within D2 + D3 + the layout of every outcome the commit step can reach well-formed. -/
theorem upgrade_results :
    (∀ (r : Report) (k : Outcome) (done : List String),
        FvdepCore.Workflow.Upgrade.texts r k done = textsUS r k done) ∧
      (∀ (r : Report) (k : Outcome) (moved : Option (Commit × Commit)),
        (FvdepCore.Workflow.Upgrade.envelope r k moved).wellFormed = true ∧
          ((envelopeUS r k moved).wellFormed = true ∧ ReceiptsWF r →
            FvdepCore.Workflow.Upgrade.envelope r k moved = envelopeUS r k moved) ∧
          (¬((envelopeUS r k moved).wellFormed = true ∧ ReceiptsWF r) →
            (FvdepCore.Workflow.Upgrade.envelope r k moved).command = .upgrade ∧
              (FvdepCore.Workflow.Upgrade.envelope r k moved).exit = .failure ∧
              (FvdepCore.Workflow.Upgrade.envelope r k moved).error.map (·.code) = some .internal ∧
              (FvdepCore.Workflow.Upgrade.envelope r k moved).result = emptyResultS ∧
              (FvdepCore.Workflow.Upgrade.envelope r k moved).trusted = [] ∧
              (FvdepCore.Workflow.Upgrade.envelope r k moved).status = fallbackS r.head)) ∧
      (∀ st : Stop,
        FvdepCore.Workflow.Upgrade.stopEnvelope st = stopEnvelopeUS st ∧
          (FvdepCore.Workflow.Upgrade.stopEnvelope st).wellFormed = true) ∧
      ∀ (r : Report) (moved : Option (Commit × Commit)) (fs : List ProjectFile),
        FvdepCore.Workflow.Upgrade.layoutOk r moved fs = true ↔
          ReceiptsWF r ∧ ∀ k, ReachableS fs k → (envelopeUS r k moved).wellFormed = true := by
  refine
    ⟨texts_eq, fun r k moved => ⟨checked_wf _ _, fun ⟨hw, hR⟩ => ?_, fun hn => ?_⟩, fun st =>
      ⟨rfl, ?_⟩, layoutOk_iff⟩
  · unfold FvdepCore.Workflow.Upgrade.envelope
    rw [upgradeEnvelopeOf_eq]
    exact checked_id _ _ hw ((receiptsOk_iff r).mpr hR)
  · unfold FvdepCore.Workflow.Upgrade.envelope
    rw [upgradeEnvelopeOf_eq]
    have hf : ((envelopeUS r k moved).wellFormed && receiptsOk r) = false := by
      cases hw : (envelopeUS r k moved).wellFormed <;> cases hk : receiptsOk r <;>
        simp_all [receiptsOk_iff]
    simp only [checked, hf, Bool.false_eq_true, ↓reduceIte]
    simp [envelopeUS, emptyResult, emptyResultS, FvdepAudit.Workflow.Check.Proof.kept_eq]
  · simp [FvdepCore.Workflow.Upgrade.stopEnvelope, stopEnvelope, FvdepCore.Doc.Envelope.wellFormed,
      emptyResult_fits]

end FvdepAudit.Workflow.Upgrade.Proof
