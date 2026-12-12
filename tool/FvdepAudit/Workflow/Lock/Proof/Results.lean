import FvdepAudit.Doc.Proof.Lock
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Lock.Proof.Run

/-! `fvdep lock`'s writes against their layouts written apart (contract
`docs/contracts/U8-workflow.md` K1 + K2 + J): the text after the commit step, the report's
envelope, a stop's envelope, the guard's stop. -/

namespace FvdepAudit.Workflow.Lock.Proof

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow FvdepCore.Workflow.Check
open FvdepAudit.Workflow.Check.Spec FvdepAudit.Workflow.Lock.Spec
open FvdepAudit.Workflow.Check.Proof (envelopeOf_eq checked_wf checked_id emptyResult_fits
  moduleJson_eq receiptsOk_iff)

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
whenever that layout is + every receipt it carries is within D2 + D3, else fvdep's `internal`
fault (`lock`, exit 2, the default `result`, no trusted base, the status snapshot = the pin, never
fetched); a stop's envelope = its layout + well-formed; the guard's stop = its table. -/
theorem lock_results :
    (∀ (r : Report) (k : FvdepCore.Workflow.Lock.Commit),
        FvdepCore.Workflow.Lock.texts r k = textsS r k) ∧
      (∀ (r : Report) (k : FvdepCore.Workflow.Lock.Commit),
        (FvdepCore.Workflow.Lock.envelope r k).wellFormed = true ∧
          ((envelopeLS r k).wellFormed = true ∧ ReceiptsWF r →
            FvdepCore.Workflow.Lock.envelope r k = envelopeLS r k) ∧
          (¬((envelopeLS r k).wellFormed = true ∧ ReceiptsWF r) →
            (FvdepCore.Workflow.Lock.envelope r k).command = .lock ∧
              (FvdepCore.Workflow.Lock.envelope r k).exit = .failure ∧
              (FvdepCore.Workflow.Lock.envelope r k).error.map (·.code) = some .internal ∧
              (FvdepCore.Workflow.Lock.envelope r k).result = emptyResultS ∧
              (FvdepCore.Workflow.Lock.envelope r k).trusted = [] ∧
              (FvdepCore.Workflow.Lock.envelope r k).status = fallbackS r.head)) ∧
      (∀ st : Stop,
        FvdepCore.Workflow.Lock.stopEnvelope st = stopEnvelopeLS st ∧
          (FvdepCore.Workflow.Lock.stopEnvelope st).wellFormed = true) ∧
      ∀ (dir : String) (g : GuardObs),
        FvdepCore.Workflow.Lock.guardStop dir g = guardStopS dir g := by
  refine
    ⟨texts_eq, fun r k => ⟨checked_wf _ _, fun ⟨hw, hR⟩ => ?_, fun hn => ?_⟩, fun st => ⟨rfl, ?_⟩,
      guardStop_eq⟩
  · unfold FvdepCore.Workflow.Lock.envelope
    rw [lockEnvelopeOf_eq]
    exact checked_id _ _ hw ((receiptsOk_iff r).mpr hR)
  · unfold FvdepCore.Workflow.Lock.envelope
    rw [lockEnvelopeOf_eq]
    have hf : ((envelopeLS r k).wellFormed && receiptsOk r) = false := by
      cases hw : (envelopeLS r k).wellFormed <;> cases hk : receiptsOk r <;>
        simp_all [receiptsOk_iff]
    simp only [checked, hf, Bool.false_eq_true, ↓reduceIte]
    simp [envelopeLS, emptyResult, emptyResultS, FvdepAudit.Workflow.Check.Proof.kept_eq]
  · simp [FvdepCore.Workflow.Lock.stopEnvelope, stopEnvelope, FvdepCore.Doc.Envelope.wellFormed,
      emptyResult_fits]

/-- U8 K1 + U3 D4: `fvdep.lock`'s bytes = the canonical J text of the lock's D4 layout; the read +
write cap = 1 MiB. -/
theorem encodeLock_exact :
    (∀ l : FvdepCore.Status.Lock,
        (FvdepCore.Doc.encodeLock l).data.toList =
          FvdepAudit.Json.Spec.canonical (FvdepAudit.Doc.Spec.lockLayout l)) ∧
      FvdepCore.Workflow.lockBytes = 1048576 := by
  refine ⟨fun l => ?_, rfl⟩
  simp [FvdepCore.Doc.encodeLock, FvdepAudit.Json.Proof.print_exact,
    FvdepAudit.Doc.Proof.lock_encode]

end FvdepAudit.Workflow.Lock.Proof
