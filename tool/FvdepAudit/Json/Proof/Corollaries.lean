import FvdepAudit.Json.Proof.Decode
import FvdepAudit.Json.Proof.Print

namespace FvdepAudit.Json.Proof

open FvdepCore.Json FvdepAudit.Json.Spec

/-- Shipped print, then shipped decode: `decode_exact` + `print_exact` + `round_trip`. -/
theorem print_decode : ∀ v : Value, FvdepAudit.Json.Spec.Valid v → decode (print v) = .ok v := by
  intro v hv
  rw [decode_exact, print_exact]
  exact round_trip v hv

/-- J2: a canonical text + LF (trailing whitespace) has the value's outcome. -/
theorem round_trip_lf :
    ∀ v : Value,
      FvdepAudit.Json.Spec.Valid v →
        FvdepAudit.Json.Spec.Outcome (FvdepAudit.Json.Spec.canonical v ++ [10]) (.ok v) := by
  intro v hv
  obtain ⟨hi, hs, hd, hk⟩ := hv
  have hn := canonical_invariants v hk
  have hl : lexicalDepth (canonical v ++ [10]) = depth v := by
    have h := lexical_canonical v [10] 0 0 (Nat.le_refl _)
    simpa [lexicalDepth, lexicalDepth.go] using h
  have ht : Text (canonical v ++ [10]) v :=
    ⟨canonical v ++ [10], [10], Ws.stop (canonical_first_not_ws v [10]),
      canonical_value v hi [10] (by simp [isDigit]), Ws.skip (by decide) (Ws.stop (by simp))⟩
  have ho :=
    FvdepAudit.Json.Spec.Outcome.ok
      (by
        rw [hl]; exact hd)
      ht hs hn.2
  simpa only [hn.1] using ho

/-- Shipped print + LF, then shipped decode. -/
theorem print_lf_decode :
    ∀ v : Value, FvdepAudit.Json.Spec.Valid v → decode ((print v).push 0x0A) = .ok v := by
  intro v hv
  apply (decode_exact _ _).mpr
  have hb : ((print v).push 0x0A).data.toList = canonical v ++ [10] := by
    simp only [ByteArray.push, Array.toList_push]
    rw [← print_exact]
  rw [hb]
  exact round_trip_lf v hv

/-- Two valid values with one canonical text: both are the decoder's single answer on it. -/
theorem canonical_injective :
    ∀ v w : Value,
      FvdepAudit.Json.Spec.Valid v →
        FvdepAudit.Json.Spec.Valid w →
        FvdepAudit.Json.Spec.canonical v = FvdepAudit.Json.Spec.canonical w → v = w := by
  intro v w hv hw h
  have hw' := round_trip w hw
  rw [← h] at hw'
  let b : ByteArray := ⟨(canonical v).toArray⟩
  have hb : b.data.toList = canonical v := by simp [b]
  have h1 : decode b = .ok v := (decode_exact b (.ok v)).mpr (hb ▸ round_trip v hv)
  have h2 : decode b = .ok w := (decode_exact b (.ok w)).mpr (hb ▸ hw')
  exact Except.ok.inj (h1.symm.trans h2)

end FvdepAudit.Json.Proof
