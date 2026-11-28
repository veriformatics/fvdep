import FvdepAudit.Index.Rules.Proof.Basic

/-! Proofs: V5's class adapter (contract U7 Part B B4a) — V5's check over the observed class's facts
slot = V5's check over the kernel's inferred type the class stands for. -/

namespace FvdepAudit.Index.Alpha.Proof

open Lean FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepAudit.Index.Rules.Proof

theorem alphaEq_self (e : Expr) : alphaEq e e = true := (alphaEq_iff e e).2 rfl

theorem sort_not_bytes : alphaEq (.sort .zero) bytesFn = false := by
  cases h : alphaEq (.sort .zero) bytesFn with
  | false => rfl
  | true =>
    have := (alphaEq_iff _ _).1 h
    simp [erase, bytesFn] at this

theorem sort_not_bytesOpt : alphaEq (.sort .zero) bytesOptFn = false := by
  cases h : alphaEq (.sort .zero) bytesOptFn with
  | false => rfl
  | true =>
    have := (alphaEq_iff _ _).1 h
    simp [erase, bytesOptFn] at this

/-- U7 B4a `abiAdapter`. -/
theorem abi_adapter (F G : Facts) (a spec : Name) (t : Option Expr) :
    abiTypeOf? F a spec = some (AbiType.classOf t).toFacts →
      abiTypeOf? G a spec = some t → abiTypeCheck F a spec = abiTypeCheck G a spec := by
  intro hF hG
  unfold abiTypeCheck
  rw [hF, hG]
  cases t with
  | none => rfl
  | some x =>
    by_cases h1 : alphaEq x bytesFn = true
    · simp [AbiType.classOf, AbiType.toFacts, h1, fail, alphaEq_self]
    · have h1' : alphaEq x bytesFn = false := by simpa using h1
      by_cases h2 : alphaEq x bytesOptFn = true
      · simp [AbiType.classOf, AbiType.toFacts, h1', h2, fail, alphaEq_self]
      · have h2' : alphaEq x bytesOptFn = false := by simpa using h2
        simp [AbiType.classOf, AbiType.toFacts, h1', h2', fail, sort_not_bytes, sort_not_bytesOpt]

end FvdepAudit.Index.Alpha.Proof
