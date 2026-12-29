import Steps.Base64.Decode.S3
import Steps.Proof.Bytes

namespace Steps.Proof.Decode.S3

open Steps.Base64 Steps.Base64.Decode.S3
open Fvdep.Base64.Rfc4648.V1_0_0 (decodeWith quad final standard)
open FvdepProofs.Base64.Rfc4648.V1_0_0 (standard_good value_spec)

set_option maxRecDepth 100000 in
theorem value_eq (c : Char) : value c = Fvdep.Base64.Rfc4648.V1_0_0.value standard c := by
  by_cases h : c.toNat < 128
  · have all : ∀ n : Fin 128, values.getD n.val none =
        Fvdep.Base64.Rfc4648.V1_0_0.value standard (Char.ofNat n.val) := by decide
    have := all ⟨c.toNat, h⟩
    rwa [Char.ofNat_toNat] at this
  · have hs : values.size = 128 := by simp [values]
    rw [value, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    cases e : Fvdep.Base64.Rfc4648.V1_0_0.value standard c with
    | none => rfl
    | some n =>
      have small := value_ascii (by decide) e
      exact absurd (UInt32.lt_iff_toNat_lt.mp small) h

theorem value_lt {c : Char} {n : Nat} (h : value c = some n) : n < 64 :=
  (value_spec standard_good ((value_eq c).symm.trans h)).1

theorem value_pad : value '=' = none := by
  rw [value_eq]
  decide

theorem byte {m n : Nat} (h : m % 256 = n % 256) : m.toUInt8 = n.toUInt8 := by
  apply UInt8.toNat.inj
  simpa using h

theorem group_quad (c0 c1 c2 c3 : Char) : group c0 c1 c2 c3 false = quad standard c0 c1 c2 c3 := by
  simp only [group, quad, ← value_eq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases h0 : value c0 <;> cases h1 : value c1 <;> cases h2 : value c2 <;> cases h3 : value c3 <;>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none]
  have := value_lt h0
  have := value_lt h1
  have := value_lt h2
  have := value_lt h3
  simp only [Option.some.injEq, List.cons.injEq, and_true]
  refine ⟨byte ?_, byte ?_, byte ?_⟩ <;> omega

theorem group_final (c0 c1 c2 c3 : Char) : group c0 c1 c2 c3 true = final standard c0 c1 c2 c3 := by
  by_cases h3 : c3 = '='
  · subst h3
    by_cases h2 : c2 = '='
    · subst h2
      simp only [group, final, ← value_eq, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    · simp only [group, final, ← value_eq, beq_self_eq_true, Bool.true_and, Bool.and_true,
        beq_iff_eq, h2, ↓reduceIte]
      cases h0 : value c0 <;> cases h1 : value c1 <;> cases hc : value c2 <;>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      have := value_lt h0
      have := value_lt h1
      have := value_lt hc
      split
      · simp only [Option.some.injEq, List.cons.injEq, and_true]
        refine ⟨byte ?_, byte ?_⟩ <;> omega
      · rfl
  · have := group_quad c0 c1 c2 c3
    simp only [group, final, h3, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      beq_iff_eq, Bool.and_eq_true, and_false] at this ⊢
    exact this

theorem decode_eq : ∀ text : List Char, decode text = decodeWith standard text
  | c0 :: c1 :: c2 :: c3 :: rest => by
    simp only [decode, decodeWith, decode_eq rest]
    cases rest with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, group_final, decodeWith, Option.bind_eq_bind,
        Option.bind_some, List.append_nil]
      cases final standard c0 c1 c2 c3 <;> rfl
    | cons c rest => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, group_quad]
  | [_, _, _] | [_, _] | [_] | [] => rfl

theorem correct : CorrectDecoder decode := correctDecoder_iff.mpr (funext decode_eq)

end Steps.Proof.Decode.S3
