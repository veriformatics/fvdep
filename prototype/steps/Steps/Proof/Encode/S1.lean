import Steps.Base64.Encode.S1
import Steps.Proof.Text

namespace Steps.Proof.Encode.S1

open Steps.Base64 Steps.Base64.Encode.S1
open Fvdep.Base64.Rfc4648.V1_0_0 (sextets encodeBits standard)

theorem sixes_eq (d : List Bool) :
    sixes d = (sextets d).map fun g => g ++ List.replicate (6 - g.length) false := by
  fun_induction sixes d with
  | case1 a b c d e f rest ih => simp [sextets, ih]
  | case2 => rfl
  | case3 short h1 h2 =>
    rcases short with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, r⟩⟩⟩⟩⟩⟩
    · exact absurd rfl h2
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (h1 a b c d e f r)

theorem encode_eq (b : List UInt8) : encode b = encodeBits standard b := by
  have hp : ∀ n : Nat, 3 * n % 4 = (4 - n % 4) % 4 := by omega
  simp only [encode, encodeBits, sixes_eq, List.map_map, List.length_map, hp]
  rfl

theorem correct : CorrectEncoder encode :=
  correctEncoder_iff.mpr <| funext fun b =>
    (encode_eq b).trans (FvdepProofs.Base64.Rfc4648.V1_0_0.encodeWith_encodeBits _ b).symm

/-- A program is correct exactly when it always gives the result of step 1. -/
theorem only (f : List UInt8 → List Char) : CorrectEncoder f ↔ f = encode := by
  rw [correctEncoder_iff, correctEncoder_iff.mp correct]

end Steps.Proof.Encode.S1
