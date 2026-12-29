import Fvdep.Regexp.Escape.V1_1_0
import Steps.Regexp.Escape.Common

namespace StepsProof.Regexp.Escape.Common

open Fvdep.Regexp.Escape.V1_1_0 (written)
open Steps.Regexp.Escape.Common (writtenFast)

theorem ascii {c : Char} (h : c.isAlphanum = true) : c.toNat < 128 := by
  simp only [Char.isAlphanum, Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  have e : c.val.toNat = c.toNat := rfl
  simp [e] at h
  omega

set_option maxRecDepth 20000 in
/-- The contract writes a letter and a digit as they are. -/
theorem written_common :
    ∀ n : Fin 128,
      (Char.ofNat n.val).isAlphanum = true → written (Char.ofNat n.val) = [Char.ofNat n.val] := by
  decide

theorem writtenFast_eq : writtenFast = written := by
  funext c
  rw [writtenFast]
  split
  · rename_i h
    have := written_common ⟨c.toNat, ascii h⟩
    rw [Char.ofNat_toNat] at this
    exact (this h).symm
  · rfl

theorem escape : Steps.Regexp.Escape.Common.escape = Fvdep.Regexp.Escape.V1_1_0.escape := by
  funext text
  cases text with
  | nil => rfl
  | cons first rest =>
    rw [Steps.Regexp.Escape.Common.escape, writtenFast_eq, Fvdep.Regexp.Escape.V1_1_0.escape]

end StepsProof.Regexp.Escape.Common
