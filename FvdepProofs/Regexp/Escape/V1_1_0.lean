import Fvdep.Regexp.Escape.V1_1_0
import FvdepProofs.Regexp.Escape.V1_0_0

/-! Obligations of `Fvdep.Regexp.Escape.V1_1_0`, and its equality with 1.0.0. -/

namespace FvdepProofs.Regexp.Escape.V1_1_0

open Fvdep.Regexp.Escape.V1_1_0

theorem correct : Correct escape := ⟨rfl, fun _ _ => rfl⟩

theorem oneResult : Fvdep.Regexp.Escape.V1_1_0.oneResult := by
  intro f
  constructor
  · rintro ⟨empty, first⟩
    funext text
    cases text with
    | nil => exact empty
    | cons c rest => exact first c rest
  · rintro rfl
    exact correct

/-- The characters that are not written as they are. -/
def special : List Char :=
  syntaxSigns ++ controls.map Prod.fst ++ otherSigns ++ spaces.map Char.ofNat

set_option maxRecDepth 20000 in
theorem written_special : ∀ c ∈ special, written c = Fvdep.Regexp.Escape.V1_0_0.encode c := by
  decide

set_option maxRecDepth 20000 in
theorem code_ascii :
    ∀ n : Fin 128,
      16 ≤ n.val → code (Char.ofNat n.val) = Fvdep.Regexp.Escape.V1_0_0.hexEscape n.val := by
  decide

theorem written_eq (c : Char) : written c = Fvdep.Regexp.Escape.V1_0_0.encode c := by
  by_cases h : c ∈ special
  · exact written_special c h
  · simp only [special, List.mem_append, not_or] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have s1 : syntaxSigns.contains c = false := by simpa using h1
    have s3 : otherSigns.contains c = false := by simpa using h3
    have s4 : spaces.contains c.toNat = false := by
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      intro m
      exact h4 (List.mem_map.mpr ⟨c.toNat, m, Char.ofNat_toNat c⟩)
    have s2 : controls.lookup c = none := by
      simp only [controls, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at h2
      simp [controls, List.lookup, h2, beq_eq_false_iff_ne.mpr]
    have new : written c = [c] := by
      simp only [written, s1, s2, s3, s4, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have o1 : (Fvdep.Regexp.Escape.V1_0_0.syntaxCharacter c || decide (c = '/')) = false := by
      have all :
        ∀ d ∈ ['^', '$', '\\', '.', '*', '+', '?', '(', ')', '[', ']', '{', '}', '|', '/'],
          d ∈ syntaxSigns := by
        decide
      have this := fun m => h1 (all c m)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, imp_false] at this
      simp [Fvdep.Regexp.Escape.V1_0_0.syntaxCharacter, this]
    have o2 : (Fvdep.Regexp.Escape.V1_0_0.controls.find? fun p => p.2 = c) = none := by
      simp only [controls, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at h2
      simp [Fvdep.Regexp.Escape.V1_0_0.controls, List.find?, Ne.symm h2.1, Ne.symm h2.2.1,
        Ne.symm h2.2.2.1, Ne.symm h2.2.2.2.1, Ne.symm h2.2.2.2.2]
    have o3 : Fvdep.Regexp.Escape.V1_0_0.otherPunctuator c = false := by
      have :
        c ∉ [',', '-', '=', '<', '>', '#', '&', '!', '%', ':', ';', '@', '~', '\'', '`', '"'] := by
        intro m
        apply h3
        revert m
        have same :
          ∀ d ∈ [',', '-', '=', '<', '>', '#', '&', '!', '%', ':', ';', '@', '~', '\'', '`', '"'],
            d ∈ otherSigns := by
          decide
        exact same c
      simpa [Fvdep.Regexp.Escape.V1_0_0.otherPunctuator] using this
    have o4 : Fvdep.Regexp.Escape.V1_0_0.whiteSpace c = false := by
      have no : ∀ n ∈ [9, 10, 11, 12, 13] ++ spaces, c.toNat ≠ n := by
        intro n m e
        rcases List.mem_append.mp m with m | m
        · apply h2
          have small : ∀ n ∈ [9, 10, 11, 12, 13], Char.ofNat n ∈ controls.map Prod.fst := by decide
          have := small n m
          rwa [← e, Char.ofNat_toNat] at this
        · exact h4 (List.mem_map.mpr ⟨n, m, by rw [← e, Char.ofNat_toNat]⟩)
      simp only [spaces, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq] at no
      simp only [Fvdep.Regexp.Escape.V1_0_0.whiteSpace, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    rw [new]
    simp only [Fvdep.Regexp.Escape.V1_0_0.encode, o1, o2, o3, o4, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]

theorem code_eq {c : Char} (h : c.isAlphanum = true) :
    code c = Fvdep.Regexp.Escape.V1_0_0.hexEscape c.toNat := by
  have small : 16 ≤ c.toNat ∧ c.toNat < 128 := by
    simp only [Char.isAlphanum, Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have e : c.val.toNat = c.toNat := rfl
    simp only [UInt32.le_iff_toNat_le, e] at h
    simp at h
    omega
  have := code_ascii ⟨c.toNat, small.2⟩ small.1
  simpa only [Char.ofNat_toNat] using this

/-- The 1.0.0 program is the same function. -/
theorem same : escape = Fvdep.Regexp.Escape.V1_0_0.escape := by
  funext text
  cases text with
  | nil => rfl
  | cons c
    rest =>
    have table : written = Fvdep.Regexp.Escape.V1_0_0.encode := funext written_eq
    have first : Fvdep.Regexp.Escape.V1_0_0.digitOrLetter c = c.isAlphanum := Bool.or_comm _ _
    simp only [escape, Fvdep.Regexp.Escape.V1_0_0.escape, table, first]
    split
    · rw [code_eq (by assumption)]
    · rfl

end FvdepProofs.Regexp.Escape.V1_1_0
