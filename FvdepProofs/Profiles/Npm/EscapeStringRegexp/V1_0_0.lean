import Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0

/-! Proofs of `npm:escape-string-regexp@5.0.0` 1.0.0's claims (phase 2): the two passes of the
package = one pass (`model_onePass`); outside both guards the contract escapes the same characters
the same way (`encode_rule`, `escape_rules`), + one pass over code units = one pass over
characters (`syntaxOnly_utf16`). -/

namespace FvdepProofs.Profiles.Npm.EscapeStringRegexp.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0
open Fvdep.Regexp.Escape.V1_0_0

/-- The two `replace` calls = one pass. -/
theorem model_onePass (s : List UInt16) : escapeStringRegexp s = syntaxOnly s := by
  induction s with
  | nil => rfl
  | cons u us
    ih =>
    have split :
      escapeStringRegexp (u :: us) =
        dashed (if special u then [92, u] else [u]) ++ escapeStringRegexp us := by
      simp only [escapeStringRegexp, backslashed, dashed, List.flatMap_cons, List.flatMap_append]
    rw [split, ih]
    simp only [syntaxOnly, List.flatMap_cons]
    congr 1
    by_cases h : u = 45
    · subst h
      rfl
    · by_cases hs : special u = true
      · simp [dashed, hs, h]
      · simp [dashed, hs, h]

/-- The package's rule on one character. -/
def rule (c : Char) : List Char :=
  if c = '-' then ['\\', 'x', '2', 'd'] else if syntaxCharacter c then ['\\', c] else [c]

theorem utf16_append (a b : List Char) : utf16 (a ++ b) = utf16 a ++ utf16 b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, utf16, ih]
    split <;> rfl

theorem unit_eq {c d : Char} (hc : c.toNat < 65536) (hd : d.toNat < 65536) :
    UInt16.ofNat c.toNat = UInt16.ofNat d.toNat ↔ c = d := by
  constructor
  · intro h
    have e := congrArg UInt16.toNat h
    simp only [UInt16.toNat_ofNat'] at e
    have : c.toNat = d.toNat := by omega
    exact Char.toNat_inj.mp this
  · rintro rfl
    rfl

/-- The package's class = the contract's syntax characters. -/
theorem special_unit (c : Char) (hc : c.toNat < 65536) :
    special (UInt16.ofNat c.toNat) = syntaxCharacter c := by
  have hu : (UInt16.ofNat c.toNat).toNat = c.toNat := by
    rw [UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt hc
  rw [Bool.eq_iff_iff]
  simp only [special, syntaxCharacter, List.contains_eq_mem, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq, ← UInt16.toNat_inj, ← Char.toNat_inj, hu]
  simp only [UInt16.reduceToNat, Char.reduceToNat]
  omega

/-- A code unit past ASCII is neither `-` nor in the class. -/
theorem high_unit (u : UInt16) (h : 128 ≤ u.toNat) : u ≠ 45 ∧ special u = false := by
  constructor
  · rintro rfl
    simp at h
  · rw [Bool.eq_false_iff]
    intro hs
    simp only [special, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq, ← UInt16.toNat_inj] at hs
    simp only [UInt16.reduceToNat] at hs
    omega

/-- One pass over code units = one pass over characters. -/
theorem syntaxOnly_utf16 (cs : List Char) : syntaxOnly (utf16 cs) = utf16 (cs.flatMap rule) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, utf16_append, ← ih]
    by_cases hc : c.toNat < 65536
    · have e : utf16 (c :: cs) = UInt16.ofNat c.toNat :: utf16 cs := by simp [utf16, hc]
      rw [e]
      simp only [syntaxOnly, List.flatMap_cons]
      congr 1
      by_cases hd : c = '-'
      · subst hd
        rfl
      · have hu : UInt16.ofNat c.toNat ≠ 45 := fun h =>
          hd ((unit_eq hc (d := '-') (by decide)).mp h)
        rw [special_unit c hc]
        simp only [hu, ↓reduceIte, rule, hd]
        split
        · have b : ('\\' : Char).toNat < 65536 := by decide
          simp only [utf16, hc, b, ↓reduceIte]
          rfl
        · simp only [utf16, hc, ↓reduceIte]
    · have hv := c.valid
      simp only [UInt32.isValidChar, Nat.isValidChar] at hv
      have ev : c.val.toNat = c.toNat := rfl
      have e (rest : List Char) :
        utf16 (c :: rest) =
          UInt16.ofNat (55296 + (c.toNat - 65536) / 1024) ::
            UInt16.ofNat (56320 + (c.toNat - 65536) % 1024) :: utf16 rest := by
        simp [utf16, hc]
      have hi :=
        high_unit (UInt16.ofNat (55296 + (c.toNat - 65536) / 1024))
          (by
            rw [UInt16.toNat_ofNat']
            omega)
      have lo :=
        high_unit (UInt16.ofNat (56320 + (c.toNat - 65536) % 1024))
          (by
            rw [UInt16.toNat_ofNat']
            omega)
      have hd : c ≠ '-' := by
        rintro rfl
        exact hc (by decide)
      have hs : syntaxCharacter c = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [syntaxCharacter, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_true_eq, ← Char.toNat_inj] at h
        simp only [Char.reduceToNat] at h
        omega
      have hr : rule c = [c] := by simp [rule, hd, hs]
      rw [hr, e cs, e []]
      simp only [syntaxOnly, List.flatMap_cons, hi.1, hi.2, lo.1, lo.2, ↓reduceIte,
        Bool.false_eq_true, utf16, List.cons_append, List.nil_append]

/-- A control character with an escape letter is white space. -/
theorem controls_white : ∀ p ∈ controls, whiteSpace p.2 = true := by decide

/-- Outside `bare` the contract encodes a character as the package does. -/
theorem encode_rule (c : Char) (h : bare c = false) : encode c = rule c := by
  by_cases hd : c = '-'
  · subst hd
    decide
  · simp only [bare, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
      bne_eq_false_iff_eq, hd, false_or] at h
    obtain ⟨hslash, hp, hw⟩ := h
    have hf : controls.find? (fun p => p.2 = c) = none := by
      rw [List.find?_eq_none]
      intro p hm he
      have := controls_white p hm
      simp only [decide_eq_true_eq] at he
      rw [he, hw] at this
      exact absurd this (by decide)
    simp only [encode, rule, hslash, decide_false, Bool.or_false, hd, ↓reduceIte, hf, hp, hw,
      Bool.false_eq_true]

theorem tail_rules (cs : List Char) (h : cs.any bare = false) :
    cs.flatMap encode = cs.flatMap rule := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.flatMap_cons, List.flatMap_cons, encode_rule c h.1, ih h.2]

/-- Outside both guards the contract applies the package's rule. -/
theorem escape_rules (cs : List Char) (h1 : cs.any bare = false)
    (h2 : cs.head?.any digitOrLetter = false) : escape cs = cs.flatMap rule := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [List.head?_cons, Option.any_some] at h2
    rw [← tail_rules _ h1]
    simp only [escape, h2, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]

theorem escapeExact : Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.escapeExact := by
  intro s _
  unfold expected
  by_cases h1 : loneSurrogateGuard s = true
  · simp [pick, h1, model_onePass]
  have h1' : loneSurrogateGuard s = false := by simpa using h1
  by_cases h2 : fewerEscapesGuard s = true
  · simp [pick, h1', h2, model_onePass]
  have h2' : fewerEscapesGuard s = false := by simpa using h2
  have hs : utf16 (scalars s) = s := by simpa [loneSurrogateGuard] using h1'
  simp only [fewerEscapesGuard, Bool.or_eq_false_iff] at h2'
  simp only [pick, h1', fewerEscapesGuard, h2'.1, h2'.2, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, scalarsIn, Option.map_some, unitsOut, model_onePass]
  rw [escape_rules _ h2'.1 h2'.2, ← syntaxOnly_utf16, hs]

theorem loneSurrogateClaim : Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.loneSurrogateClaim := by
  unfold Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.loneSurrogateClaim Witness
  decide

theorem fewerEscapesClaim : Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.fewerEscapesClaim := by
  unfold Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.fewerEscapesClaim Witness
  decide

end FvdepProofs.Profiles.Npm.EscapeStringRegexp.V1_0_0
