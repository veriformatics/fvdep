import Fvdep.Regexp.Escape.V1_0_0

/-! Proofs of `regexp.escape@1.0.0`'s obligations (phase 2). -/

namespace FvdepProofs.Regexp.Escape.V1_0_0

open Fvdep.Regexp.Escape.V1_0_0

theorem hexValue_hexDigit : ∀ d < 16, hexValue (hexDigit d) = some d := by decide

theorem hexDigit_plain :
    ∀ d < 16, (otherPunctuator (hexDigit d) || whiteSpace (hexDigit d)) = false := by decide

/-- A character is no surrogate. -/
theorem noSurrogate (c : Char) : c.toNat < 55296 ∨ 57343 < c.toNat := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  have e : c.val.toNat = c.toNat := rfl
  omega

/-- `\xHH` reads back. -/
theorem hexEscape_reads (c : Char) (hc : c.toNat ≤ 255) (p : List Char) :
    literalFrom .term (hexEscape c.toNat ++ p) = (literalFrom .term p).map fun t => c :: t := by
  have h1 := hexValue_hexDigit (c.toNat / 16) (by omega)
  have h2 := hexValue_hexDigit (c.toNat % 16) (by omega)
  have e : 16 * (c.toNat / 16) + c.toNat % 16 = c.toNat := by omega
  have hs := noSurrogate c
  simp [hexEscape, literalFrom, h1, h2, e, hs]

/-- `\uHHHH` reads back. -/
theorem unicodeEscape_reads (c : Char) (hc : c.toNat < 65536) (p : List Char) :
    literalFrom .term (unicodeEscape c.toNat ++ p) = (literalFrom .term p).map fun t => c :: t := by
  have h1 := hexValue_hexDigit (c.toNat / 4096) (by omega)
  have h2 := hexValue_hexDigit (c.toNat / 256 % 16) (by omega)
  have h3 := hexValue_hexDigit (c.toNat / 16 % 16) (by omega)
  have h4 := hexValue_hexDigit (c.toNat % 16) (by omega)
  have e :
    16 * (16 * (16 * (c.toNat / 4096) + c.toNat / 256 % 16) + c.toNat / 16 % 16) + c.toNat % 16 =
      c.toNat := by
    omega
  have hs := noSurrogate c
  simp [unicodeEscape, literalFrom, h1, h2, h3, h4, e, hs]

theorem escaped_small (c : Char) (h : (otherPunctuator c || whiteSpace c) = true) :
    c.toNat < 65536 := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [otherPunctuator, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
      decide
  · simp only [whiteSpace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- One encoded character before any pattern text reads as that character. -/
theorem encode_reads (c : Char) (p : List Char) :
    literalFrom .term (encode c ++ p) = (literalFrom .term p).map fun t => c :: t := by
  unfold encode
  split
  · rename_i h
    simp only [syntaxCharacter, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        rfl <;>
      rfl
  · rename_i hs
    split
    · rename_i q hq
      have hc := List.find?_some hq
      have hm := List.mem_of_find?_eq_some hq
      simp only [decide_eq_true_eq] at hc
      subst hc
      simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> rfl
    · split
      · rename_i h
        split
        · rename_i hc
          exact hexEscape_reads c hc p
        · exact unicodeEscape_reads c (escaped_small c h) p
      · have hb : c ≠ '\\' := by
          intro e
          subst e
          exact hs rfl
        simp only [List.cons_append, List.nil_append, literalFrom, hb, hs, Bool.false_eq_true,
          ↓reduceIte]

theorem tail_reads (cs p : List Char) :
    literalFrom .term (cs.flatMap encode ++ p) = (literalFrom .term p).map fun t => cs ++ t := by
  induction cs with
  | nil => simp
  | cons c cs
    ih =>
    rw [List.flatMap_cons, List.append_assoc, encode_reads, ih, Option.map_map]
    rfl

theorem digitOrLetter_small (c : Char) (h : digitOrLetter c = true) : c.toNat ≤ 255 := by
  simp only [digitOrLetter, Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  have e : c.val.toNat = c.toNat := rfl
  simp only [UInt32.le_iff_toNat_le, e] at h
  simp at h
  omega

theorem readsBack : Fvdep.Regexp.Escape.V1_0_0.readsBack := by
  intro s p
  cases s with
  | nil => simp [escape, literal]
  | cons c cs =>
    simp only [escape, literal, List.append_assoc]
    split
    · rename_i h
      rw [hexEscape_reads c (digitOrLetter_small c h), tail_reads, Option.map_map]
      rfl
    · rw [encode_reads, tail_reads, Option.map_map]
      rfl

theorem hexEscape_plain (n : Nat) (d : Char) (hn : n ≤ 255) (h : d ∈ hexEscape n) :
    (otherPunctuator d || whiteSpace d) = false := by
  simp only [hexEscape, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact hexDigit_plain _ (by omega)
  · exact hexDigit_plain _ (by omega)

theorem unicodeEscape_plain (n : Nat) (d : Char) (hn : n < 65536) (h : d ∈ unicodeEscape n) :
    (otherPunctuator d || whiteSpace d) = false := by
  simp only [unicodeEscape, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact hexDigit_plain _ (by omega)
  · exact hexDigit_plain _ (by omega)
  · exact hexDigit_plain _ (by omega)
  · exact hexDigit_plain _ (by omega)

/-- No character of one encoded character is an other punctuator, white space or line terminator. -/
theorem encode_plain (c d : Char) (h : d ∈ encode c) :
    (otherPunctuator d || whiteSpace d) = false := by
  unfold encode at h
  split at h
  · rename_i hs
    simp only [syntaxCharacter, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      Bool.or_eq_true, decide_eq_true_eq] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · decide
    · rcases hs with
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl <;>
        decide
  · split at h
    · rename_i q hq
      have hm := List.mem_of_find?_eq_some hq
      simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · decide
      · rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    · split at h
      · split at h
        · exact hexEscape_plain c.toNat d (by assumption) h
        · rename_i hc _
          exact unicodeEscape_plain c.toNat d (escaped_small c hc) h
      · rename_i hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        simpa using hc

theorem noOtherPunctuator : Fvdep.Regexp.Escape.V1_0_0.noOtherPunctuator := by
  intro s d h
  cases s with
  | nil => simp [escape] at h
  | cons c cs =>
    simp only [escape, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨x, _, h⟩
    · split at h
      · rename_i hc
        exact hexEscape_plain c.toNat d (digitOrLetter_small c hc) h
      · exact encode_plain c d h
    · exact encode_plain x d h

/-- An encoded character starts with a backslash or is itself. -/
theorem encode_head (c : Char) : ∃ d ds, encode c = d :: ds ∧ (d = '\\' ∨ d = c) := by
  unfold encode
  split
  · exact ⟨_, _, rfl, .inl rfl⟩
  · split
    · exact ⟨_, _, rfl, .inl rfl⟩
    · split
      · split
        · exact ⟨_, _, rfl, .inl rfl⟩
        · exact ⟨_, _, rfl, .inl rfl⟩
      · exact ⟨_, _, rfl, .inr rfl⟩

theorem headSafe : Fvdep.Regexp.Escape.V1_0_0.headSafe := by
  intro s d ds h
  have back : digitOrLetter '\\' = false := by decide
  cases s with
  | nil => simp [escape] at h
  | cons c cs =>
    simp only [escape] at h
    split at h
    · simp only [hexEscape, List.cons_append, List.cons.injEq] at h
      rw [← h.1]
      exact back
    · rename_i hc
      obtain ⟨x, xs, he, hx⟩ := encode_head c
      rw [he, List.cons_append, List.cons.injEq] at h
      rw [← h.1]
      rcases hx with rfl | rfl
      · exact back
      · simpa using hc

end FvdepProofs.Regexp.Escape.V1_0_0
