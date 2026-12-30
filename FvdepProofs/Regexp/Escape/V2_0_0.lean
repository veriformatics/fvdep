import Fvdep.Profile.V1_0_0
import Fvdep.Regexp.Escape.V2_0_0
import FvdepProofs.Regexp.Escape.V1_1_0

/-! Obligations of `Fvdep.Regexp.Escape.V2_0_0`, and its agreement with 1.1.0 on every text. -/

namespace FvdepProofs.Regexp.Escape.V2_0_0

open Fvdep.Abi.V1_1_0
open Fvdep.Regexp.Escape.V2_0_0

theorem correct : Correct escape := ⟨rfl, fun _ _ => rfl⟩

theorem oneResult : Fvdep.Regexp.Escape.V2_0_0.oneResult := by
  intro f
  constructor
  · rintro ⟨empty, first⟩
    funext string
    cases string with
    | nil => exact empty
    | cons unit rest => exact first unit rest
  · rintro rfl
    exact correct

/-! ## Bytes -/

theorem unit_bytes (unit : UInt16) :
    (unit % 256).toUInt8.toUInt16 + 256 * (unit / 256).toUInt8.toUInt16 = unit := by
  apply UInt16.toNat_inj.mp
  have := unit.toNat_lt
  simp
  omega

theorem stringOf_bytesOf (string : List UInt16) :
    stringOf (bytesOf string).data.toList = some string := by
  simp only [bytesOf]
  induction string with
  | nil => rfl
  | cons unit rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, stringOf, ih, Option.map_some,
      unit_bytes]

/-- The bytes that hold a string are its bytes. -/
theorem bytesOf_stringOf :
    ∀ (bytes : List UInt8) (string : List UInt16),
      stringOf bytes = some string → (bytesOf string).data.toList = bytes
  | [], string, h => by
    rw [stringOf, Option.some.injEq] at h
    subst h
    rfl
  | [_], _, h => by simp [stringOf] at h
  | low :: high :: rest, string, h => by
    rw [stringOf, Option.map_eq_some_iff] at h
    obtain ⟨tail, ht, rfl⟩ := h
    have ih := bytesOf_stringOf rest tail ht
    simp only [bytesOf] at ih ⊢
    rw [List.flatMap_cons, ih]
    have := low.toNat_lt
    have := high.toNat_lt
    have first : ((low.toUInt16 + 256 * high.toUInt16) % 256).toUInt8 = low := by
      apply UInt8.toNat_inj.mp
      simp
    have second : ((low.toUInt16 + 256 * high.toUInt16) / 256).toUInt8 = high := by
      apply UInt8.toNat_inj.mp
      simp
      omega
    simp only [first, second, List.cons_append, List.nil_append]

theorem stringOf_odd : ∀ bytes : List UInt8, stringOf bytes = none ↔ bytes.length % 2 = 1
  | [] => by simp [stringOf]
  | [_] => by simp [stringOf]
  | _ :: _ :: rest => by
    rw [stringOf, Option.map_eq_none_iff, stringOf_odd rest, List.length_cons, List.length_cons]
    omega

theorem oneResultBytes : Fvdep.Regexp.Escape.V2_0_0.oneResultBytes := by
  intro f
  constructor
  · rintro ⟨⟨program, right, same⟩, refused⟩
    rw [(oneResult program).mp right] at same
    funext input
    cases h : stringOf input.data.toList with
    | none =>
      rw [utf16le, h, Option.map_none]
      exact refused input ((stringOf_odd _).mp h)
    | some
      string =>
      have : bytesOf string = input := by
        have := bytesOf_stringOf _ _ h
        cases input
        cases e : bytesOf string
        simp_all
      rw [utf16le, h, Option.map_some, ← this]
      exact same string
  · rintro rfl
    refine ⟨⟨escape, correct, fun string => ?_⟩, fun input odd => ?_⟩
    · rw [utf16le, stringOf_bytesOf, Option.map_some]
    · rw [utf16le, (stringOf_odd _).mpr odd, Option.map_none]

/-! ## Agreement with 1.1.0 on every text -/

open Fvdep.Profile.V1_0_0 (utf16)
open Fvdep.Regexp.Escape

/-- §11.1.1, UTF16EncodeCodePoint: the code units of a character. -/
def unitsOf (c : Char) : List UInt16 :=
  if c.toNat < 65536 then [UInt16.ofNat c.toNat]
  else
    [UInt16.ofNat (55296 + (c.toNat - 65536) / 1024),
      UInt16.ofNat (56320 + (c.toNat - 65536) % 1024)]

theorem utf16_eq (text : List Char) : utf16 text = text.flatMap unitsOf := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    rw [utf16, ih, List.flatMap_cons, unitsOf]
    split <;> rfl

theorem not_surrogate (c : Char) (small : c.toNat < 65536) :
    isLeading c.toNat.toUInt16 = false ∧ isTrailing c.toNat.toUInt16 = false := by
  have valid : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
  simp only [isLeading, isTrailing, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    UInt16.le_iff_toNat_le]
  simp
  omega

theorem surrogates (c : Char) (large : ¬c.toNat < 65536) :
    isLeading (UInt16.ofNat (55296 + (c.toNat - 65536) / 1024)) = true ∧
      isTrailing (UInt16.ofNat (56320 + (c.toNat - 65536) % 1024)) = true := by
  have valid : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
  simp only [isLeading, isTrailing, Bool.and_eq_true, decide_eq_true_eq, UInt16.le_iff_toNat_le]
  simp
  omega

theorem characters_cons (c : Char) (rest : List UInt16) :
    characters (unitsOf c ++ rest) = unitsOf c :: characters rest := by
  by_cases small : c.toNat < 65536
  · have := not_surrogate c small
    simp only [unitsOf, small, ↓reduceIte, List.cons_append, List.nil_append]
    cases rest with
    | nil => rfl
    | cons next rest =>
      simp only [characters, this.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have := surrogates c small
    simp only [unitsOf, small, ↓reduceIte, List.cons_append, List.nil_append, characters, this.1,
      this.2, Bool.and_self]

theorem characters_text (text : List Char) :
    characters (text.flatMap unitsOf) = text.map unitsOf := by
  induction text with
  | nil => rfl
  | cons c rest ih => rw [List.flatMap_cons, characters_cons, ih, List.map_cons]

set_option maxRecDepth 40000 in
theorem written_special :
    ∀ c ∈ FvdepProofs.Regexp.Escape.V1_1_0.special,
      written (unitsOf c) = (V1_1_0.written c).flatMap unitsOf := by
  decide

set_option maxRecDepth 40000 in
theorem code_ascii :
    ∀ n : Fin 128,
      16 ≤ n.val →
        code (Char.ofNat n.val).toNat.toUInt16 =
          (V1_1_0.code (Char.ofNat n.val)).flatMap unitsOf := by
  decide

/-- The code units that `written` changes when they stand alone, surrogates aside. -/
def marked : List UInt16 := syntaxSigns ++ controls.map Prod.fst ++ otherSigns ++ spaces

theorem marked_eq :
    marked = FvdepProofs.Regexp.Escape.V1_1_0.special.map fun c => c.toNat.toUInt16 := by decide

theorem special_small : ∀ c ∈ FvdepProofs.Regexp.Escape.V1_1_0.special, c.toNat < 65536 := by decide

theorem unmarked (c : Char) (small : c.toNat < 65536)
    (plain : c ∉ FvdepProofs.Regexp.Escape.V1_1_0.special) : c.toNat.toUInt16 ∉ marked := by
  intro m
  rw [marked_eq, List.mem_map] at m
  obtain ⟨d, hd, same⟩ := m
  have := special_small d hd
  have eq := congrArg UInt16.toNat same
  simp at eq
  have : d.toNat = c.toNat := by omega
  exact plain (Char.toNat_inj.mp this ▸ hd)

theorem plain_unit (unit : UInt16) (plain : unit ∉ marked) (leading : isLeading unit = false)
    (trailing : isTrailing unit = false) : written [unit] = [unit] := by
  simp only [marked, List.mem_append, not_or] at plain
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := plain
  have s1 : syntaxSigns.contains unit = false := by simpa using h1
  have s3 : otherSigns.contains unit = false := by simpa using h3
  have s4 : spaces.contains unit = false := by simpa using h4
  have s2 : controls.lookup unit = none := by
    simp only [controls, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at h2
    simp [controls, List.lookup, h2, beq_eq_false_iff_ne.mpr]
  simp only [written, isSurrogate, s1, s2, s3, s4, leading, trailing, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]

theorem plain_text (c : Char) (plain : c ∉ FvdepProofs.Regexp.Escape.V1_1_0.special) :
    V1_1_0.written c = [c] := by
  simp only [FvdepProofs.Regexp.Escape.V1_1_0.special, List.mem_append, not_or] at plain
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := plain
  have s1 : V1_1_0.syntaxSigns.contains c = false := by simpa using h1
  have s3 : V1_1_0.otherSigns.contains c = false := by simpa using h3
  have s4 : V1_1_0.spaces.contains c.toNat = false := by
    rw [List.contains_eq_mem, decide_eq_false_iff_not]
    intro m
    exact h4 (List.mem_map.mpr ⟨c.toNat, m, Char.ofNat_toNat c⟩)
  have s2 : V1_1_0.controls.lookup c = none := by
    simp only [V1_1_0.controls, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at h2
    simp [V1_1_0.controls, List.lookup, h2, beq_eq_false_iff_ne.mpr]
  simp only [V1_1_0.written, s1, s2, s3, s4, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

theorem written_eq (c : Char) : written (unitsOf c) = (V1_1_0.written c).flatMap unitsOf := by
  by_cases h : c ∈ FvdepProofs.Regexp.Escape.V1_1_0.special
  · exact written_special c h
  · rw [plain_text c h, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases small : c.toNat < 65536
    · simp only [unitsOf, small, ↓reduceIte]
      exact plain_unit _ (unmarked c small h) (not_surrogate c small).1 (not_surrogate c small).2
    · simp only [unitsOf, small, ↓reduceIte, written]

theorem first_eq (c : Char) (rest : List UInt16) :
    escape (unitsOf c ++ rest) =
      (if c.isAlphanum then (V1_1_0.code c).flatMap unitsOf else written (unitsOf c)) ++
        (characters rest).flatMap written := by
  by_cases h : c.isAlphanum = true
  · have small : 16 ≤ c.toNat ∧ c.toNat < 128 := by
      simp only [Char.isAlphanum, Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have e : c.val.toNat = c.toNat := rfl
      simp only [UInt32.le_iff_toNat_le, e] at h
      simp at h
      omega
    have same : isAsciiLetterOrDigit c.toNat.toUInt16 = true := by
      simp only [Char.isAlphanum, Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have e : c.val.toNat = c.toNat := rfl
      simp only [UInt32.le_iff_toNat_le, e] at h
      simp at h
      simp only [isAsciiLetterOrDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        UInt16.le_iff_toNat_le]
      simp
      omega
    have low : c.toNat < 65536 := by omega
    have table := code_ascii ⟨c.toNat, small.2⟩ small.1
    simp only [Char.ofNat_toNat] at table
    simp only [unitsOf, low, ↓reduceIte, List.cons_append, List.nil_append, escape, same, h, table]
  · have other : ∀ unit rest', unitsOf c = unit :: rest' → isAsciiLetterOrDigit unit = false := by
      intro unit rest' e
      have valid : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
      by_cases low : c.toNat < 65536
      · simp only [unitsOf, low, ↓reduceIte, List.cons.injEq] at e
        rw [← e.1]
        simp only [Char.isAlphanum, Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        have e : c.val.toNat = c.toNat := rfl
        simp only [UInt32.le_iff_toNat_le, e] at h
        simp at h
        simp only [isAsciiLetterOrDigit, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, UInt16.le_iff_toNat_le]
        simp
        omega
      · simp only [unitsOf, low, ↓reduceIte, List.cons.injEq] at e
        rw [← e.1]
        simp only [isAsciiLetterOrDigit, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, UInt16.le_iff_toNat_le]
        simp
        omega
    have whole := characters_cons c rest
    cases e : unitsOf c with
    | nil =>
      simp [unitsOf] at e; split at e <;> simp at e
    | cons unit rest' =>
      rw [e] at whole
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.cons_append, escape, other unit rest' e]
      rw [← List.cons_append, whole, List.flatMap_cons]

/-- On every text, the result is the one of 1.1.0. -/
theorem onText (text : List Char) : escape (utf16 text) = utf16 (V1_1_0.escape text) := by
  rw [utf16_eq, utf16_eq]
  cases text with
  | nil => rfl
  | cons c
    rest =>
    have others :
      (characters (rest.flatMap unitsOf)).flatMap written =
        (rest.flatMap V1_1_0.written).flatMap unitsOf := by
      rw [characters_text]
      induction rest with
      | nil => rfl
      | cons d rest ih =>
        simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, ih, written_eq]
    rw [List.flatMap_cons, first_eq, others, V1_1_0.escape, List.flatMap_append]
    split
    · rfl
    · rw [written_eq]

end FvdepProofs.Regexp.Escape.V2_0_0
