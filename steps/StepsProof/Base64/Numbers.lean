import StepsProof.Base64.Bytes

/-! What the proofs of the decoders share. A table gives each byte the number of its symbol, or 64.
These lemmas say what four such numbers make. -/

namespace StepsProof.Base64

open Fvdep.Base64.Rfc4648.V1_1_0

/-! ## The number of a symbol, as a byte -/

/-- The number of the symbol that a byte is, or 64 for a byte that is no symbol. -/
def place (a : Vector Char 64) (c : UInt8) : UInt8 := (a.toList.idxOf (chr c)).toUInt8

theorem place_toNat (a : Vector Char 64) (c : UInt8) :
    (place a c).toNat = a.toList.idxOf (chr c) := by
  have h : a.toList.idxOf (chr c) ≤ 64 := by
    simpa using List.idxOf_le_length (l := a.toList) (a := chr c)
  simp only [place, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  omega

theorem number_chr (a : Vector Char 64) (c : UInt8) :
    number a (chr c) = if place a c < 64 then some (place a c).toNat else none := by
  have size : a.toList.length = 64 := by simp
  by_cases h : chr c ∈ a.toList
  · have lt := List.idxOf_lt_length_of_mem h
    have small : place a c < 64 := by
      rw [UInt8.lt_iff_toNat_lt, place_toNat]
      exact Nat.lt_of_lt_of_eq lt size
    rw [ite_eq_left small, place_toNat, number, List.idxOf?_eq_some_iff]
    exact ⟨lt, by simp, fun j hj => by simpa using List.not_of_lt_findIdx hj⟩
  · have none : number a (chr c) = none := List.idxOf?_eq_none_iff.mpr h
    have large : ¬place a c < 64 := by
      rw [UInt8.lt_iff_toNat_lt, place_toNat, List.idxOf_eq_length h]
      exact Nat.not_lt.mpr (Nat.le_of_eq size.symm)
    rw [none, ite_eq_right large]

/-- A byte read, with a range check, from a table that a function made. -/
theorem get_ofFn {size : Nat} (f : Fin size → UInt8) (n : UInt8) (h : n.toNat < size) :
    (ByteArray.mk (Array.ofFn f)).get! n.toNat = f ⟨n.toNat, h⟩ := by
  show (Array.ofFn f)[n.toNat]! = _
  rw [getElem!_pos _ _ (by simpa using h), Array.getElem_ofFn]

theorem or_lt (x y : UInt8) : x ||| y < 64 ↔ x < 64 ∧ y < 64 := by
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_or]
  constructor
  · intro h
    exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro h
    exact Nat.or_lt_two_pow (n := 6) h.1 h.2

set_option maxRecDepth 10000 in
/-- The byte 61 is `=`. -/
theorem chr_pad (c : UInt8) : (chr c == '=') = (c == 61) := by
  have h : ∀ n : Fin 256, (chr n.val.toUInt8 == '=') = (n.val.toUInt8 == 61) := by decide
  simpa using h ⟨c.toNat, c.toNat_lt⟩

/-! ## Four numbers -/

/-- The next four elements of a list. -/
theorem drop_four {α : Type} {l : List α} {i : Nat} (h : i + 4 ≤ l.length) :
    l.drop i = l[i] :: l[i + 1] :: l[i + 2] :: l[i + 3] :: l.drop (i + 4) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
    List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
    List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega)]

theorem drop_more {α β : Type} {l : List α} {i : Nat} (f : α → β) (h : i < l.length) :
    ((l.drop i).map f).isEmpty = false := by
  simp only [List.isEmpty_map, List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]
  omega

/-- Three bytes from the numbers of four symbols. -/
def three (x y z w : UInt8) : List UInt8 := [x * 4 + y / 16, y * 16 + z / 4, z * 64 + w]

/-- A group that is not the last one. -/
theorem group_bytes (a : Vector Char 64) (c0 c1 c2 c3 : UInt8) :
    group a (chr c0) (chr c1) (chr c2) (chr c3) false =
      if place a c0 ||| place a c1 ||| place a c2 ||| place a c3 < 64 then
        some (three (place a c0) (place a c1) (place a c2) (place a c3))
      else none := by
  simp only [group, number_chr, or_lt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : place a c0 < 64 <;> by_cases h1 : place a c1 < 64 <;>
    by_cases h2 : place a c2 < 64 <;>
    by_cases h3 : place a c3 < 64 <;>
    simp only [h0, h1, h2, h3, ↓reduceIte, and_self, and_true, and_false, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none]
  simp only [UInt8.lt_iff_toNat_lt] at h0 h1 h2 h3
  simp only [three, Option.some.injEq, List.cons.injEq, and_true, ← UInt8.toNat_inj]
  simp at h0 h1 h2 h3 ⊢
  omega

/-- What the steps write for the last four symbols. -/
def lastBytes (value : UInt8 → UInt8) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=
  let x := value c0
  let y := value c1
  if c3 = 61 then
    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none
    else
      let z := value c2
      if x ||| y ||| z < 64 && z % 4 = 0 then
        some ((out.push (x * 4 + y / 16)).push (y * 16 + z / 4))
      else none
  else
    let z := value c2
    let w := value c3
    if x ||| y ||| z ||| w < 64 then
      some (((out.push (x * 4 + y / 16)).push (y * 16 + z / 4)).push (z * 64 + w))
    else none

theorem lastBytes_group (a : Vector Char 64) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :
    (lastBytes (place a) c0 c1 c2 c3 out).map (·.data.toList) =
      (group a (chr c0) (chr c1) (chr c2) (chr c3) true).map (out.data.toList ++ ·) := by
  by_cases h3 : c3 = 61
  · subst h3
    by_cases h2 : c2 = 61
    · subst h2
      simp only [lastBytes, group, chr_pad, beq_self_eq_true, Bool.and_self, ↓reduceIte, number_chr,
        or_lt, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h0 : place a c0 < 64 <;> by_cases h1 : place a c1 < 64 <;>
        simp only [h0, h1, ↓reduceIte, and_self, and_false, false_and, true_and,
          Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none]
      simp only [UInt8.lt_iff_toNat_lt] at h0 h1
      by_cases hz : place a c1 % 16 = 0
      · have hz' : (place a c1).toNat % 16 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_some, ByteArray.data_push, Array.toList_push,
          Option.some.injEq, List.append_cancel_left_eq, List.cons.injEq, and_true,
          ← UInt8.toNat_inj]
        simp at h0 h1 ⊢
      · have hz' : ¬(place a c1).toNat % 16 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_none]
    · have h2' : (c2 == 61) = false := by simpa using h2
      simp only [lastBytes, group, chr_pad, beq_self_eq_true, h2, h2', Bool.and_false,
        Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, number_chr, or_lt,
        Bool.and_eq_true, decide_eq_true_eq]
      by_cases h0 : place a c0 < 64 <;> by_cases h1 : place a c1 < 64 <;>
        by_cases hc : place a c2 < 64 <;>
        simp only [h0, h1, hc, ↓reduceIte, and_self, and_false, false_and, true_and,
          Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none]
      simp only [UInt8.lt_iff_toNat_lt] at h0 h1 hc
      by_cases hz : place a c2 % 4 = 0
      · have hz' : (place a c2).toNat % 4 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_some, ByteArray.data_push, Array.toList_push,
          List.append_assoc, List.cons_append, List.nil_append, Option.some.injEq,
          List.append_cancel_left_eq, List.cons.injEq, and_true, ← UInt8.toNat_inj]
        simp at h0 h1 hc ⊢
        omega
      · have hz' : ¬(place a c2).toNat % 4 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_none]
  · have h3' : (c3 == 61) = false := by simpa using h3
    have same :
      group a (chr c0) (chr c1) (chr c2) (chr c3) true =
        group a (chr c0) (chr c1) (chr c2) (chr c3) false := by
      simp only [group, chr_pad, h3', Bool.and_false, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte]
    rw [same, group_bytes]
    simp only [lastBytes, h3, ↓reduceIte, three]
    split <;> simp [ByteArray.data_push]

theorem decodeWith_last {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : Char) :
    decodeWith a [c0, c1, c2, c3] = group a c0 c1 c2 c3 true := by
  rw [decodeWith_four good, List.isEmpty_nil, decodeWith_nil]
  cases group a c0 c1 c2 c3 true <;>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, List.append_nil]

theorem lastBytes_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :
    (lastBytes (place a) c0 c1 c2 c3 out).map (·.data.toList) =
      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by
  rw [decodeWith_last good, lastBytes_group]

end StepsProof.Base64
