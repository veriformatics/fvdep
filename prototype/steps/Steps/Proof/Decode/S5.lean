import Steps.Base64.Decode.S5
import Steps.Proof.Bytes

namespace Steps.Proof.Decode.S5

open Steps.Base64 Steps.Base64.Decode.S5
open Fvdep.Base64.Rfc4648.V1_0_0 (decodeWith quad final standard)

/-- The number that the statement gives to a character. -/
def number (c : Char) : Option Nat := Fvdep.Base64.Rfc4648.V1_0_0.value standard c

set_option maxRecDepth 100000 in
theorem number_eq (c : UInt8) :
    number (chr c) = if value c < 64 then some (value c).toNat else none := by
  have all : ∀ n : Fin 256, number (chr n.val.toUInt8) =
      if values.get! n.val < 64 then some (values.get! n.val).toNat else none := by decide
  have h := all ⟨c.toNat, c.toNat_lt⟩
  rw [show (⟨c.toNat, c.toNat_lt⟩ : Fin 256).val.toUInt8 = c from UInt8.ofNat_toNat] at h
  have e : value c = values.get! c.toNat := (getElem!_pos values.data c.toNat _).symm
  rw [e]
  exact h

set_option maxRecDepth 10000 in
theorem pad (c : UInt8) : chr c = '=' ↔ c = 61 := by
  have h : ∀ n : Fin 256, chr n.val.toUInt8 = '=' ↔ n.val.toUInt8 = 61 := by decide
  simpa using h ⟨c.toNat, c.toNat_lt⟩

theorem or_lt (x y : UInt8) : x ||| y < 64 ↔ x < 64 ∧ y < 64 := by
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_or]
  constructor
  · intro h
    exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro h
    exact Nat.or_lt_two_pow (n := 6) h.1 h.2

theorem quad_eq (a b c d : UInt8) : quad standard (chr a) (chr b) (chr c) (chr d) =
    if value a ||| value b ||| value c ||| value d < 64 then
      some [value a * 4 + value b / 16, value b % 16 * 16 + value c / 4,
        value c % 4 * 64 + value d]
    else none := by
  simp only [quad, ← number.eq_1, number_eq, or_lt]
  by_cases ha : value a < 64 <;> by_cases hb : value b < 64 <;> by_cases hc : value c < 64 <;>
    by_cases hd : value d < 64 <;>
    simp only [ha, hb, hc, hd, ↓reduceIte, and_self, and_true, and_false, Bind.bind, Option.bind]
  simp only [UInt8.lt_iff_toNat_lt] at ha hb hc hd
  simp only [Option.some.injEq, List.cons.injEq, and_true, ← UInt8.toNat_inj]
  simp at ha hb hc hd ⊢
  omega

theorem last_eq (a b c d : UInt8) (out : ByteArray) : (last a b c d out).map (·.data.toList) =
    (final standard (chr a) (chr b) (chr c) (chr d)).map (out.data.toList ++ ·) := by
  simp only [last, final, pad, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h3 : d = 61
  · by_cases h2 : c = 61
    · simp only [h3, h2, ↓reduceIte, ← number.eq_1, number_eq, or_lt]
      by_cases ha : value a < 64 <;> by_cases hb : value b < 64 <;>
        simp only [ha, hb, ↓reduceIte, and_self, and_false, false_and, true_and, Bind.bind,
          Option.bind, Option.map_none]
      simp only [UInt8.lt_iff_toNat_lt] at ha hb
      by_cases hz : value b % 16 = 0
      · have hz' : (value b).toNat % 16 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_some, ByteArray.data_push, Array.toList_push,
          Option.some.injEq, List.append_cancel_left_eq, List.cons.injEq, and_true,
          ← UInt8.toNat_inj]
        simp at ha hb ⊢
      · have hz' : ¬(value b).toNat % 16 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_none]
    · simp only [h3, h2, ↓reduceIte, ← number.eq_1, number_eq, or_lt]
      by_cases ha : value a < 64 <;> by_cases hb : value b < 64 <;> by_cases hc : value c < 64 <;>
        simp only [ha, hb, hc, ↓reduceIte, and_self, and_false, false_and, true_and, Bind.bind,
          Option.bind, Option.map_none]
      simp only [UInt8.lt_iff_toNat_lt] at ha hb hc
      by_cases hz : value c % 4 = 0
      · have hz' : (value c).toNat % 4 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_some, ByteArray.data_push, Array.toList_push,
          List.append_assoc, List.cons_append, List.nil_append, Option.some.injEq,
          List.append_cancel_left_eq, List.cons.injEq, and_true, ← UInt8.toNat_inj]
        simp at ha hb hc ⊢
        omega
      · have hz' : ¬(value c).toNat % 4 = 0 := by simpa [← UInt8.toNat_inj] using hz
        simp only [hz, hz', ↓reduceIte, Option.map_none]
  · simp only [h3, ↓reduceIte, quad_eq]
    split <;> simp [ByteArray.data_push]

theorem decodeFrom_eq (text : ByteArray) (i : Nat) (out : ByteArray) (hi : i ≤ text.size) :
    (decodeFrom text i out).map (·.data.toList) =
      (decodeWith standard ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by
  fun_induction decodeFrom text i out with
  | case1 i out h x y z w hs ih =>
    have h' : i + 4 < text.data.toList.length := h
    rw [ih (by omega), List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega)]
    have hne : ((text.data.toList.drop (i + 1 + 1 + 1 + 1)).map chr).isEmpty = false := by
      simp only [List.isEmpty_map, List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]
      omega
    simp only [List.map_cons, decodeWith, hne, Bool.false_eq_true, ↓reduceIte, quad_eq]
    have hs' : value text.data.toList[i] ||| value text.data.toList[i + 1] |||
        value text.data.toList[i + 1 + 1] ||| value text.data.toList[i + 1 + 1 + 1] < 64 := hs
    simp only [hs', ↓reduceIte, Bind.bind, Option.bind]
    cases decodeWith standard ((text.data.toList.drop (i + 1 + 1 + 1 + 1)).map chr) <;>
      simp [ByteArray.data_push, x, y, z, w, ByteArray.getElem_eq_getElem_data]
  | case2 i out h x y z w hs =>
    have h' : i + 4 < text.data.toList.length := h
    rw [List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega)]
    have hne : ((text.data.toList.drop (i + 1 + 1 + 1 + 1)).map chr).isEmpty = false := by
      simp only [List.isEmpty_map, List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]
      omega
    simp only [List.map_cons, decodeWith, hne, Bool.false_eq_true, ↓reduceIte, quad_eq]
    have hs' : ¬ value text.data.toList[i] ||| value text.data.toList[i + 1] |||
        value text.data.toList[i + 1 + 1] ||| value text.data.toList[i + 1 + 1 + 1] < 64 := hs
    simp only [hs', ↓reduceIte, Bind.bind, Option.bind, Option.map_none]
  | case3 i out h0 h =>
    have h' : i + 4 = text.data.toList.length := h
    rw [List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega),
      List.drop_eq_nil_of_le (by omega)]
    simp only [List.map_cons, List.map_nil, decodeWith, List.isEmpty_nil, ↓reduceIte]
    exact last_eq _ _ _ _ out
  | case4 out h0 h1 =>
    have hd : text.data.toList.drop text.size = [] :=
      List.drop_eq_nil_of_le (Nat.le_refl text.data.toList.length)
    rw [hd]
    simp [decodeWith]
  | case5 i out h0 h1 h =>
    have hl : (text.data.toList.drop i).length = text.size - i := by simp
    match hd : text.data.toList.drop i with
    | [] => rw [hd] at hl; simp at hl; omega
    | [_] => simp [decodeWith]
    | [_, _] => simp [decodeWith]
    | [_, _, _] => simp [decodeWith]
    | _ :: _ :: _ :: _ :: _ => rw [hd] at hl; simp at hl; omega

theorem correct : CorrectByteDecoder decode := by
  apply correctByteDecoder_of
  intro text
  have h := decodeFrom_eq text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3)) (Nat.zero_le _)
  have he : (ByteArray.emptyWithCapacity (text.size / 4 * 3)).data.toList = [] := rfl
  simpa only [decode, he, List.nil_append, List.drop_zero, Option.map_id'] using h

end Steps.Proof.Decode.S5
