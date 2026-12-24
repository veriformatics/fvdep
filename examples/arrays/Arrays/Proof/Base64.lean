import Arrays.Base64
import Fvdep.Abi.V1_0_0
import Fvdep.Base64.Decode.V1_0_0
import Fvdep.Base64.DecodeUrl.V1_0_0
import Fvdep.Base64.Encode.V1_0_0
import Fvdep.Base64.EncodeUrl.V1_0_0

/-! Array example's proofs: each operation = the C shape applied to its spec
(`@impl = Fvdep.Abi.V1_0_0.<shape> @spec`). The loops are followed over the input's list of bytes;
the tables are compared with the spec's alphabets value by value (64 and 256 cases). -/

namespace Arrays.Proof.Base64

open Fvdep.Base64.Rfc4648.V1_0_0
open Arrays.Base64 (entry encodeFrom decodeFrom last)

/-! ## Encoding -/

theorem toList_loop_eq (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    have h' : i < b.data.toList.length := h
    rw [ih, List.drop_eq_getElem_cons h']
    have : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      simp [getElem!_pos b.data i h]
    simp [this]
  | case2 i r h =>
    have h' : b.data.toList.length ≤ i := Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le h']

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, toList_loop_eq]

/-- The spec's characters as bytes. -/
def bytesOf (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

theorem read_eq {table : ByteArray} {alphabet : List Char}
    (ht : ∀ n : Fin 64, String.utf8EncodeChar (symbol alphabet n.val) = [table.get! n.val])
    {i : UInt8} {n : Nat} (h : i.toNat = n) (hn : n < 64) :
    String.utf8EncodeChar (symbol alphabet n) = [entry table i] := by
  subst h
  exact ht ⟨i.toNat, hn⟩

theorem pad_eq : String.utf8EncodeChar '=' = [61] := by decide

section
variable {table : ByteArray} {alphabet : List Char}
  (ht : ∀ n : Fin 64, String.utf8EncodeChar (symbol alphabet n.val) = [table.get! n.val])
include ht

theorem encode_three (x y z : UInt8) (l : List UInt8) :
    bytesOf (encodeWith alphabet (x :: y :: z :: l)) =
      entry table (x / 4) :: entry table (x % 4 * 16 + y / 16) ::
        entry table (y % 16 * 4 + z / 64) :: entry table (z % 64) ::
          bytesOf (encodeWith alphabet l) := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hz := z.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons]
  rw [read_eq ht (i := x / 4) (by simp; omega) (by omega),
    read_eq ht (i := x % 4 * 16 + y / 16) (by simp; omega) (by omega),
    read_eq ht (i := y % 16 * 4 + z / 64) (by simp; omega) (by omega),
    read_eq ht (i := z % 64) (by simp; omega) (by omega)]
  simp

theorem encode_two (x y : UInt8) :
    bytesOf (encodeWith alphabet [x, y]) =
      [entry table (x / 4), entry table (x % 4 * 16 + y / 16), entry table (y % 16 * 4), 61] := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, List.flatMap_nil]
  rw [read_eq ht (i := x / 4) (by simp; omega) (by omega),
    read_eq ht (i := x % 4 * 16 + y / 16) (by simp; omega) (by omega),
    read_eq ht (i := y % 16 * 4) (by simp; omega) (by omega), pad_eq]
  simp

theorem encode_one (x : UInt8) :
    bytesOf (encodeWith alphabet [x]) =
      [entry table (x / 4), entry table (x % 4 * 16), 61, 61] := by
  have hx := x.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, List.flatMap_nil]
  rw [read_eq ht (i := x / 4) (by simp; omega) (by omega),
    read_eq ht (i := x % 4 * 16) (by simp; omega) (by omega), pad_eq]
  simp

theorem encodeFrom_eq (b : ByteArray) (i : Nat) (out : ByteArray) :
    (encodeFrom table b i out).data.toList =
      out.data.toList ++ bytesOf (encodeWith alphabet (b.data.toList.drop i)) := by
  fun_induction encodeFrom table b i out with
  | case1 i out h x y z ih =>
    have h' : i + 2 < b.data.toList.length := h
    rw [ih, List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega), encode_three ht]
    simp [ByteArray.data_push, x, y, z, ByteArray.getElem_eq_getElem_data]
  | case2 i out h0 h x y =>
    have h' : i + 1 < b.data.toList.length := h
    have h1 : b.data.toList.length ≤ i + 1 + 1 := Nat.le_of_not_lt h0
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_nil_of_le h1, encode_two ht]
    simp [ByteArray.data_push, x, y, ByteArray.getElem_eq_getElem_data]
  | case3 i out h0 h1 h x =>
    have h' : i < b.data.toList.length := h
    have h2 : b.data.toList.length ≤ i + 1 := Nat.le_of_not_lt h1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le h2, encode_one ht]
    simp [ByteArray.data_push, x, ByteArray.getElem_eq_getElem_data]
  | case4 i out h0 h1 h =>
    have h' : b.data.toList.length ≤ i := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h']
    simp [bytesOf, encodeWith]

theorem encodeWith_eq (b : ByteArray) :
    Arrays.Base64.encodeWith table b =
      Fvdep.Abi.V1_0_0.encoder (encodeWith alphabet) b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [Arrays.Base64.encodeWith, encodeFrom_eq ht]
  simp only [Fvdep.Abi.V1_0_0.encoder, toList_eq]
  show [] ++ bytesOf (encodeWith alphabet (b.data.toList.drop 0)) = _
  rfl

end

/-! ## Decoding -/

/-- The character of one byte (Unicode's first 256 code points). -/
def chr (b : UInt8) : Char := Char.ofNat b.toNat

/-- The table's value for a byte = the spec's value for its character, 255 = none. -/
def Agree (values : ByteArray) (alphabet : List Char) : Prop :=
  ∀ n : Fin 256, value alphabet (chr n.val.toUInt8) =
    if values.get! n.val < 64 then some (values.get! n.val).toNat else none

theorem or_lt (x y : UInt8) : x ||| y < 64 ↔ x < 64 ∧ y < 64 := by
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_or]
  constructor
  · intro h
    exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro h
    exact Nat.or_lt_two_pow (n := 6) h.1 h.2

set_option maxRecDepth 10000 in
theorem chr_pad (c : UInt8) : chr c = '=' ↔ c = 61 := by
  have h : ∀ n : Fin 256, chr n.val.toUInt8 = '=' ↔ n.val.toUInt8 = 61 := by decide
  simpa using h ⟨c.toNat, c.toNat_lt⟩

section
variable {values : ByteArray} {alphabet : List Char} (hv : Agree values alphabet)
include hv

theorem value_eq (c : UInt8) :
    value alphabet (chr c) = if entry values c < 64 then some (entry values c).toNat else none := by
  have h := hv ⟨c.toNat, c.toNat_lt⟩
  rw [show (⟨c.toNat, c.toNat_lt⟩ : Fin 256).val.toUInt8 = c from UInt8.ofNat_toNat] at h
  exact h

theorem quad_eq (a b c d : UInt8) :
    quad alphabet (chr a) (chr b) (chr c) (chr d) =
      if entry values a ||| entry values b ||| entry values c ||| entry values d < 64 then
        some [entry values a * 4 + entry values b / 16,
          entry values b % 16 * 16 + entry values c / 4, entry values c % 4 * 64 + entry values d]
      else none := by
  simp only [quad, value_eq hv, or_lt]
  by_cases ha : entry values a < 64 <;> by_cases hb : entry values b < 64 <;>
    by_cases hc : entry values c < 64 <;> by_cases hd : entry values d < 64 <;>
    simp only [ha, hb, hc, hd, ↓reduceIte, and_self, and_true, and_false, Bind.bind, Option.bind]
  simp only [UInt8.lt_iff_toNat_lt] at ha hb hc hd
  simp only [Option.some.injEq, List.cons.injEq, and_true, ← UInt8.toNat_inj]
  simp at ha hb hc hd ⊢
  omega

theorem last_eq (a b c d : UInt8) (out : ByteArray) :
    (last values a b c d out).map (·.data.toList) =
      (final alphabet (chr a) (chr b) (chr c) (chr d)).map (out.data.toList ++ ·) := by
  simp only [last, final, chr_pad]
  by_cases h3 : d = 61
  · by_cases h2 : c = 61
    · simp only [h3, h2, ↓reduceIte, value_eq hv, or_lt]
      by_cases ha : entry values a < 64 <;> by_cases hb : entry values b < 64 <;>
        simp only [ha, hb, ↓reduceIte, and_self, and_false, false_and, Bind.bind, Option.bind,
          Option.map_none]
      simp only [UInt8.lt_iff_toNat_lt] at ha hb
      by_cases hz : (entry values b).toNat % 16 = 0
      · have hz' : entry values b % 16 = 0 := by
          simp only [← UInt8.toNat_inj]
          simpa using hz
        simp only [hz, hz', ↓reduceIte, Option.map_some, ByteArray.data_push, Array.toList_push]
        simp only [Option.some.injEq, List.append_cancel_left_eq, List.cons.injEq, and_true,
          ← UInt8.toNat_inj]
        simp at ha hb ⊢
      · have hz' : ¬ entry values b % 16 = 0 := by
          simp only [← UInt8.toNat_inj]
          simpa using hz
        simp only [hz, hz', ↓reduceIte, Option.map_none]
    · simp only [h3, h2, ↓reduceIte, value_eq hv, or_lt]
      by_cases ha : entry values a < 64 <;> by_cases hb : entry values b < 64 <;>
        by_cases hc : entry values c < 64 <;>
        simp only [ha, hb, hc, ↓reduceIte, and_self, and_false, and_true, Bind.bind, Option.bind,
          Option.map_none]
      simp only [UInt8.lt_iff_toNat_lt] at ha hb hc
      by_cases hz : (entry values c).toNat % 4 = 0
      · have hz' : entry values c % 4 = 0 := by
          simp only [← UInt8.toNat_inj]
          simpa using hz
        simp only [hz, hz', ↓reduceIte, Option.map_some, ByteArray.data_push, Array.toList_push,
          List.append_assoc]
        simp only [Option.some.injEq, List.append_cancel_left_eq, List.cons.injEq, and_true,
          List.cons_append, List.nil_append, ← UInt8.toNat_inj]
        simp at ha hb hc ⊢
        omega
      · have hz' : ¬ entry values c % 4 = 0 := by
          simp only [← UInt8.toNat_inj]
          simpa using hz
        simp only [hz, hz', ↓reduceIte, Option.map_none]
  · simp only [h3, ↓reduceIte, quad_eq hv]
    split <;> simp [ByteArray.data_push]

theorem decodeFrom_eq (b : ByteArray) (i : Nat) (hi : i ≤ b.size) (out : ByteArray) :
    (decodeFrom values b i out).map (·.data.toList) =
      (decodeWith alphabet ((b.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by
  fun_induction decodeFrom values b i out with
  | case1 i out h x y z w hs ih =>
    have h' : i + 4 < b.data.toList.length := h
    rw [ih (by omega), List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega)]
    have hne : ((b.data.toList.drop (i + 1 + 1 + 1 + 1)).map chr).isEmpty = false := by
      simp only [List.isEmpty_map, List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]
      omega
    simp only [List.map_cons, decodeWith, hne, Bool.false_eq_true, ↓reduceIte, quad_eq hv]
    have hs' : entry values b.data.toList[i] ||| entry values b.data.toList[i + 1] |||
        entry values b.data.toList[i + 1 + 1] |||
          entry values b.data.toList[i + 1 + 1 + 1] < 64 := hs
    simp only [hs', ↓reduceIte, Bind.bind, Option.bind]
    cases decodeWith alphabet ((b.data.toList.drop (i + 1 + 1 + 1 + 1)).map chr) <;>
      simp [ByteArray.data_push, x, y, z, w, ByteArray.getElem_eq_getElem_data]
  | case2 i out h x y z w hs =>
    have h' : i + 4 < b.data.toList.length := h
    rw [List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega)]
    have hne : ((b.data.toList.drop (i + 1 + 1 + 1 + 1)).map chr).isEmpty = false := by
      simp only [List.isEmpty_map, List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]
      omega
    simp only [List.map_cons, decodeWith, hne, Bool.false_eq_true, ↓reduceIte, quad_eq hv]
    have hs' : ¬ entry values b.data.toList[i] ||| entry values b.data.toList[i + 1] |||
        entry values b.data.toList[i + 1 + 1] |||
          entry values b.data.toList[i + 1 + 1 + 1] < 64 := hs
    simp only [hs', ↓reduceIte, Bind.bind, Option.bind, Option.map_none]
  | case3 i out h0 h =>
    have h' : i + 4 = b.data.toList.length := h
    rw [List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega),
      List.drop_eq_nil_of_le (by omega)]
    simp only [List.map_cons, List.map_nil, decodeWith, List.isEmpty_nil, ↓reduceIte]
    exact last_eq hv _ _ _ _ out
  | case4 out h0 h1 =>
    have hd : b.data.toList.drop b.size = [] :=
      List.drop_eq_nil_of_le (Nat.le_refl b.data.toList.length)
    rw [hd]
    simp [decodeWith]
  | case5 i out h0 h1 h =>
    have hl : (b.data.toList.drop i).length = b.size - i := by simp
    match hd : b.data.toList.drop i with
    | [] => rw [hd] at hl; simp at hl; omega
    | [_] => simp [decodeWith]
    | [_, _] => simp [decodeWith]
    | [_, _, _] => simp [decodeWith]
    | _ :: _ :: _ :: _ :: _ => rw [hd] at hl; simp at hl; omega

end

/-! ### Bytes that are not ASCII -/

theorem value_ascii {alphabet : List Char} (ha : ∀ c ∈ alphabet, c.val < 128) {c : Char} {n : Nat}
    (h : value alphabet c = some n) : c.val < 128 := by
  apply ha
  have := List.idxOf?_eq_none_iff (a := c) (l := alphabet)
  exact Classical.byContradiction fun bad => by
    rw [value, this.mpr bad] at h
    cases h

theorem quad_ascii {alphabet : List Char} (ha : ∀ c ∈ alphabet, c.val < 128) {c0 c1 c2 c3 : Char}
    {r : List UInt8} (h : quad alphabet c0 c1 c2 c3 = some r) :
    c0.val < 128 ∧ c1.val < 128 ∧ c2.val < 128 ∧ c3.val < 128 := by
  cases h0 : value alphabet c0 <;> cases h1 : value alphabet c1 <;>
    cases h2 : value alphabet c2 <;> cases h3 : value alphabet c3 <;>
      simp [quad, h0, h1, h2, h3] at h
  exact ⟨value_ascii ha h0, value_ascii ha h1, value_ascii ha h2, value_ascii ha h3⟩

theorem final_ascii {alphabet : List Char} (ha : ∀ c ∈ alphabet, c.val < 128) {c0 c1 c2 c3 : Char}
    {r : List UInt8} (h : final alphabet c0 c1 c2 c3 = some r) :
    c0.val < 128 ∧ c1.val < 128 ∧ c2.val < 128 ∧ c3.val < 128 := by
  have hp : ('=' : Char).val < 128 := by decide
  by_cases h3 : c3 = '='
  · subst h3
    by_cases h2 : c2 = '='
    · subst h2
      cases h0 : value alphabet c0 <;> cases h1 : value alphabet c1 <;> simp [final, h0, h1] at h
      exact ⟨value_ascii ha h0, value_ascii ha h1, hp, hp⟩
    · cases h0 : value alphabet c0 <;> cases h1 : value alphabet c1 <;>
        cases hc : value alphabet c2 <;> simp [final, h2, h0, h1, hc] at h
      exact ⟨value_ascii ha h0, value_ascii ha h1, value_ascii ha hc, hp⟩
  · simp only [final, h3, ↓reduceIte] at h
    exact quad_ascii ha h

/-- The strict decoder accepts ASCII characters alone. -/
theorem decodeWith_ascii {alphabet : List Char} (ha : ∀ c ∈ alphabet, c.val < 128) :
    ∀ (s : List Char) (r : List UInt8), decodeWith alphabet s = some r → ∀ c ∈ s, c.val < 128 := by
  intro s
  fun_induction decodeWith alphabet s with
  | case1 => simp
  | case2 c0 c1 c2 c3 rest he =>
    intro r h
    rw [List.isEmpty_iff.mp he]
    simpa using final_ascii ha h
  | case3 c0 c1 c2 c3 rest he ih =>
    intro r h
    cases hq : quad alphabet c0 c1 c2 c3 with
    | none => simp [hq] at h
    | some q =>
      cases ht : decodeWith alphabet rest with
      | none => simp [hq, ht] at h
      | some t =>
        have h4 := quad_ascii ha hq
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ih t ht⟩
  | case4 => simp

/-! ### The operations -/

theorem utf8_ascii : ∀ (l : List UInt8), (∀ b ∈ l, b < 128) → bytesOf (l.map chr) = l := by
  have h1 : ∀ n : Fin 128, String.utf8EncodeChar (chr n.val.toUInt8) = [n.val.toUInt8] := by decide
  intro l h
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hb : b.toNat < 128 := by simpa [UInt8.lt_iff_toNat_lt] using h.1
    have h2 := h1 ⟨b.toNat, hb⟩
    simp only [UInt8.ofNat_toNat, Nat.toUInt8_eq] at h2
    simp only [bytesOf, List.map_cons, List.flatMap_cons, h2, List.cons_append, List.nil_append,
      List.cons.injEq, true_and]
    exact ih h.2

theorem bytes_of_string (s : String) : s.toUTF8.data.toList = bytesOf s.toList := by
  have h : s.toList.utf8Encode = s.toByteArray := String.utf8Encode_toList
  show s.toByteArray.data.toList = _
  rw [← h]
  simp [List.utf8Encode, bytesOf]

theorem bytes_ascii {s : List Char} (h : ∀ c ∈ s, c.val < 128) : ∀ b ∈ bytesOf s, b < 128 := by
  intro b hb
  obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
  have hc : c.val.toNat < 128 := by simpa [UInt32.lt_iff_toNat_lt] using h c hc
  rw [String.utf8EncodeChar, ite_eq_left (Nat.le_of_lt_succ hc)] at hb
  rw [List.mem_singleton.mp hb, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide))]
  exact hc

set_option maxRecDepth 10000 in
theorem byte_ascii {b : UInt8} : (chr b).val < 128 → b < 128 := by
  have h : ∀ n : Fin 256, (chr n.val.toUInt8).val < 128 → n.val.toUInt8 < 128 := by decide
  simpa using h ⟨b.toNat, b.toNat_lt⟩

theorem fromUTF8_of_string (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  rw [String.fromUTF8?, dite_eq_left h]
  rfl

theorem decodeWith_eq {values : ByteArray} {alphabet : List Char} (hv : Agree values alphabet)
    (ha : ∀ c ∈ alphabet, c.val < 128) (b : ByteArray) :
    Arrays.Base64.decodeWith values b = Fvdep.Abi.V1_0_0.decoder (decodeWith alphabet) b := by
  have h0 := decodeFrom_eq hv b 0 (Nat.zero_le _) (ByteArray.emptyWithCapacity (b.size / 4 * 3))
  have he : (ByteArray.emptyWithCapacity (b.size / 4 * 3)).data.toList = [] := rfl
  simp only [he, List.nil_append, List.drop_zero] at h0
  change (Arrays.Base64.decodeWith values b).map (·.data.toList) = _ at h0
  by_cases hb : ∀ x ∈ b.data.toList, x < 128
  · have hs : (String.ofList (b.data.toList.map chr)).toUTF8 = b := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [bytes_of_string, String.toList_ofList, utf8_ascii _ hb]
    have hd : Fvdep.Abi.V1_0_0.decoder (decodeWith alphabet) b =
        (decodeWith alphabet (b.data.toList.map chr)).map fun l => ⟨l.toArray⟩ := by
      have hf := fromUTF8_of_string (String.ofList (b.data.toList.map chr))
      rw [hs] at hf
      simp only [Fvdep.Abi.V1_0_0.decoder, hf, Option.bind_some, String.toList_ofList]
    rw [hd]
    cases h1 : Arrays.Base64.decodeWith values b <;>
      cases h2 : decodeWith alphabet (b.data.toList.map chr) <;> simp [h1, h2] at h0 ⊢
    subst h0
    rfl
  · have h1 : Arrays.Base64.decodeWith values b = none := by
      cases h2 : decodeWith alphabet (b.data.toList.map chr) with
      | none => simpa [h2] using h0
      | some r =>
        exact absurd (fun x hx =>
          byte_ascii (decodeWith_ascii ha _ r h2 _ (List.mem_map_of_mem hx))) hb
    rw [h1, Fvdep.Abi.V1_0_0.decoder]
    cases hf : String.fromUTF8? b with
    | none => rfl
    | some s =>
      have hs : s.toUTF8 = b := by
        rw [String.fromUTF8?] at hf
        split at hf
        · exact (congrArg String.toUTF8 (Option.some.inj hf)).symm
        · cases hf
      cases h2 : decodeWith alphabet s.toList with
      | none => simp [h2]
      | some r =>
        have h3 := bytes_ascii (decodeWith_ascii ha _ r h2)
        rw [← bytes_of_string, hs] at h3
        exact absurd h3 hb

/-! ### The four statements -/

theorem encode_eq :
    Arrays.Base64.encode = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_0_0.encode :=
  funext (encodeWith_eq (by decide))

theorem encodeUrl_eq :
    Arrays.Base64.encodeUrl = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl :=
  funext (encodeWith_eq (by decide))

set_option maxRecDepth 100000 in
theorem decode_eq :
    Arrays.Base64.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_0_0.decode :=
  funext (decodeWith_eq (by unfold Agree; decide) (by decide))

set_option maxRecDepth 100000 in
theorem decodeUrl_eq :
    Arrays.Base64.decodeUrl = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl :=
  funext (decodeWith_eq (by unfold Agree; decide) (by decide))

end Arrays.Proof.Base64
