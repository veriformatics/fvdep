import Fvdep.Abi.V1_0_0
import Steps.Proof.Text

/-! From the statement over lists to the statement over byte arrays. -/

namespace Steps.Proof

open Steps.Base64
open Fvdep.Abi.V1_0_0 (encoder decoder)
open Fvdep.Base64.Rfc4648.V1_0_0 (encodeWith decodeWith standard)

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

/-- The characters of a text as bytes. -/
def bytesOf (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

theorem utf8_inj {s t : String} (h : s.toUTF8 = t.toUTF8) : s = t := String.toByteArray_inj.mp h

theorem correctByteEncoder_iff {f : ByteArray → ByteArray} :
    CorrectByteEncoder f ↔ f = encoder (encodeWith standard) := by
  constructor
  · intro h
    funext b
    obtain ⟨t, h1, h2⟩ := h b
    rw [h1, encoder, toList_eq, ← isBase64_iff.mp h2, String.ofList_toList]
  · rintro rfl b
    refine ⟨String.ofList (encodeWith standard b.data.toList), by rw [encoder, toList_eq], ?_⟩
    rw [String.toList_ofList]
    exact encodeWith_isBase64 _

theorem fromUTF8_of_string (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  rw [String.fromUTF8?, dite_eq_left h]
  rfl

theorem fromUTF8_some {b : ByteArray} {s : String} (h : String.fromUTF8? b = some s) :
    b = s.toUTF8 := by
  rw [String.fromUTF8?] at h
  split at h
  · exact congrArg String.toUTF8 (Option.some.inj h)
  · cases h

theorem decoder_iff {b out : ByteArray} : decoder (decodeWith standard) b = some out ↔
    ∃ text : String, b = text.toUTF8 ∧ IsBase64 text.toList out.data.toList := by
  constructor
  · intro h
    simp only [decoder, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s, h1, l, h2, rfl⟩ := h
    exact ⟨s, fromUTF8_some h1, decodeWith_iff.mp h2⟩
  · rintro ⟨s, rfl, h⟩
    simp only [decoder, fromUTF8_of_string, Option.bind_some, decodeWith_iff.mpr h, Option.map_some]

theorem correctByteDecoder_iff {f : ByteArray → Option ByteArray} :
    CorrectByteDecoder f ↔ f = decoder (decodeWith standard) := by
  constructor
  · intro h
    funext b
    apply Option.ext
    intro out
    rw [h b out, decoder_iff]
  · rintro rfl b out
    exact decoder_iff

/-! ## Bytes that are no characters of the alphabet -/

open Fvdep.Base64.Rfc4648.V1_0_0 (quad final value)

/-- The character of one byte. -/
def chr (b : UInt8) : Char := Char.ofNat b.toNat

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

theorem chars_ascii : ∀ s : List Char, (∀ c ∈ s, c.val < 128) → (bytesOf s).map chr = s := by
  intro s h
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hc : c.val.toNat < 128 := by simpa [UInt32.lt_iff_toNat_lt] using h.1
    have one : String.utf8EncodeChar c = [c.val.toUInt8] := by
      rw [String.utf8EncodeChar, ite_eq_left (Nat.le_of_lt_succ hc)]
      rfl
    have back : chr c.val.toUInt8 = c := by
      have e : c.val.toUInt8.toNat = c.toNat := by
        simp only [UInt32.toNat_toUInt8, Char.toNat]
        omega
      rw [chr, e, Char.ofNat_toNat]
    simp only [bytesOf, List.flatMap_cons, one, List.cons_append, List.nil_append, List.map_cons,
      back, List.cons.injEq, true_and]
    exact ih h.2

theorem correctByteDecoder_of {f : ByteArray → Option ByteArray}
    (h : ∀ b, (f b).map (·.data.toList) = decodeWith standard (b.data.toList.map chr)) :
    CorrectByteDecoder f := by
  have ha : ∀ c ∈ standard, c.val < 128 := by decide
  intro b out
  have hb := h b
  constructor
  · intro e
    rw [e, Option.map_some] at hb
    have small := decodeWith_ascii ha _ _ hb.symm
    have bytes : b.data.toList = bytesOf (b.data.toList.map chr) :=
      (utf8_ascii _ fun x hx => byte_ascii (small _ (List.mem_map_of_mem hx))).symm
    refine ⟨String.ofList (b.data.toList.map chr), ?_, ?_⟩
    · apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [bytes_of_string, String.toList_ofList, ← bytes]
    · rw [String.toList_ofList]
      exact decodeWith_iff.mp hb.symm
  · rintro ⟨text, rfl, e⟩
    have d := decodeWith_iff.mpr e
    have small := decodeWith_ascii ha _ _ d
    have chars : text.toUTF8.data.toList.map chr = text.toList := by
      rw [bytes_of_string]
      exact chars_ascii _ small
    rw [chars, d, Option.map_eq_some_iff] at hb
    obtain ⟨out', e1, e2⟩ := hb
    rw [e1]
    exact congrArg some (ByteArray.ext (Array.toList_inj.mp e2))

end Steps.Proof
