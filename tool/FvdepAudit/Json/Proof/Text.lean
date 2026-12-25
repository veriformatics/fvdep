import FvdepAudit.Json.Proof.Print

/-! Proofs: canonical JSON text (contract `docs/contracts/U3-codecs.md` J4) is some string's UTF-8.
-/

namespace FvdepAudit.Json.Proof

open FvdepCore.Json FvdepAudit.Json.Spec

def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/-- Bytes that are some text's UTF-8. -/
def IsText (xs : List UInt8) : Prop := ∃ s : String, utf8 s = xs

theorem text_nil : IsText [] := ⟨"", by simp [utf8]⟩

theorem text_append {xs ys : List UInt8} : IsText xs → IsText ys → IsText (xs ++ ys)
  | ⟨s, hs⟩, ⟨t, ht⟩ =>
    ⟨s ++ t, by
      rw [← hs, ← ht]; simp [utf8]⟩

theorem text_char (c : Char) : IsText (String.utf8EncodeChar c) :=
  ⟨String.singleton c, by simp [utf8, List.utf8Encode_singleton]⟩

theorem text_byte (b : UInt8) (h : b < 128) : IsText [b] := by
  have ha : ∀ n < 128, String.utf8EncodeChar (Char.ofNat n) = [n.toUInt8] := by decide +kernel
  have e := ha b.toNat h
  rw [show b.toNat.toUInt8 = b from UInt8.ofNat_toNat] at e
  exact e ▸ text_char _

theorem text_cons {b : UInt8} {xs : List UInt8} (h : b < 128) (hx : IsText xs) : IsText (b :: xs) :=
  text_append (text_byte b h) hx

theorem text_bytes : ∀ xs : List UInt8, (∀ b ∈ xs, b < 128) → IsText xs
  | [], _ => text_nil
  | b :: xs, h => text_cons (h b (by simp)) (text_bytes xs fun x hx => h x (by simp [hx]))

theorem hexDigit_ascii : ∀ n < 16, hexDigit n < 128 := by decide

theorem text_escape (c : Char) : IsText (escapeChar c) := by
  unfold escapeChar
  repeat' split
  all_goals
    first
    | exact text_char c
    | exact text_bytes _ (by decide)
    | skip
  next
    h =>
    have hn : c.toNat < 128 := by
      rcases h with h | h
      · exact Nat.lt_trans (UInt32.lt_iff_toNat_lt.1 h) (by decide)
      · rw [Char.toNat, h]
        decide
    refine text_bytes _ ?_
    have h1 := hexDigit_ascii (c.toNat / 16) (by omega)
    have h2 := hexDigit_ascii (c.toNat % 16) (by omega)
    simp [h1, h2]

theorem text_flatMap (f : Char → List UInt8) (h : ∀ c, IsText (f c)) :
    ∀ cs : List Char, IsText (cs.flatMap f)
  | [] => text_nil
  | c :: cs => by
    rw [List.flatMap_cons]
    exact text_append (h c) (text_flatMap f h cs)

theorem text_str (s : String) : IsText (strText s) :=
  text_append (text_cons (by decide) (text_flatMap _ text_escape _)) (text_byte _ (by decide))

theorem text_int (n : Int) : IsText (intText n) := by
  refine text_append ?_ (text_bytes _ ?_)
  · split
    · exact text_byte _ (by decide)
    · exact text_nil
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have h9 : c.toNat ≤ 57 := UInt32.le_iff_toNat_le.1 hd.2
    rw [UInt8.lt_iff_toNat_lt]
    have : c.toNat.toUInt8.toNat = c.toNat := by
      rw [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    rw [this]
    exact Nat.lt_of_le_of_lt h9 (by decide)

mutual
/-- Every value's canonical text is UTF-8. -/
theorem text_canonical : ∀ v : Value, IsText (canonical v)
  | .null => text_bytes _ (by decide)
  | .bool true => text_bytes _ (by decide)
  | .bool false => text_bytes _ (by decide)
  | .int n => text_int n
  | .str s => text_str s
  | .arr xs => by
    rw [canonical]
    exact text_append (text_cons (by decide) (text_list xs)) (text_byte _ (by decide))
  | .obj ms => by
    rw [canonical]
    exact text_append (text_cons (by decide) (text_members ms)) (text_byte _ (by decide))
theorem text_list : ∀ xs : List Value, IsText (canonicalList xs)
  | [] => text_nil
  | [v] => by
    rw [canonicalList]
    exact text_canonical v
  | v :: w :: vs => by
    rw [canonicalList]
    · exact text_append (text_canonical v) (text_cons (by decide) (text_list (w :: vs)))
    · simp
theorem text_members : ∀ ms : List (String × Value), IsText (canonicalMembers ms)
  | [] => text_nil
  | [(k, v)] => by
    rw [canonicalMembers]
    exact text_append (text_str k) (text_cons (by decide) (text_canonical v))
  | (k, v) :: m :: ms => by
    rw [canonicalMembers]
    · exact
        text_append (text_append (text_str k) (text_cons (by decide) (text_canonical v)))
          (text_cons (by decide) (text_members (m :: ms)))
    · simp
end

/-- A printed value is some string's UTF-8. -/
theorem print_text (v : Value) : ∃ s : String, print v = s.toUTF8 := by
  obtain ⟨s, hs⟩ := text_canonical v
  refine ⟨s, ByteArray.ext (Array.toList_inj.1 ?_)⟩
  rw [print_exact]
  exact hs.symm

end FvdepAudit.Json.Proof
