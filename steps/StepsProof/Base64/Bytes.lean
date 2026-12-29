import Fvdep.Abi.V1_0_0
import StepsProof.Base64.Text

/-! From lists to byte arrays. A program over byte arrays is the contract's operation when its
result, read as a list of bytes, is the contract's text in ASCII (`encoder_of`), or when it decodes
the bytes read as characters (`decoder_of`). -/

namespace StepsProof.Base64

open Fvdep.Abi.V1_0_0 (encoder decoder)
open Fvdep.Base64.Rfc4648.V1_1_0
open FvdepProofs.Base64.Rfc4648.V1_1_0 (toList_eq fromUTF8_of_string fromUTF8_some)

/-! ## Text to bytes -/

/-- The bytes of a text in UTF-8. -/
def bytesOf (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

theorem bytesOf_nil : bytesOf [] = [] := rfl

theorem bytesOf_append (s t : List Char) : bytesOf (s ++ t) = bytesOf s ++ bytesOf t :=
  List.flatMap_append

theorem bytes_of_string (s : String) : s.toUTF8.data.toList = bytesOf s.toList := by
  have h : s.toList.utf8Encode = s.toByteArray := String.utf8Encode_toList
  show s.toByteArray.data.toList = _
  rw [← h]
  simp [List.utf8Encode, bytesOf]

theorem encoder_at {a : Vector Char 64} {b out : ByteArray}
    (h : out.data.toList = bytesOf (encodeWith a b.data.toList)) :
    out = encoder (encodeWith a) b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [h, encoder, bytes_of_string, String.toList_ofList, toList_eq]

theorem encoder_of {a : Vector Char 64} {f : ByteArray → ByteArray}
    (h : ∀ b, (f b).data.toList = bytesOf (encodeWith a b.data.toList)) :
    f = encoder (encodeWith a) := funext fun b => encoder_at (h b)

/-! ## Each symbol is one byte -/

/-- The character of one byte. -/
def chr (b : UInt8) : Char := Char.ofNat b.toNat

theorem one_byte {c : Char} (h : c.val < 128) :
    String.utf8EncodeChar c = [c.toNat.toUInt8] ∧ chr c.toNat.toUInt8 = c := by
  have hc : c.val.toNat < 128 := by simpa [UInt32.lt_iff_toNat_lt] using h
  constructor
  · rw [String.utf8EncodeChar, ite_eq_left (Nat.le_of_lt_succ hc)]
    rfl
  · have e : c.toNat.toUInt8.toNat = c.toNat := by
      have : c.toNat < 128 := hc
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    rw [chr, e, Char.ofNat_toNat]

/-- Every symbol is an ASCII character. -/
def Ascii (a : Vector Char 64) : Prop := ∀ g : Fin 64, (a.get g).val < 128

set_option maxRecDepth 20000 in
theorem standard_ascii : Ascii standard := by
  unfold Ascii; decide

set_option maxRecDepth 20000 in
theorem url_ascii : Ascii url := by
  unfold Ascii; decide

/-- The byte of the symbol for the last six bits of `n`. -/
def letter (a : Vector Char 64) (n : Nat) : UInt8 := (symbol a n).toNat.toUInt8

theorem letter_eq (a : Vector Char 64) {m n : Nat} (h : m % 64 = n % 64) :
    letter a m = letter a n := by
  have e : Fin.ofNat 64 m = Fin.ofNat 64 n := Fin.ext h
  rw [letter, letter, symbol, symbol, e]

theorem bytesOf_symbol {a : Vector Char 64} (ascii : Ascii a) (n : Nat) (text : List Char) :
    bytesOf (symbol a n :: text) = letter a n :: bytesOf text := by
  have small : (symbol a n).val < 128 := ascii (Fin.ofNat 64 n)
  rw [bytesOf, List.flatMap_cons, (one_byte small).1]
  rfl

/-- A byte read, without a range check, from a table that a function made. -/
theorem read_ofFn {size : Nat} (f : Fin size → UInt8) {n : Nat}
    (h : n < (ByteArray.mk (Array.ofFn f)).size) (h' : n < size) :
    (ByteArray.mk (Array.ofFn f))[n]'h = f ⟨n, h'⟩ := Array.getElem_ofFn h

/-- The byte 61 is `=`. -/
theorem bytesOf_pad (text : List Char) : bytesOf ('=' :: text) = 61 :: bytesOf text := by
  have e : String.utf8EncodeChar '=' = [61] := by decide
  rw [bytesOf, List.flatMap_cons, e]
  rfl

theorem bytes_nil (a : Vector Char 64) : bytesOf (encodeWith a []) = [] := by
  rw [encodeWith_nil]
  rfl

theorem bytes_three {a : Vector Char 64} (ascii : Ascii a) (x y z : UInt8) (rest : List UInt8) :
    bytesOf (encodeWith a (x :: y :: z :: rest)) =
      letter a (x / 4).toNat ::
        letter a (x * 16 + y / 16).toNat ::
        letter a (y * 4 + z / 64).toNat :: letter a z.toNat :: bytesOf (encodeWith a rest) := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hz := z.toNat_lt
  simp only [encodeWith_three, bytesOf_symbol ascii]
  congr 1
  · apply letter_eq
    simp
    omega
  · congr 1
    · apply letter_eq
      simp
      omega
    · congr 1
      · apply letter_eq
        simp
        omega
      · congr 1
        apply letter_eq
        omega

theorem bytes_two {a : Vector Char 64} (ascii : Ascii a) (x y : UInt8) :
    bytesOf (encodeWith a [x, y]) =
      [letter a (x / 4).toNat, letter a (x * 16 + y / 16).toNat, letter a (y * 4).toNat, 61] := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [encodeWith_two, bytesOf_symbol ascii, bytesOf_pad]
  congr 1
  · apply letter_eq
    simp
    omega
  · congr 1
    · apply letter_eq
      simp
      omega
    · congr 1
      apply letter_eq
      simp
      omega

theorem bytes_one {a : Vector Char 64} (ascii : Ascii a) (x : UInt8) :
    bytesOf (encodeWith a [x]) = [letter a (x / 4).toNat, letter a (x * 16).toNat, 61, 61] := by
  have hx := x.toNat_lt
  simp only [encodeWith_one, bytesOf_symbol ascii, bytesOf_pad]
  congr 1
  · apply letter_eq
    simp
    omega
  · congr 1
    apply letter_eq
    simp
    omega

/-! ## Bytes to text -/

theorem encodeWith_ascii {a : Vector Char 64} (ascii : Ascii a) :
    ∀ b : List UInt8, ∀ c ∈ encodeWith a b, c.val < 128
  | x :: y :: z :: rest => by
    have s (n : Nat) : (symbol a n).val < 128 := ascii (Fin.ofNat 64 n)
    rw [encodeWith_three]
    simpa [s] using encodeWith_ascii ascii rest
  | [x, y] => by
    have s (n : Nat) : (symbol a n).val < 128 := ascii (Fin.ofNat 64 n)
    simp [encodeWith_two, s]
  | [x] => by
    have s (n : Nat) : (symbol a n).val < 128 := ascii (Fin.ofNat 64 n)
    simp [encodeWith_one, s]
  | [] => by simp [encodeWith_nil]

set_option maxRecDepth 10000 in
theorem byte_ascii {b : UInt8} : (chr b).val < 128 → b < 128 := by
  have h : ∀ n : Fin 256, (chr n.val.toUInt8).val < 128 → n.val.toUInt8 < 128 := by decide
  simpa using h ⟨b.toNat, b.toNat_lt⟩

theorem utf8_ascii : ∀ l : List UInt8, (∀ b ∈ l, b < 128) → bytesOf (l.map chr) = l := by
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

theorem chars_ascii : ∀ s : List Char, (∀ c ∈ s, c.val < 128) → (bytesOf s).map chr = s := by
  intro s h
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [bytesOf, List.flatMap_cons, one_byte h.1, List.cons_append, List.nil_append,
      List.map_cons, List.cons.injEq, true_and]
    exact ih h.2

theorem decoder_at {a : Vector Char 64} (good : Good a) (ascii : Ascii a) {b : ByteArray}
    {result : Option ByteArray}
    (hb : result.map (·.data.toList) = decodeWith a (b.data.toList.map chr)) :
    result = decoder (decodeWith a) b := by
  apply Option.ext
  intro out
  simp only [decoder, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · intro e
    rw [e, Option.map_some] at hb
    have text := (decodeWith_iff good).mp hb.symm
    have small := encodeWith_ascii ascii out.data.toList
    rw [text] at small
    have bytes : bytesOf (b.data.toList.map chr) = b.data.toList :=
      utf8_ascii _ fun x hx => byte_ascii (small _ (List.mem_map_of_mem hx))
    refine ⟨String.ofList (b.data.toList.map chr), ?_, out.data.toList, ?_, rfl⟩
    · have : b = (String.ofList (b.data.toList.map chr)).toUTF8 := by
        apply ByteArray.ext
        apply Array.toList_inj.mp
        rw [bytes_of_string, String.toList_ofList, bytes]
      rw [congrArg String.fromUTF8? this, fromUTF8_of_string]
    · rw [String.toList_ofList]
      exact hb.symm
  · rintro ⟨s, h1, l, h2, rfl⟩
    have text := (decodeWith_iff good).mp h2
    have small := encodeWith_ascii ascii l
    rw [text] at small
    rw [fromUTF8_some h1, bytes_of_string, chars_ascii _ small, h2, Option.map_eq_some_iff] at hb
    obtain ⟨out, e1, e2⟩ := hb
    rw [e1, ← e2]

theorem decoder_of {a : Vector Char 64} (good : Good a) (ascii : Ascii a)
    {f : ByteArray → Option ByteArray}
    (h : ∀ b, (f b).map (·.data.toList) = decodeWith a (b.data.toList.map chr)) :
    f = decoder (decodeWith a) := funext fun b => decoder_at good ascii (h b)

end StepsProof.Base64
