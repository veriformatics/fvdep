import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Encode.InPlace

open Fvdep.Base64.Rfc4648.V1_1_0

/-- The byte of the symbol for the lowest six bits of `n`. -/
def letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=
  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8

/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/
abbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }

/-- Piece number `k` of the input. The last one can be smaller. -/
def pieceOf (input : ByteArray) (k : Nat) : Piece :=
  ⟨input.extract (49152 * k) (49152 * k + 49152),
    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)
      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩

/-- `out` with four bytes from place `j` on, written without a range check. -/
def write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :
    ByteArray :=
  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))
  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm
  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))
  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm
  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)
  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm
  out2.set (j.toNat + 3) z h2

/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes
of `out` from place `j` on. -/
def encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray) :
    ByteArray :=
  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then
    let n :=
      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +
        piece.val[i.toNat + 2].toNat
    have small := piece.property
    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl
    encodeFrom alphabet piece (i + 3) (j + 4)
      (write out j (letter alphabet (n / 262144)) (letter alphabet (n / 4096))
        (letter alphabet (n / 64)) (letter alphabet n) h.2)
  else out
termination_by piece.val.size - i.toNat
decreasing_by omega

/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all
of them. Two copies from the piece fill it, so no loop is necessary. -/
def blank (piece : ByteArray) (groups : Nat) : ByteArray :=
  let out := ByteArray.emptyWithCapacity (4 * groups)
  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups

/-- Encode the whole groups of a piece. -/
def encodePiece (alphabet : Vector Char 64) (piece : Piece) : ByteArray :=
  encodeFrom alphabet piece 0 0 (blank piece.val (piece.val.size / 3))

/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/
def last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 1 < input.size then
    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256
    let out := out.push (letter alphabet (n / 262144))
    let out := out.push (letter alphabet (n / 4096))
    let out := out.push (letter alphabet (n / 64))
    out.push 61
  else
    if h : i < input.size then
      let n := input[i].toNat * 65536
      let out := out.push (letter alphabet (n / 262144))
      let out := out.push (letter alphabet (n / 4096))
      let out := out.push 61
      out.push 61
    else out

/-- Read the input piece by piece. -/
def encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=
  let out :=
    (List.range (input.size / 49152 + 1)).foldl
      (fun out k => out ++ encodePiece alphabet (pieceOf input k))
      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))
  last alphabet input (input.size / 3 * 3) out

def encode (input : ByteArray) : ByteArray := encodeWhole standard input

def encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input

end Steps.Base64.Encode.InPlace
