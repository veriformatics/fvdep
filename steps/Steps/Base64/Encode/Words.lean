import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Encode.Words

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

/-- Encode the whole three-byte groups of a piece from place `i` on, and add the text to `out`. -/
def encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :
    ByteArray :=
  if h : i.toNat + 2 < piece.val.size then
    let n :=
      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +
        piece.val[i.toNat + 2].toNat
    let out := out.push (letter alphabet (n / 262144))
    let out := out.push (letter alphabet (n / 4096))
    let out := out.push (letter alphabet (n / 64))
    let out := out.push (letter alphabet n)
    have small := piece.property
    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl
    encodeFrom alphabet piece (i + 3) out
  else out
termination_by piece.val.size - i.toNat
decreasing_by omega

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
      (fun out k => encodeFrom alphabet (pieceOf input k) 0 out)
      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))
  last alphabet input (input.size / 3 * 3) out

def encode (input : ByteArray) : ByteArray := encodeWhole standard input

def encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input

end Steps.Base64.Encode.Words
