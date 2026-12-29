import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Encode.Tasks

open Fvdep.Base64.Rfc4648.V1_1_0

/-- 256 bytes, so that every byte is a place in the table. -/
abbrev Table256 := { bytes : ByteArray // bytes.size = 256 }

/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/
def lettersOf (alphabet : Vector Char 64) : Table256 :=
  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩

/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/
def letter (letters : Table256) (n : UInt8) : UInt8 :=
  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)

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
def encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=
  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then
    let a := piece.val[i.toNat]
    let b := piece.val[i.toNat + 1]
    let c := piece.val[i.toNat + 2]
    have small := piece.property
    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl
    encodeFrom letters piece (i + 3) (j + 4)
      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))
        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)
  else out
termination_by piece.val.size - i.toNat
decreasing_by omega

/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all
of them. Two copies from the piece fill it, so no loop is necessary. -/
def blank (piece : ByteArray) (groups : Nat) : ByteArray :=
  let out := ByteArray.emptyWithCapacity (4 * groups)
  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups

/-- Encode the whole groups of a piece. -/
def encodePiece (letters : Table256) (piece : Piece) : ByteArray :=
  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))

/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/
def last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 1 < input.size then
    let a := input[i]
    let b := input[i + 1]
    let out := out.push (letter letters (a / 4))
    let out := out.push (letter letters (a * 16 + b / 16))
    let out := out.push (letter letters (b * 4))
    out.push 61
  else
    if h : i < input.size then
      let a := input[i]
      let out := out.push (letter letters (a / 4))
      let out := out.push (letter letters (a * 16))
      let out := out.push 61
      out.push 61
    else out

/-- Each full piece runs in a task of its own. Meanwhile the program itself encodes the last
piece. -/
def encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=
  let count := input.size / 49152
  let tasks :=
    (List.range count).map fun k => Task.spawn fun _ => encodePiece letters (pieceOf input k)
  let rest := encodePiece letters (pieceOf input count)
  let out :=
    tasks.foldl (fun out task => out ++ task.get)
      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))
  last letters input (input.size / 3 * 3) (out ++ rest)

def encode (input : ByteArray) : ByteArray := encodeWhole (lettersOf standard) input

def encodeUrl (input : ByteArray) : ByteArray := encodeWhole (lettersOf url) input

end Steps.Base64.Encode.Tasks
