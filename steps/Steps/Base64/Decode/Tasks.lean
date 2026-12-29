import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Decode.Tasks

open Fvdep.Base64.Rfc4648.V1_1_0

/-- 256 bytes, so that every byte is a place in the table. -/
abbrev Table256 := { bytes : ByteArray // bytes.size = 256 }

/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/
def valuesOf (alphabet : Vector Char 64) : Table256 :=
  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩

/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/
def value (values : Table256) (c : UInt8) : UInt8 :=
  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)

/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/
abbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }

/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/
def pieceOf (text : ByteArray) (size k : Nat) : Piece :=
  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),
    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)
      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩

/-- `out` with three bytes from place `j` on, written without a range check. -/
def write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=
  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))
  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm
  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)
  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm
  out1.set (j.toNat + 2) c h1

/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes
of `out` from place `j` on. -/
def decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :
    Option ByteArray :=
  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then
    let x := value values piece.val[i.toNat]
    let y := value values piece.val[i.toNat + 1]
    let z := value values piece.val[i.toNat + 2]
    let w := value values piece.val[i.toNat + 3]
    have small := piece.property
    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl
    if x ||| y ||| z ||| w < 64 then
      decodeFrom values piece (i + 4) (j + 3)
        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)
    else none
  else some out
termination_by piece.val.size - i.toNat
decreasing_by omega

/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,
and the loop writes over it. -/
def decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=
  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))

/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/
def last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=
  let x := value values c0
  let y := value values c1
  if c3 = 61 then
    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none
    else
      let z := value values c2
      if x ||| y ||| z < 64 && z % 4 = 0 then
        let out := out.push (x * 4 + y / 16)
        some (out.push (y * 16 + z / 4))
      else none
  else
    let z := value values c2
    let w := value values c3
    if x ||| y ||| z ||| w < 64 then
      let out := out.push (x * 4 + y / 16)
      let out := out.push (y * 16 + z / 4)
      some (out.push (z * 64 + w))
    else none

/-- Each full piece runs in a task of its own. Meanwhile the program itself decodes the last piece.
The last group can have `=` signs, so it stays outside the pieces. -/
def decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=
  let groups := text.size / 4 - 1
  if text.size = 0 then some ByteArray.empty
  else
    if h : 4 * groups + 4 = text.size then do
      let count := groups / 16384
      let tasks :=
        (List.range count).map fun k =>
          Task.spawn fun _ => decodePiece values (pieceOf text (4 * groups) k)
      let rest := decodePiece values (pieceOf text (4 * groups) count)
      let out ←
        tasks.foldlM
            (fun out task => do
              some (out ++ (← task.get)))
            (ByteArray.emptyWithCapacity (3 * groups + 3))
      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]
          (out ++ (← rest))
    else none

def decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text

def decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text

end Steps.Base64.Decode.Tasks
