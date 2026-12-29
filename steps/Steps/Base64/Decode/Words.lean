import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Decode.Words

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

/-- Decode the whole four-byte groups of a piece from place `i` on, and add the result to `out`. -/
def decodeFrom (values : Table256) (piece : Piece) (i : UInt32) (out : ByteArray) :
    Option ByteArray :=
  if h : i.toNat + 3 < piece.val.size then
    let x := value values piece.val[i.toNat]
    let y := value values piece.val[i.toNat + 1]
    let z := value values piece.val[i.toNat + 2]
    let w := value values piece.val[i.toNat + 3]
    have small := piece.property
    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl
    if x ||| y ||| z ||| w < 64 then
      let out := out.push (x * 4 + y / 16)
      let out := out.push (y * 16 + z / 4)
      let out := out.push (z * 64 + w)
      decodeFrom values piece (i + 4) out
    else none
  else some out
termination_by piece.val.size - i.toNat
decreasing_by omega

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

/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the
pieces. -/
def decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=
  let groups := text.size / 4 - 1
  if text.size = 0 then some ByteArray.empty
  else
    if h : 4 * groups + 4 = text.size then do
      let out ←
        (List.range (groups / 16384 + 1)).foldlM
            (fun out k => decodeFrom values (pieceOf text (4 * groups) k) 0 out)
            (ByteArray.emptyWithCapacity (3 * groups + 3))
      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]
          out
    else none

def decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text

def decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text

end Steps.Base64.Decode.Words
