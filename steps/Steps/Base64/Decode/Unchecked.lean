import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Decode.Unchecked

open Fvdep.Base64.Rfc4648.V1_1_0

/-- 256 bytes, so that every byte is a place in the table. -/
abbrev Table256 := { bytes : ByteArray // bytes.size = 256 }

/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/
def valuesOf (alphabet : Vector Char 64) : Table256 :=
  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩

/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/
def value (values : Table256) (c : UInt8) : UInt8 :=
  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)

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

/-- Decode the text from place `i` on, and add the result to `out`. -/
def decodeFrom (values : Table256) (text : ByteArray) (i : Nat) (out : ByteArray) :
    Option ByteArray :=
  if h : i + 4 < text.size then
    let x := value values text[i]
    let y := value values text[i + 1]
    let z := value values text[i + 2]
    let w := value values text[i + 3]
    if x ||| y ||| z ||| w < 64 then
      let out := out.push (x * 4 + y / 16)
      let out := out.push (y * 16 + z / 4)
      let out := out.push (z * 64 + w)
      decodeFrom values text (i + 4) out
    else none
  else
    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out
    else if i = text.size then some out else none
termination_by text.size - i

def decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=
  decodeFrom values text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))

def decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text

def decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text

end Steps.Base64.Decode.Unchecked
