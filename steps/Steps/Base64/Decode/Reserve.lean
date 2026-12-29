import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Decode.Reserve

open Fvdep.Base64.Rfc4648.V1_1_0

/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/
def valuesOf (alphabet : Vector Char 64) : ByteArray :=
  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩

def value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat

/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/
def last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=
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
def decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :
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

def decode (text : ByteArray) : Option ByteArray :=
  decodeFrom (valuesOf standard) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))

def decodeUrl (text : ByteArray) : Option ByteArray :=
  decodeFrom (valuesOf url) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))

end Steps.Base64.Decode.Reserve
