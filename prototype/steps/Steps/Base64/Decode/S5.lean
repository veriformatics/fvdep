import Steps.Base64.Statement

namespace Steps.Base64.Decode.S5

/-- For each of the 256 bytes the number of its symbol, 64 for a byte that is no symbol. -/
def values : ByteArray :=
  ⟨((List.range 256).map fun c => (alphabet.idxOf (Char.ofNat c)).toUInt8).toArray⟩

theorem values_size : values.size = 256 := by simp [values, ByteArray.size]

/-- A byte is always below 256, so the read needs no range check. -/
def value (c : UInt8) : UInt8 :=
  values.uget c.toUSize (by simpa [values_size] using c.toNat_lt)

/-- The bytes of the last four symbols, after `out`. The byte 61 is `=`. -/
def last (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=
  let x := value c0
  let y := value c1
  if c3 = 61 then
    if c2 = 61 then
      if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none
    else
      let z := value c2
      if x ||| y ||| z < 64 && z % 4 = 0 then
        some ((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4))
      else none
  else
    let z := value c2
    let w := value c3
    if x ||| y ||| z ||| w < 64 then
      some (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))
    else none

/-- The bytes of the text from position `i` on, after `out`. -/
def decodeFrom (text : ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :=
  if h : i + 4 < text.size then
    let x := value text[i]
    let y := value text[i + 1]
    let z := value text[i + 2]
    let w := value text[i + 3]
    if x ||| y ||| z ||| w < 64 then
      decodeFrom text (i + 4)
        (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))
    else none
  else if h : i + 4 = text.size then
    last text[i] text[i + 1] text[i + 2] text[i + 3] out
  else if i = text.size then some out
  else none
termination_by text.size - i

def decode (text : ByteArray) : Option ByteArray :=
  decodeFrom text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))

end Steps.Base64.Decode.S5
