import Fvdep.Regexp.Escape.V2_0_0

namespace Steps.Regexp.Escape.V2_0_0.Runs

open Fvdep.Abi.V1_1_0 (bytesOf)
open Fvdep.Regexp.Escape.V2_0_0

/-- The code unit at place `i` of the input, the low byte first. -/
def unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=
  input[i].toUInt16 + 256 * input[i + 1].toUInt16

/-- A trailing surrogate stands at place `i`. -/
def trailingAt (input : ByteArray) (i : Nat) : Bool :=
  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false

/-- Add a code unit to `out`, the low byte first. -/
def push (out : ByteArray) (unit : UInt16) : ByteArray :=
  let out := out.push (unit % 256).toUInt8
  out.push (unit / 256).toUInt8

/-- What each ASCII character becomes, as bytes. The program makes this table once, by the
contract's rules. -/
def texts : Vector ByteArray 128 := .ofFn fun n => bytesOf (written [n.val.toUInt16])

/-- The code of each ASCII character, as bytes. An ASCII letter or an ASCII digit at the start of
the string becomes this. The program makes this table once too. -/
def codes : Vector ByteArray 128 := .ofFn fun n => bytesOf (code n.val.toUInt16)

/-- For each ASCII character: 1 when it stays as it is, else 0. -/
def stays : { bytes : ByteArray // bytes.size = 128 } :=
  ⟨⟨Array.ofFn fun n : Fin 128 => if written [n.val.toUInt16] = [n.val.toUInt16] then 1 else 0⟩,
    Array.size_ofFn⟩

/-- The white space and the line ends of `spaces` that are not ASCII characters. -/
def isWideSpace (unit : UInt16) : Bool :=
  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||
    unit == 0x2029 ||
    unit == 0x202F ||
    unit == 0x205F ||
    unit == 0x3000 ||
    unit == 0xFEFF

/-- Add the bytes of the input from place `start` to place `i` to `out`, all at once. -/
def copy (input : ByteArray) (start i : Nat) (out : ByteArray) : ByteArray :=
  if start < i then input.copySlice start out out.size (i - start) false else out

/-- Write the characters from place `i` on, and add them to `out`. The characters from place
`start` to place `i` stay as they are, and they are not in `out` yet. -/
def escapeFrom (input : ByteArray) (start i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 1 < input.size then
    let unit := unitAt input i h
    if ascii : unit.toNat < 128 then
      if stays.val[unit.toNat]'(Nat.lt_of_lt_of_eq ascii stays.property.symm) = 1 then
        escapeFrom input start (i + 2) out
      else escapeFrom input (i + 2) (i + 2) (copy input start i out ++ texts[unit.toNat])
    else
      if isLeading unit && trailingAt input (i + 2) then escapeFrom input start (i + 4) out
      else
        if isWideSpace unit || isSurrogate unit then
          escapeFrom input (i + 2) (i + 2) ((code unit).foldl push (copy input start i out))
        else escapeFrom input start (i + 2) out
  else copy input start i out
termination_by input.size - i

def escape (input : ByteArray) : Option ByteArray :=
  if input.size % 2 = 1 then none
  else
    let out := ByteArray.emptyWithCapacity (2 * input.size)
    if h : 0 + 1 < input.size then
      let first := unitAt input 0 h
      if ascii : isAsciiLetterOrDigit first ∧ first.toNat < 128 then
        some (escapeFrom input 2 2 (out ++ codes[first.toNat]))
      else some (escapeFrom input 0 0 out)
    else some out

end Steps.Regexp.Escape.V2_0_0.Runs
