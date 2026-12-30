import Fvdep.Regexp.Escape.V2_0_0

namespace Steps.Regexp.Escape.V2_0_0.Arrays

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

/-- Write the characters from place `i` on, and add them to `out`. -/
def escapeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 1 < input.size then
    let unit := unitAt input i h
    if isLeading unit && trailingAt input (i + 2) then
      escapeFrom input (i + 4) (out ++ input.extract i (i + 4))
    else escapeFrom input (i + 2) ((written [unit]).foldl push out)
  else out
termination_by input.size - i

def escape (input : ByteArray) : Option ByteArray :=
  if input.size % 2 = 1 then none
  else
    let out := ByteArray.empty
    if h : 0 + 1 < input.size then
      let first := unitAt input 0 h
      if isAsciiLetterOrDigit first then some (escapeFrom input 2 ((code first).foldl push out))
      else some (escapeFrom input 0 out)
    else some out

end Steps.Regexp.Escape.V2_0_0.Arrays
