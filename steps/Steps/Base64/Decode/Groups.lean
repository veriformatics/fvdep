import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Decode.Groups

open Fvdep.Base64.Rfc4648.V1_1_0

/-- The number of a symbol. `none` for every other character. -/
def value (alphabet : Vector Char 64) (c : Char) : Option Nat := alphabet.toList.idxOf? c

/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does
not use must be zero. -/
def group (alphabet : Vector Char 64) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do
  let v0 ← value alphabet c0
  let v1 ← value alphabet c1
  if last && c2 == '=' && c3 == '=' then
    if v1 % 16 = 0 then
      some [(v0 * 4 + v1 / 16).toUInt8]
    else
      none
  else
    let v2 ← value alphabet c2
    if last && c3 == '=' then
      if v2 % 4 = 0 then
        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]
      else
        none
    else
      let v3 ← value alphabet c3
      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]

def decodeWith (alphabet : Vector Char 64) : List Char → Option (List UInt8)
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let bytes ← group alphabet c0 c1 c2 c3 rest.isEmpty
    let more ← decodeWith alphabet rest
    some (bytes ++ more)
  | [] => some []
  | _ => none

def decode : List Char → Option (List UInt8) := decodeWith standard

def decodeUrl : List Char → Option (List UInt8) := decodeWith url

end Steps.Base64.Decode.Groups
