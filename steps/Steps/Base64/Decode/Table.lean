import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Decode.Table

open Fvdep.Base64.Rfc4648.V1_1_0

/-- For each of the 128 ASCII characters, the number of its symbol, or `none`. -/
def valuesOf (alphabet : Vector Char 64) : Array (Option Nat) :=
  Array.ofFn fun c : Fin 128 => alphabet.toList.idxOf? (Char.ofNat c)

/-- The number of a symbol. `none` for every other character. -/
def value (values : Array (Option Nat)) (c : Char) : Option Nat := values.getD c.toNat none

/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does
not use must be zero. -/
def group (values : Array (Option Nat)) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) :=
  do
  let v0 ← value values c0
  let v1 ← value values c1
  if last && c2 == '=' && c3 == '=' then
    if v1 % 16 = 0 then
      some [(v0 * 4 + v1 / 16).toUInt8]
    else
      none
  else
    let v2 ← value values c2
    if last && c3 == '=' then
      if v2 % 4 = 0 then
        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]
      else
        none
    else
      let v3 ← value values c3
      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]

def decodeWith (values : Array (Option Nat)) : List Char → Option (List UInt8)
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let bytes ← group values c0 c1 c2 c3 rest.isEmpty
    let more ← decodeWith values rest
    some (bytes ++ more)
  | [] => some []
  | _ => none

def decode : List Char → Option (List UInt8) := decodeWith (valuesOf standard)

def decodeUrl : List Char → Option (List UInt8) := decodeWith (valuesOf url)

end Steps.Base64.Decode.Table
