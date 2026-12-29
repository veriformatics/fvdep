import Steps.Base64.Statement

namespace Steps.Base64.Decode.S3

/-- For each of the first 128 characters the number of its symbol, or `none`. -/
def values : Array (Option Nat) :=
  ((List.range 128).map fun c => alphabet.idxOf? (Char.ofNat c)).toArray

/-- The number of a symbol. `none` for every other character. -/
def value (c : Char) : Option Nat := values.getD c.toNat none

/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text
does not use must be zero. -/
def group (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do
  let v0 ← value c0
  let v1 ← value c1
  if last && c2 == '=' && c3 == '=' then
    if v1 % 16 = 0 then some [(v0 * 4 + v1 / 16).toUInt8] else none
  else
    let v2 ← value c2
    if last && c3 == '=' then
      if v2 % 4 = 0 then
        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]
      else none
    else
      let v3 ← value c3
      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8,
        (v2 % 4 * 64 + v3).toUInt8]

def decode : List Char → Option (List UInt8)
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let bytes ← group c0 c1 c2 c3 rest.isEmpty
    let more ← decode rest
    some (bytes ++ more)
  | [] => some []
  | _ => none

end Steps.Base64.Decode.S3
