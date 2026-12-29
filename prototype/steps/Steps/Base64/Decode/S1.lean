import Steps.Base64.Encode.S1

namespace Steps.Base64.Decode.S1

/-! The encoder that `decode` calls is step 1 of `base64.encode`. -/

/-- The number that a list of binary digits writes. -/
def number (digits : List Bool) : Nat := digits.foldl (fun n digit => 2 * n + digit.toNat) 0

/-- Whole groups of eight digits, one byte each. An incomplete last group is dropped. -/
def eights : List Bool → List UInt8
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    (number [a, b, c, d, e, f, g, h]).toUInt8 :: eights rest
  | _ => []

def decode (text : List Char) : Option (List UInt8) :=
  let symbols := text.takeWhile (· ≠ '=')
  let bytes := eights (symbols.flatMap fun c => bits 6 (alphabet.idxOf c))
  if Encode.S1.encode bytes = text then some bytes else none

end Steps.Base64.Decode.S1
