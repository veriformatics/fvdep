import Steps.Base64.Statement

namespace Steps.Base64.Encode.S1

/-- The number that a list of binary digits writes. -/
def number (digits : List Bool) : Nat := digits.foldl (fun n digit => 2 * n + digit.toNat) 0

/-- Groups of six digits, the last one filled with zeros. -/
def sixes : List Bool → List (List Bool)
  | a :: b :: c :: d :: e :: f :: rest => [a, b, c, d, e, f] :: sixes rest
  | [] => []
  | short => [short ++ List.replicate (6 - short.length) false]

def encode (bytes : List UInt8) : List Char :=
  let text := (sixes (bytes.flatMap byteBits)).map fun group => symbol (number group)
  text ++ List.replicate (3 * text.length % 4) '='

end Steps.Base64.Encode.S1
