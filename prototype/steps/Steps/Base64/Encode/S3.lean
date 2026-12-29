import Steps.Base64.Statement

namespace Steps.Base64.Encode.S3

/-- The 64 symbols in an array: symbol number `n` is at position `n`. -/
def symbols : Array Char := alphabet.toArray

def symbolAt (n : Nat) : Char := symbols.getD n '='

def encode : List UInt8 → List Char
  | a :: b :: c :: rest =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    symbolAt (n / 262144) :: symbolAt (n / 4096 % 64) :: symbolAt (n / 64 % 64) ::
      symbolAt (n % 64) :: encode rest
  | [a, b] =>
    let n := a.toNat * 65536 + b.toNat * 256
    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), symbolAt (n / 64 % 64), '=']
  | [a] =>
    let n := a.toNat * 65536
    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), '=', '=']
  | [] => []

end Steps.Base64.Encode.S3
