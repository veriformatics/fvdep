import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Encode.Groups

open Fvdep.Base64.Rfc4648.V1_1_0

/-- The symbol for the lowest six bits of `n`. -/
def symbol (alphabet : Vector Char 64) (n : Nat) : Char := alphabet.get (Fin.ofNat 64 n)

def encodeWith (alphabet : Vector Char 64) : List UInt8 → List Char
  | a :: b :: c :: rest =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    symbol alphabet (n / 262144) ::
      symbol alphabet (n / 4096) ::
      symbol alphabet (n / 64) :: symbol alphabet n :: encodeWith alphabet rest
  | [a, b] =>
    let n := a.toNat * 65536 + b.toNat * 256
    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), symbol alphabet (n / 64), '=']
  | [a] =>
    let n := a.toNat * 65536
    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), '=', '=']
  | [] => []

def encode : List UInt8 → List Char := encodeWith standard

def encodeUrl : List UInt8 → List Char := encodeWith url

end Steps.Base64.Encode.Groups
