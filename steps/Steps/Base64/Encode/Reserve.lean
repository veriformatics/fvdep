import Fvdep.Base64.Rfc4648.V1_1_0

namespace Steps.Base64.Encode.Reserve

open Fvdep.Base64.Rfc4648.V1_1_0

/-- The byte of the symbol for the lowest six bits of `n`. -/
def letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=
  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8

/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/
def encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :
    ByteArray :=
  if h : i + 2 < input.size then
    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat
    let out := out.push (letter alphabet (n / 262144))
    let out := out.push (letter alphabet (n / 4096))
    let out := out.push (letter alphabet (n / 64))
    let out := out.push (letter alphabet n)
    encodeFrom alphabet input (i + 3) out
  else
    if h : i + 1 < input.size then
      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256
      let out := out.push (letter alphabet (n / 262144))
      let out := out.push (letter alphabet (n / 4096))
      let out := out.push (letter alphabet (n / 64))
      out.push 61
    else
      if h : i < input.size then
        let n := input[i].toNat * 65536
        let out := out.push (letter alphabet (n / 262144))
        let out := out.push (letter alphabet (n / 4096))
        let out := out.push 61
        out.push 61
      else out
termination_by input.size - i

/-- Ask once for the memory of the whole text: four bytes for every three, rounded up. -/
def encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=
  encodeFrom alphabet input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))

def encode (input : ByteArray) : ByteArray := encodeWhole standard input

def encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input

end Steps.Base64.Encode.Reserve
