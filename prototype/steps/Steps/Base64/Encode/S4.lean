import Steps.Base64.Statement

namespace Steps.Base64.Encode.S4

/-- The 64 symbols, one byte each, side by side in memory. -/
def letters : ByteArray := ⟨(alphabet.map fun c => c.toNat.toUInt8).toArray⟩

def letter (n : Nat) : UInt8 := letters.get! n

/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/
def encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 2 < input.size then
    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat
    encodeFrom input (i + 3)
      ((((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push
        (letter (n / 64 % 64))).push (letter (n % 64)))
  else if h : i + 1 < input.size then
    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256
    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push
      (letter (n / 64 % 64))).push 61
  else if h : i < input.size then
    let n := input[i].toNat * 65536
    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push 61).push 61
  else out
termination_by input.size - i

def encode (input : ByteArray) : ByteArray := encodeFrom input 0 ByteArray.empty

end Steps.Base64.Encode.S4
