import Steps.Base64.Statement

namespace Steps.Base64.Encode.S5

/-- The 64 symbols, one byte each, side by side in memory. -/
def letters : ByteArray := ⟨(alphabet.map fun c => c.toNat.toUInt8).toArray⟩

def letter (n : UInt8) : UInt8 := letters.get! n.toNat

/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/
def encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 2 < input.size then
    let a := input[i]
    let b := input[i + 1]
    let c := input[i + 2]
    encodeFrom input (i + 3)
      ((((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push
        (letter (b % 16 * 4 + c / 64))).push (letter (c % 64)))
  else if h : i + 1 < input.size then
    let a := input[i]
    let b := input[i + 1]
    (((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push
      (letter (b % 16 * 4))).push 61
  else if h : i < input.size then
    let a := input[i]
    (((out.push (letter (a / 4))).push (letter (a % 4 * 16))).push 61).push 61
  else out
termination_by input.size - i

def encode (input : ByteArray) : ByteArray :=
  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))

end Steps.Base64.Encode.S5
