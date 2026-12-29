/-! What a correct base64 text is. Every program below is measured against this page alone. -/

namespace Steps.Base64

/-- The 64 symbols, in order: symbol number 0 is `A`, symbol number 63 is `/`. -/
def alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

def symbol (n : Nat) : Char := alphabet.getD n '='

/-- `n` written with `width` binary digits, highest digit first. -/
def bits (width n : Nat) : List Bool := (List.range width).reverse.map n.testBit

def byteBits (b : UInt8) : List Bool := bits 8 b.toNat

def groupBits (g : Fin 64) : List Bool := bits 6 g.val

/-- `text` is the base64 text of `bytes`. -/
def IsBase64 (text : List Char) (bytes : List UInt8) : Prop :=
  ∃ (groups : List (Fin 64)) (zeros pads : Nat),
    groups.flatMap groupBits = bytes.flatMap byteBits ++ List.replicate zeros false ∧
    zeros < 6 ∧
    text = groups.map (fun g => symbol g.val) ++ List.replicate pads '=' ∧
    pads < 4 ∧ 4 ∣ text.length

/-- A correct encoder: its result is the base64 text of its input. -/
def CorrectEncoder (encode : List UInt8 → List Char) : Prop :=
  ∀ bytes, IsBase64 (encode bytes) bytes

/-- A correct decoder: it returns `bytes` exactly when the text is the base64 text of `bytes`. -/
def CorrectDecoder (decode : List Char → Option (List UInt8)) : Prop :=
  ∀ text bytes, decode text = some bytes ↔ IsBase64 text bytes

/-! ## The same two statements for programs over byte arrays -/

def CorrectByteEncoder (encode : ByteArray → ByteArray) : Prop :=
  ∀ input, ∃ text : String, encode input = text.toUTF8 ∧ IsBase64 text.toList input.data.toList

def CorrectByteDecoder (decode : ByteArray → Option ByteArray) : Prop :=
  ∀ input output, decode input = some output ↔
    ∃ text : String, input = text.toUTF8 ∧ IsBase64 text.toList output.data.toList

end Steps.Base64
