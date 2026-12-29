/-! What a base64 text is, from RFC 4648: §4 (the standard alphabet) and §5 (the alphabet for URLs
and file names). `IsBase64` is the whole statement. The two alphabets and `bits` stand above it. The
programs below it are the simplest ones that follow it.

A text holds symbols of its alphabet, then the `=` signs that it needs (§3.2), and nothing else: no
line breaks (§3.1) and no other characters (§3.3). The bits that hold no data are zeros. The RFC
lets a decoder refuse other bits there (§3.5), and this contract refuses them. So in each alphabet,
each list of bytes has exactly one text.

Shared by `base64.encode`, `base64.decode`, `base64.encode_url` and `base64.decode_url` 1.1.0. -/

namespace Fvdep.Base64.Rfc4648.V1_1_0

/-- §4, Table 1: the symbols for 0 to 63, in order. -/
def standard : Vector Char 64 :=
  ⟨"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray, rfl⟩

/-- §5, Table 2: the same symbols, with `-` and `_` for 62 and 63. -/
def url : Vector Char 64 :=
  ⟨"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList.toArray, rfl⟩

/-- The bits of `x`, the highest first. -/
def bits {width : Nat} (x : BitVec width) : List Bool := List.ofFn x.getMsb

/-- `text` is the base64 text of `bytes`. The bits of the bytes, with as few zeros as possible after
them, make groups of six. Each group gives one symbol of the alphabet. As few `=` signs as possible
after the symbols make the length a multiple of four. -/
def IsBase64 (alphabet : Vector Char 64) (text : List Char) (bytes : List UInt8) : Prop :=
  ∃ (groups : List (BitVec 6)) (zeros pads : Nat),
    groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false ∧
      zeros < 6 ∧
      text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '=' ∧
      text.length % 4 = 0 ∧ pads < 4

/-! ## The simplest programs -/

/-- Groups of six bits. Whole bytes leave no bits, two bits or four bits at the end, and zeros fill
that last group. -/
def sixes : List Bool → List (BitVec 6)
  | a :: b :: c :: d :: e :: f :: rest => .ofBoolListBE [a, b, c, d, e, f] :: sixes rest
  | [a, b, c, d] => [.ofBoolListBE [a, b, c, d, false, false]]
  | [a, b] => [.ofBoolListBE [a, b, false, false, false, false]]
  | _ => []

/-- One symbol for each group, then `=` signs up to a multiple of four. -/
def encodeWith (alphabet : Vector Char 64) (bytes : List UInt8) : List Char :=
  let groups := sixes (bytes.flatMap fun b => bits b.toBitVec)
  let text := groups.map fun g => alphabet.get g.toFin
  text ++ List.replicate ((4 - text.length % 4) % 4) '='

/-- Whole groups of eight bits, one byte each. Bits after the last whole group give no byte. -/
def eights : List Bool → List UInt8
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    .ofBitVec (.ofBoolListBE [a, b, c, d, e, f, g, h]) :: eights rest
  | _ => []

/-- The program reads the bytes from the symbols before the first `=`. It accepts the text exactly
when the text is the base64 text of these bytes. -/
def decodeWith (alphabet : Vector Char 64) (text : List Char) : Option (List UInt8) :=
  let symbols := text.takeWhile (· ≠ '=')
  let bytes := eights (symbols.flatMap fun c => bits (BitVec.ofNat 6 (alphabet.toList.idxOf c)))
  if encodeWith alphabet bytes = text then some bytes else none

end Fvdep.Base64.Rfc4648.V1_1_0
