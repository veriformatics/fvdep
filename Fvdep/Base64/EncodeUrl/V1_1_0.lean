import Fvdep.Abi.V1_0_0
import Fvdep.Base64.Rfc4648.V1_1_0

/-! `base64.encode_url@1.1.0`: RFC 4648 §5, the alphabet for URLs and file names. `Correct` is the
statement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is. -/

namespace Fvdep.Base64.EncodeUrl.V1_1_0

open Fvdep.Base64.Rfc4648.V1_1_0

/-- A correct encoder gives the base64 text of every list of bytes. -/
def Correct (encode : List UInt8 → List Char) : Prop := ∀ bytes, IsBase64 url (encode bytes) bytes

/-- The same statement for a program over byte arrays: its result is the text in UTF-8. -/
def CorrectBytes (encode : ByteArray → ByteArray) : Prop :=
  ∀ input, ∃ text : String, encode input = text.toUTF8 ∧ IsBase64 url text.toList input.data.toList

/-! ## The simplest program -/

def encodeUrl : List UInt8 → List Char := encodeWith url

/-- A program is correct exactly when it gives the same result as `encodeUrl` for every input. -/
def oneResult : Prop := ∀ f, Correct f ↔ f = encodeUrl

/-- A program over byte arrays is correct exactly when it gives the same result as `encodeUrl`, with
the text in UTF-8, for every input. -/
def oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.encoder encodeUrl

end Fvdep.Base64.EncodeUrl.V1_1_0
