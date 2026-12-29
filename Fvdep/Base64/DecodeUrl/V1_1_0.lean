import Fvdep.Abi.V1_0_0
import Fvdep.Base64.Rfc4648.V1_1_0

/-! `base64.decode_url@1.1.0`: RFC 4648 §5, the alphabet for URLs and file names. `Correct` is the
statement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is. -/

namespace Fvdep.Base64.DecodeUrl.V1_1_0

open Fvdep.Base64.Rfc4648.V1_1_0

/-- A correct decoder returns `bytes` exactly when the text is the base64 text of `bytes`. It
refuses every other text. -/
def Correct (decode : List Char → Option (List UInt8)) : Prop :=
  ∀ text bytes, decode text = some bytes ↔ IsBase64 url text bytes

/-- The same statement for a program over byte arrays: its input is the text in UTF-8. It also
refuses an input that is not UTF-8. -/
def CorrectBytes (decode : ByteArray → Option ByteArray) : Prop :=
  ∀ input output,
    decode input = some output ↔
      ∃ text : String, input = text.toUTF8 ∧ IsBase64 url text.toList output.data.toList

/-! ## The simplest program -/

def decodeUrl : List Char → Option (List UInt8) := decodeWith url

/-- A program is correct exactly when it gives the same result as `decodeUrl` for every input. -/
def oneResult : Prop := ∀ f, Correct f ↔ f = decodeUrl

/-- A program over byte arrays is correct exactly when it reads its input as a text in UTF-8 and
gives the same result as `decodeUrl`, for every input. It refuses an input that is not UTF-8. -/
def oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.decoder decodeUrl

end Fvdep.Base64.DecodeUrl.V1_1_0
