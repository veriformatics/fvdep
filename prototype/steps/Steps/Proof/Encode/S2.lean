import Steps.Base64.Encode.S2
import Steps.Proof.Text

namespace Steps.Proof.Encode.S2

open Steps.Base64 Steps.Base64.Encode.S2
open Fvdep.Base64.Rfc4648.V1_0_0 (encodeWith standard)

theorem encode_eq : ∀ b : List UInt8, encode b = encodeWith standard b
  | _ :: _ :: _ :: rest => by simp only [encode, encodeWith, encode_eq rest, symbol_eq]
  | [_, _] | [_] | [] => rfl

theorem correct : CorrectEncoder encode := correctEncoder_iff.mpr (funext encode_eq)

end Steps.Proof.Encode.S2
