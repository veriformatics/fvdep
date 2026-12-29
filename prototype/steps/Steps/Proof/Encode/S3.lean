import Steps.Base64.Encode.S3
import Steps.Proof.Text

namespace Steps.Proof.Encode.S3

open Steps.Base64 Steps.Base64.Encode.S3
open Fvdep.Base64.Rfc4648.V1_0_0 (encodeWith standard)

theorem symbolAt_eq (n : Nat) : symbolAt n = Fvdep.Base64.Rfc4648.V1_0_0.symbol standard n := by
  simp [symbolAt, symbols, Fvdep.Base64.Rfc4648.V1_0_0.symbol, List.getD,
    Array.getD_eq_getD_getElem?]
  rfl

theorem encode_eq : ∀ b : List UInt8, encode b = encodeWith standard b
  | _ :: _ :: _ :: rest => by simp only [encode, encodeWith, encode_eq rest, symbolAt_eq]
  | [_, _] | [_] => by simp only [encode, encodeWith, symbolAt_eq]
  | [] => rfl

theorem correct : CorrectEncoder encode := correctEncoder_iff.mpr (funext encode_eq)

end Steps.Proof.Encode.S3
