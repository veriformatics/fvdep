import Fvdep.Base64.Encode.V1_1_0
import Fvdep.Base64.EncodeUrl.V1_1_0
import Steps.Base64.Encode.Groups
import StepsProof.Base64.Text

namespace StepsProof.Base64.Encode.Groups

open Fvdep.Base64.Rfc4648.V1_1_0 (standard url)

theorem same (a : Vector Char 64) :
    ∀ b, Steps.Base64.Encode.Groups.encodeWith a b = Fvdep.Base64.Rfc4648.V1_1_0.encodeWith a b
  | x :: y :: z :: rest => by
    rw [encodeWith_three, ← same a rest]
    rfl
  | [x, y] => (encodeWith_two a x y).symm
  | [x] => (encodeWith_one a x).symm
  | [] => (encodeWith_nil a).symm

theorem encode :
    Steps.Base64.Encode.Groups.encode = Fvdep.Base64.Encode.V1_1_0.encode := funext (same standard)

theorem encodeUrl :
    Steps.Base64.Encode.Groups.encodeUrl = Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=
  funext (same url)

end StepsProof.Base64.Encode.Groups
