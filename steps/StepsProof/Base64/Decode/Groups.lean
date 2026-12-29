import Fvdep.Base64.Decode.V1_1_0
import Fvdep.Base64.DecodeUrl.V1_1_0
import Steps.Base64.Decode.Groups
import StepsProof.Base64.Text

namespace StepsProof.Base64.Decode.Groups

open Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)

theorem same {a : Vector Char 64} (good : Good a) :
    ∀ text, Steps.Base64.Decode.Groups.decodeWith a text = decodeWith a text
  | c0 :: c1 :: c2 :: c3 :: rest => by
    rw [decodeWith_four good, ← same good rest]
    rfl
  | [] => (decodeWith_nil a).symm
  | [_] | [_, _] | [_, _, _] => (decodeWith_short good _ (by simp) (by simp)).symm

theorem decode : Steps.Base64.Decode.Groups.decode = Fvdep.Base64.Decode.V1_1_0.decode :=
  funext (same standard_good)

theorem decodeUrl :
    Steps.Base64.Decode.Groups.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=
  funext (same url_good)

end StepsProof.Base64.Decode.Groups
