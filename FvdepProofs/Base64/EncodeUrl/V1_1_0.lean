import Fvdep.Base64.EncodeUrl.V1_0_0
import Fvdep.Base64.EncodeUrl.V1_1_0
import FvdepProofs.Base64.Rfc4648.V1_1_0

/-! Obligations of `Fvdep.Base64.EncodeUrl.V1_1_0`, and its equality with 1.0.0. -/

namespace FvdepProofs.Base64.EncodeUrl.V1_1_0

open FvdepProofs.Base64.Rfc4648.V1_1_0

theorem oneResult : Fvdep.Base64.EncodeUrl.V1_1_0.oneResult := fun _ => encoder_iff

theorem oneResultBytes : Fvdep.Base64.EncodeUrl.V1_1_0.oneResultBytes := fun _ => encoderBytes_iff

theorem same : Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl = Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl :=
  funext fun b => encodeWith_eq _ b

end FvdepProofs.Base64.EncodeUrl.V1_1_0
