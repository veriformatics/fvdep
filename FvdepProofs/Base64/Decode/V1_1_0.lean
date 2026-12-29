import Fvdep.Base64.Decode.V1_0_0
import Fvdep.Base64.Decode.V1_1_0
import FvdepProofs.Base64.Rfc4648.V1_1_0

/-! Obligations of `Fvdep.Base64.Decode.V1_1_0`, and its equality with 1.0.0. -/

namespace FvdepProofs.Base64.Decode.V1_1_0

open FvdepProofs.Base64.Rfc4648.V1_1_0

theorem oneResult : Fvdep.Base64.Decode.V1_1_0.oneResult := fun _ => decoder_iff standard_good

theorem oneResultBytes : Fvdep.Base64.Decode.V1_1_0.oneResultBytes := fun _ =>
  decoderBytes_iff standard_good

theorem same : Fvdep.Base64.Decode.V1_1_0.decode = Fvdep.Base64.Decode.V1_0_0.decode :=
  funext fun t => decodeWith_eq standard_good FvdepProofs.Base64.Rfc4648.V1_0_0.standard_good t

end FvdepProofs.Base64.Decode.V1_1_0
