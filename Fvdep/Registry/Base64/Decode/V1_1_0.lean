import Fvdep.Abi.V1_0_0
import Fvdep.Base64.Decode.V1_1_0
import Fvdep.Registry.Types.V1

/-! Registry entry `base64.decode@1.1.0` (`docs/library.md` Registry). -/

namespace Fvdep.Registry.Base64.Decode.V1_1_0

def entry : Fvdep.Registry.Types.V1.Module where
  id := "base64.decode"
  version := "1.1.0"
  spec := ``Fvdep.Base64.Decode.V1_1_0.decode
  obligations :=
    [``Fvdep.Base64.Decode.V1_1_0.oneResult, ``Fvdep.Base64.Decode.V1_1_0.oneResultBytes]
  abi := some ``Fvdep.Abi.V1_0_0.decoder
  compat := some "1.0.0"

end Fvdep.Registry.Base64.Decode.V1_1_0
