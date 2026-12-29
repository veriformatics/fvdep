import Fvdep.Abi.V1_0_0
import Fvdep.Base64.Encode.V1_1_0
import Fvdep.Registry.Types.V1

/-! Registry entry `base64.encode@1.1.0` (`docs/library.md` Registry). -/

namespace Fvdep.Registry.Base64.Encode.V1_1_0

def entry : Fvdep.Registry.Types.V1.Module where
  id := "base64.encode"
  version := "1.1.0"
  spec := ``Fvdep.Base64.Encode.V1_1_0.encode
  obligations :=
    [``Fvdep.Base64.Encode.V1_1_0.oneResult, ``Fvdep.Base64.Encode.V1_1_0.oneResultBytes]
  abi := some ``Fvdep.Abi.V1_0_0.encoder
  compat := some "1.0.0"

end Fvdep.Registry.Base64.Encode.V1_1_0
