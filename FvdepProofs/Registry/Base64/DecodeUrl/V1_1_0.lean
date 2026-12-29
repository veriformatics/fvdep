import Fvdep.Registry.Base64.DecodeUrl.V1_1_0
import FvdepProofs.Base64.DecodeUrl.V1_1_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Base64.DecodeUrl.V1_1_0`. -/

namespace FvdepProofs.Registry.Base64.DecodeUrl.V1_1_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Base64.DecodeUrl.V1_1_0.oneResult, ``FvdepProofs.Base64.DecodeUrl.V1_1_0.oneResult),
      (``Fvdep.Base64.DecodeUrl.V1_1_0.oneResultBytes,
        ``FvdepProofs.Base64.DecodeUrl.V1_1_0.oneResultBytes)]
  compat := some ``FvdepProofs.Base64.DecodeUrl.V1_1_0.same

end FvdepProofs.Registry.Base64.DecodeUrl.V1_1_0
