import Fvdep.Registry.Profiles.Cpython.Base64.V1_0_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Cpython.Base64.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Cpython.Base64.V1_0_0`. -/

namespace FvdepProofs.Registry.Profiles.Cpython.Base64.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64encodeExact,
        ``FvdepProofs.Profiles.Cpython.Base64.V1_0_0.b64encodeExact),
      (``Fvdep.Profiles.Cpython.Base64.V1_0_0.urlsafeB64encodeExact,
        ``FvdepProofs.Profiles.Cpython.Base64.V1_0_0.urlsafeB64encodeExact),
      (``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64decodeValidateExact,
        ``FvdepProofs.Profiles.Cpython.Base64.V1_0_0.b64decodeValidateExact),
      (``Fvdep.Profiles.Cpython.Base64.V1_0_0.unusedBitsClaim,
        ``FvdepProofs.Profiles.Cpython.Base64.V1_0_0.unusedBitsClaim)]
  compat := none

end FvdepProofs.Registry.Profiles.Cpython.Base64.V1_0_0
