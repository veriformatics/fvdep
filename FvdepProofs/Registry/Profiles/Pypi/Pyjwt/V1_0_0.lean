import Fvdep.Registry.Profiles.Pypi.Pyjwt.V1_0_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Pypi.Pyjwt.V1_0_0`. -/

namespace FvdepProofs.Registry.Profiles.Pypi.Pyjwt.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlEncodeExact,
        ``FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0.base64urlEncodeExact),
      (``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingClaim,
        ``FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingClaim),
      (``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlDecodeExact,
        ``FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0.base64urlDecodeExact),
      (``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.paddingClaim,
        ``FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0.paddingClaim),
      (``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.unusedBitsClaim,
        ``FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0.unusedBitsClaim),
      (``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.laxAlphabetClaim,
        ``FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0.laxAlphabetClaim)]
  compat := none

end FvdepProofs.Registry.Profiles.Pypi.Pyjwt.V1_0_0
