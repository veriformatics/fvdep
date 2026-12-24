import Fvdep.Registry.Profiles.Npm.Base64Js.V1_2_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Npm.Base64Js.V1_0_0
import FvdepProofs.Profiles.Npm.Base64Js.V1_2_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Npm.Base64Js.V1_2_0`. -/

namespace FvdepProofs.Registry.Profiles.Npm.Base64Js.V1_2_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Npm.Base64Js.V1_0_0.fromByteArrayExact,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_0_0.fromByteArrayExact),
      (``Fvdep.Profiles.Npm.Base64Js.V1_2_0.toByteArrayExact,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.toByteArrayExact),
      (``Fvdep.Profiles.Npm.Base64Js.V1_2_0.excessPaddingClaim,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.excessPaddingClaim),
      (``Fvdep.Profiles.Npm.Base64Js.V1_2_0.singletonClaim,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.singletonClaim),
      (``Fvdep.Profiles.Npm.Base64Js.V1_2_0.afterPaddingClaim,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.afterPaddingClaim),
      (``Fvdep.Profiles.Npm.Base64Js.V1_2_0.invalidClaim,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.invalidClaim),
      (``Fvdep.Profiles.Npm.Base64Js.V1_2_0.urlClaim,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.urlClaim),
      (``Fvdep.Profiles.Npm.Base64Js.V1_2_0.unusedBitsClaim,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.unusedBitsClaim)]
  compat := none

end FvdepProofs.Registry.Profiles.Npm.Base64Js.V1_2_0
