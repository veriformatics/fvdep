import Fvdep.Registry.Types.V1
import FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_1_0
import FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0

/-! Proof registry (phase 2, preview; `docs/library.md` Registry) of
`FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_1_0`: the exact relation + the six witnesses. -/

namespace FvdepProofs.Preview.Registry.Profiles.Npm.Base64Js.V1_1_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArrayExact,
        ``FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0.toByteArrayExact),
      (``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingClaim,
        ``FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingClaim),
      (``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.singletonClaim,
        ``FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0.singletonClaim),
      (``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingClaim,
        ``FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingClaim),
      (``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.invalidClaim,
        ``FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0.invalidClaim),
      (``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.urlClaim,
        ``FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0.urlClaim),
      (``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsClaim,
        ``FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsClaim)]
  compat := none

end FvdepProofs.Preview.Registry.Profiles.Npm.Base64Js.V1_1_0
