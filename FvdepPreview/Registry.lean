import Fvdep.Registry.ProfileTypes.V1
import FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_1_0
import FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_3_0

/-! The preview registry (`docs/library.md` Profiles; contract `docs/contracts/U10-profiles.md` R3 +
R4): every preview profile entry once. `fvdep index` + `fvdep admit` read this list like
`Fvdep.Registry.profiles`. -/

namespace FvdepPreview.Registry

def profiles : List Fvdep.Registry.ProfileTypes.V1.Profile :=
  [FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_1_0.entry,
    FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_3_0.entry]

end FvdepPreview.Registry
