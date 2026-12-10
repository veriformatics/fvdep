import Fvdep.Registry.Profiles.Npm.Base64Js.V1_0_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Npm.Base64Js.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Npm.Base64Js.V1_0_0`. -/

namespace FvdepProofs.Registry.Profiles.Npm.Base64Js.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Npm.Base64Js.V1_0_0.fromByteArrayExact,
        ``FvdepProofs.Profiles.Npm.Base64Js.V1_0_0.fromByteArrayExact)]
  compat := none

end FvdepProofs.Registry.Profiles.Npm.Base64Js.V1_0_0
