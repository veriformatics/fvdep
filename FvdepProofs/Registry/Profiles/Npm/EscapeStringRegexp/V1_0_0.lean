import Fvdep.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Npm.EscapeStringRegexp.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0`. -/

namespace FvdepProofs.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.escapeExact,
        ``FvdepProofs.Profiles.Npm.EscapeStringRegexp.V1_0_0.escapeExact),
      (``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.loneSurrogateClaim,
        ``FvdepProofs.Profiles.Npm.EscapeStringRegexp.V1_0_0.loneSurrogateClaim),
      (``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.fewerEscapesClaim,
        ``FvdepProofs.Profiles.Npm.EscapeStringRegexp.V1_0_0.fewerEscapesClaim)]
  compat := none

end FvdepProofs.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0
