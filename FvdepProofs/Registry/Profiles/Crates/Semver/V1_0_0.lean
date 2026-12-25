import Fvdep.Registry.Profiles.Crates.Semver.V1_0_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Crates.Semver.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Crates.Semver.V1_0_0`. -/

namespace FvdepProofs.Registry.Profiles.Crates.Semver.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Crates.Semver.V1_0_0.parseExact,
        ``FvdepProofs.Profiles.Crates.Semver.V1_0_0.parseExact),
      (``Fvdep.Profiles.Crates.Semver.V1_0_0.aboveClaim,
        ``FvdepProofs.Profiles.Crates.Semver.V1_0_0.aboveClaim),
      (``Fvdep.Profiles.Crates.Semver.V1_0_0.cmpPrecedenceExact,
        ``FvdepProofs.Profiles.Crates.Semver.V1_0_0.cmpPrecedenceExact),
      (``Fvdep.Profiles.Crates.Semver.V1_0_0.cmpExact,
        ``FvdepProofs.Profiles.Crates.Semver.V1_0_0.cmpExact),
      (``Fvdep.Profiles.Crates.Semver.V1_0_0.buildClaim,
        ``FvdepProofs.Profiles.Crates.Semver.V1_0_0.buildClaim)]
  compat := none

end FvdepProofs.Registry.Profiles.Crates.Semver.V1_0_0
