import Fvdep.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Npm.Semver.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0`. -/

namespace FvdepProofs.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Npm.Semver.V1_0_0.parseExact,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.parseExact),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.tooLongClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.unsafeCoreClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.trimmedClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.leadingVClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.validExact,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.validExact),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongValidClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.tooLongValidClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreValidClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.unsafeCoreValidClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedValidClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.trimmedValidClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVValidClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.leadingVValidClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.buildClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.buildClaim),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.compareExact,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.compareExact),
      (``Fvdep.Profiles.Npm.Semver.V1_0_0.roundedClaim,
        ``FvdepProofs.Profiles.Npm.Semver.V1_0_0.roundedClaim)]
  compat := none

end FvdepProofs.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0
