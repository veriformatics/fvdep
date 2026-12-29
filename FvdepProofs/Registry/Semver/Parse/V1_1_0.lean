import Fvdep.Registry.Semver.Parse.V1_1_0
import FvdepProofs.Semver.Parse.V1_1_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Semver.Parse.V1_1_0`. -/

namespace FvdepProofs.Registry.Semver.Parse.V1_1_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Semver.Parse.V1_1_0.oneResult, ``FvdepProofs.Semver.Parse.V1_1_0.oneResult)]
  compat := some ``FvdepProofs.Semver.Parse.V1_1_0.same

end FvdepProofs.Registry.Semver.Parse.V1_1_0
