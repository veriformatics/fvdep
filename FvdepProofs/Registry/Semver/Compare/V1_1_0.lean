import Fvdep.Registry.Semver.Compare.V1_1_0
import FvdepProofs.Semver.Compare.V1_1_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Semver.Compare.V1_1_0`. -/

namespace FvdepProofs.Registry.Semver.Compare.V1_1_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Semver.Compare.V1_1_0.oneResult, ``FvdepProofs.Semver.Compare.V1_1_0.oneResult)]
  compat := some ``FvdepProofs.Semver.Compare.V1_1_0.same

end FvdepProofs.Registry.Semver.Compare.V1_1_0
