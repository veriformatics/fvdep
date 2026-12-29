import Fvdep.Registry.Types.V1
import Fvdep.Semver.Compare.V1_1_0

/-! Registry entry `semver.compare@1.1.0` (`docs/library.md` Registry). -/

namespace Fvdep.Registry.Semver.Compare.V1_1_0

def entry : Fvdep.Registry.Types.V1.Module where
  id := "semver.compare"
  version := "1.1.0"
  spec := ``Fvdep.Semver.Compare.V1_1_0.compare
  obligations := [``Fvdep.Semver.Compare.V1_1_0.oneResult]
  abi := none
  compat := some "1.0.0"

end Fvdep.Registry.Semver.Compare.V1_1_0
