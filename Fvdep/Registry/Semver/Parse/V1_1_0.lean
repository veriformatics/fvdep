import Fvdep.Registry.Types.V1
import Fvdep.Semver.Parse.V1_1_0

/-! Registry entry `semver.parse@1.1.0` (`docs/library.md` Registry). -/

namespace Fvdep.Registry.Semver.Parse.V1_1_0

def entry : Fvdep.Registry.Types.V1.Module where
  id := "semver.parse"
  version := "1.1.0"
  spec := ``Fvdep.Semver.Parse.V1_1_0.parse
  obligations := [``Fvdep.Semver.Parse.V1_1_0.oneResult]
  abi := none
  compat := some "1.0.0"

end Fvdep.Registry.Semver.Parse.V1_1_0
