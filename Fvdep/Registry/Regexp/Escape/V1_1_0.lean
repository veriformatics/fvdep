import Fvdep.Regexp.Escape.V1_1_0
import Fvdep.Registry.Types.V1

/-! Registry entry `regexp.escape@1.1.0` (`docs/library.md` Registry). -/

namespace Fvdep.Registry.Regexp.Escape.V1_1_0

def entry : Fvdep.Registry.Types.V1.Module where
  id := "regexp.escape"
  version := "1.1.0"
  spec := ``Fvdep.Regexp.Escape.V1_1_0.escape
  obligations := [``Fvdep.Regexp.Escape.V1_1_0.oneResult]
  abi := none
  compat := some "1.0.0"

end Fvdep.Registry.Regexp.Escape.V1_1_0
