import Fvdep.Abi.V1_1_0
import Fvdep.Regexp.Escape.V2_0_0
import Fvdep.Registry.Types.V1

/-! Registry entry `regexp.escape@2.0.0` (`docs/library.md` Registry). -/

namespace Fvdep.Registry.Regexp.Escape.V2_0_0

def entry : Fvdep.Registry.Types.V1.Module where
  id := "regexp.escape"
  version := "2.0.0"
  spec := ``Fvdep.Regexp.Escape.V2_0_0.escape
  obligations :=
    [``Fvdep.Regexp.Escape.V2_0_0.oneResult, ``Fvdep.Regexp.Escape.V2_0_0.oneResultBytes]
  abi := some ``Fvdep.Abi.V1_1_0.utf16le
  compat := none

end Fvdep.Registry.Regexp.Escape.V2_0_0
