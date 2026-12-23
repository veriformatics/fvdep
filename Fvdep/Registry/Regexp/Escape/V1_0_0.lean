import Fvdep.Regexp.Escape.V1_0_0
import Fvdep.Registry.Types.V1

/-! Registry entry `regexp.escape@1.0.0` (`docs/library.md` Registry). -/

namespace Fvdep.Registry.Regexp.Escape.V1_0_0

def entry : Fvdep.Registry.Types.V1.Module where
  id := "regexp.escape"
  version := "1.0.0"
  spec := ``Fvdep.Regexp.Escape.V1_0_0.escape
  obligations :=
    [``Fvdep.Regexp.Escape.V1_0_0.readsBack, ``Fvdep.Regexp.Escape.V1_0_0.noOtherPunctuator,
      ``Fvdep.Regexp.Escape.V1_0_0.headSafe]
  abi := none
  compat := none

end Fvdep.Registry.Regexp.Escape.V1_0_0
