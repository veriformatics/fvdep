import Fvdep.Registry.Regexp.Escape.V1_0_0
import FvdepProofs.Regexp.Escape.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Regexp.Escape.V1_0_0`. -/

namespace FvdepProofs.Registry.Regexp.Escape.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Regexp.Escape.V1_0_0.readsBack, ``FvdepProofs.Regexp.Escape.V1_0_0.readsBack),
      (``Fvdep.Regexp.Escape.V1_0_0.noOtherPunctuator,
        ``FvdepProofs.Regexp.Escape.V1_0_0.noOtherPunctuator),
      (``Fvdep.Regexp.Escape.V1_0_0.headSafe, ``FvdepProofs.Regexp.Escape.V1_0_0.headSafe)]
  compat := none

end FvdepProofs.Registry.Regexp.Escape.V1_0_0
