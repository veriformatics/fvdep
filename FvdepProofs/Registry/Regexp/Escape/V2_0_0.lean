import Fvdep.Registry.Regexp.Escape.V2_0_0
import FvdepProofs.Regexp.Escape.V2_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Regexp.Escape.V2_0_0`. -/

namespace FvdepProofs.Registry.Regexp.Escape.V2_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Regexp.Escape.V2_0_0.oneResult, ``FvdepProofs.Regexp.Escape.V2_0_0.oneResult),
      (``Fvdep.Regexp.Escape.V2_0_0.oneResultBytes,
        ``FvdepProofs.Regexp.Escape.V2_0_0.oneResultBytes)]
  compat := none

end FvdepProofs.Registry.Regexp.Escape.V2_0_0
