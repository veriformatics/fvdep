import Fvdep.Registry.Regexp.Escape.V1_1_0
import FvdepProofs.Regexp.Escape.V1_1_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Regexp.Escape.V1_1_0`. -/

namespace FvdepProofs.Registry.Regexp.Escape.V1_1_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Regexp.Escape.V1_1_0.oneResult, ``FvdepProofs.Regexp.Escape.V1_1_0.oneResult)]
  compat := some ``FvdepProofs.Regexp.Escape.V1_1_0.same

end FvdepProofs.Registry.Regexp.Escape.V1_1_0
