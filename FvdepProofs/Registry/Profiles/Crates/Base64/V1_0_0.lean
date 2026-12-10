import Fvdep.Registry.Profiles.Crates.Base64.V1_0_0
import Fvdep.Registry.Types.V1
import FvdepProofs.Profiles.Crates.Base64.V1_0_0

/-! Proof registry (phase 2; `docs/library.md` Registry) of
`Fvdep.Registry.Profiles.Crates.Base64.V1_0_0`. -/

namespace FvdepProofs.Registry.Profiles.Crates.Base64.V1_0_0

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Profiles.Crates.Base64.V1_0_0.stdEncodeExact,
        ``FvdepProofs.Profiles.Crates.Base64.V1_0_0.stdEncodeExact),
      (``Fvdep.Profiles.Crates.Base64.V1_0_0.stdDecodeExact,
        ``FvdepProofs.Profiles.Crates.Base64.V1_0_0.stdDecodeExact),
      (``Fvdep.Profiles.Crates.Base64.V1_0_0.urlEncodeExact,
        ``FvdepProofs.Profiles.Crates.Base64.V1_0_0.urlEncodeExact),
      (``Fvdep.Profiles.Crates.Base64.V1_0_0.urlDecodeExact,
        ``FvdepProofs.Profiles.Crates.Base64.V1_0_0.urlDecodeExact)]
  compat := none

end FvdepProofs.Registry.Profiles.Crates.Base64.V1_0_0
