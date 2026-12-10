import Fvdep.Profiles.Crates.Base64.V1_0_0

/-! Proofs of `crates:base64@0.22.1` 1.0.0's claims (phase 2): each model is its contract through
the adapters. -/

namespace FvdepProofs.Profiles.Crates.Base64.V1_0_0

theorem stdEncodeExact : Fvdep.Profiles.Crates.Base64.V1_0_0.stdEncodeExact := by
  intro x _
  rfl

theorem stdDecodeExact : Fvdep.Profiles.Crates.Base64.V1_0_0.stdDecodeExact := by
  intro x _
  rfl

theorem urlEncodeExact : Fvdep.Profiles.Crates.Base64.V1_0_0.urlEncodeExact := by
  intro x _
  rfl

theorem urlDecodeExact : Fvdep.Profiles.Crates.Base64.V1_0_0.urlDecodeExact := by
  intro x _
  rfl

end FvdepProofs.Profiles.Crates.Base64.V1_0_0
