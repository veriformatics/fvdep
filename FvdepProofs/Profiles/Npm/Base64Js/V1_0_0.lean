import Fvdep.Profiles.Npm.Base64Js.V1_0_0

/-! Proof of `npm:base64-js@1.5.1` 1.0.0's claim (phase 2): the model is its contract through the
adapters. -/

namespace FvdepProofs.Profiles.Npm.Base64Js.V1_0_0

theorem fromByteArrayExact : Fvdep.Profiles.Npm.Base64Js.V1_0_0.fromByteArrayExact := by
  intro x _
  rfl

end FvdepProofs.Profiles.Npm.Base64Js.V1_0_0
