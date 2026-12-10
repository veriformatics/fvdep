import FvdepPreview.Profiles.Npm.Base64Js.V1_1_0

/-! Proofs of `npm:base64-js@1.5.1` 1.1.0's witness claims (phase 2; preview): each witness lies
inside its guard alone + the package's behaviour there differs from the contract. The exact relation
is open (`.agent/deferred.md`). -/

namespace FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0

open Fvdep.Profile.V1_0_0

theorem excessPaddingClaim : FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingClaim := by
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingClaim Witness
  decide

theorem singletonClaim : FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.singletonClaim := by
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.singletonClaim Witness
  decide

theorem afterPaddingClaim : FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingClaim := by
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingClaim Witness
  decide

theorem invalidClaim : FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.invalidClaim := by
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.invalidClaim Witness
  decide

theorem urlClaim : FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.urlClaim := by
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.urlClaim Witness
  decide

theorem unusedBitsClaim : FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsClaim := by
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsClaim Witness
  decide

end FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0
