import FvdepPreview.Profiles.Npm.Base64Js.V1_1_0
import FvdepProofs.Profiles.Npm.Base64Js.V1_2_0

/-! Proofs of `npm:base64-js@1.5.1` 1.1.0's claims (phase 2; preview): the exact relation = 1.2.0's,
whose guards + behaviours are the same definitions under published names, the model equal to it
(`toByteArray_eq`); each witness lies
inside its guard alone + the package's behaviour there differs from the contract. -/

namespace FvdepProofs.Preview.Profiles.Npm.Base64Js.V1_1_0

open Fvdep.Profile.V1_0_0

/-- The two quartet loops agree (each compiles its own recursion, so `rfl` stops here). -/
theorem quartets_eq (s : List UInt16) (k : Nat) :
    FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.quartets s k =
      Fvdep.Profiles.Npm.Base64Js.V1_2_0.quartets s k := by
  fun_induction FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.quartets s k with
  | case1 a b c d rest k n
    ih =>
    rw [Fvdep.Profiles.Npm.Base64Js.V1_2_0.quartets, ih]
    rfl
  | case2 s k h => exact (Fvdep.Profiles.Npm.Base64Js.V1_2_0.quartets.eq_2 s k h).symm

theorem toByteArray_eq :
    FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArray =
      Fvdep.Profiles.Npm.Base64Js.V1_2_0.toByteArray := by
  funext s
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArray
  simp only [quartets_eq]
  rfl

theorem toByteArrayExact : FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArrayExact := by
  unfold FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArrayExact
  rw [toByteArray_eq]
  exact FvdepProofs.Profiles.Npm.Base64Js.V1_2_0.toByteArrayExact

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
