import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `npm:base64-js@1.5.1` 1.3.0 (preview; contract `docs/contracts/U10-profiles.md`
L3): empty since 1.2.0 published `toByteArray`. -/

namespace FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_3_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "npm:base64-js@1.5.1"
  version := "1.3.0"
  artifact :=
    "sha512:00aa5a6251e7f2de1255b3870b2f9be7e28a82f478bebb03f2f6efadb890269b3b7ca0d3923903af2ea38\
      b4ad42630b49336cd78f2f0cf1abc8b2a68e35a9e58"
  runtime := "node 26.14.0"
  options := []
  notes := ["No operation is in preview: 1.2.0 publishes toByteArray with fromByteArray."]
  operations := []
  uncovered := ["fromByteArray", "toByteArray", "byteLength"]

end FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_3_0
