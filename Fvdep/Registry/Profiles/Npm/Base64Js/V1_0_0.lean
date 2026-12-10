import Fvdep.Profiles.Npm.Base64Js.V1_0_0
import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `npm:base64-js@1.5.1` 1.0.0 (published; contract `docs/contracts/U10-profiles.md`
L3). -/

namespace Fvdep.Registry.Profiles.Npm.Base64Js.V1_0_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "npm:base64-js@1.5.1"
  version := "1.0.0"
  artifact :=
    "sha512:00aa5a6251e7f2de1255b3870b2f9be7e28a82f478bebb03f2f6efadb890269b3b7ca0d3923903af2ea38\
      b4ad42630b49336cd78f2f0cf1abc8b2a68e35a9e58"
  runtime := "node 26.14.0"
  options := []
  notes :=
    ["Measured: the npm tarball's CommonJS index.js under Node 26.14.0 linux-x64 (the \
        nodejs.org archive, sha256 \
        9d71dc178e15eb59247e7acfc863b1ad501d0c8feffbec81ff775d43cfb0e8f1).",
      "Host premise: stable, unmodified built-ins, an input whose bytes and length stay \
        unchanged during the call (no concurrent writer through a shared buffer) and an \
        allocation that succeeds; other argument types (a plain Array, objects) are not \
        covered."]
  operations :=
    [{  name := "fromByteArray"
        api := "base64js.fromByteArray(uint8)"
        contract := "base64.encode@1.0.0"
        model := ``Fvdep.Profiles.Npm.Base64Js.V1_0_0.fromByteArray
        modelSays :=
          "The contract as a JavaScript string: the standard alphabet with = padding. The \
         package encodes in chunks of 16,383 bytes, a multiple of 3, so the chunks join to the \
         one-pass encoding."
        domain := ``Fvdep.Profiles.Npm.Base64Js.V1_0_0.encodeDomain
        domainSays :=
          "Every Uint8Array of at most 402,653,166 bytes whose contents stay unchanged during \
         the call: a longer one's encoding passes V8 x64's string length."
        input := ``Fvdep.Profiles.Npm.Base64Js.V1_0_0.bytesIn
        output := ``Fvdep.Profiles.Npm.Base64Js.V1_0_0.unitsOut
        adapterSays := "Bytes in unchanged; the contract's text out as UTF-16 code units."
        samples := ``Fvdep.Profiles.Npm.Base64Js.V1_0_0.fromByteArraySamples
        claim := ``Fvdep.Profiles.Npm.Base64Js.V1_0_0.fromByteArrayExact
        deviations := [] }]
  uncovered := ["toByteArray", "byteLength"]

end Fvdep.Registry.Profiles.Npm.Base64Js.V1_0_0
