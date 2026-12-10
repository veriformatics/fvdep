import Fvdep.Registry.ProfileTypes.V1
import FvdepPreview.Profiles.Npm.Base64Js.V1_1_0

/-! Registry entry `npm:base64-js@1.5.1` 1.1.0 (preview; contract `docs/contracts/U10-profiles.md`
L3): `toByteArray` with its six deviations; its exact relation is not proven yet. -/

namespace FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_1_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "npm:base64-js@1.5.1"
  version := "1.1.0"
  artifact :=
    "sha512:00aa5a6251e7f2de1255b3870b2f9be7e28a82f478bebb03f2f6efadb890269b3b7ca0d3923903af2ea38\
      b4ad42630b49336cd78f2f0cf1abc8b2a68e35a9e58"
  runtime := "node 26.14.0"
  options := []
  notes :=
    ["Measured: the npm tarball's CommonJS index.js under Node 26.14.0 linux-x64 (the \
        nodejs.org archive, sha256 \
        9d71dc178e15eb59247e7acfc863b1ad501d0c8feffbec81ff775d43cfb0e8f1).",
      "Host premise: stable, unmodified built-ins and an allocation that succeeds; other \
        argument types (a plain Array, objects) are not covered."]
  operations :=
    [{  name := "toByteArray"
        api := "base64js.toByteArray(b64)"
        contract := "base64.decode@1.0.0"
        model := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArray
        modelSays :=
          "A port of the tarball's index.js over the string's UTF-16 code units: getLens (a \
         length that is not a multiple of 4 throws; a leading = makes the array length \
         negative, a RangeError: both reject), _byteLength into a zero-filled Uint8Array \
         (writes past its end are dropped), the quartet loop and the two- or three-symbol \
         tail, revLookup with an unmapped unit read as 0."
        domain := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.decodeDomain
        domainSays := "Every JavaScript string of V8 x64 (at most 536,870,888 code units)."
        input := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.scalarsIn
        output := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.resultOut
        adapterSays :=
          "The code units as scalar values (a lone surrogate as U+FFFD) for the \
         contract; the result unchanged."
        samples := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArraySamples
        claim := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.toByteArrayExact
        deviations :=
          [{  name := "excess-padding-zero-bytes"
              says :=
                "A first = at a positive multiple of 4 (four placeholders): the last \
               quartet before it is never read and its three bytes become two zero bytes \
               (QUJD==== decodes to 00 00)."
              guard := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingGuard
              behaviour := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingBehaviour
              witness := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingWitness
              claim := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.excessPaddingClaim },
            { name := "padding-singleton-ignored"
              says :=
                "A first = one symbol after a quartet (three placeholders): that symbol \
               is dropped (B=== decodes to nothing)."
              guard := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.singletonGuard
              behaviour := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.singletonBehaviour
              witness := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.singletonWitness
              claim := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.singletonClaim },
            { name := "data-after-padding-dropped"
              says :=
                "After a two- or three-symbol tail, anything other than exactly its = \
               placeholders is never read (QQ=A decodes to A)."
              guard := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingGuard
              behaviour := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingBehaviour
              witness := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingWitness
              claim := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.afterPaddingClaim },
            { name := "invalid-chars-as-zero"
              says :=
                "A read code unit outside the alphabet and - and _ counts as the value \
               0 (!AAA decodes to 00 00 00)."
              guard := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.invalidGuard
              behaviour := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.invalidBehaviour
              witness := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.invalidWitness
              claim := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.invalidClaim },
            { name := "url-chars-accepted"
              says := "A read - or _ counts as + or / (the URL alphabet): -A== decodes to F8."
              guard := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.urlGuard
              behaviour := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.urlBehaviour
              witness := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.urlWitness
              claim := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.urlClaim },
            { name := "unused-bits-ignored"
              says :=
                "A padded tail whose filling bits are not zero is accepted as if they \
               were zero (AB== decodes to 00)."
              guard := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsGuard
              behaviour := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsBehaviour
              witness := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsWitness
              claim := ``FvdepPreview.Profiles.Npm.Base64Js.V1_1_0.unusedBitsClaim }] }]
  uncovered := ["fromByteArray", "byteLength"]

end FvdepPreview.Registry.Profiles.Npm.Base64Js.V1_1_0
