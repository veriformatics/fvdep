import Fvdep.Profiles.Cpython.Base64.V1_0_0
import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `cpython:base64@3.14` 1.0.0 (published; contract `docs/contracts/U10-profiles.md`
L2). -/

namespace Fvdep.Registry.Profiles.Cpython.Base64.V1_0_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "cpython:base64@3.14"
  version := "1.0.0"
  artifact := "sha256:aba74de36483922c75f15c424def465a0024885e5b01bf53cb56e465329af83c"
  runtime := "cpython 3.14.10"
  options := []
  notes :=
    ["Measured: the python-build-standalone 20261201 build of CPython 3.14.10 (install_only, \
        x86_64-unknown-linux-gnu); the artifact is that archive.",
      "Source review, not a measurement: from 3.14.0 to 3.14.11 the encoders are identical, and \
        the strict decoder accepts and returns the same values; only its error texts differ.",
      "The lax decoder (validate=False) changed at 3.14.4: it is not covered.",
      "Host premise: an allocation that succeeds; each domain's bound is CPython's own size \
        check (OverflowError before any allocation)."]
  operations :=
    [{  name := "b64encode"
        api := "base64.b64encode(s)"
        contract := "base64.encode@1.0.0"
        model := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64encode
        modelSays := "The contract, its text as ASCII bytes: binascii.b2a_base64(s, newline=False)."
        domain := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.encodeDomain
        domainSays :=
          "Every bytes argument of at most (PY_SSIZE_T_MAX − 35) / 2 bytes (x86-64): \
          b2a_base64 asks its writer for 2n + 2 bytes, and a bytes object holds at most \
          PY_SSIZE_T_MAX − 33."
        input := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.bytesIn
        output := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.asciiOut
        adapterSays := "Bytes in unchanged; the contract's text out as its ASCII bytes."
        samples := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64encodeSamples
        claim := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64encodeExact
        deviations := [] },
      { name := "urlsafe_b64encode"
        api := "base64.urlsafe_b64encode(s)"
        contract := "base64.encode_url@1.0.0"
        model := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.urlsafeB64encode
        modelSays :=
          "The contract, its text as ASCII bytes: b64encode(s) with + and / translated \
          to - and _."
        domain := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.encodeDomain
        domainSays :=
          "Every bytes argument of at most (PY_SSIZE_T_MAX − 35) / 2 bytes (x86-64): \
          b2a_base64 asks its writer for 2n + 2 bytes, and a bytes object holds at most \
          PY_SSIZE_T_MAX − 33."
        input := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.bytesIn
        output := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.asciiOut
        adapterSays := "Bytes in unchanged; the contract's text out as its ASCII bytes."
        samples := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.urlsafeB64encodeSamples
        claim := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.urlsafeB64encodeExact
        deviations := [] },
      { name := "b64decode_validate"
        api := "base64.b64decode(s, validate=True)"
        contract := "base64.decode@1.0.0"
        model := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64decodeValidate
        modelSays :=
          "binascii.a2b_base64(s, strict_mode=True) from CPython 3.14.10 \
          Modules/binascii.c, restated group by group: groups of four alphabet symbols, the last \
          one optionally xx== or xxx=, nothing after the padding; the filling bits are dropped \
          without a check."
        domain := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.decodeDomain
        domainSays :=
          "Every bytes argument (at most PY_SSIZE_T_MAX − 33 bytes on x86-64, the longest \
          bytes object); a str argument is not covered."
        input := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.latin1In
        output := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.resultOut
        adapterSays :=
          "Each input byte as the character with that code point; the result \
          unchanged."
        samples := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64decodeValidateSamples
        claim := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.b64decodeValidateExact
        deviations :=
          [{  name := "unused-bits-ignored"
              says :=
                "A padded last group whose filling bits are not zero is accepted, as if they \
               were zero (QR== decodes to A, like QQ==); the contract rejects it."
              guard := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.unusedBitsGuard
              behaviour := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.unusedBitsBehaviour
              witness := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.unusedBitsWitness
              claim := ``Fvdep.Profiles.Cpython.Base64.V1_0_0.unusedBitsClaim }] }]
  uncovered :=
    ["b64decode", "standard_b64encode", "standard_b64decode", "urlsafe_b64decode",
      "b64encode with altchars", "b64decode with altchars", "b64decode with a str argument",
      "b64encode with a bytes-like argument other than bytes",
      "urlsafe_b64encode with a bytes-like argument other than bytes",
      "b64decode with a bytes-like argument other than bytes", "encode", "decode", "encodebytes",
      "decodebytes", "b32encode", "b32decode", "b32hexencode", "b32hexdecode", "b16encode",
      "b16decode", "b85encode", "b85decode", "a85encode", "a85decode", "z85encode", "z85decode"]

end Fvdep.Registry.Profiles.Cpython.Base64.V1_0_0
