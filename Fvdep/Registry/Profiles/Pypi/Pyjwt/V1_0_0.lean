import Fvdep.Profiles.Pypi.Pyjwt.V1_0_0
import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `pypi:pyjwt@2.15.1` 1.0.0 (published). -/

namespace Fvdep.Registry.Profiles.Pypi.Pyjwt.V1_0_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "pypi:pyjwt@2.15.1"
  version := "1.0.0"
  artifact := "sha256:42d59d631f7768a1028a64c7ff581a9bf7519804daf91fc5b6c56e30eec5e193"
  runtime := "cpython 3.14.10"
  options := []
  notes :=
    ["Measured: the PyPI wheel pyjwt-2.15.1-py3-none-any.whl (the artifact) on the \
        python-build-standalone 20261201 build of CPython 3.14.10 (install_only, \
        x86_64-unknown-linux-gnu).",
      "The claims cover jwt.utils.base64url_encode and jwt.utils.base64url_decode alone. PyJWS and \
        PyJWT are not covered: PyJWS validates each segment itself around base64url_decode \
        (jwt/api_jws.py lines 327–354), so the decoder's deviations are not those of jwt.decode.",
      "The decoder calls base64.urlsafe_b64decode, CPython's lax decoder: CPython 3.14.4 changed \
        it, so another CPython version can accept other inputs.",
      "The decoder counts = signs in a C int; an input past the domain can overflow it, which C \
        leaves undefined.",
      "Host premise: an allocation that succeeds; the encoder's bound is CPython's own size check \
        (OverflowError before any allocation)."]
  operations :=
    [{  name := "base64url_encode"
        api := "jwt.utils.base64url_encode(input)"
        contract := "base64.encode_url@1.0.0"
        model := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlEncode
        modelSays :=
          "The bytes of base64.urlsafe_b64encode with every = removed: the contract's text as \
          ASCII bytes without its padding."
        domain := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.encodeDomain
        domainSays :=
          "Every bytes argument of at most (PY_SSIZE_T_MAX − 35) / 2 bytes (x86-64): \
          b2a_base64 asks its writer for 2n + 2 bytes, and a bytes object holds at most \
          PY_SSIZE_T_MAX − 33; another bytes-like argument is not covered."
        input := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.bytesIn
        output := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.asciiOut
        adapterSays := "Bytes in unchanged; the contract's text out as its ASCII bytes."
        samples := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.encodeSamples
        claim := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlEncodeExact
        deviations :=
          [{  name := "no-padding"
              says :=
                "The result ends at the contract's first =: RFC 7515 section 2 (Base64url \
                Encoding) omits all trailing = signs."
              guard := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingGuard
              behaviour := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingBehaviour
              witness := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingWitness
              claim := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingClaim }] },
      { name := "base64url_decode"
        api := "jwt.utils.base64url_decode(input)"
        contract := "base64.decode_url@1.0.0"
        model := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlDecode
        modelSays :=
          "The input completed with = to a multiple of four bytes, then \
          binascii.a2b_base64(s, strict_mode=False) from CPython 3.14.10 Modules/binascii.c over \
          - and _ read as + and /: bytes outside the alphabet are skipped, filling bits are \
          dropped without a check."
        domain := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.decodeDomain
        domainSays :=
          "Every bytes argument of at most 2147483644 bytes (INT_MAX − 3): a2b_base64 counts = \
          signs in a C int; a str argument is not covered."
        input := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.latin1In
        output := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.resultOut
        adapterSays := "Each byte as the character with that code point; the result unchanged."
        samples := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.decodeSamples
        claim := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlDecodeExact
        deviations :=
          [{  name := "padding-completed"
              says :=
                "An input that lacks trailing = signs is decoded as if they were there (QQ like \
                QQ==); the contract rejects it."
              guard := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.paddingGuard
              behaviour := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.completedBehaviour
              witness := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.paddingWitness
              claim := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.paddingClaim },
            { name := "unused-bits-ignored"
              says :=
                "A last group whose filling bits are not zero is accepted, as if they were zero \
                (QR== decodes to A, like QQ==), also when some or all of its = signs are missing; \
                the contract rejects it."
              guard := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.unusedBitsGuard
              behaviour := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.spellingBehaviour
              witness := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.unusedBitsWitness
              claim := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.unusedBitsClaim },
            { name := "lax-alphabet"
              says :=
                "The standard alphabet's + and / count as - and _. Every other byte outside the \
                alphabet is skipped, and so is each = sign that does not complete the last group. \
                What remains is decoded with its missing = signs added and its filling bits \
                cleared (QUJD. and QUJD= like QUJD, +/ like -w==). The contract rejects such an \
                input."
              guard := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.laxAlphabetGuard
              behaviour := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.spellingBehaviour
              witness := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.laxAlphabetWitness
              claim := ``Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.laxAlphabetClaim }] }]
  uncovered :=
    ["encode", "decode", "decode_complete", "get_unverified_header", "register_algorithm",
      "unregister_algorithm", "get_algorithm_by_name", "PyJWS", "PyJWT", "PyJWK", "PyJWKSet",
      "PyJWKClient", "InsecureKeyLengthWarning", "DecodeError", "ExpiredSignatureError",
      "ImmatureSignatureError", "InvalidAlgorithmError", "InvalidAudienceError",
      "InvalidIssuedAtError", "InvalidIssuerError", "InvalidKeyError", "InvalidSignatureError",
      "InvalidTokenError", "MissingRequiredClaimError", "PyJWKClientConnectionError",
      "PyJWKClientError", "PyJWKError", "PyJWKSetError", "PyJWTError",
      "utils.base64url_encode with a bytes-like argument other than bytes",
      "utils.base64url_decode with a str argument", "utils.force_bytes", "utils.to_base64url_uint",
      "utils.from_base64url_uint", "utils.number_to_bytes", "utils.bytes_to_number",
      "utils.bytes_from_int", "utils.der_to_raw_signature", "utils.raw_to_der_signature",
      "utils.is_pem_format", "utils.is_ssh_key", "algorithms (module)",
      "exceptions.MissingCryptographyError", "exceptions.InvalidSubjectError",
      "exceptions.InvalidJTIError", "warnings (module)", "types (module)", "help (module)",
      "jwk_set_cache (module)", "api_jwk.PyJWTSetWithTimestamp"]

end Fvdep.Registry.Profiles.Pypi.Pyjwt.V1_0_0
