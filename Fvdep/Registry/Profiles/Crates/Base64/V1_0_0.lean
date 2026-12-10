import Fvdep.Profiles.Crates.Base64.V1_0_0
import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `crates:base64@0.22.1` 1.0.0 (published; contract
`docs/contracts/U10-profiles.md` L1). -/

namespace Fvdep.Registry.Profiles.Crates.Base64.V1_0_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "crates:base64@0.22.1"
  version := "1.0.0"
  artifact := "sha256:72b3254f16251a8381aa12e40e3c4d2f0199f8c6508fbecb9d91f575e0fbb8c6"
  runtime := "rustc 1.100.1"
  options := ["features=default"]
  notes :=
    ["Measured: the crates.io .crate compiled by rustc 1.100.1 for x86_64-unknown-linux-gnu \
        (the rustc + rust-std archives, sha256 \
        e8e8f0a79da23a7526aea34f2da59e96ea8f51e4ef5e5a3831f71f41e63a495e + \
        27c6ff8ce7d6a968dc98c74e0c214a92a1e7b61d7c2b027189040bc649a4bdc1) as an rlib with its \
        default features (std, alloc).",
      "STANDARD and URL_SAFE are GeneralPurpose engines with encode_padding = true, \
        decode_allow_trailing_bits = false and DecodePaddingMode::RequireCanonical; \
        prelude::BASE64_STANDARD and prelude::BASE64_URL_SAFE are the same engines.",
      "Host premise: an allocation that succeeds. An encoding input past its domain's bound \
        panics (a capacity overflow) before any allocation: not covered."]
  operations :=
    [{  name := "STANDARD.encode"
        api := "base64::engine::general_purpose::STANDARD.encode(input)"
        contract := "base64.encode@1.0.0"
        model := ``Fvdep.Profiles.Crates.Base64.V1_0_0.stdEncode
        modelSays := "The contract itself: the engine pads and uses the standard alphabet."
        domain := ``Fvdep.Profiles.Crates.Base64.V1_0_0.encodeDomain
        domainSays := "Every byte string of at most 3·⌊isize::MAX / 4⌋ bytes (x86-64)."
        input := ``Fvdep.Profiles.Crates.Base64.V1_0_0.bytesIn
        output := ``Fvdep.Profiles.Crates.Base64.V1_0_0.textOut
        adapterSays := "Bytes in and text out, both unchanged."
        samples := ``Fvdep.Profiles.Crates.Base64.V1_0_0.stdEncodeSamples
        claim := ``Fvdep.Profiles.Crates.Base64.V1_0_0.stdEncodeExact
        deviations := [] },
      { name := "STANDARD.decode"
        api := "base64::engine::general_purpose::STANDARD.decode(input)"
        contract := "base64.decode@1.0.0"
        model := ``Fvdep.Profiles.Crates.Base64.V1_0_0.stdDecode
        modelSays :=
          "The contract over the input bytes read as Latin-1 text: the engine requires \
          canonical padding and zero trailing bits."
        domain := ``Fvdep.Profiles.Crates.Base64.V1_0_0.decodeDomain
        domainSays := "Every byte string of at most isize::MAX bytes (x86-64)."
        input := ``Fvdep.Profiles.Crates.Base64.V1_0_0.latin1In
        output := ``Fvdep.Profiles.Crates.Base64.V1_0_0.resultOut
        adapterSays :=
          "Each input byte as the character with that code point; the result \
          unchanged."
        samples := ``Fvdep.Profiles.Crates.Base64.V1_0_0.stdDecodeSamples
        claim := ``Fvdep.Profiles.Crates.Base64.V1_0_0.stdDecodeExact
        deviations := [] },
      { name := "URL_SAFE.encode"
        api := "base64::engine::general_purpose::URL_SAFE.encode(input)"
        contract := "base64.encode_url@1.0.0"
        model := ``Fvdep.Profiles.Crates.Base64.V1_0_0.urlEncode
        modelSays :=
          "The contract itself: the engine pads and uses the URL and filename safe \
          alphabet."
        domain := ``Fvdep.Profiles.Crates.Base64.V1_0_0.encodeDomain
        domainSays := "Every byte string of at most 3·⌊isize::MAX / 4⌋ bytes (x86-64)."
        input := ``Fvdep.Profiles.Crates.Base64.V1_0_0.bytesIn
        output := ``Fvdep.Profiles.Crates.Base64.V1_0_0.textOut
        adapterSays := "Bytes in and text out, both unchanged."
        samples := ``Fvdep.Profiles.Crates.Base64.V1_0_0.urlEncodeSamples
        claim := ``Fvdep.Profiles.Crates.Base64.V1_0_0.urlEncodeExact
        deviations := [] },
      { name := "URL_SAFE.decode"
        api := "base64::engine::general_purpose::URL_SAFE.decode(input)"
        contract := "base64.decode_url@1.0.0"
        model := ``Fvdep.Profiles.Crates.Base64.V1_0_0.urlDecode
        modelSays :=
          "The contract over the input bytes read as Latin-1 text: the engine requires \
          canonical padding and zero trailing bits."
        domain := ``Fvdep.Profiles.Crates.Base64.V1_0_0.decodeDomain
        domainSays := "Every byte string of at most isize::MAX bytes (x86-64)."
        input := ``Fvdep.Profiles.Crates.Base64.V1_0_0.latin1In
        output := ``Fvdep.Profiles.Crates.Base64.V1_0_0.resultOut
        adapterSays :=
          "Each input byte as the character with that code point; the result \
          unchanged."
        samples := ``Fvdep.Profiles.Crates.Base64.V1_0_0.urlDecodeSamples
        claim := ``Fvdep.Profiles.Crates.Base64.V1_0_0.urlDecodeExact
        deviations := [] }]
  uncovered :=
    ["encode", "decode", "encode_engine", "encode_engine_string", "encode_engine_slice",
      "decode_engine", "decode_engine_vec", "decode_engine_slice", "encoded_len",
      "decoded_len_estimate", "DecodeError", "DecodeSliceError", "EncodeSliceError",
      "Engine::encode_string", "Engine::encode_slice", "Engine::decode_vec", "Engine::decode_slice",
      "Engine::decode_slice_unchecked", "Engine::internal_encode", "Engine::internal_decode",
      "Engine::internal_decoded_len_estimate", "Engine::config", "Engine::Config",
      "Engine::DecodeEstimate", "engine::Config", "engine::DecodeEstimate",
      "engine::DecodeMetadata", "engine::DecodePaddingMode",
      "engine::general_purpose::GeneralPurpose::new",
      "engine::general_purpose::GeneralPurposeConfig",
      "engine::general_purpose::GeneralPurposeEstimate", "engine::general_purpose::PAD",
      "engine::general_purpose::NO_PAD", "engine::general_purpose::STANDARD_NO_PAD",
      "engine::general_purpose::URL_SAFE_NO_PAD", "prelude::BASE64_STANDARD_NO_PAD",
      "prelude::BASE64_URL_SAFE_NO_PAD", "alphabet::Alphabet", "alphabet::STANDARD",
      "alphabet::URL_SAFE", "alphabet::CRYPT", "alphabet::BCRYPT", "alphabet::IMAP_MUTF7",
      "alphabet::BIN_HEX", "alphabet::ParseAlphabetError", "display::Base64Display",
      "read::DecoderReader", "write::EncoderWriter", "write::EncoderStringWriter",
      "write::StrConsumer"]

end Fvdep.Registry.Profiles.Crates.Base64.V1_0_0
