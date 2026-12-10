import Fvdep.Base64.Decode.V1_0_0
import Fvdep.Base64.DecodeUrl.V1_0_0
import Fvdep.Profile.V1_0_0

/-! Profile `crates:base64@0.22.1` 1.0.0 (contract `docs/contracts/U10-profiles.md` L1): the
`GeneralPurpose` engines `STANDARD` + `URL_SAFE` (`encode_padding = true`,
`decode_allow_trailing_bits = false`, `DecodePaddingMode::RequireCanonical`) accept exactly RFC
4648's strict language ⇒ each model = its contract through the adapters, no deviation.
`Engine::decode` takes bytes (`AsRef<[u8]>`): read as Latin-1 text. -/

namespace Fvdep.Profiles.Crates.Base64.V1_0_0

open Fvdep.Profile.V1_0_0

/-- `STANDARD.encode`. -/
def stdEncode (x : List UInt8) : List Char := Fvdep.Base64.Encode.V1_0_0.encode x

/-- `STANDARD.decode` over the input bytes. -/
def stdDecode (x : List UInt8) : Option (List UInt8) := Fvdep.Base64.Decode.V1_0_0.decode (latin1 x)

/-- `URL_SAFE.encode`. -/
def urlEncode (x : List UInt8) : List Char := Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl x

/-- `URL_SAFE.decode` over the input bytes. -/
def urlDecode (x : List UInt8) : Option (List UInt8) :=
  Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl (latin1 x)

/-- `isize::MAX` (x86-64): the largest `Vec<u8>` (`Layout`'s size cap). -/
def isizeMax : Nat := 9223372036854775807

/-- 3·⌊isize::MAX / 4⌋: the padded encoding of n bytes fills one `Vec<u8>` of 4·⌈n / 3⌉ bytes, so
one byte more panics with a capacity overflow before any allocation (`encoded_len` itself still
fits `usize`); `FvdepProofs.Profiles.Bounds` proves it the largest such n. -/
def encodeMax : Nat := 6917529027641081853

/-- Encoding inputs: at most `encodeMax` bytes. -/
def encodeDomain (x : List UInt8) : Bool := x.length ≤ encodeMax

/-- Decoding inputs: any slice (at most `isize::MAX` bytes); its decoded estimate fits too. -/
def decodeDomain (x : List UInt8) : Bool := x.length ≤ isizeMax

/-- Bytes in unchanged. -/
def bytesIn (x : List UInt8) : Option (List UInt8) := some x

/-- Text out unchanged. -/
def textOut (s : List Char) : List Char := s

/-- Bytes read as Latin-1 text. -/
def latin1In (x : List UInt8) : Option (List Char) := some (latin1 x)

/-- The result out unchanged. -/
def resultOut (r : Option (List UInt8)) : Option (List UInt8) := r

/-- ASCII text as its bytes. -/
def bytesOf (s : List Char) : List UInt8 := s.map fun c => c.toNat.toUInt8

/-- Group boundaries, RFC 4648 §10's vectors, the bytes behind `+`/`-` + `/`/`_`, every byte value,
a long input. -/
def byteSamples : List (List UInt8) :=
  [[], [0], [255], [0, 0], [255, 255], [0, 0, 0], [255, 255, 255], [251, 255], [255, 254, 253],
      [0, 16, 131, 16, 81, 135], [251, 239, 190]] ++
    ((List.range 6).map fun k => bytesOf ("foobar".toList.take (k + 1))) ++
    ((List.range 256).map fun n => [n.toUInt8]) ++
    [(List.range 1000).map fun n => (n * 7 % 256).toUInt8,
      (List.range 3001).map fun n => (n * 13 % 256).toUInt8]

/-- Malformed or non-canonical texts: wrong lengths, padding out of place, filling bits set,
characters outside the alphabet (whitespace, `.`, NUL, bytes ≥ 0x80), the other alphabet's
symbols. -/
def badTexts : List (List UInt8) :=
  ((["A", "AA", "AAA", "AAAAA", "A===", "====", "=AAA", "AA=A", "AA==AA==", "QQ==QUJD", "QR==",
          "AB==", "AAB=", "AAAB=", "Zg", "Zg=", "Zm8", "Zm9v\n", " Zm9v", "Zm9v YmFy",
          "Zm9v\r\nYmFy", "Zm9v.", "+/+/", "-_-_", "++++", "----", "____", "////", "Zm9vYg=",
          "Zm9vYg===", "Zm9vYmE", "Zm9vYmE==", "=", "==", "AAA=A", "Q===", "QUJDRA==",
          "QUJDRA"]).map
      fun s => bytesOf s.toList) ++
    [[0, 65, 65, 65], [65, 65, 65, 0], [128, 65, 65, 65], [65, 65, 255, 61], [255, 255, 255, 255],
      [195, 169, 65, 65]]

/-- `STANDARD`'s samples: the byte samples. -/
def stdEncodeSamples : List (List UInt8) := byteSamples

/-- `URL_SAFE`'s samples: the byte samples. -/
def urlEncodeSamples : List (List UInt8) := byteSamples

/-- Every byte sample's standard encoding, then the malformed texts. -/
def stdDecodeSamples : List (List UInt8) :=
  (byteSamples.map fun x => bytesOf (Fvdep.Base64.Encode.V1_0_0.encode x)) ++ badTexts

/-- Every byte sample's URL-safe encoding, then the malformed texts. -/
def urlDecodeSamples : List (List UInt8) :=
  (byteSamples.map fun x => bytesOf (Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl x)) ++ badTexts

/-- `STANDARD.encode` = `base64.encode@1.0.0` on every input. -/
def stdEncodeExact : Prop :=
  @Exact (List UInt8) (List Char) (List UInt8) (List Char) stdEncode encodeDomain [] bytesIn textOut
    Fvdep.Base64.Encode.V1_0_0.encode

/-- `STANDARD.decode` = `base64.decode@1.0.0` over Latin-1 on every input. -/
def stdDecodeExact : Prop :=
  @Exact (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) stdDecode decodeDomain
    [] latin1In resultOut Fvdep.Base64.Decode.V1_0_0.decode

/-- `URL_SAFE.encode` = `base64.encode_url@1.0.0` on every input. -/
def urlEncodeExact : Prop :=
  @Exact (List UInt8) (List Char) (List UInt8) (List Char) urlEncode encodeDomain [] bytesIn textOut
    Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl

/-- `URL_SAFE.decode` = `base64.decode_url@1.0.0` over Latin-1 on every input. -/
def urlDecodeExact : Prop :=
  @Exact (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) urlDecode decodeDomain
    [] latin1In resultOut Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl

end Fvdep.Profiles.Crates.Base64.V1_0_0
