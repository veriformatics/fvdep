import Fvdep.Base64.Encode.V1_0_0
import Fvdep.Profile.V1_0_0

/-! Profile `npm:base64-js@1.5.1` 1.0.0 (contract `docs/contracts/U10-profiles.md` L3):
`fromByteArray` = `base64.encode@1.0.0` as a JavaScript string (UTF-16 code units), no deviation.
`toByteArray` sits in preview 1.1.0. -/

namespace Fvdep.Profiles.Npm.Base64Js.V1_0_0

open Fvdep.Profile.V1_0_0

/-- `fromByteArray(uint8)`: the standard alphabet, `=` padding, as code units. -/
def fromByteArray (x : List UInt8) : List UInt16 := utf16 (Fvdep.Base64.Encode.V1_0_0.encode x)

/-- V8 x64's longest string (`String::kMaxLength`): 536,870,888 code units. -/
def v8MaxLength : Nat := 536870888

/-- 3·⌊536,870,888 / 4⌋: the longest input whose encoding, 4·⌈n / 3⌉ code units, is a V8 string
(`FvdepProofs.Profiles.Bounds` proves it the largest). -/
def encodeMax : Nat := 402653166

/-- Encoding inputs: at most `encodeMax` bytes. -/
def encodeDomain (x : List UInt8) : Bool := x.length ≤ encodeMax

/-- Bytes in unchanged. -/
def bytesIn (x : List UInt8) : Option (List UInt8) := some x

/-- The contract's text as UTF-16 code units. -/
def unitsOut (s : List Char) : List UInt16 := utf16 s

/-- Group boundaries, RFC 4648 §10's vectors, the bytes behind `+` + `/`, every byte value, both
sides of the encoder's 16,383-byte chunks. -/
def fromByteArraySamples : List (List UInt8) :=
  [[], [0], [255], [0, 0], [255, 255], [0, 0, 0], [255, 255, 255], [251, 255], [255, 254, 253],
      [0, 16, 131, 16, 81, 135], [251, 239, 190]] ++
    ((List.range 6).map fun k => ("foobar".toList.take (k + 1)).map fun c => c.toNat.toUInt8) ++
    ((List.range 256).map fun n => [n.toUInt8]) ++
    ([16382, 16383, 16384, 16385, 32766].map fun m =>
      (List.range m).map fun n => (n * 31 % 256).toUInt8)

/-- `fromByteArray` = `base64.encode@1.0.0` as UTF-16 on every representable input. -/
def fromByteArrayExact : Prop :=
  @Exact (List UInt8) (List UInt16) (List UInt8) (List Char) fromByteArray encodeDomain [] bytesIn
    unitsOut Fvdep.Base64.Encode.V1_0_0.encode

end Fvdep.Profiles.Npm.Base64Js.V1_0_0
