import Fvdep.Base64.Decode.V1_0_0
import Fvdep.Base64.EncodeUrl.V1_0_0
import Fvdep.Profile.V1_0_0

/-! Profile `cpython:base64@3.14` 1.0.0 (contract `docs/contracts/U10-profiles.md` L2):
`b64encode` + `urlsafe_b64encode` = the contracts through the adapters;
`b64decode(s, validate=True)` = `binascii.a2b_base64(s, strict_mode=True)` (CPython 3.14.10
`Modules/binascii.c`) restated group by group, deviating from `base64.decode@1.0.0` in one class: a
padded last group's filling bits are dropped unchecked (`unused-bits-ignored`). -/

namespace Fvdep.Profiles.Cpython.Base64.V1_0_0

open Fvdep.Profile.V1_0_0

/-- `base64.b64encode(s)` = `binascii.b2a_base64(s, newline=False)`: the contract's text as
bytes. -/
def b64encode (x : List UInt8) : List UInt8 := ascii (Fvdep.Base64.Encode.V1_0_0.encode x)

/-- `base64.urlsafe_b64encode(s)`: `b64encode` with `+/` translated to `-_`. -/
def urlsafeB64encode (x : List UInt8) : List UInt8 :=
  ascii (Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl x)

/-- `table_a2b_base64` over a byte's value: the standard alphabet's 6-bit values, `none` (≥ 64 in
C) for every other byte, `=` included. -/
def sextetOf (n : Nat) : Option Nat :=
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else
    if 97 ≤ n && n ≤ 122 then some (n - 71)
    else
      if 48 ≤ n && n ≤ 57 then some (n + 4)
      else if n = 43 then some 62 else if n = 47 then some 63 else none

/-- `table_a2b_base64` over a byte. -/
def sextet (b : UInt8) : Option Nat := sextetOf b.toNat

/-- A full group: `case 1` `(leftchar << 2) | (ch >> 4)`, `case 2` `(leftchar << 4) | (ch >> 2)`,
`case 3` `(leftchar << 6) | ch`, each `leftchar` = the previous symbol's low bits. -/
def quad (c0 c1 c2 c3 : UInt8) : Option (List UInt8) := do
  let i0 ← sextet c0
  let i1 ← sextet c1
  let i2 ← sextet c2
  let i3 ← sextet c3
  some [(i0 * 4 + i1 / 16).toUInt8, (i1 % 16 * 16 + i2 / 4).toUInt8, (i2 % 4 * 64 + i3).toUInt8]

/-- The last group: `xx==` → one byte, `xxx=` → two bytes, the low bits left in `leftchar` never
read (no check: `quad_pos + pads` alone decides the end), else four symbols. -/
def final (c0 c1 c2 c3 : UInt8) : Option (List UInt8) :=
  if c3 = 61 then
    if c2 = 61 then do
      let i0 ← sextet c0
      let i1 ← sextet c1
      some [(i0 * 4 + i1 / 16).toUInt8]
    else do
      let i0 ← sextet c0
      let i1 ← sextet c1
      let i2 ← sextet c2
      some [(i0 * 4 + i1 / 16).toUInt8, (i1 % 16 * 16 + i2 / 4).toUInt8]
  else quad c0 c1 c2 c3

/-- The strict path's language + values, group by group: a leading `=`, a `=` before the third
symbol of its group (`Excess padding`), any byte outside the alphabet (`Only base64 data`), a
symbol after `=` (`Excess data after padding` | `Discontinuous padding`), a dangling symbol (`1 more
than a multiple of 4`) and a short last group (`Incorrect padding`) each reject. -/
def strict : List UInt8 → Option (List UInt8)
  | [] => some []
  | c0 :: c1 :: c2 :: c3 :: rest =>
    if rest.isEmpty then final c0 c1 c2 c3
    else do
      let q ← quad c0 c1 c2 c3
      let t ← strict rest
      some (q ++ t)
  | _ => none

/-- `base64.b64decode(s, validate=True)` over a bytes argument. -/
def b64decodeValidate (x : List UInt8) : Option (List UInt8) := strict x

/-- `PY_SSIZE_T_MAX` (x86-64). -/
def pySsizeTMax : Nat := 9223372036854775807

/-- `PyBytesObject_SIZE` = `offsetof(PyBytesObject, ob_sval) + 1` (3.14, default build, x86-64): a
bytes object holds at most `PY_SSIZE_T_MAX − PyBytesObject_SIZE` bytes, else `OverflowError` before
any allocation (`Objects/bytesobject.c`'s `_PyBytes_FromSize`). -/
def bytesHeader : Nat := 33

/-- (PY_SSIZE_T_MAX − PyBytesObject_SIZE − 2) / 2: `b2a_base64(s, newline=False)` asks its bytes
writer for 2n + 2 bytes (`BASE64_MAXBIN` = (PY_SSIZE_T_MAX − 3) / 2 never binds below it);
`FvdepProofs.Profiles.Bounds` proves it the largest n whose request fits. -/
def encodeMax : Nat := 4611686018427387886

/-- Encoding inputs: at most `encodeMax` bytes. -/
def encodeDomain (x : List UInt8) : Bool := x.length ≤ encodeMax

/-- PY_SSIZE_T_MAX − PyBytesObject_SIZE: the longest bytes object. -/
def decodeMax : Nat := 9223372036854775774

/-- Decoding inputs: any bytes object (at most `decodeMax` bytes). -/
def decodeDomain (x : List UInt8) : Bool := x.length ≤ decodeMax

/-- Bytes in unchanged. -/
def bytesIn (x : List UInt8) : Option (List UInt8) := some x

/-- The contract's text as its ASCII bytes. -/
def asciiOut (s : List Char) : List UInt8 := ascii s

/-- Bytes read as Latin-1 text. -/
def latin1In (x : List UInt8) : Option (List Char) := some (latin1 x)

/-- The result out unchanged. -/
def resultOut (r : Option (List UInt8)) : Option (List UInt8) := r

/-- The byte of the standard symbol with value `i`. -/
def symbolByte (i : Nat) : UInt8 :=
  (Fvdep.Base64.Rfc4648.V1_0_0.symbol Fvdep.Base64.Rfc4648.V1_0_0.standard i).toNat.toUInt8

/-- A symbol with its value's low bits cleared (`k` = 16: four bits, 4: two bits); any other byte
unchanged. -/
def clearLow (k : Nat) (c : UInt8) : UInt8 :=
  match sextet c with
  | some i => symbolByte (i / k * k)
  | none => c

/-- The input with a padded last group's filling bits cleared: `xx==` → the second symbol's low
four bits, `xxx=` → the third symbol's low two bits. -/
def clearFill : List UInt8 → List UInt8
  | [c0, c1, c2, c3] =>
    if c3 = 61 then if c2 = 61 then [c0, clearLow 16 c1, c2, c3] else [c0, c1, clearLow 4 c2, c3]
    else [c0, c1, c2, c3]
  | c0 :: c1 :: c2 :: c3 :: rest => c0 :: c1 :: c2 :: c3 :: clearFill rest
  | s => s

/-- `unused-bits-ignored`: clearing the filling bits changes the input, and the result decodes. -/
def unusedBitsGuard (x : List UInt8) : Bool :=
  clearFill x != x && (Fvdep.Base64.Decode.V1_0_0.decode (latin1 (clearFill x))).isSome

/-- The decoding of the canonical spelling (the filling bits cleared). -/
def unusedBitsBehaviour (x : List UInt8) : Option (List UInt8) :=
  Fvdep.Base64.Decode.V1_0_0.decode (latin1 (clearFill x))

/-- `QR==`: `Q` `R` = 010000 010001 → the byte 0x41 + the filling bits 0001. -/
def unusedBitsWitness : List UInt8 := [81, 82, 61, 61]

/-- Bytes as their ASCII text's bytes. -/
def bytesOf (s : List Char) : List UInt8 := s.map fun c => c.toNat.toUInt8

/-- Group boundaries, RFC 4648 §10's vectors, the bytes behind `+`/`-` + `/`/`_`, every byte value,
long inputs. -/
def byteSamples : List (List UInt8) :=
  [[], [0], [255], [0, 0], [255, 255], [0, 0, 0], [255, 255, 255], [251, 255], [255, 254, 253],
      [0, 16, 131, 16, 81, 135], [251, 239, 190]] ++
    ((List.range 6).map fun k => bytesOf ("foobar".toList.take (k + 1))) ++
    ((List.range 256).map fun n => [n.toUInt8]) ++
    [(List.range 1000).map fun n => (n * 7 % 256).toUInt8,
      (List.range 3001).map fun n => (n * 13 % 256).toUInt8]

/-- `b64encode`'s samples. -/
def b64encodeSamples : List (List UInt8) := byteSamples

/-- `urlsafe_b64encode`'s samples. -/
def urlsafeB64encodeSamples : List (List UInt8) := byteSamples

/-- Every byte sample's encoding; then filling bits set in each position, every strict-mode
refusal (leading `=`, excess + discontinuous padding, data after padding, a dangling symbol, short
groups, whitespace, NUL, `.`, the URL alphabet, bytes ≥ 0x80). -/
def b64decodeValidateSamples : List (List UInt8) :=
  (byteSamples.map fun x => bytesOf (Fvdep.Base64.Encode.V1_0_0.encode x)) ++
    ((["QR==", "AB==", "AAB=", "QUJDRF==", "QUJDRA==", "QUJDREV=", "QUJDREX=", "Zm9vYh==",
          "Zm9vYmF=", "A", "AA", "AAA", "AAAAA", "A===", "====", "=AAA", "AA=A", "AA==AA==",
          "QQ==QUJD", "QUI=QUJD", "Q===", "AA===", "AAA==", "Zg", "Zg=", "Zm8", "Zm9v\n", " Zm9v",
          "Zm9v YmFy", "Zm9v.", "=", "==", "-_-_", "+/+/", "Zm9v=", "Zm9vYg=", "Zm9vYmE"]).map
      fun s => bytesOf s.toList) ++
    [[0, 65, 65, 65], [65, 65, 65, 0], [128, 65, 65, 65], [65, 65, 255, 61], [255, 255, 255, 255]]

/-- `b64encode` = `base64.encode@1.0.0` as ASCII bytes on every input. -/
def b64encodeExact : Prop :=
  @Exact (List UInt8) (List UInt8) (List UInt8) (List Char) b64encode encodeDomain [] bytesIn
    asciiOut Fvdep.Base64.Encode.V1_0_0.encode

/-- `urlsafe_b64encode` = `base64.encode_url@1.0.0` as ASCII bytes on every input. -/
def urlsafeB64encodeExact : Prop :=
  @Exact (List UInt8) (List UInt8) (List UInt8) (List Char) urlsafeB64encode encodeDomain [] bytesIn
    asciiOut Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl

/-- `b64decode(s, validate=True)` = `base64.decode@1.0.0` over Latin-1, `unused-bits-ignored`
applied, on every input. -/
def b64decodeValidateExact : Prop :=
  @Exact (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) b64decodeValidate
    decodeDomain
    [@Deviation.mk (List UInt8) (Option (List UInt8)) unusedBitsGuard unusedBitsBehaviour] latin1In
    resultOut Fvdep.Base64.Decode.V1_0_0.decode

/-- `QR==` shows `unused-bits-ignored`. -/
def unusedBitsClaim : Prop :=
  @Witness (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain []
    (@Deviation.mk (List UInt8) (Option (List UInt8)) unusedBitsGuard unusedBitsBehaviour) latin1In
    resultOut Fvdep.Base64.Decode.V1_0_0.decode unusedBitsWitness

end Fvdep.Profiles.Cpython.Base64.V1_0_0
