import Fvdep.Base64.Decode.V1_0_0
import Fvdep.Profile.V1_0_0

/-! Profile `npm:base64-js@1.5.1` 1.1.0 (preview; contract `docs/contracts/U10-profiles.md` L3):
`toByteArray` as a port of the tarball's `index.js` over the string's UTF-16 code units, with
researcher-21's six ordered deviations from `base64.decode@1.0.0`. Behaviours = contract terms: the
first two decode the quartets the package reads (sanitized) and state their tails' bytes; the
other four = `N(s)`, the strict decoding of the input's sanitized spelling (`sanitized`: every read
unit → its standard symbol — `-` → `+`, `_` → `/`, any other unmapped unit → `A` —, a padded
tail's filling bits cleared, the padding `p` copies of `=`). -/

namespace FvdepPreview.Profiles.Npm.Base64Js.V1_1_0

open Fvdep.Profile.V1_0_0

/-- `revLookup[u]`: the standard symbols, `-` (62) + `_` (63); any other code unit reads as 0 in the
shifts (`undefined << n` = 0: ECMAScript ToInt32(NaN)). -/
def rev (u : UInt16) : Nat :=
  let n := u.toNat
  if 65 ≤ n && n ≤ 90 then n - 65
  else
    if 97 ≤ n && n ≤ 122 then n - 71
    else
      if 48 ≤ n && n ≤ 57 then n + 4
      else if n = 43 || n = 45 then 62 else if n = 47 || n = 95 then 63 else 0

/-- The loop over `k` quartets: `tmp = (rev a << 18) | (rev b << 12) | (rev c << 6) | rev d` → its
three bytes. -/
def quartets : List UInt16 → Nat → List UInt8
  | a :: b :: c :: d :: rest, k + 1 =>
    let n := rev a * 262144 + rev b * 4096 + rev c * 64 + rev d
    [(n / 65536 % 256).toUInt8, (n / 256 % 256).toUInt8, (n % 256).toUInt8] ++ quartets rest k
  | _, _ => []

/-- A zero-filled typed array of length `n` after the writes `bytes`: writes past its end are
dropped. -/
def fit (n : Nat) (bytes : List UInt8) : List UInt8 := (bytes ++ List.replicate n 0).take n

/-- `toByteArray(b64)`: `getLens` (a length not a multiple of 4 throws; `validLen` = the first `=`,
else the length; `placeHoldersLen` = `4 - validLen % 4` when padded), `new Arr(_byteLength)` (a
leading `=` makes it -1: `RangeError`), the quartet loop up to `validLen - 4` when padded, then the
two-symbol (`p` = 2) or three-symbol (`p` = 1) tail. -/
def toByteArray (s : List UInt16) : Option (List UInt8) :=
  if s.length % 4 ≠ 0 then none
  else
    let v := List.idxOf 61 s
    let p := if v = s.length then 0 else 4 - v % 4
    if v = 0 && p = 4 then none
    else
      let k := if p = 0 then v / 4 else (v - 1) / 4
      let a := rev (s.getD (4 * k) 0)
      let b := rev (s.getD (4 * k + 1) 0)
      let c := rev (s.getD (4 * k + 2) 0)
      let tail :=
        if p = 2 then [(a * 4 + b / 16).toUInt8]
        else
          if p = 1 then
            [((a * 1024 + b * 16 + c / 4) / 256 % 256).toUInt8,
              ((a * 1024 + b * 16 + c / 4) % 256).toUInt8]
          else []
      some (fit ((v + p) * 3 / 4 - p) (quartets s k ++ tail))

/-- A JavaScript string of V8 x64's (≤ 536,870,888 code units). -/
def decodeDomain (s : List UInt16) : Bool := s.length ≤ 536870888

/-- Code units as scalar values (the contract reads text). -/
def scalarsIn (s : List UInt16) : Option (List Char) := some (scalars s)

/-- The result out unchanged. -/
def resultOut (r : Option (List UInt8)) : Option (List UInt8) := r

/-- `index.js`'s first `=`, else the length. -/
def validLen (s : List UInt16) : Nat := List.idxOf 61 s

/-- Padded: a `=` occurs. -/
def padded (s : List UInt16) : Bool := validLen s < s.length

/-- Every guard's eligibility: a length that is a multiple of 4 + no `=` at index 0. -/
def eligible (s : List UInt16) : Bool := s.length % 4 == 0 && !(padded s && validLen s == 0)

/-- A read code unit as its standard symbol: the standard alphabet itself, `-` → `+`, `_` → `/`, any
other unit → `A` (it reads as 0). -/
def sanitize (u : UInt16) : Char :=
  Fvdep.Base64.Rfc4648.V1_0_0.symbol Fvdep.Base64.Rfc4648.V1_0_0.standard (rev u)

/-- A symbol with its value's low `m` bits cleared (`m` = 16: four bits, 4: two bits). -/
def cleared (m : Nat) (u : UInt16) : Char :=
  Fvdep.Base64.Rfc4648.V1_0_0.symbol Fvdep.Base64.Rfc4648.V1_0_0.standard (rev u / m * m)

/-- The sanitized spelling of an ordinary input: unpadded = every unit sanitized; padded with
`v` = 4q + 2 | 4q + 3 = the first `v` units sanitized, the last one's filling bits cleared, then the
`p` padding symbols. -/
def sanitized (s : List UInt16) : List Char :=
  let v := validLen s
  if v = s.length then s.map sanitize
  else
    if v % 4 = 2 then (s.take (v - 1)).map sanitize ++ [cleared 16 (s.getD (v - 1) 0), '=', '=']
    else (s.take (v - 1)).map sanitize ++ [cleared 4 (s.getD (v - 1) 0), '=']

/-- `N(s)`: the strict decoding of the sanitized spelling. -/
def ordinaryDecode (s : List UInt16) : Option (List UInt8) :=
  Fvdep.Base64.Decode.V1_0_0.decode (sanitized s)

/-- `excess-padding-zero-bytes`: padded, `validLen` = 4q with q ≥ 1 (four placeholders). -/
def excessPaddingGuard (s : List UInt16) : Bool := eligible s && padded s && validLen s % 4 == 0

/-- The first q − 1 quartets decoded (sanitized), then two zero bytes: the last quartet before the
`=` is never read, its bytes stay zero. -/
def excessPaddingBehaviour (s : List UInt16) : Option (List UInt8) :=
  (Fvdep.Base64.Decode.V1_0_0.decode ((s.take (validLen s - 4)).map sanitize)).map fun b =>
    b ++ [0, 0]

/-- `QUJD====`. -/
def excessPaddingWitness : List UInt16 := [81, 85, 74, 68, 61, 61, 61, 61]

/-- `padding-singleton-ignored`: padded, `validLen` = 4q + 1. -/
def singletonGuard (s : List UInt16) : Bool := eligible s && padded s && validLen s % 4 == 1

/-- The q full quartets decoded (sanitized); the lone symbol before the `=` dropped. -/
def singletonBehaviour (s : List UInt16) : Option (List UInt8) :=
  Fvdep.Base64.Decode.V1_0_0.decode ((s.take (validLen s - 1)).map sanitize)

/-- `B===`. -/
def singletonWitness : List UInt16 := [66, 61, 61, 61]

/-- The canonical tail after `validLen` = 4q + 2 | 4q + 3: exactly `p` copies of `=` to the end. -/
def canonicalTail (s : List UInt16) : Bool :=
  let v := validLen s
  s.drop v == List.replicate (s.length - v) 61 && s.length - v == 4 - v % 4

/-- `data-after-padding-dropped`: padded, `validLen` = 4q + 2 | 4q + 3, the suffix from the first
`=` not exactly its `p` placeholders (data or more `=` follow: never read). -/
def afterPaddingGuard (s : List UInt16) : Bool :=
  eligible s && padded s && (validLen s % 4 == 2 || validLen s % 4 == 3) && !canonicalTail s

/-- `N(s)`: the units read, decoded as their sanitized spelling. -/
def afterPaddingBehaviour (s : List UInt16) : Option (List UInt8) := ordinaryDecode s

/-- `QQ=A`. -/
def afterPaddingWitness : List UInt16 := [81, 81, 61, 65]

/-- The units the decoder reads: every unit when unpadded, else those before the first `=`. -/
def readUnits (s : List UInt16) : List UInt16 := s.take (validLen s)

/-- A standard symbol. -/
def standardUnit (u : UInt16) : Bool :=
  (Fvdep.Base64.Rfc4648.V1_0_0.value Fvdep.Base64.Rfc4648.V1_0_0.standard
      (Char.ofNat u.toNat)).isSome

/-- `invalid-chars-as-zero`: an ordinary input (unpadded, or a canonical tail) reading a unit
outside the standard alphabet + `-` + `_`: it counts as 0. -/
def invalidGuard (s : List UInt16) : Bool :=
  eligible s && (!padded s || canonicalTail s) &&
    (readUnits s).any fun u => !standardUnit u && u != 45 && u != 95

/-- `N(s)`. -/
def invalidBehaviour (s : List UInt16) : Option (List UInt8) := ordinaryDecode s

/-- `!AAA`. -/
def invalidWitness : List UInt16 := [33, 65, 65, 65]

/-- `url-chars-accepted`: an ordinary input reading `-` or `_` (62 + 63, as `+` + `/`). -/
def urlGuard (s : List UInt16) : Bool :=
  eligible s && (!padded s || canonicalTail s) && (readUnits s).any fun u => u == 45 || u == 95

/-- `N(s)`. -/
def urlBehaviour (s : List UInt16) : Option (List UInt8) := ordinaryDecode s

/-- `-A==`. -/
def urlWitness : List UInt16 := [45, 65, 61, 61]

/-- `unused-bits-ignored`: a canonical padded tail whose last symbol's filling bits are not zero
(`xx==`: four bits, `xxx=`: two). -/
def unusedBitsGuard (s : List UInt16) : Bool :=
  let v := validLen s
  eligible s && padded s && canonicalTail s &&
    (if v % 4 == 2 then rev (s.getD (v - 1) 0) % 16 != 0 else rev (s.getD (v - 1) 0) % 4 != 0)

/-- `N(s)`. -/
def unusedBitsBehaviour (s : List UInt16) : Option (List UInt8) := ordinaryDecode s

/-- `AB==`. -/
def unusedBitsWitness : List UInt16 := [65, 66, 61, 61]

/-- Text as its code units. -/
def unitsOf (s : String) : List UInt16 := utf16 s.toList

/-- Every byte sample's standard encoding as code units, the six classes + their neighbours, the
rejections (lengths, a leading `=`), surrogates + other units outside the alphabet. -/
def toByteArraySamples : List (List UInt16) :=
  ((List.range 256).map fun n => utf16 (Fvdep.Base64.Encode.V1_0_0.encode [n.toUInt8])) ++
    (["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy", "QUJD====", "QUJDRA==QUJD",
          "QUJDREVG====", "B===", "A===", "QUJDB===", "QQ=A", "QQ==QUJD", "QUI=QUJD", "AA======",
          "QUI===", "!AAA", " A==", "QUJD!AAA", "-A==", "_A==", "QU-D", "AB==", "AAB=", "QUJDRB==",
          "A", "AA", "AAA", "AAAAA", "====", "=AAA", "AA=A", "QR=="].map
      fun t => unitsOf t) ++
    [[55296, 65, 61, 61], [55357, 56832, 61, 61], [56320, 65, 65, 65], [233, 65, 65, 65],
      [65, 65, 65, 65, 55296, 65, 65, 65]]

/-- `toByteArray` = `base64.decode@1.0.0` over scalar values, the six deviations applied. -/
def toByteArrayExact : Prop :=
  @Exact (List UInt16) (Option (List UInt8)) (List Char) (Option (List UInt8)) toByteArray
    decodeDomain
    [@Deviation.mk (List UInt16) (Option (List UInt8)) excessPaddingGuard excessPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) singletonGuard singletonBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) afterPaddingGuard afterPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) invalidGuard invalidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) urlGuard urlBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) unusedBitsGuard unusedBitsBehaviour]
    scalarsIn resultOut Fvdep.Base64.Decode.V1_0_0.decode

/-- `excessPaddingWitness` shows `excess-padding-zero-bytes`. -/
def excessPaddingClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain []
    (@Deviation.mk (List UInt16) (Option (List UInt8)) excessPaddingGuard excessPaddingBehaviour)
    scalarsIn resultOut Fvdep.Base64.Decode.V1_0_0.decode excessPaddingWitness

/-- `singletonWitness` shows `padding-singleton-ignored`. -/
def singletonClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain
    [@Deviation.mk (List UInt16) (Option (List UInt8)) excessPaddingGuard excessPaddingBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt8)) singletonGuard singletonBehaviour) scalarsIn
    resultOut Fvdep.Base64.Decode.V1_0_0.decode singletonWitness

/-- `afterPaddingWitness` shows `data-after-padding-dropped`. -/
def afterPaddingClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain
    [@Deviation.mk (List UInt16) (Option (List UInt8)) excessPaddingGuard excessPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) singletonGuard singletonBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt8)) afterPaddingGuard afterPaddingBehaviour)
    scalarsIn resultOut Fvdep.Base64.Decode.V1_0_0.decode afterPaddingWitness

/-- `invalidWitness` shows `invalid-chars-as-zero`. -/
def invalidClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain
    [@Deviation.mk (List UInt16) (Option (List UInt8)) excessPaddingGuard excessPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) singletonGuard singletonBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) afterPaddingGuard afterPaddingBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt8)) invalidGuard invalidBehaviour) scalarsIn
    resultOut Fvdep.Base64.Decode.V1_0_0.decode invalidWitness

/-- `urlWitness` shows `url-chars-accepted`. -/
def urlClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain
    [@Deviation.mk (List UInt16) (Option (List UInt8)) excessPaddingGuard excessPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) singletonGuard singletonBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) afterPaddingGuard afterPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) invalidGuard invalidBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt8)) urlGuard urlBehaviour) scalarsIn resultOut
    Fvdep.Base64.Decode.V1_0_0.decode urlWitness

/-- `unusedBitsWitness` shows `unused-bits-ignored`. -/
def unusedBitsClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain
    [@Deviation.mk (List UInt16) (Option (List UInt8)) excessPaddingGuard excessPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) singletonGuard singletonBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) afterPaddingGuard afterPaddingBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) invalidGuard invalidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt8)) urlGuard urlBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt8)) unusedBitsGuard unusedBitsBehaviour)
    scalarsIn resultOut Fvdep.Base64.Decode.V1_0_0.decode unusedBitsWitness

end FvdepPreview.Profiles.Npm.Base64Js.V1_1_0
