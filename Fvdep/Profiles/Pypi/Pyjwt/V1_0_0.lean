import Fvdep.Base64.DecodeUrl.V1_0_0
import Fvdep.Base64.EncodeUrl.V1_0_0
import Fvdep.Profile.V1_0_0

/-! Profile `pypi:pyjwt@2.15.1` 1.0.0: PyJWT's base64url pair (`jwt/utils.py` of the wheel), its
models ported from that file + from the CPython 3.14.10 functions it calls (`Lib/base64.py`,
`Modules/binascii.c`). The encoder = `base64.encode_url@1.0.0` without its padding; the decoder
completes the padding, then runs CPython's lax decoder: of the many spellings of the same symbols it
accepts each whose last group is whole or completed by `=` signs after its last symbol, where
`base64.decode_url@1.0.0` accepts one. -/

namespace Fvdep.Profiles.Pypi.Pyjwt.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Base64.Rfc4648.V1_0_0 (symbol url)

/-! ## Encoder -/

/-- `base64url_encode(input)` (`jwt/utils.py` lines 36–37): `urlsafe_b64encode`
(`Lib/base64.py` lines 48–59, 106, 109–116), every `=` removed. -/
def base64urlEncode (x : List UInt8) : List UInt8 :=
  (ascii (Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl x)).filter fun b => b != 61

/-! ## Decoder -/

/-- `_urlsafe_decode_translation` (`Lib/base64.py` line 107): `-` → `+`, `_` → `/`. -/
def translated (b : UInt8) : UInt8 := if b = 45 then 43 else if b = 95 then 47 else b

/-- `table_a2b_base64` (`Modules/binascii.c` lines 79–97) over a byte's value: the standard
alphabet's 6-bit values, `none` (255 in C) for every other byte. The table's 0 for `=` is never
read: the loop takes `=` first (line 413). -/
def sextetOf (n : Nat) : Option Nat :=
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else
    if 97 ≤ n && n ≤ 122 then some (n - 71)
    else
      if 48 ≤ n && n ≤ 57 then some (n + 4)
      else if n = 43 then some 62 else if n = 47 then some 63 else none

/-- A byte's 6-bit value after the translation: `+` + `/` keep theirs beside `-` + `_`. -/
def sextet (b : UInt8) : Option Nat := sextetOf (translated b).toNat

/-- `a2b_base64`'s end (`Modules/binascii.c` lines 488–512): one symbol past a group = an error;
two or three need `=` signs after them that complete the group. -/
def ends (pos pads : Nat) : Bool := pos == 0 || (pos != 1 && 4 ≤ pos + pads)

/-- `a2b_base64(data, strict_mode=False)`'s loop (`Modules/binascii.c` lines 404–486): `pos` =
`quad_pos`, `left` = `leftchar`, `pads` = the `=` signs since the last symbol; a `=` is counted,
any other byte outside the alphabet is skipped, a symbol resets the count. -/
def lax (pos left pads : Nat) : List UInt8 → Option (List UInt8)
  | [] => if ends pos pads then some [] else none
  | b :: rest =>
    if b = 61 then lax pos left (pads + 1) rest
    else
      match sextet b with
      | none => lax pos left pads rest
      | some v =>
        match pos with
        | 0 => lax 1 v 0 rest
        | 1 => (lax 2 (v % 16) 0 rest).map fun t => (left * 4 + v / 16).toUInt8 :: t
        | 2 => (lax 3 (v % 4) 0 rest).map fun t => (left * 16 + v / 4).toUInt8 :: t
        | _ => (lax 0 0 0 rest).map fun t => (left * 64 + v).toUInt8 :: t

/-- The input with `=` signs to a multiple of four bytes (`jwt/utils.py` lines 28–31). -/
def completed (x : List UInt8) : List UInt8 := x ++ List.replicate ((4 - x.length % 4) % 4) 61

/-- `base64url_decode(input)` over a bytes argument (`jwt/utils.py` lines 25–33), through
`urlsafe_b64decode` + `b64decode` (`Lib/base64.py` lines 62–85, 107, 118–131). -/
def base64urlDecode (x : List UInt8) : Option (List UInt8) := lax 0 0 0 (completed x)

/-! ## Domains -/

/-- (PY_SSIZE_T_MAX − PyBytesObject_SIZE − 2) / 2 (x86-64): `b2a_base64` asks its writer for
2n + 2 bytes (`Modules/binascii.c` lines 550–567), a bytes object holds at most
PY_SSIZE_T_MAX − 33. -/
def encodeMax : Nat := 4611686018427387886

/-- Encoding inputs: at most `encodeMax` bytes. -/
def encodeDomain (x : List UInt8) : Bool := x.length ≤ encodeMax

/-- INT_MAX − 3: `a2b_base64` counts `=` signs in a C `int` + adds up to 3 to it
(`Modules/binascii.c` lines 406, 414, 415, 504), so past it a long enough run of `=` overflows. A
multiple of four: the completed input stays within it. -/
def decodeMax : Nat := 2147483644

/-- Decoding inputs: at most `decodeMax` bytes, any values. -/
def decodeDomain (x : List UInt8) : Bool := x.length ≤ decodeMax

/-! ## Adapters -/

/-- Bytes in unchanged. -/
def bytesIn (x : List UInt8) : Option (List UInt8) := some x

/-- The contract's text as its ASCII bytes. -/
def asciiOut (s : List Char) : List UInt8 := ascii s

/-- Each byte as the character with that code point. -/
def latin1In (x : List UInt8) : Option (List Char) := some (latin1 x)

/-- The result out unchanged. -/
def resultOut (r : Option (List UInt8)) : Option (List UInt8) := r

/-! ## Deviations -/

/-- `no-padding`: the input's length is no multiple of three. -/
def noPaddingGuard (x : List UInt8) : Bool := x.length % 3 != 0

/-- The contract's text up to its first `=`. -/
def noPaddingBehaviour (x : List UInt8) : List UInt8 :=
  ascii ((Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl x).takeWhile fun c => c != '=')

/-- One byte: `AA` without `==`. -/
def noPaddingWitness : List UInt8 := [0]

/-- The contract's result for the completed input. -/
def completedBehaviour (x : List UInt8) : Option (List UInt8) :=
  Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl (latin1 (completed x))

/-- `padding-completed`: the input lacks `=` signs, + the contract accepts it once they are
added. -/
def paddingGuard (x : List UInt8) : Bool := x.length % 4 != 0 && (completedBehaviour x).isSome

/-- The values of the input's symbols in order, every other byte left out. -/
def symbols (x : List UInt8) : List Nat := x.filterMap sextet

/-- The `=` signs after the last symbol. -/
def padsAfter (pads : Nat) : List UInt8 → Nat
  | [] => pads
  | b :: rest =>
    if b = 61 then padsAfter (pads + 1) rest
    else if (sextet b).isSome then padsAfter 0 rest else padsAfter pads rest

/-- The decoder accepts the completed input: its symbols end a group, or `=` signs complete it. -/
def accepted (x : List UInt8) : Bool :=
  ends ((symbols (completed x)).length % 4) (padsAfter 0 (completed x))

/-- RFC 4648 §5's one spelling of the symbols `vs`: a short last group with its filling bits
cleared + padded; a single last symbol has none (kept alone, which the contract rejects). -/
def spelling : List Nat → List Char
  | a :: b :: c :: d :: rest =>
    symbol url a :: symbol url b :: symbol url c :: symbol url d :: spelling rest
  | [a, b, c] => [symbol url a, symbol url b, symbol url (c / 4 * 4), '=']
  | [a, b] => [symbol url a, symbol url (b / 16 * 16), '=', '=']
  | [a] => [symbol url a]
  | [] => []

/-- The symbols `vs` as given, padded: `spelling` with the filling bits kept. -/
def given : List Nat → List Char
  | a :: b :: c :: d :: rest =>
    symbol url a :: symbol url b :: symbol url c :: symbol url d :: given rest
  | [a, b, c] => [symbol url a, symbol url b, symbol url c, '=']
  | [a, b] => [symbol url a, symbol url b, '=', '=']
  | [a] => [symbol url a]
  | [] => []

/-- Accepted in another spelling than RFC 4648 §5's. -/
def otherSpelling (x : List UInt8) : Bool :=
  accepted x && spelling (symbols (completed x)) != latin1 (completed x)

/-- `unused-bits-ignored`: the completed input is its symbols + their padding, so the filling bits
alone differ from the one spelling. -/
def unusedBitsGuard (x : List UInt8) : Bool :=
  otherSpelling x && given (symbols (completed x)) == latin1 (completed x)

/-- `lax-alphabet`: any other accepted spelling. -/
def laxAlphabetGuard (x : List UInt8) : Bool := otherSpelling x

/-- The decoding of the symbols' one spelling. -/
def spellingBehaviour (x : List UInt8) : Option (List UInt8) :=
  Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl (spelling (symbols (completed x)))

/-- Bytes as their ASCII text's bytes. -/
def bytesOf (s : List Char) : List UInt8 := s.map fun c => c.toNat.toUInt8

/-- `QQ`: `Q` `Q` = 010000 010000 → the byte 0x41, `==` left out. -/
def paddingWitness : List UInt8 := bytesOf "QQ".toList

/-- `QR==`: `Q` `R` = 010000 010001 → the byte 0x41 + the filling bits 0001. -/
def unusedBitsWitness : List UInt8 := bytesOf "QR==".toList

/-- `QUJD.`: a `.` after a whole group. -/
def laxAlphabetWitness : List UInt8 := bytesOf "QUJD.".toList

/-! ## Samples -/

/-- Group boundaries, RFC 4648 §10's vectors, the bytes behind `-` + `_`, every byte value, long
inputs. -/
def encodeSamples : List (List UInt8) :=
  [[], [0], [255], [0, 0], [255, 255], [0, 0, 0], [255, 255, 255], [251, 255], [255, 254, 253],
      [0, 16, 131, 16, 81, 135], [251, 239, 190]] ++
    ((List.range 6).map fun k => bytesOf ("foobar".toList.take (k + 1))) ++
    ((List.range 256).map fun n => [n.toUInt8]) ++
    [(List.range 1000).map fun n => (n * 7 % 256).toUInt8,
      (List.range 3001).map fun n => (n * 13 % 256).toUInt8]

/-- Every encoder sample's segment, padded + not; filling bits set; `+` + `/` beside `-` + `_`;
bytes outside the alphabet at each place (`.`, space, line feed, NUL, bytes from 0x80); `=` signs at
the front, in the middle, in excess; short groups; every single byte after two symbols. -/
def decodeSamples : List (List UInt8) :=
  (encodeSamples.map base64urlEncode) ++
    ((List.range 6).map fun k =>
      bytesOf (Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl (bytesOf ("foobar".toList.take (k + 1))))) ++
    (["QR", "QR==", "AB", "AAB", "AAB=", "QUJDRF", "QUJDREV", "QUJDREX", "Zm9vYh", "Zm9vYmF", "A",
          "AAAAA", "A===", "====", "=", "==", "===", "=AAA", "AA=A", "AA=A==", "AA==AA==",
          "QQ==QUJD", "QUI=QUJD", "Q===", "AA===", "AAA==", "QUJD.", "QUJD=", "QUJD====", "QQ===",
          "Q.Q=", "Q.Q==", "Q=Q", "Q=Q=", "Q..Q", "QQ..", "+/", "+/==", "Zm9v\n", " Zm9v",
          "Zm9v YmFy", "Zm9v.", "-_-_", "+/+/", "-/+_", "Zm9v=", "Zm9vYg=", "Zm9vYmE", "Zm9vYmE.",
          "Zm9vYmE=.", "eyJhbGciOiJIUzI1NiJ9", "eyJhbGciOiJIUzI1NiJ9.e30"].map
      fun s => bytesOf s.toList) ++
    [[0, 65, 65, 65], [65, 65, 65, 0], [128, 65, 65, 65], [65, 65, 255, 61],
      [255, 255, 255, 255]] ++
    ((List.range 256).map fun n => [81, 81, n.toUInt8])

/-! ## Claims -/

/-- `base64url_encode` = `base64.encode_url@1.0.0` as ASCII bytes, `no-padding` applied, on every
input. -/
def base64urlEncodeExact : Prop :=
  @Exact (List UInt8) (List UInt8) (List UInt8) (List Char) base64urlEncode encodeDomain
    [@Deviation.mk (List UInt8) (List UInt8) noPaddingGuard noPaddingBehaviour] bytesIn asciiOut
    Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl

/-- `[0]` shows `no-padding`. -/
def noPaddingClaim : Prop :=
  @Witness (List UInt8) (List UInt8) (List UInt8) (List Char) encodeDomain []
    (@Deviation.mk (List UInt8) (List UInt8) noPaddingGuard noPaddingBehaviour) bytesIn asciiOut
    Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl noPaddingWitness

/-- `base64url_decode` = `base64.decode_url@1.0.0`, the three deviations applied, on every
input. -/
def base64urlDecodeExact : Prop :=
  @Exact (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) base64urlDecode
    decodeDomain
    [@Deviation.mk (List UInt8) (Option (List UInt8)) paddingGuard completedBehaviour,
      @Deviation.mk (List UInt8) (Option (List UInt8)) unusedBitsGuard spellingBehaviour,
      @Deviation.mk (List UInt8) (Option (List UInt8)) laxAlphabetGuard spellingBehaviour]
    latin1In resultOut Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl

/-- `QQ` shows `padding-completed`. -/
def paddingClaim : Prop :=
  @Witness (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain []
    (@Deviation.mk (List UInt8) (Option (List UInt8)) paddingGuard completedBehaviour) latin1In
    resultOut Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl paddingWitness

/-- `QR==` shows `unused-bits-ignored`. -/
def unusedBitsClaim : Prop :=
  @Witness (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain
    [@Deviation.mk (List UInt8) (Option (List UInt8)) paddingGuard completedBehaviour]
    (@Deviation.mk (List UInt8) (Option (List UInt8)) unusedBitsGuard spellingBehaviour) latin1In
    resultOut Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl unusedBitsWitness

/-- `QUJD.` shows `lax-alphabet`. -/
def laxAlphabetClaim : Prop :=
  @Witness (List UInt8) (Option (List UInt8)) (List Char) (Option (List UInt8)) decodeDomain
    [@Deviation.mk (List UInt8) (Option (List UInt8)) paddingGuard completedBehaviour,
      @Deviation.mk (List UInt8) (Option (List UInt8)) unusedBitsGuard spellingBehaviour]
    (@Deviation.mk (List UInt8) (Option (List UInt8)) laxAlphabetGuard spellingBehaviour) latin1In
    resultOut Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl laxAlphabetWitness

end Fvdep.Profiles.Pypi.Pyjwt.V1_0_0
