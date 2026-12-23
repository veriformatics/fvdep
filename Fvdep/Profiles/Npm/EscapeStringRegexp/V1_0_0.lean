import Fvdep.Profile.V1_0_0
import Fvdep.Regexp.Escape.V1_0_0

/-! Profile `npm:escape-string-regexp@5.0.0` 1.0.0: the package's one function, ported from
`index.js` (line numbers at commit `ba9a4473850cb367936417e97f1f2191b7cc67dd`, the registry's
`gitHead`; the published file equals that commit's), against `regexp.escape@1.0.0`. It escapes the
syntax characters and `-`, nothing else: two deviations. -/

namespace Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Regexp.Escape.V1_0_0 (digitOrLetter otherPunctuator whiteSpace)

/-- The character class of `index.js:9`, in its order: `|`, `\`, `{`, `}`, `(`, `)`, `[`, `]`, `^`,
`$`, `+`, `*`, `?`, `.`. -/
def special (u : UInt16) : Bool :=
  [124, 92, 123, 125, 40, 41, 91, 93, 94, 36, 43, 42, 63, 46].contains u

/-- `index.js:9`: a backslash put before each code unit of the class (the pattern is global and has
neither the `u` nor the `v` flag, so it matches one code unit at a time; `\$&` = a backslash and the
match: ECMA-262 §22.2.6.11, §22.1.3.19.1). -/
def backslashed (s : List UInt16) : List UInt16 :=
  s.flatMap fun u => if special u then [92, u] else [u]

/-- `index.js:10`: each `-` as `\x2d`. -/
def dashed (s : List UInt16) : List UInt16 :=
  s.flatMap fun u => if u = 45 then [92, 120, 50, 100] else [u]

/-- `escapeStringRegexp(string)` of a string (`index.js:8-10`). -/
def escapeStringRegexp (s : List UInt16) : List UInt16 := dashed (backslashed s)

/-- V8 x64's longest string (`String::kMaxLength`): 536,870,888 code units. -/
def v8MaxLength : Nat := 536870888

/-- A string whose result V8 can hold; a longer result makes the call throw. -/
def textDomain (s : List UInt16) : Bool := (escapeStringRegexp s).length ≤ v8MaxLength

/-- Code units as scalar values (the contract reads text). -/
def scalarsIn (s : List UInt16) : Option (List Char) := some (scalars s)

/-- The contract's text as UTF-16 code units. -/
def unitsOut (s : List Char) : List UInt16 := utf16 s

/-- The two passes of `index.js:9-10` as one: `-` as `\x2d`, a syntax character after a backslash,
every other code unit as it is. -/
def syntaxOnly (s : List UInt16) : List UInt16 :=
  s.flatMap fun u => if u = 45 then [92, 120, 50, 100] else if special u then [92, u] else [u]

/-- `lone-surrogate-kept`: the text holds an unpaired surrogate (its scalar values, U+FFFD in place
of each one, are another text). -/
def loneSurrogateGuard (s : List UInt16) : Bool := utf16 (scalars s) != s

/-- U+D800 alone. -/
def loneSurrogateWitness : List UInt16 := [55296]

/-- A character that the contract escapes at every place and the package never. -/
def bare (c : Char) : Bool := c = '/' || (c != '-' && (otherPunctuator c || whiteSpace c))

/-- `fewer-escapes`: the text starts with an ASCII letter or digit, or holds a `bare` character. -/
def fewerEscapesGuard (s : List UInt16) : Bool :=
  (scalars s).any bare || (scalars s).head?.any digitOrLetter

/-- `a`. -/
def fewerEscapesWitness : List UInt16 := [97]

/-- Text as its code units. -/
def unitsOf (t : String) : List UInt16 := utf16 t.toList

/-- Upstream's test texts and its readme's, texts that mix escaped and bare characters; every code
unit below 256 alone, between `a` and `-`, and after `_`; each white space character and line
terminator above, with its neighbours; surrogates paired, unpaired and reversed. -/
def samples : List (List UInt16) :=
  (["", "\\ ^ $ * + ? . ( ) | { } [ ]", "foo - bar", "-", "How much $ for a 🦄?", "a", "0", "_",
          "\\^$*+?.()|{}[]", "1.0", "(?<year>[0-9]{4})-", " a/b,c=d#e&f!g%h:i;j@k~l'm`n\"o<p>q\n",
          ".\t\r\n", "_a-b_", "[a-z]", "é.ü", "-🦄-"].map
      unitsOf) ++
    ((List.range 256).map fun n => [n.toUInt16]) ++
    ((List.range 256).map fun n => [97, n.toUInt16, 45]) ++
    ((List.range 256).map fun n => [95, n.toUInt16]) ++
    ([5759, 5760, 5761, 8191, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202,
          8203, 8231, 8232, 8233, 8234, 8238, 8239, 8240, 8286, 8287, 8288, 12287, 12288, 12289,
          65278, 65279, 65280, 65533, 65535].flatMap
      fun u => [[u], [46, u, 46]]) ++
    [[55296], [57343], [55357, 56832], [56832, 55357], [95, 55296, 45], [46, 56320], [55296, 46],
      [55357, 55357, 56832], [55357, 56832, 46, 55357, 56832]]

/-- `escapeStringRegexp` = `regexp.escape@1.0.0` over scalar values, its two deviations applied. -/
def escapeExact : Prop :=
  @Exact (List UInt16) (List UInt16) (List Char) (List Char) escapeStringRegexp textDomain
    [@Deviation.mk (List UInt16) (List UInt16) loneSurrogateGuard syntaxOnly,
      @Deviation.mk (List UInt16) (List UInt16) fewerEscapesGuard syntaxOnly]
    scalarsIn unitsOut Fvdep.Regexp.Escape.V1_0_0.escape

/-- `lone-surrogate-kept`. -/
def loneSurrogateClaim : Prop :=
  @Witness (List UInt16) (List UInt16) (List Char) (List Char) textDomain []
    (@Deviation.mk (List UInt16) (List UInt16) loneSurrogateGuard syntaxOnly) scalarsIn unitsOut
    Fvdep.Regexp.Escape.V1_0_0.escape loneSurrogateWitness

/-- `fewer-escapes`. -/
def fewerEscapesClaim : Prop :=
  @Witness (List UInt16) (List UInt16) (List Char) (List Char) textDomain
    [@Deviation.mk (List UInt16) (List UInt16) loneSurrogateGuard syntaxOnly]
    (@Deviation.mk (List UInt16) (List UInt16) fewerEscapesGuard syntaxOnly) scalarsIn unitsOut
    Fvdep.Regexp.Escape.V1_0_0.escape fewerEscapesWitness

end Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0
