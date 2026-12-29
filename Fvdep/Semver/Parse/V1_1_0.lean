import Fvdep.Semver.Version.V1_0_0

/-! `semver.parse@1.1.0`: SemVer 2.0.0 §2, §9 and §10, the text of a version. `Correct` is the
statement. `IsVersion`, which it uses, says what the text of a version is. The definitions above it
are the words that it uses. The program below it is the simplest one that follows it. -/

namespace Fvdep.Semver.Parse.V1_1_0

open Fvdep.Semver.Version.V1_0_0

/-- The words with a dot between them. -/
def dotted (words : List (List Char)) : List Char := ['.'].intercalate words

/-- `sign`, then the words with a dot between them. Nothing at all when there are no words. -/
def part (sign : Char) (words : List (List Char)) : List Char :=
  if words = [] then [] else sign :: dotted words

/-- §9: a number in the digits 0 to 9, without leading zeros. A word as it is. -/
def identText : Ident → List Char
  | .num n => Nat.toDigits 10 n
  | .alnum word => word

/-- §9, §10: one or more characters, each an ASCII letter, an ASCII digit or a hyphen. -/
def isWord (word : List Char) : Bool := word ≠ [] && word.all fun c => c.isAlphanum || c = '-'

/-- §9: a number, or a word that is not digits alone. Digits alone are a number. -/
def isIdent : Ident → Bool
  | .num _ => true
  | .alnum word => isWord word && !word.all Char.isDigit

/-- `text` is the text of the version `v`. Major, minor and patch are numbers in the digits 0 to 9,
without leading zeros, with a dot between them (§2). The pre-release identifiers follow a hyphen
(§9), and the build identifiers follow a plus sign (§10). A build identifier is a word, even when it
is digits alone. The text holds nothing else. -/
abbrev IsVersion (text : List Char) (v : Version) : Prop :=
  text =
      dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10)) ++
        part '-' (v.pre.map identText) ++
        part '+' v.build ∧
    v.pre.all isIdent ∧ v.build.all isWord

/-- A correct parser returns `v` exactly when the text is the text of `v`. It refuses every other
text. -/
def Correct (parse : List Char → Option Version) : Prop :=
  ∀ text v, parse text = some v ↔ IsVersion text v

/-! ## The simplest program -/

/-- The number that a list of the digits 0 to 9 stands for. -/
def number (digits : List Char) : Nat := Nat.ofDigitChars 10 digits 0

def ident (word : List Char) : Ident :=
  if word.all Char.isDigit then .num (number word) else .alnum word

/-- The text before the first `sign`, and the text after it, cut at each dot. A part can be empty.
Without a `sign`: the whole text, and no parts. -/
def cut (sign : Char) (text : List Char) : List Char × List (List Char) :=
  match text.dropWhile (· ≠ sign) with
  | [] => (text, [])
  | _ :: rest => (text.takeWhile (· ≠ sign), rest.splitOn '.')

/-- The program reads the parts into a version. It accepts the text exactly when the text is the
text of this version. -/
def parse (text : List Char) : Option Version :=
  let (rest, build) := cut '+' text
  let (core, pre) := cut '-' rest
  match core.splitOn '.' with
  | [major, minor, patch] =>
    let v : Version := ⟨number major, number minor, number patch, pre.map ident, build⟩
    if IsVersion text v then some v else none
  | _ => none

/-- A program is correct exactly when it gives the same result as `parse` for every input. -/
def oneResult : Prop := ∀ f, Correct f ↔ f = parse

end Fvdep.Semver.Parse.V1_1_0
