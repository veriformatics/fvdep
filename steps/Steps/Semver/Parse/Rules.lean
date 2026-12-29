import Fvdep.Semver.Version.V1_0_0

namespace Steps.Semver.Parse.Rules

open Fvdep.Semver.Version.V1_0_0

/-- Read decimal digits as a number. An empty text and a leading zero are refused. -/
def number (digits : List Char) : Option Nat :=
  match digits with
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | _ => if digits.all Char.isDigit then some (Nat.ofDigitChars 10 digits 0) else none

def isWord (word : List Char) : Bool := word ≠ [] && word.all fun c => c.isAlphanum || c = '-'

def ident (word : List Char) : Option Ident :=
  if word.all Char.isDigit then (number word).map .num
  else if isWord word then some (.alnum word) else none

/-- The text before the first `sign`, and the parts between the dots after it. -/
def cut (sign : Char) (text : List Char) : List Char × List (List Char) :=
  match text.dropWhile (· ≠ sign) with
  | [] => (text, [])
  | _ :: rest => (text.takeWhile (· ≠ sign), rest.splitOn '.')

/-- Check each part by its own rule. The program does not write the version as a text again. -/
def parse (text : List Char) : Option Version := do
  let (rest, build) := cut '+' text
  let (core, pre) := cut '-' rest
  let [major, minor, patch] := core.splitOn '.' | none
  let major ← number major
  let minor ← number minor
  let patch ← number patch
  let pre ← pre.mapM ident
  if build.all isWord then
    some ⟨major, minor, patch, pre, build⟩
  else
    none

end Steps.Semver.Parse.Rules
