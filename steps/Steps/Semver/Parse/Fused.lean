import Fvdep.Semver.Version.V1_0_0

namespace Steps.Semver.Parse.Fused

open Fvdep.Semver.Version.V1_0_0

/-- Only digits: a number without leading zeros. Else a word. -/
def ident (word : List Char) : Option Ident :=
  if word.all Char.isDigit then
    match word with
    | [] => none
    | ['0'] => some (.num 0)
    | '0' :: _ => none
    | _ => some (.num (Nat.ofDigitChars 10 word 0))
  else some (.alnum word)

/-- The build identifiers. `word` and `done` hold what the program has read, the last one first. -/
def build (major minor patch : Nat) (pre : List Ident) (word : List Char)
    (done : List (List Char)) : List Char → Option Version
  | [] =>
    if word = [] then none else some ⟨major, minor, patch, pre, (word.reverse :: done).reverse⟩
  | c :: text =>
    if c = '.' then
      if word = [] then none else build major minor patch pre [] (word.reverse :: done) text
    else if c.isAlphanum || c = '-' then build major minor patch pre (c :: word) done text else none

/-- The pre-release identifiers. A plus sign ends them. -/
def pre (major minor patch : Nat) (word : List Char) (done : List Ident) :
    List Char → Option Version
  | [] =>
    match ident word.reverse with
    | some last => some ⟨major, minor, patch, (last :: done).reverse, []⟩
    | none => none
  | c :: text =>
    if c = '.' then
      match ident word.reverse with
      | some last => pre major minor patch [] (last :: done) text
      | none => none
    else
      if c = '+' then
        match ident word.reverse with
        | some last => build major minor patch (last :: done).reverse [] [] text
        | none => none
      else if c.isAlphanum || c = '-' then pre major minor patch (c :: word) done text else none

/-- The digits of the patch number after `n`. No digit follows a leading zero. -/
def patch (major minor n : Nat) : List Char → Option Version
  | [] => some ⟨major, minor, n, [], []⟩
  | c :: text =>
    if c = '-' then pre major minor n [] [] text
    else
      if c = '+' then build major minor n [] [] [] text
      else if c.isDigit && n ≠ 0 then patch major minor (10 * n + (c.toNat - 48)) text else none

def minor (major n : Nat) : List Char → Option Version
  | [] => none
  | '.' :: c :: text => if c.isDigit then patch major n (c.toNat - 48) text else none
  | c :: text => if c.isDigit && n ≠ 0 then minor major (10 * n + (c.toNat - 48)) text else none

def major (n : Nat) : List Char → Option Version
  | [] => none
  | '.' :: c :: text => if c.isDigit then minor n (c.toNat - 48) text else none
  | c :: text => if c.isDigit && n ≠ 0 then major (10 * n + (c.toNat - 48)) text else none

/-- Each function gives all that the program has read to the next function. -/
def parse : List Char → Option Version
  | [] => none
  | c :: text => if c.isDigit then major (c.toNat - 48) text else none

end Steps.Semver.Parse.Fused
