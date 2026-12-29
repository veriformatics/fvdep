import Fvdep.Semver.Version.V1_0_0

namespace Steps.Semver.Parse.OnePass

open Fvdep.Semver.Version.V1_0_0

/-- The number that starts with `n` and goes on with the next digits, and the text after them. -/
def digits (n : Nat) : List Char → Nat × List Char
  | [] => (n, [])
  | c :: text => if c.isDigit then digits (10 * n + (c.toNat - 48)) text else (n, c :: text)

/-- The number at the start of the text, and the text after it. A leading zero ends the number. -/
def number : List Char → Option (Nat × List Char)
  | [] => none
  | '0' :: text => some (0, text)
  | c :: text => if c.isDigit then some (digits (c.toNat - 48) text) else none

def ident (word : List Char) : Option Ident :=
  if word.all Char.isDigit then
    match number word with
    | some (n, []) => some (.num n)
    | _ => none
  else some (.alnum word)

/-- The build identifiers. `word` and `done` hold what the program has read, the last one first. -/
def build (word : List Char) (done : List (List Char)) : List Char → Option (List (List Char))
  | [] => if word = [] then none else some (word.reverse :: done).reverse
  | c :: text =>
    if c = '.' then if word = [] then none else build [] (word.reverse :: done) text
    else if c.isAlphanum || c = '-' then build (c :: word) done text else none

/-- The pre-release identifiers, then the build identifiers when a plus sign follows. -/
def pre (word : List Char) (done : List Ident) : List Char → Option (List Ident × List (List Char))
  | [] => do
    let last ← ident word.reverse
    some ((last :: done).reverse, [])
  | c :: text =>
    if c = '.' then do
      let last ← ident word.reverse
      pre [] (last :: done) text
    else
      if c = '+' then do
        let last ← ident word.reverse
        let build ← build [] [] text
        some ((last :: done).reverse, build)
      else if c.isAlphanum || c = '-' then pre (c :: word) done text else none

/-- The program reads the text once, from left to right. -/
def parse (text : List Char) : Option Version := do
  let (major, '.' :: text) ← number text | none
  let (minor, '.' :: text) ← number text | none
  let (patch, text) ← number text
  match text with
  | [] =>
    some ⟨major, minor, patch, [], []⟩
  | '-' :: text =>
    let (pre, build) ← pre [] [] text
    some ⟨major, minor, patch, pre, build⟩
  | '+' :: text =>
    let build ← build [] [] text
    some ⟨major, minor, patch, [], build⟩
  | _ =>
    none

end Steps.Semver.Parse.OnePass
