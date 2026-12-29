import Fvdep.Regexp.Escape.V1_1_0

namespace Steps.Regexp.Escape.Table

open Fvdep.Regexp.Escape.V1_1_0

/-- What each ASCII character becomes. The program makes it once, by the contract's rules. -/
def table : Vector (List Char) 128 := .ofFn fun n => written (Char.ofNat n)

def writtenFast (c : Char) : List Char := if h : c.toNat < 128 then table[c.toNat] else written c

def escape : List Char → List Char
  | [] => []
  | first :: rest =>
    (if first.isAlphanum then code first else written first) ++ rest.flatMap writtenFast

end Steps.Regexp.Escape.Table
