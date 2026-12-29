import Fvdep.Regexp.Escape.V1_1_0

namespace Steps.Regexp.Escape.OnePass

open Fvdep.Regexp.Escape.V1_1_0

/-- What each ASCII character becomes. The program makes it once, by the contract's rules. -/
def table : Vector (List Char) 128 := .ofFn fun n => written (Char.ofNat n)

def writtenFast (c : Char) : List Char := if h : c.toNat < 128 then table[c.toNat] else written c

/-- `done` holds the result so far, the last character first. -/
def loop (done : List Char) : List Char → List Char
  | [] => done.reverse
  | c :: text => loop ((writtenFast c).reverseAux done) text

def escape : List Char → List Char
  | [] => []
  | first :: rest => loop (if first.isAlphanum then code first else written first).reverse rest

end Steps.Regexp.Escape.OnePass
