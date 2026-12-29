import Fvdep.Regexp.Escape.V1_1_0

namespace Steps.Regexp.Escape.Common

open Fvdep.Regexp.Escape.V1_1_0

/-- An ASCII letter or digit stays as it is. The rules decide about every other character. -/
def writtenFast (c : Char) : List Char := if c.isAlphanum then [c] else written c

def escape : List Char → List Char
  | [] => []
  | first :: rest =>
    (if first.isAlphanum then code first else written first) ++ rest.flatMap writtenFast

end Steps.Regexp.Escape.Common
