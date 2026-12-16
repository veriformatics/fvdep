/-! Regular expressions over characters for Y5's token tables (`docs/contracts/U12-scan.md` Y5):
classes, runs of one class, sequence + choice. A match consumes the whole text; `rests` lists what a
match at the front leaves (with repeats). -/

namespace FvdepCore.Scan.Regex

/-- A character class: inclusive ranges. -/
abbrev Cls := List (Char × Char)

/-- An expression: the empty text, one character of a class, a run of a class, sequence, choice. -/
inductive Re where
  | eps
  | chr (k : Cls)
  | many (k : Cls)
  | seq (a b : Re)
  | alt (a b : Re)
  deriving Repr, Inhabited, DecidableEq

/-- `c` lies in class `k`. -/
def inCls (k : Cls) (c : Char) : Bool := k.any fun r => r.1 ≤ c && c ≤ r.2

/-- The texts left after a run of `k` at the front of `cs`, one per run length, onto `acc`. -/
def manyRests (k : Cls) : List Char → List (List Char) → List (List Char)
  | [], acc => [] :: acc
  | c :: r, acc => if inCls k c then manyRests k r ((c :: r) :: acc) else (c :: r) :: acc

/-- The texts left after a match of `e` at the front of `cs`. -/
def rests : Re → List Char → List (List Char)
  | .eps, cs => [cs]
  | .chr k, cs =>
    match cs with
    | c :: r => if inCls k c then [r] else []
    | [] => []
  | .many k, cs => manyRests k cs []
  | .seq a b, cs => (rests a cs).flatMap (rests b)
  | .alt a b, cs => rests a cs ++ rests b cs

/-- `e` matches the whole of `cs`. -/
def fullMatch (e : Re) (cs : List Char) : Bool := (rests e cs).any (·.isEmpty)

/-- One character. -/
def one (c : Char) : Cls := [(c, c)]

/-- Optional. -/
def opt (r : Re) : Re := .alt .eps r

/-- The characters in order. -/
def lit : List Char → Re
  | [] => .eps
  | c :: cs => .seq (.chr (one c)) (lit cs)

/-- In sequence. -/
def seqs : List Re → Re
  | [] => .eps
  | r :: rs => .seq r (seqs rs)

/-- Any one of (none: the empty class, which matches nothing). -/
def alts : List Re → Re
  | [] => .chr []
  | r :: rs => .alt r (alts rs)

/-- One or more characters of `k`. -/
def plus (k : Cls) : Re := .seq (.chr k) (.many k)

/-- Exactly `n` characters of `k`. -/
def times : Nat → Cls → Re
  | 0, _ => .eps
  | n + 1, k => .seq (.chr k) (times n k)

end FvdepCore.Scan.Regex
