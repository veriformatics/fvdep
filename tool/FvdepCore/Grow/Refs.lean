import FvdepCore.Library

/-! G4's ref listing (contract `docs/contracts/U13-growth.md` G4, F3): the output of git's
`for-each-ref --format=%(objectname) %(refname)` read exactly (git 2.53.0's measured layout: one
line per ref — 40 lowercase hex, SP, the ref's full name, LF —, names in ascending byte order, any
byte git allows in a ref name: above the space, never DEL, a byte ≥ 0x80 printed raw), then
growth's own names among them: `refs/heads/attempt/<n>` + `refs/heads/admitted/<n>`, `<n>` a
canonical decimal ≥ 1. -/

namespace FvdepCore.Grow.Refs

open FvdepCore.Library

/-- One listed ref: its object name (40 lowercase hex) + its full name. -/
structure Ref where
  oid : List UInt8
  name : List UInt8
  deriving DecidableEq, Repr

/-- `refs/heads/`. -/
def heads : List UInt8 := [114, 101, 102, 115, 47, 104, 101, 97, 100, 115, 47]

/-- A ref name's byte: above the space, never DEL (git refuses a control character, the space +
DEL in a ref name). -/
def nameByte (b : UInt8) : Bool := 32 < b && b != 127

/-- One line's bytes before its LF: 40 lowercase hex, SP, a name under `refs/heads/`. -/
def line (l : List UInt8) : Option Ref :=
  match l.drop 40 with
  | 32 :: name =>
    if (l.take 40).all isHexByte && heads.isPrefixOf name && name.all nameByte then
      some ⟨l.take 40, name⟩
    else none
  | _ => none

/-- The LF-ended lines of `bs` (`cur` = the current line so far, reversed; `acc` = the lines read,
newest first); bytes after the last LF = `none`. -/
def linesGo : List UInt8 → List UInt8 → List (List UInt8) → Option (List (List UInt8))
  | [], [], acc => some acc.reverse
  | [], _ :: _, _ => none
  | b :: bs, cur, acc =>
    if b == 10 then linesGo bs [] (cur.reverse :: acc) else linesGo bs (b :: cur) acc

/-- The lines' refs in order (`acc` newest first); a line `line` refuses = `none`. -/
def refsOf : List (List UInt8) → List Ref → Option (List Ref)
  | [], acc => some acc.reverse
  | l :: ls, acc =>
    match line l with
    | some r => refsOf ls (r :: acc)
    | none => none

/-- G4: a whole listing, its refs in git's order (an empty listing = no ref; any other line =
`none`). -/
def read (b : ByteArray) : Option (List Ref) :=
  match linesGo b.data.toList [] [] with
  | some ls => refsOf ls []
  | none => none

/-! ## Growth's names -/

/-- A canonical decimal ≥ 1: ASCII digits alone, no leading `0` (`Ids.parseNat`: exactly the
digits it prints back). -/
def decimal (s : List UInt8) : Option Nat :=
  if s.all isDigitByte then (FvdepCore.Ids.parseNat (s.map charOf)).filter fun n => decide (0 < n)
  else none

/-- Growth's two ref families. -/
inductive Kind where
  | attempt
  | admitted
  deriving DecidableEq, Repr

/-- `refs/heads/attempt/`. -/
def attemptPre : List UInt8 := heads ++ [97, 116, 116, 101, 109, 112, 116, 47]

/-- `refs/heads/admitted/`. -/
def admittedPre : List UInt8 := heads ++ [97, 100, 109, 105, 116, 116, 101, 100, 47]

/-- F3 + G4: a ref name growth owns → its family + attempt number (`refs/heads/attempt/<n>` |
`refs/heads/admitted/<n>`, `<n>` canonical); every other name = `none`. -/
def ours (name : List UInt8) : Option (Kind × Nat) :=
  if attemptPre.isPrefixOf name then
    (decimal (name.drop attemptPre.length)).map fun n => (.attempt, n)
  else
    if admittedPre.isPrefixOf name then
      (decimal (name.drop admittedPre.length)).map fun n => (.admitted, n)
    else none

end FvdepCore.Grow.Refs
