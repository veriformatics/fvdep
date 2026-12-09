import FvdepCore.Admit.Discover
import FvdepCore.Export
import FvdepCore.Judge.Compare

/-! Fuzz target `export-decode` (contract U5b X6 + U7 X6/X7 + Part B B5): any bytes through the
export reader against fvdep's own Lean (no panic, no hang) + its line rule: an accepted export reads
the same with or without its final LF; + the judge's comparisons on it: every expression + every
constant of an accepted export equals itself (one memo for the run; a budget past the walk's need);
+ admission's budgeted registry decode over its provisional facts (a budget from byte 0, then B5's
default): it terminates, and an accepted read = C2's own read of the same facts. A violation
panics. -/

namespace FvdepFuzz

open FvdepCore.Export FvdepCore.Judge

def sameDecls (a b : List Decl) : Bool :=
  a.length == b.length &&
    (a.zip b).all fun (x, y) =>
      x.name == y.name && x.kind == y.kind && x.levelParams == y.levelParams && x.type == y.type &&
        x.value == y.value

/-- U7 X7's reflexivity over one memo: `.differ` = a violation (`.exhausted` is no verdict). -/
def selfEqual (t : Tables) : Bool :=
  Id.run do
    let fuel := 16 * (t.rawNames.size + t.rawLevels.size + t.rawExprs.size) + 64
    let mut seen : Std.HashSet Pair := {}
    for i in [0:t.rawExprs.size] do
      let (c, _, s) := eqExpr t i t i fuel seen
      if c == .differ then
        return false
      seen := s
    for e in t.rawDecls.toList.flatMap entries do
      let (c, _, s) := declEq t e t e fuel seen
      if c == .differ then
        return false
      seen := s
    return true

/-- U7 B5: the budgeted registry decode over `t`'s provisional facts — an accepted read = C2's read
of the same facts (forcing every countdown + the read: termination is the property under test). -/
def budgeted (t : Tables) (k : Nat) : Bool :=
  let F := FvdepCore.Admit.provisionalFacts t []
  match FvdepCore.Admit.budgetedRaw k F with
  | .ok r =>
    match FvdepCore.Index.Registry.readRaw F with
    | .ok r' => FvdepCore.Admit.sameRaw r r'
    | .error _ => false
  | .error _ => true

@[export fvdep_fuzz_export]
def exportTarget (b : ByteArray) : UInt8 :=
  match readTables Lean.githash Lean.versionString b with
  | .error _ => 0
  | .ok t =>
    let ds := t.decls.toList
    let other := if b.size > 0 && b[b.size - 1]! == 10 then b.extract 0 (b.size - 1) else b.push 10
    match read Lean.githash Lean.versionString other with
    | .ok ds' =>
      if !sameDecls ds ds' then panic! "export: the final LF changed the decls"
      else
        if !selfEqual t then panic! "export: a judge comparison found an export unequal to itself"
        else
          if !budgeted t (if b.size > 0 then b[0]!.toNat * 64 else 0) || !budgeted t 1000000 then
            panic! "export: the budgeted registry read accepted what C2's read does not give"
          else 0
    | .error _ => panic! "export: the final LF changed acceptance"

end FvdepFuzz
