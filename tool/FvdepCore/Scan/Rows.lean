import FvdepCore.Json.Decode
import FvdepCore.Json.Print
import FvdepCore.Scan.Classify
import Std.Data.HashSet

/-! L8's rows + B4's report budget (contract `docs/contracts/U12-scan.md` L8, B4, O2): one lock
file's occurrences, each classified into a row; rows equal but for their scope merged (direct iff
any is direct); L8's order; B4 over the report's rows. -/

namespace FvdepCore.Scan

open FvdepCore.Json

/-- L8: what a row reports — a resolved occurrence's recorded version (`none` = no locked version)
+ class, or an unresolved declaration's range. -/
inductive Subject where
  | resolved (version : Option String) (cls : Class)
  | unresolved (range : String)
  deriving DecidableEq, Repr, Hashable

/-- L8 + O2: one row of the report (`direct` = its scope; `lockfile` = O2's `<dir>/<name>`). -/
structure Row where
  eco : Eco
  package : String
  subject : Subject
  direct : Bool
  verdict : Verdict
  lockfile : String
  deriving DecidableEq, Repr, Hashable

/-- L6–L8: an occurrence's row under the classification `v` (an unresolved row counts direct). -/
def rowOf (v : Occurrence → Verdict) (file : String) (o : Occurrence) : Row :=
  match o with
  | .resolved eco pkg ver cls _ d => ⟨eco, pkg, .resolved ver cls, d, v o, file⟩
  | .unresolved eco pkg range => ⟨eco, pkg, .unresolved range, true, v o, file⟩

/-- O2's `coverage` text. -/
def Coverage.text : Coverage → String
  | .covered => "covered"
  | .conditional => "conditional"
  | .preview => "preview"
  | .notCovered => "not_covered"
  | .unresolved => "unresolved"

/-- O2: the row's object of the `scan` result (interface §6), its members in J's key order. -/
def Row.json (r : Row) : Value :=
  .obj
    [("assumes", .arr (r.verdict.assumes.map .str)), ("coverage", .str r.verdict.coverage.text),
      ("ecosystem", .str r.eco.text), ("lockfile", .str r.lockfile),
      ("operations",
        match r.verdict.operations with
        | some (k, n) => .obj [("proven", .int k), ("total", .int n)]
        | none => .null),
      ("package", .str r.package),
      ("range",
        match r.subject with
        | .unresolved g => .str g
        | .resolved .. => .null),
      ("resolved",
        match r.subject with
        | .resolved (some x) _ => .str x
        | _ => .null),
      ("scope", .str (if r.direct then "direct" else "indirect")),
      ("suggestions", .arr (r.verdict.suggestions.map .str))]

/-- L8's scope rank: direct first. -/
def Row.scopeRank (r : Row) : Nat := if r.direct then 0 else 1

/-- L8's kind: resolved < no locked version < unresolved. -/
def Subject.kind : Subject → Nat
  | .resolved (some _) _ => 0
  | .resolved none _ => 1
  | .unresolved _ => 2

/-- L8's version or range text (`""` with no locked version). -/
def Subject.text : Subject → String
  | .resolved (some x) _ => x
  | .resolved none _ => ""
  | .unresolved g => g

/-- L8's class name (`""` for an unresolved row). -/
def Subject.clsText : Subject → String
  | .resolved _ c => c.text
  | .unresolved _ => ""

/-- L8's last key part: the row's canonical J bytes. -/
def Row.bytes (r : Row) : List Nat := (print r.json).data.toList.map UInt8.toNat

/-- L8: `a` before `b` — scope, package, kind, version or range, class, then the canonical J bytes,
printed only for two distinct rows equal on every earlier part. -/
def Row.before (a b : Row) : Bool :=
  decide (a.scopeRank < b.scopeRank) ||
    a.scopeRank == b.scopeRank &&
      (decide (a.package < b.package) ||
        a.package == b.package &&
          (decide (a.subject.kind < b.subject.kind) ||
            a.subject.kind == b.subject.kind &&
              (decide (a.subject.text < b.subject.text) ||
                a.subject.text == b.subject.text &&
                  (decide (a.subject.clsText < b.subject.clsText) ||
                    a.subject.clsText == b.subject.clsText &&
                      (a != b && decide (a.bytes < b.bytes))))))

/-- L8: the row with its scope set direct. -/
def Row.norm (r : Row) : Row := { r with direct := true }

/-- `dedupAdj`'s step: `x` before the list kept after it, unless equal to its head. -/
def dedupStep {α : Type} [BEq α] (x : α) : List α → List α
  | y :: ys => if x == y then y :: ys else x :: y :: ys
  | [] => [x]

/-- Drops each element equal to the one after it. -/
def dedupAdj {α : Type} [BEq α] (l : List α) : List α := l.foldr dedupStep []

/-- L8: one lock file's rows — the occurrences' rows (`v` classifies), rows equal but for their
scope merged (direct iff one is direct: each takes its direct twin when one exists), sorted, each
once. -/
def rows (v : Occurrence → Verdict) (file : String) (occs : List Occurrence) : List Row :=
  let all := occs.map (rowOf v file)
  let twins : Std.HashSet Row := .ofList ((all.filter (·.direct)).map Row.norm)
  let ups := all.map fun r => if twins.contains r.norm then r.norm else r
  dedupAdj (ups.mergeSort fun a b => !b.before a)

/-- B4's refusals, in their precedence. -/
inductive Budget where
  | string
  | int
  | size
  deriving DecidableEq, Repr

/-- B4: the `scan` result's cap (64 MiB). -/
def reportCap : Nat := 67108864

/-- B4: `acc` + each row's canonical bytes after one separator byte passes the cap — read row by row
until it does. -/
def passesCap (acc : Nat) : List Row → Bool
  | [] => decide (reportCap < acc)
  | r :: rs =>
    let acc := acc + 1 + (print r.json).size
    decide (reportCap < acc) || passesCap acc rs

/-- B4 over the report's rows, in its precedence: a string over J's 64 KiB, an integer outside J
(the index's operation counts: unreachable), then the `scan` result's canonical bytes past 64 MiB —
the sum starts at 18 (`{"dependencies":[` + `]}` = 19 bytes, less the first row's separator) +
one separator + the bytes per row: exact for a nonempty report (19 + the rows + their commas); an
empty one (19 bytes) always fits. -/
def budget (rs : List Row) : Option Budget :=
  if !rs.all fun r => stringsFit r.json then some .string
  else
    if !rs.all fun r => r.verdict.operations.all fun p => p.1 ≤ maxInt && p.2 ≤ maxInt then
      some .int
    else if passesCap 18 rs then some .size else none

end FvdepCore.Scan
