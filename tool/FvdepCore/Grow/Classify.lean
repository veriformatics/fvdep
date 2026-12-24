import FvdepCore.Admit.Bridge

/-! R2's classification (contract `docs/contracts/U13-growth.md` R2) over the bridge's typed result,
the base index (G2) + the staged archive's verified SHA-512 hex (A5's re-hash): an infrastructure
stop, then a refusal, then the key's new entries (R2 (3)–(5)). G3's growth stop precedes the
admission run (the plan's). Every text = A5's stop-line form (§1-escaped, then cut to ≤ 1,024 bytes;
an empty line = `noMessage`: an S4 `<text>` holds ≥ 1 byte). -/

namespace FvdepCore.Grow.Classify

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Index FvdepCore.Index.Registry
open FvdepCore.Admit.Bridge

/-- R2's classes: a growth stop or an infrastructure stop (each keeps the attempt open: A5), a
refusal, or an end of the key's (R1). -/
inductive Class where
  | growth (text : String)
  | infra (text : String)
  | refused (reason : String)
  | admitted
  | drafted
  deriving DecidableEq, Repr

def noMessage : String := "the admission printed no message"

/-- A5's stop line: an empty line → `noMessage`; else §1-escaped, then cut to ≤ 1,024 bytes. -/
def stopText (l : String) : String :=
  if l.isEmpty then noMessage else FvdepCore.Profile.cutDetail (FvdepCore.Doc.escapeControls l)

def noEntryText (key : String) : String := "the draft adds no entry of " ++ key

def artifactText (a sha : String) : String :=
  "the profile measures " ++ a ++ ", the staged package is sha512:" ++ sha

/-- R2 (3): the base index lists the profile entry's (id, version) — a profile row of either area,
or a removed profile record. -/
def listed (base : IndexFile) (pe : ProfileEntry) : Bool :=
  (base.profiles.getD []).any (fun r => r.id == pe.id && toString r.version == pe.version) ||
    base.removed.any fun r => r.id == .profile pe.id && toString r.version == pe.version

/-- R2 (3): the key's new entry a target holds (`true` = published); an operation is never of the
key (a profile id holds `:`, an operation id none). -/
def keyEntry (key : String) (base : IndexFile) : Target → Option (Bool × ProfileEntry)
  | .op _ => none
  | .pub pe => if pe.id == key && !listed base pe then some (true, pe) else none
  | .pre pe => if pe.id == key && !listed base pe then some (false, pe) else none

/-- Each target with its outcome by position (`loop`'s order); none = not run. -/
def pair : List Target → List (Admit.Outcome × List String) → List (Target × Option Admit.Outcome)
  | [], _ => []
  | t :: ts, [] => (t, none) :: pair ts []
  | t :: ts, r :: rs => (t, some r.1) :: pair ts rs

def isPreview : Admit.Outcome → Bool
  | .preview .. => true
  | _ => false

/-- R2 (3): the key's new entries among the targets, each with its outcome. -/
def newsOf (key : String) (base : IndexFile) (ps : List (Target × Option Admit.Outcome)) :
    List ((Bool × ProfileEntry) × Option Admit.Outcome) :=
  ps.filterMap fun x => (keyEntry key base x.1).map (·, x.2)

/-- R2 (4): ≥ 1 new published entry, each `admitted`. -/
def admittedAll (news : List ((Bool × ProfileEntry) × Option Admit.Outcome)) : Bool :=
  let pubs := news.filter (·.1.1)
  !pubs.isEmpty && pubs.all fun x => x.2.any Admit.Outcome.isAdmitted

/-- R2 (4): a new preview entry with a `preview` outcome (`previewEmpty` never). -/
def draftedAny (news : List ((Bool × ProfileEntry) × Option Admit.Outcome)) : Bool :=
  news.any fun x => !x.1.1 && x.2.any isPreview

/-- R2 (4): the key's end, else none (the no-entry stop). -/
def verdictOf (news : List ((Bool × ProfileEntry) × Option Admit.Outcome)) : Option Class :=
  if admittedAll news then some .admitted else if draftedAny news then some .drafted else none

/-- R2 (5): the first new entry (target order) whose artifact is not `sha512:<sha>` → its growth
stop; none → `v`. -/
def artifactCheck (sha : String) (news : List ((Bool × ProfileEntry) × Option Admit.Outcome))
    (v : Class) : Class :=
  match news.find? (fun x => x.1.2.artifact != "sha512:" ++ sha) with
  | some x => .growth (stopText (artifactText x.1.2.artifact sha))
  | none => v

/-- R2 (3)–(5) over the targets + the outcomes by position. -/
def keyed (key : String) (base : IndexFile) (sha : String) (ts : List Target)
    (rs : List (Admit.Outcome × List String)) : Class :=
  let news := newsOf key base (pair ts rs)
  match verdictOf news with
  | none => .growth (stopText (noEntryText key))
  | some v => artifactCheck sha news v

/-- A refused outcome's line (B8). -/
def refusedOf (r : Admit.Outcome × List String) : Option String :=
  match r.1 with
  | .refused s why _ => some (refusedLine s why)
  | _ => none

/-- R2 (1)–(5): `key` = the attempt's profile id, `sha` = the staged archive's SHA-512 hex. -/
def classify (key : String) (base : IndexFile) (sha : String) : Judged → Class
  | .global (.fail st) => .infra (stopText st.line)
  | .global (.refused ss) => .refused (stopText ((ss.map fun y => refusedLine y.1 y.2).headD ""))
  | .empty => .growth (stopText (noEntryText key))
  | .build st => .infra (stopText st.line)
  | .results c _ rs =>
    match infraLineOf rs with
    | some l => .infra (stopText l)
    | none =>
      match rs.findSome? refusedOf with
      | some l => .refused (stopText l)
      | none => keyed key base sha (targets c.lists) rs

end FvdepCore.Grow.Classify
