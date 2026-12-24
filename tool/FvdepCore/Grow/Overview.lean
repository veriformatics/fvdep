import FvdepCore.Grow.Delta
import FvdepCore.Grow.Next
import FvdepCore.Grow.Refs

/-! `fvdep-grow status` (contract `docs/contracts/U13-growth.md` C4, G4, F2, F3, S1, S3, S5, S6, B1,
B6): read-only — no lock, no network, nothing written. S1's root (absent = `no growth state at
<state>`, nothing created), S4's state, S5's settings, S6's snapshot, the clock (B6), the free
space, the growth repository (G4: absent, else three git reads — `main`, every `attempt/` +
`admitted/` ref, the `admitted/` refs merged into `main`), the listings (F3: `attempts/`, then each
state attempt's `inputs/`, `record/` + `record/files/`), then `judge` (the report: the budget, the
open attempt, the 10 latest ends, G4's verdicts, F3's orphans + damaged records) + its lines. A fact
the report needs that cannot be read = a stop (exit 2, its line on stderr, stdout empty); a damaged
record = the whole report + a stderr line per file, exit 2. -/

namespace FvdepCore.Grow.Overview

open FvdepCore FvdepCore.Grow

/-! ## What the run read -/

/-- G4: the growth repository as read — absent, or `main`'s commit (`none`: no `main`), every
`attempt/` + `admitted/` ref, the `admitted/` refs merged into `main` (none without `main`). -/
inductive Repo where
  | absent
  | read (main : Option String) (refs merged : List Refs.Ref)

/-- F3: a directory as judged — absent (it or a directory on its way), not a directory (it or one
on its way a link or another non-directory), or its entries. -/
inductive Dir where
  | absent
  | notDir
  | entries (es : List DirEntry)

/-- F3: a state attempt's three directories as listed. -/
structure Dirs where
  inputs : Dir
  record : Dir
  files : Dir

/-- What `status` judges beside the state, the settings + the snapshot: the clock reading, the
free bytes, the repository, `attempts/` + each state attempt's directories (state order). -/
structure Seen where
  now : Nat
  free : Nat
  repo : Repo
  attempts : Dir
  dirs : List Dirs

/-! ## The report (kernel: G4's verdicts, F3's orphans + damaged records, the exit) -/

/-- G4: an admitted or drafted end's verdict — its tip an ancestor of `main` (as of `head`); its
`admitted/<n>` at its tip, not merged (its age in seconds); `admitted/<n>` missing or moved. -/
inductive Verdict where
  | merged (head : String)
  | unmerged (age : Nat)
  | lost
  deriving DecidableEq

/-- F3: an orphan — an entry of the directory `dir` (components below the root), or a ref's full
name. -/
inductive Orphan where
  | path (dir : List String) (name : List UInt8)
  | ref (name : List UInt8)
  deriving DecidableEq

/-- F3: why a recorded file is damaged — no such entry (or its directory absent), a directory on
its way a link or not a directory, the entry a link, a directory, another non-regular file, or a
regular file of another size (its size, the recorded one). -/
inductive Cause where
  | missing
  | below
  | link
  | dir
  | other
  | size (actual recorded : Nat)
  deriving DecidableEq

/-- F3: a damaged record — the file (components below the root) + why. -/
structure Damage where
  path : List String
  cause : Cause
  deriving DecidableEq

/-- C4's report. -/
structure Report where
  /-- B1: today's used minutes + `daily_minutes`. -/
  used : Nat
  daily : Nat
  /-- The open attempt (S4 (2): at most one) + whether it is live (before its lease). -/
  opened : Option (Attempt × Bool)
  /-- F2: the open attempt's `attempt/<n>` absent from the repository. -/
  lost : Option Nat
  /-- The 10 latest ended attempts, newest first. -/
  ends : List Attempt
  /-- G4: the repository — absent (`none`), no `main` (`some none`), `main`'s commit. -/
  repo : Option (Option String)
  /-- G4: each admitted or drafted end among `ends` or not merged, newest first. -/
  merges : List (Attempt × Verdict)
  /-- The oldest unmerged end's age (seconds). -/
  oldest : Option Nat
  queue : Nat
  /-- S6: the current snapshot's digest + its document. -/
  snap : Option (String × Snapshot)
  /-- F3: the orphans, in order. -/
  orphans : List Orphan
  /-- F3: the damaged records, in order. -/
  damaged : List Damage
  free : Nat

/-- S4 (2): the open attempt (no end; at most one). -/
def openOf (st : State) : Option Attempt := (st.attempts.filter fun a => a.ended = none).head?

/-- G4: the repository's listings (none when it is absent). -/
def Repo.refs : Repo → List Refs.Ref
  | .absent => []
  | .read _ rs _ => rs

/-- G4: the object a listing names for growth's ref `refs/heads/<k>/<n>` (its first line of that
name). -/
def refAt (rs : List Refs.Ref) (k : Refs.Kind) (n : Nat) : Option (List UInt8) :=
  ((rs.filter fun r => Refs.ours r.name = some (k, n)).head?).map (·.oid)

/-- An end's recorded tip as bytes (its 40 hex). -/
def tipOf (a : Attempt) : Option (List UInt8) :=
  (a.ended.bind (·.tip)).map fun c => (toString c).toList.map fun ch => ch.toNat.toUInt8

/-- An end's time. -/
def endTime (a : Attempt) :
    Nat := match a.ended with
  | some e => e.time
  | none => 0

/-- An end judged by G4: `admitted` or `drafted`. -/
def judged (a : Attempt) : Bool :=
  match a.ended with
  | some e => e.result = .admitted ∨ e.result = .drafted
  | none => false

/-- G4 at `now`: no repository, no recorded tip, or `admitted/<n>` not listed at the tip = lost;
else no `main` = unmerged; the merged listing naming `admitted/<n>` at the tip = merged into
`main`, at another object = lost (moved between the reads), not naming it = unmerged (its age). -/
def verdict (repo : Repo) (now : Nat) (a : Attempt) : Verdict :=
  match repo, tipOf a with
  | .read main refs merged, some t =>
    if refAt refs .admitted a.n = some t then
      match main, refAt merged .admitted a.n with
      | none, _ => .unmerged (now - endTime a)
      | some h, some m => if m = t then .merged h else .lost
      | some _, none => .unmerged (now - endTime a)
    else .lost
  | _, _ => .lost

def Verdict.isMerged : Verdict → Bool
  | .merged _ => true
  | _ => false

/-- The 10 latest ended attempts (state order ascends by `n`), newest first. -/
def latest (st : State) : List Attempt :=
  ((st.attempts.filter fun a => a.ended ≠ none).reverse).take 10

/-- G4's lines: each judged end, newest first, with its verdict — among `latest`, or not merged. -/
def merges (st : State) (s : Seen) : List (Attempt × Verdict) :=
  (((st.attempts.filter judged).reverse.map fun a => (a, verdict s.repo s.now a)).filter fun p =>
    (latest st).any (·.n = p.1.n) || !p.2.isMerged)

/-- The oldest unmerged end's age. -/
def oldest (st : State) (s : Seen) : Option Nat :=
  ((st.attempts.filter judged).filterMap fun a =>
      match verdict s.repo s.now a with
      | .unmerged age => some age
      | _ => none).max?

/-- F3: entries of `d` none of `keep` names, in name byte order. -/
def strays (d : Dir) (keep : List String) : List DirEntry :=
  match d with
  | .entries es =>
    (es.filter fun e => ∀ k ∈ keep, k.toUTF8.data.toList ≠ e.name).mergeSort fun x y =>
      decide (x.name ≤ y.name)
  | _ => []

/-- A stored input's file name. -/
def storedName : Input → Option String
  | .stored _ _ name _ _ => some name
  | .absent .. => none

/-- F3: a state attempt's unnamed files — `inputs/` entries no stored input names, `record/`
entries other than `files` + (while the end records an admission) `admission.txt`, `record/files/`
entries no `files` entry names. -/
def attemptStrays (a : Attempt) (d : Dirs) : List Orphan :=
  (strays d.inputs (a.inputs.filterMap storedName)).map
      (fun e => .path ["attempts", toString a.n, "inputs"] e.name) ++
    (strays d.record
          ("files" :: if (a.ended.bind (·.admission)).isSome then ["admission.txt"] else [])).map
      (fun e => .path ["attempts", toString a.n, "record"] e.name) ++
    (strays d.files (a.files.map (·.name))).map fun e =>
      .path ["attempts", toString a.n, "record", "files"] e.name

/-- F3: the orphans — `attempts/<n>` entries (any kind) with `n` ≥ `next`, ascending; each state
attempt's unnamed files (state order, each directory's in name byte order); refs `attempt/<n>`
with `n` ≥ `next`, then `admitted/<n>` for no attempt `n` ended admitted or drafted, ascending. -/
def orphans (st : State) (s : Seen) : List Orphan :=
  let byN (ps : List (Nat × List UInt8)) : List (Nat × List UInt8) :=
    ps.mergeSort fun x y => decide (x.1 ≤ y.1)
  let ours (k : Refs.Kind) (keep : Nat → Bool) : List (Nat × List UInt8) :=
    s.repo.refs.filterMap fun r =>
      match Refs.ours r.name with
      | some (k', n) => if k' = k ∧ keep n then some (n, r.name) else none
      | none => none
  (match s.attempts with
    | .entries es =>
      (byN
            (es.filterMap fun e =>
              match Refs.decimal e.name with
              | some n => if st.next ≤ n then some (n, e.name) else none
              | none => none)).map
        fun x => .path ["attempts"] x.2
    | _ => []) ++
    ((st.attempts.zip s.dirs).flatMap fun p => attemptStrays p.1 p.2) ++
    (byN (ours .attempt fun n => st.next ≤ n)).map (fun x => .ref x.2) ++
    (byN (ours .admitted fun n => !st.attempts.any fun a => a.n = n ∧ judged a)).map fun x =>
      .ref x.2

/-- F3: a recorded file named `name` of `bytes` bytes in `d` — `none` = a regular file of that
size. -/
def check (d : Dir) (name : String) (bytes : Nat) : Option Cause :=
  match d with
  | .absent => some .missing
  | .notDir => some .below
  | .entries es =>
    match (es.filter fun e => e.name = name.toUTF8.data.toList).head? with
    | none => some .missing
    | some e =>
      match e.kind with
      | .regular => if e.bytes = bytes then none else some (.size e.bytes bytes)
      | .link => some .link
      | .directory => some .dir
      | _ => some .other

/-- F3: one recorded file's damage, at `dir` ++ its name. -/
def damage (dir : List String) (d : Dir) (name : String) (bytes : Nat) : List Damage :=
  match check d name bytes with
  | some c => [⟨dir ++ [name], c⟩]
  | none => []

/-- F3: a state attempt's damaged records — its stored inputs (state order), `admission.txt`
(while its end records an admission), its `files` (state order). -/
def attemptDamage (a : Attempt) (d : Dirs) : List Damage :=
  (a.inputs.flatMap fun
      | .stored _ b name _ _ => damage ["attempts", toString a.n, "inputs"] d.inputs name b
      | .absent .. => []) ++
    (match a.ended.bind (·.admission) with
    | some r => damage ["attempts", toString a.n, "record"] d.record "admission.txt" r.bytes
    | none => []) ++
    a.files.flatMap fun r =>
      damage ["attempts", toString a.n, "record", "files"] d.files r.name r.bytes

/-- C4's report over the state `st`, the settings `cfg`, the snapshot `snap` + what the run read. -/
def judge (cfg : Config) (st : State) (snap : Option Snapshot) (s : Seen) : Report :=
  { used := usedOn (day s.now) st.attempts
    daily := cfg.daily
    opened := (openOf st).map fun a => (a, decide (s.now < a.lease))
    lost :=
      (openOf st).bind fun a =>
        match refAt s.repo.refs .attempt a.n with
        | some _ => none
        | none => some a.n
    ends := latest st
    repo :=
      match s.repo with
      | .absent => none
      | .read main _ _ => some main
    merges := merges st s
    oldest := oldest st s
    queue := st.queue.length
    snap :=
      match st.ranking, snap with
      | some d, some x => some (d, x)
      | _, _ => none
    orphans := orphans st s
    damaged := (st.attempts.zip s.dirs).flatMap fun p => attemptDamage p.1 p.2
    free := s.free }

/-- C4: the exit — 2 while a record is damaged, else 0. -/
def code (r : Report) : UInt32 := if r.damaged.isEmpty then 0 else 2

/-! ## The lines (tested presentation) -/

/-- An age: minutes below 2 hours, hours below 48, then days. -/
def ageText (s : Nat) : String :=
  let unit (k : Nat) (w : String) := s!"{k} {w}" ++ if k == 1 then "" else "s"
  if s < 7200 then unit (s / 60) "minute"
  else if s < 172800 then unit (s / 3600) "hour" else unit (s / 86400) "day"

def openLine (p : Attempt × Bool) : String :=
  if p.2 then s!"attempt {p.1.n} ({p.1.target}) is live until {Library.utcText p.1.lease}"
  else Next.expiredLine p.1

def endLine (a : Attempt) : String :=
  match a.ended with
  | some e =>
    s!"attempt {a.n} ({a.target}) {e.result.text}, started {Library.utcText a.started}, " ++
      s!"charged {e.charged} minutes"
  | none => s!"attempt {a.n} ({a.target}) is open"

def repoLine (root : String) : Option (Option String) → String
  | none => s!"no growth repository at {Base.repo root}"
  | some none => s!"growth repository {Base.repo root} has no main"
  | some (some h) => s!"growth repository {Base.repo root} at main {Base.short h}"

def resultText (a : Attempt) : String := ((a.ended.map (·.result.text)).getD "")

def mergeLine (p : Attempt × Verdict) : String :=
  s!"attempt {p.1.n} ({p.1.target}) " ++
    match p.2 with
    | .merged h =>
      (if resultText p.1 == "drafted" then "merged (preview) into main "
        else "merged into main ") ++
        Base.short h
    | .unmerged age => s!"not merged, admitted {ageText age} ago"
    | .lost => s!"admitted/{p.1.n} is missing or moved"

def snapLine : Option (String × Snapshot) → String
  | some (d, s) =>
    s!"snapshot {Base.short d}: {s.entries.length} ranked, {s.periodStart}..{s.periodEnd}, " ++
      s!"fetched {Library.utcText s.fetched}"
  | none => "no ranking snapshot"

/-- A path below the root, its last component shown (`Delta.shown`). -/
def pathText (root : String) (dir : List String) (name : String) : String :=
  String.intercalate "/" (root :: dir ++ [name])

def orphanLine (root : String) : Orphan → String
  | .path dir name => "orphan " ++ pathText root dir (Delta.shown name)
  | .ref name => "orphan ref " ++ Delta.shown name

def causeText : Cause → String
  | .missing => "does not exist"
  | .below => "lies below a link or a non-directory"
  | .link => "is a link"
  | .dir => "is a directory"
  | .other => "is not a regular file"
  | .size k b => s!"holds {k} bytes, the state records {b}"

def damageLine (root : String) (d : Damage) : String :=
  s!"damaged record: {String.intercalate "/" (root :: d.path)}: {causeText d.cause}"

/-! ### The report as data (interface §6) -/

open FvdepCore.Json (Value)

/-- A free text (U3 D1's `clip`). -/
def textJson (s : String) : Value := .str (FvdepCore.Doc.clip s)

/-- A moment. -/
def utcJson (t : Nat) : Value := .str (Library.utcText t)

/-- The open attempt (`lost` = its missing ref), null without one. -/
def openJson (lost : Option Nat) : Option (Attempt × Bool) → Value
  | none => .null
  | some (a, live) =>
    .obj
      [("cutoff", utcJson a.lease), ("draft", .bool lost.isNone), ("live", .bool live),
        ("minutes", .int a.reserved), ("n", .int a.n), ("started", utcJson a.started),
        ("target", .str a.target)]

/-- An ended attempt. -/
def endJson (a : Attempt) : Option Value :=
  a.ended.map fun e =>
    .obj
      [("charged", .int e.charged), ("ended", utcJson e.time), ("n", .int a.n),
        ("reason", (e.reason.map textJson).getD .null), ("result", .str e.result.text),
        ("started", utcJson a.started), ("target", .str a.target)]

/-- G4's verdict on an admitted attempt. -/
def mergeJson (p : Attempt × Verdict) : Value :=
  let (state, age) : String × Value :=
    match p.2 with
    | .merged _ => ("merged", .null)
    | .unmerged age => ("not_merged", .int age)
    | .lost => ("lost", .null)
  .obj [("n", .int p.1.n), ("state", .str state), ("target", .str p.1.target), ("unmerged_s", age)]

/-- An orphan: its path under the state root, or its ref's name. -/
def orphanJson (root : String) : Orphan → Value
  | .path dir name => textJson (pathText root dir (Delta.shown name))
  | .ref name => textJson (Delta.shown name)

/-- The current ranking snapshot, null without one. -/
def snapJson : Option (String × Snapshot) → Value
  | none => .null
  | some (d, s) =>
    .obj
      [("digest", .str d), ("fetched", utcJson s.fetched), ("from", .str s.periodStart),
        ("ranked", .int s.entries.length), ("to", .str s.periodEnd)]

/-- Interface §6's `fvdep-grow status` result over the state root. -/
def facts (root : String) (r : Report) : List (String × Value) :=
  [("report",
      .obj
        [("budget", .obj [("daily", .int r.daily), ("used", .int r.used)]),
          ("damaged",
            .arr
              (r.damaged.map fun d =>
                .obj
                  [("cause", .str (causeText d.cause)),
                    ("path", textJson (String.intercalate "/" (root :: d.path)))])),
          ("ended", .arr (r.ends.filterMap endJson)), ("free_mib", .int (r.free / mib)),
          ("merges", .arr (r.merges.map mergeJson)),
          ("oldest_unmerged_s", (r.oldest.map fun s => .int s).getD .null),
          ("open", openJson r.lost r.opened), ("orphans", .arr (r.orphans.map (orphanJson root))),
          ("queue", .int r.queue),
          ("repository",
            (r.repo.map fun main => .obj [("main", (main.map .str).getD .null)]).getD .null),
          ("snapshot", snapJson r.snap)]),
    ("state", textJson root)]

/-- C4's lines: the budget, the open attempt, its lost ref, the 10 latest ends, the repository,
G4's verdicts, the oldest unmerged age, the queue, the snapshot, the orphans, the free space;
stderr = the damaged records; the exit = `code`. -/
def render (root : String) (r : Report) : Outcome :=
  let budget :=
    s!"budget {r.used}/{r.daily} minutes today" ++
      match r.opened with
      | some (a, true) => s!" ({a.reserved} reserved by attempt {a.n})"
      | _ => ""
  ⟨[budget] ++ (r.opened.map openLine).toList ++
      (r.lost.map fun n => s!"attempt/{n} is missing").toList ++
      r.ends.map endLine ++
      [repoLine root r.repo] ++
      r.merges.map mergeLine ++
      (r.oldest.map fun s => s!"oldest unmerged {ageText s}").toList ++
      [s!"queue {r.queue} entries", snapLine r.snap] ++
      r.orphans.map (orphanLine root) ++
      [s!"free {r.free / mib} MiB on {root}"],
    r.damaged.map (damageLine root), code r, facts root r⟩

/-! ## The reads -/

/-- G4: `for-each-ref`'s format (one line per ref: its object, SP, its full name). -/
def format : String := "--format=%(objectname) %(refname)"

/-- G4 (b): every `attempt/` + `admitted/` ref. -/
def refsArgs : List String :=
  ["for-each-ref", format, "--end-of-options", "refs/heads/attempt/", "refs/heads/admitted/"]

/-- G4 (c): the `admitted/` refs merged into the commit `h` (`main`). -/
def mergedArgs (h : String) : List String :=
  ["for-each-ref", "--merged=" ++ h, format, "--end-of-options", "refs/heads/admitted/"]

/-- G4: a ref listing's cap (16 MiB). -/
def refsCap : Nat := 16777216

/-- F3: `attempts/`'s cap (2^20 entries) + every other directory's (4,096). -/
def attemptsCap : Nat := 1048576

def dirCap : Nat := 4096

/-- G4: a ref listing's run → its refs (`Refs.read`); another exit or layout = the repository could
not be read. -/
def refsSeen (root : String) (o : GitObs) : Except String (List Refs.Ref) :=
  match Base.ended o with
  | .error why => .error (Base.readText root why)
  | .ok (0, out, _) =>
    match Refs.read out with
    | some rs => .ok rs
    | none => .error (Base.readText root "git printed an unexpected ref listing")
  | .ok (n, _, err) => .error (Base.readText root (Base.exitText n err))

/-- One growth git read of `sub` (`cap` bytes of stdout) → `k` with its observation. -/
def gitRead (root : String) (sub : List String) (cap : Nat) (k : GitObs → Plan Outcome) :
    Plan Outcome :=
  ask (.git (Base.repo root) (Base.args root sub) cap Base.secs) Response.git?
    (.pure (refusal [internalText "git"])) k

/-- G4: the repository — `repo.git` examined (absent = `Repo.absent`; anything else: git decides),
`main`'s commit (no `main` = none), the ref listing, the merged listing (with `main` alone); a read
that fails = its `io` line. -/
def repoRead (root : String) (k : Repo → Plan Outcome) : Plan Outcome :=
  ask (.examine (Base.repo root)) Response.examine?
    (.pure (refusal [internalText "the repository's examination"])) fun
    | .absent => k .absent
    | _ =>
      gitRead root Base.mainArgs Base.mainCap fun o =>
        match Base.mainSeen root o with
        | .error l => .pure (refusal [l])
        | .ok main =>
          gitRead root refsArgs refsCap fun o =>
            match refsSeen root o with
            | .error l => .pure (refusal [l])
            | .ok refs =>
              match main with
              | none => k (.read none refs [])
              | some h =>
                gitRead root (mergedArgs h) refsCap fun o =>
                  match refsSeen root o with
                  | .error l => .pure (refusal [l])
                  | .ok ms => k (.read (some h) refs ms)

def overText (root : String) (rel : List String) (cap : Nat) : String :=
  s!"io: {pathOf root rel} holds more than {cap} entries"

def listText (root : String) (rel : List String) (why : String) : String :=
  s!"io: {pathOf root rel} could not be listed: {why}"

/-- F3: `<root>/<rel>` listed (at most `cap` entries) → `k` with it; more = `io`, a fault = `io`. -/
def listing (root : String) (rel : List String) (cap : Nat) (k : Dir → Plan Outcome) :
    Plan Outcome :=
  ask (.list root rel cap) Response.listed? (.pure (refusal [internalText "a listing"])) fun
    | .absent => k .absent
    | .notDir => k .notDir
    | .entries es => k (.entries es)
    | .over => .pure (refusal [overText root rel cap])
    | .fault why => .pure (refusal [listText root rel why])

/-- F3: attempt `n`'s `inputs/`, `record/` + `record/files/` listed in order, then `k` with
them. -/
def dirsOf (root : String) (n : Nat) (k : Dirs → Plan Outcome) : Plan Outcome :=
  listing root ["attempts", toString n, "inputs"] dirCap fun i =>
    listing root ["attempts", toString n, "record"] dirCap fun r =>
      listing root ["attempts", toString n, "record", "files"] dirCap fun f => k ⟨i, r, f⟩

/-- F3: each attempt's directories listed in order (`dirsOf`; `acc` newest first), then `k` with
them in state order. -/
def dirsGo (root : String) (k : List Dirs → Plan Outcome) : List Attempt → List Dirs → Plan Outcome
  | [], acc => k acc.reverse
  | a :: as, acc => dirsOf root a.n fun d => dirsGo root k as (d :: acc)

/-! ## The plan -/

/-- C4 past S6: the clock (B6), the free space, the repository (G4), the listings (F3), then the
report's lines. -/
def atNow (root : String) (cfg : Config) (st : State) (snap : Option Snapshot) : Plan Outcome :=
  clockThen st .pure fun now =>
    ask (.free root) Response.free? (.pure (refusal [internalText "the free space"])) fun
      | .error why => .pure (refusal [freeText root why])
      | .ok f =>
        repoRead root fun repo =>
          listing root ["attempts"] attemptsCap fun la =>
            dirsGo root (fun ds => .pure (render root (judge cfg st snap ⟨now, f, repo, la, ds⟩)))
              st.attempts []

/-- C4 over the state root: S4's state (absent = the empty state; damaged = `io`), S5's settings,
S6's snapshot, then `atNow`. -/
def run (sha : ByteArray → String) (root : String) : Plan Outcome :=
  withState root .pure fun _ st =>
    withConfig root .pure fun cfg => Next.withSnapshot sha root st (atNow root cfg st)

def absentText (root : String) : String := "no growth state at " ++ root

/-- An absent state root: its line, no report. -/
def absent (root : String) : Outcome :=
  ⟨[absentText root], [], 0, [("report", .null), ("state", textJson root)]⟩

/-- Interface §6: `fvdep-grow status --json` (its default result = a stop's before the report). -/
def asJson (json : Bool) : Option JsonAs :=
  if json then some ⟨.growStatus, [("report", .null), ("state", .null)]⟩ else none

/-- `fvdep-grow status` (C4): S1's root (absent = its line, exit 0, nothing created), `run`, the
writes. -/
def plan (sha : ByteArray → String) (json : Bool := false) : Plan UInt32 :=
  overRoot false (fun root => .pure (absent root)) (run sha) (asJson json)

end FvdepCore.Grow.Overview
