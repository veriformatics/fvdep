import FvdepAudit.Grow.Budget.Spec
import FvdepAudit.Grow.Next.Spec
import FvdepAudit.Grow.Refs.Spec
import FvdepCore.Grow.Overview

/-! `fvdep-grow status` written apart (contract `docs/contracts/U13-growth.md` C4, G4, F2, F3, S1,
S4–S6, B1, B6): a run = S1's root (absent = its one line, exit 0, nothing created), S4's state read,
S5's settings (`ConfigRun`), S6's snapshot (`SnapRun`), the clock (B6), the free space, the
repository (`RepoRun`: absent, else G4's git reads: `main`, the refs, then with `main` the merged
ones), the listings (`ListRun`, `DirsRun`), then the report's lines + its exit (`Reported`). The
report = `reportS`: the budget (B1), the open attempt + its lost ref (F2), the 10 latest ends, G4's
verdicts, the oldest unmerged age, the queue, the snapshot, F3's orphans + damaged records. Shared
with the shipped code: `main`'s reading (`Base.mainSeen`: G2's data tier; its commit line =
`commitLineExact`), the ref listings' reading (`Overview.refsSeen`: `refsSeenExact`, over
`Refs.read`: `refsReadExact`), growth's ref names + attempt directories (`Refs.ours`,
`Refs.decimal`: `refsOursExact`, `refsDecimalExact`), the lines (`render`: tested presentation).
`--json`'s result = `statusS`: every member written apart. -/

namespace FvdepAudit.Grow.Overview.Spec

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Overview
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Next.Spec FvdepAudit.Grow.Budget.Spec
open FvdepAudit.Library.Spec (ascii)
open FvdepAudit.Hash.Spec (utf8)

/-! ## The report (C4, G4, F3) -/

/-- S4 (2): the open attempt (an attempt without an end; at most one). -/
def openS (st : State) : Option Attempt := (st.attempts.filter fun a => a.ended = none).head?

/-- G4: the listings the repository gave (none when it is absent). -/
def refsS : Repo → List Refs.Ref
  | .absent => []
  | .read _ rs _ => rs

/-- G4: the object a listing names for growth's ref `refs/heads/<k>/<n>` (its first line of that
name). -/
def objectS (rs : List Refs.Ref) (k : Refs.Kind) (n : Nat) : Option (List UInt8) :=
  ((rs.filter fun r => Refs.ours r.name = some (k, n)).head?).map (·.oid)

/-- An end's recorded tip as bytes (its 40 hex). -/
def tipS (a : Attempt) : Option (List UInt8) :=
  (a.ended.bind (·.tip)).map fun c => ascii (toString c)

/-- An end's time. -/
def endAtS (a : Attempt) :
    Nat := match a.ended with
  | some e => e.time
  | none => 0

/-- G4: an end `merged` judges — `admitted` or `drafted`. -/
def judgedS (a : Attempt) : Bool :=
  match a.ended with
  | some e => e.result = .admitted ∨ e.result = .drafted
  | none => false

/-- G4's verdict at `now` over the repository's reads: no repository, no recorded tip, or
`admitted/<n>` not listed at the tip = lost (missing or moved); else no `main` = unmerged; the
merged listing naming `admitted/<n>` at the tip = merged into `main`, at another object = lost
(moved between the reads), not naming it = unmerged. An unmerged end's age = `now` − its end's
time. -/
def verdictS (repo : Repo) (now : Nat) (a : Attempt) : Verdict :=
  match repo, tipS a with
  | .read main refs merged, some t =>
    if objectS refs .admitted a.n = some t then
      match main, objectS merged .admitted a.n with
      | none, _ => .unmerged (now - endAtS a)
      | some h, some m => if m = t then .merged h else .lost
      | some _, none => .unmerged (now - endAtS a)
    else .lost
  | _, _ => .lost

/-- A merged verdict. -/
def mergedS : Verdict → Bool
  | .merged _ => true
  | _ => false

/-- C4: the 10 latest ended attempts (state order ascends by `n`: S4), newest first. -/
def endsS (st : State) : List Attempt :=
  ((st.attempts.filter fun a => a.ended ≠ none).reverse).take 10

/-- G4's lines: each judged end, newest first, with its verdict — those among `endsS` + every
other that is not merged. -/
def mergesS (st : State) (s : Seen) : List (Attempt × Verdict) :=
  (((st.attempts.filter judgedS).reverse.map fun a => (a, verdictS s.repo s.now a)).filter fun p =>
    (endsS st).any (·.n = p.1.n) || !mergedS p.2)

/-- C4: the oldest unmerged end's age. -/
def oldestS (st : State) (s : Seen) : Option Nat :=
  ((st.attempts.filter judgedS).filterMap fun a =>
      match verdictS s.repo s.now a with
      | .unmerged age => some age
      | _ => none).max?

/-- F3: a directory's entries none of `keep` names, in name byte order. -/
def straysS (d : Dir) (keep : List String) : List DirEntry :=
  match d with
  | .entries es =>
    (es.filter fun e => ∀ k ∈ keep, utf8 k ≠ e.name).mergeSort fun x y => decide (x.name ≤ y.name)
  | _ => []

/-- S4: the name a stored input's file holds (an absent input holds none). -/
def storedS : Input → Option String
  | .stored _ _ name _ _ => some name
  | .absent .. => none

/-- F3: a state attempt's files no entry names — `inputs/` entries no stored input names,
`record/` entries other than `files` + (while its end records an admission) R4's
`admission.txt`, `record/files/` entries no `files` entry names. -/
def attemptStraysS (a : Attempt) (d : Dirs) : List Orphan :=
  (straysS d.inputs (a.inputs.filterMap storedS)).map
      (fun e => .path ["attempts", toString a.n, "inputs"] e.name) ++
    (straysS d.record
          ("files" :: if (a.ended.bind (·.admission)).isSome then ["admission.txt"] else [])).map
      (fun e => .path ["attempts", toString a.n, "record"] e.name) ++
    (straysS d.files (a.files.map (·.name))).map fun e =>
      .path ["attempts", toString a.n, "record", "files"] e.name

/-- F3's orphans, in order: `attempts/<n>` entries (any kind, `<n>` a canonical decimal) with `n` ≥
`next`, ascending `n`; each state attempt's unnamed files (state order, each directory's in name
byte order); refs `attempt/<n>` with `n` ≥ `next`, ascending, then `admitted/<n>` whose attempt
did not end admitted or drafted, ascending. -/
def orphansS (st : State) (s : Seen) : List Orphan :=
  let byN (ps : List (Nat × List UInt8)) : List (Nat × List UInt8) :=
    ps.mergeSort fun x y => decide (x.1 ≤ y.1)
  let ours (k : Refs.Kind) (keep : Nat → Bool) : List (Nat × List UInt8) :=
    (refsS s.repo).filterMap fun r =>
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
    ((st.attempts.zip s.dirs).flatMap fun p => attemptStraysS p.1 p.2) ++
    (byN (ours .attempt fun n => st.next ≤ n)).map (fun x => .ref x.2) ++
    (byN (ours .admitted fun n => !st.attempts.any fun a => a.n = n ∧ judgedS a)).map fun x =>
      .ref x.2

/-- F3: why the recorded file `name` of `bytes` bytes is damaged in its directory's listing —
`none` = a regular file of that size. -/
def causeS (d : Dir) (name : String) (bytes : Nat) : Option Cause :=
  match d with
  | .absent => some .missing
  | .notDir => some .below
  | .entries es =>
    match (es.filter fun e => e.name = utf8 name).head? with
    | none => some .missing
    | some e =>
      match e.kind with
      | .regular => if e.bytes = bytes then none else some (.size e.bytes bytes)
      | .link => some .link
      | .directory => some .dir
      | _ => some .other

/-- F3: one recorded file's damage, at `dir` ++ its name. -/
def damageS (dir : List String) (d : Dir) (name : String) (bytes : Nat) : List Damage :=
  match causeS d name bytes with
  | some c => [⟨dir ++ [name], c⟩]
  | none => []

/-- F3: a state attempt's damaged records — its stored inputs (state order) in `inputs/`, R4's
`admission.txt` in `record/` (while its end records an admission), its `files` (state order) in
`record/files/`. -/
def attemptDamageS (a : Attempt) (d : Dirs) : List Damage :=
  (a.inputs.flatMap fun
      | .stored _ b name _ _ => damageS ["attempts", toString a.n, "inputs"] d.inputs name b
      | .absent .. => []) ++
    (match a.ended.bind (·.admission) with
    | some r => damageS ["attempts", toString a.n, "record"] d.record "admission.txt" r.bytes
    | none => []) ++
    a.files.flatMap fun r =>
      damageS ["attempts", toString a.n, "record", "files"] d.files r.name r.bytes

/-- C4's report over the state `st`, the settings `cfg`, the snapshot `snap` + what the run read
(`s`): B1's used minutes today, the open attempt (live while before its lease) + its `attempt/<n>`
absent from the repository (F2), the 10 latest ends, the repository, G4's lines, the oldest
unmerged age, the queue's length, the snapshot with its digest, F3's orphans + damaged records,
the free bytes. -/
def reportS (cfg : Config) (st : State) (snap : Option Snapshot) (s : Seen) : Report :=
  { used := usedS (s.now / 86400) st.attempts
    daily := cfg.daily
    opened := (openS st).map fun a => (a, decide (s.now < a.lease))
    lost :=
      (openS st).bind fun a =>
        match objectS (refsS s.repo) .attempt a.n with
        | some _ => none
        | none => some a.n
    ends := endsS st
    repo :=
      match s.repo with
      | .absent => none
      | .read main _ _ => some main
    merges := mergesS st s
    oldest := oldestS st s
    queue := st.queue.length
    snap :=
      match st.ranking, snap with
      | some d, some x => some (d, x)
      | _, _ => none
    orphans := orphansS st s
    damaged := (st.attempts.zip s.dirs).flatMap fun p => attemptDamageS p.1 p.2
    free := s.free }

/-! ## The run -/

/-- G1: one growth git read of `sub` (`cap` bytes of stdout, 60 s) in `<root>/repo.git`, hooks off,
the repository named. -/
def GitS (root : String) (sub : List String) (cap : Nat) (evs : Evs) (P : GitObs → Evs → Prop) :
    Prop :=
  Asked
    (.git (root ++ "/repo.git")
      (["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (root ++ "/repo.git")] ++ sub) cap 60)
    Grow.Response.git evs P

/-- G4 (a): `main`'s commit. -/
def mainSubS : List String :=
  ["rev-parse", "--verify", "--quiet", "--end-of-options", "refs/heads/main^{commit}"]

/-- G4 (b): every `attempt/` + `admitted/` ref, one line each (its object, SP, its name). -/
def refsSubS : List String :=
  ["for-each-ref", "--format=%(objectname) %(refname)", "--end-of-options", "refs/heads/attempt/",
    "refs/heads/admitted/"]

/-- G4 (c): the `admitted/` refs merged into `h`. -/
def mergedSubS (h : String) : List String :=
  ["for-each-ref", "--merged=" ++ h, "--format=%(objectname) %(refname)", "--end-of-options",
    "refs/heads/admitted/"]

/-- G4: `repo.git` examined — absent = no repository; else (git decides) `main`'s commit (at most
64 bytes), the ref listing (at most 16 MiB), then, with `main`, the merged listing (16 MiB); a read
that fails = its `io` line, the run ended. -/
def RepoRun (root : String) (evs : Evs) (res : Outcome) (P : Repo → Evs → Prop) : Prop :=
  Asked (.examine (root ++ "/repo.git")) Grow.Response.examine evs fun k rest =>
    k = .absent ∧ P .absent rest ∨
      k ≠ .absent ∧
        GitS root mainSubS 64 rest fun o rest2 =>
          match Base.mainSeen root o with
          | .error l => rest2 = [] ∧ res = refusal [l]
          | .ok main =>
            GitS root refsSubS 16777216 rest2 fun o rest3 =>
              match refsSeen root o with
              | .error l => rest3 = [] ∧ res = refusal [l]
              | .ok refs =>
                match main with
                | none => P (.read none refs []) rest3
                | some h =>
                  GitS root (mergedSubS h) 16777216 rest3 fun o rest4 =>
                    match refsSeen root o with
                    | .error l => rest4 = [] ∧ res = refusal [l]
                    | .ok ms => P (.read (some h) refs ms) rest4

/-- F3: `<root>/<rel>` listed (at most `cap` entries) — absent, not a directory, or its entries →
`P`; more than `cap` = `io`, a fault = `io`, the run ended. -/
def ListRun (root : String) (rel : List String) (cap : Nat) (evs : Evs) (res : Outcome)
    (P : Dir → Evs → Prop) : Prop :=
  Asked (.list root rel cap) Grow.Response.listed evs fun l rest =>
    match l with
    | .absent => P .absent rest
    | .notDir => P .notDir rest
    | .entries es => P (.entries es) rest
    | .over => rest = [] ∧ res = refusal [overText root rel cap]
    | .fault why => rest = [] ∧ res = refusal [listText root rel why]

/-- F3: each attempt's `inputs/`, `record/` + `record/files/` listed in order (4,096 entries each),
then `P` with them in state order. -/
def DirsRun (root : String) (res : Outcome) : List Attempt → (List Dirs → Evs → Prop) → Evs → Prop
  | [], P, evs => P [] evs
  | a :: as, P, evs =>
    ListRun root ["attempts", toString a.n, "inputs"] 4096 evs res fun i rest =>
      ListRun root ["attempts", toString a.n, "record"] 4096 rest res fun r rest2 =>
        ListRun root ["attempts", toString a.n, "record", "files"] 4096 rest2 res fun f rest3 =>
          DirsRun root res as (fun ds rest4 => P (⟨i, r, f⟩ :: ds) rest4) rest3

/-! ### The report as data (interface §6), written apart -/

/-- A free text (U3 D1's `clip`). -/
def freeS (s : String) : FvdepCore.Json.Value := .str (FvdepCore.Doc.clip s)

/-- A moment: U3's UTC text. -/
def momentS (t : Nat) : FvdepCore.Json.Value := .str (Library.utcText t)

/-- The open attempt `a` (`live` = its lease runs): its number, target, start, cutoff + reserved
minutes; `draft` = its ref is there (`lost` = none). Null without an open attempt. -/
def openValS (lost : Option Nat) : Option (Attempt × Bool) → FvdepCore.Json.Value
  | some (a, live) =>
    .obj
      [("cutoff", momentS a.lease), ("draft", .bool (lost = none)), ("live", .bool live),
        ("minutes", .int a.reserved), ("n", .int a.n), ("started", momentS a.started),
        ("target", .str a.target)]
  | none => .null

/-- An attempt with an end: its number, target, start, end, charged minutes, result word + reason
(null: none). -/
def endValS (a : Attempt) : Option FvdepCore.Json.Value :=
  match a.ended with
  | some e =>
    some
      (.obj
        [("charged", .int e.charged), ("ended", momentS e.time), ("n", .int a.n),
          ("reason",
            match e.reason with
            | some r => freeS r
            | none => .null),
          ("result", .str e.result.text), ("started", momentS a.started),
          ("target", .str a.target)])
  | none => none

/-- G4's verdict word on an admitted attempt + its age in seconds while unmerged (else null). -/
def mergeWordS : Verdict → String × FvdepCore.Json.Value
  | .merged _ => ("merged", .null)
  | .unmerged age => ("not_merged", .int age)
  | .lost => ("lost", .null)

/-- An admitted attempt's verdict. -/
def mergeValS (p : Attempt × Verdict) : FvdepCore.Json.Value :=
  .obj
    [("n", .int p.1.n), ("state", .str (mergeWordS p.2).1), ("target", .str p.1.target),
      ("unmerged_s", (mergeWordS p.2).2)]

/-- F3: an orphan — a path under the state root, or a ref's name. -/
def orphanValS (root : String) : Orphan → FvdepCore.Json.Value
  | .path dir name => freeS (pathText root dir (Delta.shown name))
  | .ref name => freeS (Delta.shown name)

/-- S6: the current ranking snapshot — its digest, fetch time, period + count of packages. Null
without one. -/
def snapValS : Option (String × Snapshot) → FvdepCore.Json.Value
  | some (d, s) =>
    .obj
      [("digest", .str d), ("fetched", momentS s.fetched), ("from", .str s.periodStart),
        ("ranked", .int s.entries.length), ("to", .str s.periodEnd)]
  | none => .null

/-- G4: the growth repository — `main`'s commit (null: no `main`). Null without a repository. -/
def repoValS : Option (Option String) → FvdepCore.Json.Value
  | some (some h) => .obj [("main", .str h)]
  | some none => .obj [("main", .null)]
  | none => .null

/-- Interface §6's `fvdep-grow status` result: every part of the report under its member, the state
root beside it. -/
def statusS (root : String) (r : Report) : List (String × FvdepCore.Json.Value) :=
  [("report",
      .obj
        [("budget", .obj [("daily", .int r.daily), ("used", .int r.used)]),
          ("damaged",
            .arr
              (r.damaged.map fun d =>
                .obj
                  [("cause", .str (causeText d.cause)),
                    ("path", freeS (String.intercalate "/" (root :: d.path)))])),
          ("ended", .arr (r.ends.filterMap endValS)), ("free_mib", .int (r.free / 1048576)),
          ("merges", .arr (r.merges.map mergeValS)),
          ("oldest_unmerged_s",
            match r.oldest with
            | some s => .int s
            | none => .null),
          ("open", openValS r.lost r.opened), ("orphans", .arr (r.orphans.map (orphanValS root))),
          ("queue", .int r.queue), ("repository", repoValS r.repo), ("snapshot", snapValS r.snap)]),
    ("state", freeS root)]

/-- S1 + interface §6: an absent root's one line; its result = no report, the root. -/
def absentS (root : String) : Outcome :=
  ⟨["no growth state at " ++ root], [], 0, [("report", .null), ("state", freeS root)]⟩

/-- Interface §6: `--json` = the `fvdep-grow status` envelope; a stop before the report = neither a
report nor a root. -/
def statusAsS (json : Bool) : Option JsonAs :=
  if json then some ⟨.growStatus, [("report", .null), ("state", .null)]⟩ else none

/-- C4: the report's lines (`render`: tested presentation), its exit — 2 while a record is
damaged, else 0 — + its typed result (`statusS`). -/
def Reported (root : String) (r : Report) (res : Outcome) : Prop :=
  res.out = (render root r).out ∧
    res.err = (render root r).err ∧
    (res.code = if r.damaged = [] then 0 else 2) ∧ res.facts = statusS root r

/-- C4 past S6: the clock (B6: `clockStop`), the free space (unread = `io`), the repository, the
listings (`attempts/` at most 2^20 entries, then each state attempt's), then the shipped report
`judge` (claimed apart against `reportS`: `growStatusReport`), its lines + exit. -/
def AtRun (root : String) (cfg : Config) (st : State) (snap : Option Snapshot) (evs : Evs)
    (res : Outcome) : Prop :=
  Asked .now Grow.Response.now evs fun now rest =>
    match clockStop st now with
    | some m => rest = [] ∧ res = refusal [m]
    | none =>
      Asked (.free root) Grow.Response.free rest fun fr rest2 =>
        match fr with
        | .error why => rest2 = [] ∧ res = refusal [freeText root why]
        | .ok f =>
          RepoRun root rest2 res fun repo rest3 =>
            ListRun root ["attempts"] 1048576 rest3 res fun la rest4 =>
              DirsRun root res st.attempts
                (fun ds rest5 =>
                  rest5 = [] ∧
                    Reported root (FvdepCore.Grow.Overview.judge cfg st snap ⟨now, f, repo, la, ds⟩)
                      res)
                rest4

/-- C4 over the root: `state.json` read once (S4: damaged = `io`; absent = the empty state), S5's
settings (a refusal ends the run), S6's snapshot, then `AtRun`. -/
def ReportRun (sha : ByteArray → String) (root : String) (evs : Evs) (res : Outcome) : Prop :=
  ∃ o rest,
    evs = (.file root "state.json" stateCap, .file o) :: rest ∧
      match readState o with
      | .damaged why => rest = [] ∧ res = refusal [damagedText root why]
      | .absent =>
        ConfigRun root rest (fun o' rest2 => rest2 = [] ∧ res = o') fun cfg rest2 =>
          SnapRun sha root State.empty rest2 res fun snap rest3 =>
            AtRun root cfg State.empty snap rest3 res
      | .valid st =>
        ConfigRun root rest (fun o' rest2 => rest2 = [] ∧ res = o') fun cfg rest2 =>
          SnapRun sha root st rest2 res fun snap rest3 => AtRun root cfg st snap rest3 res

/-- A complete run of `status`: S1's root (read-only: an absent root = `no growth state at
<state>`, exit 0, nothing created), then `ReportRun`, then the writes (`json`: interface §6's
envelope). -/
def StatusRun (json : Bool) (sha : ByteArray → String) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun false evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o,
          evs₂ = evs₃ ++ evs₄ ∧ ReportRun sha root evs₃ o ∧ EmittedAs (statusAsS json) o evs₄ code
      | .absent root => EmittedAs (statusAsS json) (absentS root) evs₂ code
      | .stop o => EmittedAs (statusAsS json) o evs₂ code

/-- G1 + G4: a git read of `status` — the repository `<root>/repo.git` named by G1's options first,
then one of G4's three reads: `main`'s commit (at most 64 bytes), the ref listing or the merged
listing (at most 16 MiB each); 60 s each. -/
def StatusGitS (e : FvdepCore.Eff) : Prop :=
  ∃ root sub cap,
    e =
        .grow
          (.git (root ++ "/repo.git")
            (["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (root ++ "/repo.git")] ++ sub) cap
            60) ∧
      (sub = mainSubS ∧ cap = 64 ∨
        sub = refsSubS ∧ cap = 16777216 ∨ (∃ h, sub = mergedSubS h) ∧ cap = 16777216)

/-- The effects a `status` run may issue — read-only: no lock, root creation, state write,
publish, sweep, staging, request or monotonic clock. The setting, an `lstat` (the root,
`repo.git`), `state.json`'s, the settings' + a snapshot's reads under a root, the clock, the free
space, G4's git reads (`StatusGitS`), F3's listings under a root (`attempts/` at most 2^20 entries;
an attempt's `inputs/`, `record/` or `record/files/` at most 4,096), an output. -/
def StatusAllowed (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    (∃ r, e = .file r "config.toml" configCap) ∨
    (∃ r d, e = .file (r ++ "/rankings") (d ++ ".json") rankingCap) ∨
    e = .grow .now ∨
    (∃ r, e = .grow (.free r)) ∨
    StatusGitS e ∨
    (∃ r, e = .grow (.list r ["attempts"] 1048576)) ∨
    (∃ r n,
      e = .grow (.list r ["attempts", n, "inputs"] 4096) ∨
        e = .grow (.list r ["attempts", n, "record"] 4096) ∨
        e = .grow (.list r ["attempts", n, "record", "files"] 4096)) ∨
    (∃ s, e = .out s) ∨ (∃ s, e = .err s) ∨ ∃ b, e = .outBytes b

end FvdepAudit.Grow.Overview.Spec
