import FvdepCore.Grow.Classify
import FvdepCore.Grow.Finish

/-! `fvdep-grow admit <n>` (contract `docs/contracts/U13-growth.md` A5, A10, R2–R4, G1–G3, S3, F1,
F3): S1's root (created when absent); the preflight — S4's state (damaged = `io`; absent = the empty
state), S5's settings, the clock (B6), attempt `n` past A4's fence at that reading —; the admit lock
`attempts/<n>/.admit.lock` (S3: held elsewhere = `busy`), released on every path once held; attempt
`n`'s leftover admission directories' removal issued under it; R0 = the draft's commit; the
attempt's base an ancestor of R0; G3's delta (a refused path = R2's growth stop: the commit at once,
no admission run); the base's `index.json` (G2's reads at the base); the stored inputs re-hashed
(I3); F3's listings; R3's intake; F1's floor; R0 cloned into `admit/<n>-<unique>/tree`; the
admission (A10's bridge under `fvdep admit`'s own arguments, its cache `<state>/cache`), its stderr
lines written at once; the clone removed; R2; then A2's commit deciding `decide` (A4 again at the
commit's clock reading): a stop = its `stops` entry + the state alone, an end = F3's removals,
`record/admission.txt` (R4), R3's copies, `admitted/<n>` = R0 (`admitted`, `drafted`), the state. A
written state exits with the class's code (C2). -/

namespace FvdepCore.Grow.Judging

open FvdepCore FvdepCore.Grow
open FvdepCore.Ids (Commit)
open FvdepCore.Index (IndexFile)
open FvdepCore.Grow.Classify (Class)

/-! ## Names, argv + texts -/

/-- S3 + A5: attempt `n`'s admit lock below the root. -/
def lockRel (n : Nat) : List String := ["attempts", toString n, ".admit.lock"]

/-- A5: attempt `n`'s stored inputs below the root. -/
def inputsRel (n : Nat) : List String := ["attempts", toString n, "inputs"]

/-- R4: attempt `n`'s record below the root. -/
def recordRel (n : Nat) : List String := ["attempts", toString n, "record"]

/-- G1: attempt `n`'s draft. -/
def draftRef (n : Nat) : String := "refs/heads/attempt/" ++ toString n

/-- G1 + A5: attempt `n`'s judged tip. -/
def admittedRef (n : Nat) : String := "refs/heads/admitted/" ++ toString n

/-- R0: the draft's commit (G2's `rev-parse` form). -/
def tipArgs (n : Nat) : List String :=
  ["rev-parse", "--verify", "--quiet", "--end-of-options", draftRef n ++ "^{commit}"]

/-- A5: the base an ancestor of R0. -/
def ancestryArgs (base tip : String) : List String := ["merge-base", "--is-ancestor", base, tip]

/-- G3: the delta from the base to R0. -/
def deltaArgs (base tip : String) : List String :=
  ["diff-tree", "-r", "-z", "--no-renames", "--ignore-submodules=none", "--raw", base, tip]

/-- G3: the delta's stdout cap (16 MiB): past it = a stop, never a cut read. -/
def deltaCap : Nat := 16777216

/-- A5: an admission directory below the root. -/
def admitDir (root u : String) : String := root ++ "/admit/" ++ u

/-- G2: the clone's work tree in the admission directory `dir`. -/
def treeOf (dir : String) : String := dir ++ "/tree"

/-- G2: R0's clone source = the growth repository (no checkout, no hardlinks: a later push into
the repository changes nothing the clone holds). No `--git-dir`: `clone` would take it as the new
repository's. -/
def cloneArgs (root dir : String) : List String :=
  ["-c", "core.hooksPath=/dev/null", "clone", "--quiet", "--no-checkout", "--no-hardlinks", "--",
    Base.repo root, treeOf dir]

/-- G2: R0 checked out in the clone, detached (its repository named: no discovery). -/
def checkoutArgs (dir tip : String) : List String :=
  ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ treeOf dir ++ "/.git",
    "--work-tree=" ++ treeOf dir, "checkout", "--quiet", "--detach", tip]

/-- G2: the clone's + the checkout's time (seconds). -/
def cloneSecs : Nat := 600

/-- A5: the admission's cache (`FVDEP_CACHE` for its effects). -/
def cacheOf (root : String) : String := root ++ "/cache"

def noDraftText (n : Nat) : String :=
  s!"the growth repository has no attempt/{n}: push the draft first"

def notDescendText (n : Nat) (tip base : String) : String :=
  s!"attempt/{n} {Base.short tip} does not descend from the attempt's base {Base.short base}"

def deltaText : String := "git printed an unexpected delta"

def admitDirText (root why : String) : String :=
  s!"io: a directory in {root}/admit could not be created: {why}"

def cloneText (why : String) : String := s!"io: the draft could not be cloned: {why}"

def cacheText (root why : String) : String :=
  s!"io: the admission's cache {cacheOf root} could not be set: {why}"

/-- S7 + A5: the 65th `stops` entry. -/
def stopsText (n : Nat) : String := s!"io: attempt {n} holds 64 stops: finish it"

def noInputText (n : Nat) (name : String) : String :=
  s!"io: attempt {n} holds no stored inputs/{name}"

/-- A5 + I3: a stored input whose bytes are not those `start` recorded. -/
def changedText (name : String) : String := s!"io: inputs/{name} changed since start"

/-- A5: a stored input's read that gave no bytes — gone, another kind or past its cap = changed
since start; a fault = its reason. -/
def inputReadText (root : String) (n : Nat) (name : String) : FvdepCore.Project.FileObs → String
  | .fault why => s!"io: {Overview.pathOf root (inputsRel n ++ [name])} could not be read: {why}"
  | _ => changedText name

/-- A5's last stdout line (`key` = the attempt's target). -/
def endLine (n : Nat) (key : String) : Class → String
  | .growth t => s!"ATTEMPT {n} {key} not admitted: {t}"
  | .infra t => s!"ATTEMPT {n} {key} not admitted: {t}"
  | .refused r => s!"ATTEMPT {n} {key} refused: {r}"
  | .admitted => s!"ATTEMPT {n} {key} admitted"
  | .drafted => s!"ATTEMPT {n} {key} drafted"

/-- C2: the exit once the commit wrote the state — 0 admitted or drafted, 1 refused or a growth
stop, 2 an infrastructure stop. -/
def exitOf : Class → UInt32
  | .growth _ => 1
  | .infra _ => 2
  | .refused _ => 1
  | .admitted => 0
  | .drafted => 0

/-- C2 after the commit: a written state (no stderr line: every refusal of `commitOn` holds one;
`decide` never keeps) exits with the class's code; a refusal keeps its own. -/
def exitAs (c : Class) (o : Outcome) : Outcome :=
  if o.err.isEmpty then { o with code := exitOf c } else o

/-- R4: `record/admission.txt` = the admission's stdout lines, `--- stderr`, its stderr lines, as
`fvdep admit` prints them (interface §1's line rule). -/
def recordOf (out err : List String) : ByteArray :=
  (Index.Command.lines (out ++ ["--- stderr"] ++ err)).toUTF8

/-! ## The commit (A2, A4, A5, R2, R3, F3) -/

/-- R2's stop: its kind + its line; none = an end. -/
def stopOf : Class → Option (StopKind × String)
  | .growth t => some (.growth, t)
  | .infra t => some (.infrastructure, t)
  | _ => none

/-- R1's end of the class with the tip + the record (a stop = none). -/
def closingOf (tip : Commit) (r : Rec) : Class → Option Closing
  | .admitted => some (.admitted tip r)
  | .drafted => some (.drafted tip r)
  | .refused why => some (.refused tip r why)
  | _ => none

/-- G1 + A5: the refs an end writes — `admitted/<n>` = R0 for `admitted` + `drafted`. -/
def refsOf (n : Nat) (tip : Commit) : Class → List RefOp
  | .admitted => [.create (admittedRef n) (toString tip)]
  | .drafted => [.create (admittedRef n) (toString tip)]
  | _ => []

/-- At the commit (the re-read state `st`, B6's reading `now`): A4's fence; a stop = its entry
(`step`'s `.stop`: S7's 64) + the state alone; an end = R3's comparison with the re-read
attempt's recorded files, `step`'s `.close` (the record `⟨size, admission.txt, rh⟩`, the new
files), then the attempt's unnamed files removed (judged against the next state's attempt),
`record/` ensured, `admission.txt` put, the new copies, the refs — stdout = the admission's lines
`out`, then A5's line. -/
def decide (cfg : Config) (n : Nat) (tip : Commit) (c : Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Overview.Dirs) (st : State)
    (now : Nat) : Choice :=
  match fence false st.attempts n now with
  | .error s => .stop [fenceText n s] 2
  | .ok a =>
    match stopOf c with
    | some (k, t) =>
      match step cfg st now (.stop n k t tip) with
      | .error (.fenced _ s) => .stop [fenceText n s] 2
      | .error (.stops _) => .stop [stopsText n] 2
      | .error _ => .stop [internalText "the stop"] 2
      | .ok next => .write next [] [] (out ++ [endLine n a.target c])
    | none =>
      match closingOf tip ⟨record.size, Drop.reserved, rh⟩ c with
      | none => .stop [internalText "the class"] 2
      | some cl =>
        match Drop.fresh a.files items with
        | .error l => .stop [l] 2
        | .ok new =>
          match step cfg st now (.close n cl (Drop.recs new)) with
          | .error (.fenced _ s) => .stop [fenceText n s] 2
          | .error (.files _) => .stop [Finish.filesText n] 2
          | .error _ => .stop [internalText "the change"] 2
          | .ok next =>
            match next.attempts.find? (·.n == n) with
            | some a' =>
              .write next
                (Download.removals a' d ++
                  [.mkdir (recordRel n), .put (recordRel n) Drop.reserved record] ++
                  Drop.copies n new)
                (refsOf n tip c) (out ++ [endLine n a.target c])
            | none => .stop [internalText "the attempt"] 2

/-- A2's commit over the class `c` (every read its premise; F1's floor there) deciding `decide`,
then C2's exit for a written state (`exitAs`). -/
def committed (root : String) (cfg : Config) (n : Nat) (tip : Commit) (c : Class)
    (out : List String) (record : ByteArray) (rh : String) (items : List Drop.Item)
    (d : Overview.Dirs) : Plan Outcome :=
  (commitOn root ⟨some cfg.minFree, true⟩ (fun _ => true)
        (.pure (refusal [internalText "the state's read"]))
        (decide cfg n tip c out record rh items d)).bind
    fun o => .pure (exitAs c o)

/-! ## The plan -/

/-- C5: lines on stderr as they come (none = no write), then `k`. -/
def progress (ls : List String) (k : Plan Outcome) : Plan Outcome :=
  if ls.isEmpty then k else .step (.err (Index.Command.lines ls)) fun _ => k

/-- One growth git run of the whole argv `argv` (G1's environment) → `k` with its observation;
another kind = `other`. -/
def gitRun (root : String) (argv : List String) (cap secs : Nat) (other : Plan Outcome)
    (k : GitObs → Plan Outcome) : Plan Outcome :=
  ask (.git (Base.repo root) argv cap secs) Response.git? other k

/-- A git run that ended by itself with exit 0; else why (git's first stderr line, else its
exit). -/
def gitDone (o : GitObs) : Except String Unit :=
  match Base.ended o with
  | .error why => .error why
  | .ok (0, _, _) => .ok ()
  | .ok (k, _, err) => .error (Base.exitText k err)

/-- R0 (G2's `rev-parse` reading: exit 1 with nothing printed = no draft). -/
def tipOf (root : String) (n : Nat) (o : GitObs) : Except String Commit :=
  match Base.mainSeen root o with
  | .ok (some c) =>
    match Commit.parse c with
    | some x => .ok x
    | none => .error (Base.readText root "git printed no commit")
  | .ok none => .error (noDraftText n)
  | .error l => .error l

/-- A5: the base an ancestor of R0 — exit 0 = yes; exit 1 with nothing printed = no; else the
repository could not be read. -/
def descends (root : String) (n : Nat) (base tip : String) (o : GitObs) : Except String Unit :=
  match Base.ended o with
  | .error why => .error (Base.readText root why)
  | .ok (0, _, _) => .ok ()
  | .ok (1, out, err) =>
    if out.isEmpty && err.isEmpty then .error (notDescendText n tip base)
    else .error (Base.readText root (Base.exitText 1 err))
  | .ok (k, _, err) => .error (Base.readText root (Base.exitText k err))

/-- G3: the delta's run → the first refused path (`none` = every record allowed); a run that did
not end by itself (its cap included), another exit or other bytes = the repository could not be
read. -/
def deltaOf (root : String) (o : GitObs) : Except String (Option (List UInt8)) :=
  match Base.ended o with
  | .error why => .error (Base.readText root why)
  | .ok (0, out, _) =>
    match Delta.read out with
    | some rs => .ok (Delta.first rs)
    | none => .error (Base.readText root deltaText)
  | .ok (k, _, err) => .error (Base.readText root (Base.exitText k err))

/-- A5: the attempt's stored input `name`'s SHA-256 (hex); none = not stored. -/
def storedSha (a : Attempt) (name : String) : Option String :=
  a.inputs.findSome? fun
    | .stored _ _ x h _ => if x == name then some h else none
    | .absent .. => none

/-- A5: a stored input read (U5 S1's read, at most `cap` bytes) → `k` with its bytes, which hash
to the recorded SHA-256 (else changed since start). -/
def readInput (sha : ByteArray → String) (root : String) (n : Nat) (a : Attempt) (name : String)
    (cap : Nat) (k : ByteArray → Plan Outcome) : Plan Outcome :=
  match storedSha a name with
  | none => .pure (refusal [noInputText n name])
  | some h =>
    .step (.file (Overview.pathOf root (inputsRel n)) name cap) fun
      | .file (.bytes b) => if sha b == h then k b else .pure (refusal [changedText name])
      | .file o => .pure (refusal [inputReadText root n name o])
      | _ => .pure (refusal [internalText "an input's read"])

/-- I2: a registry document's `dist.integrity` (one canonical `sha512` token) → its hex. -/
def integrityOf (b : ByteArray) : Option String :=
  match FvdepCore.Json.decodeLoose b with
  | .ok (.obj ms) =>
    match Registry.obj ms "dist" "" with
    | .ok ds =>
      match Registry.str ds "integrity" "" with
      | .ok i => (Registry.sha512Of i).toOption
      | .error _ => none
    | .error _ => none
  | _ => none

/-- A5 + I3: `inputs/registry.json` + `inputs/package.tgz` re-hashed — each its recorded SHA-256,
the archive's SHA-512 = the document's `dist.integrity` — → `k` with that SHA-512 (hex). -/
def rehash (sha sha512 : ByteArray → String) (root : String) (n : Nat) (a : Attempt)
    (k : String → Plan Outcome) : Plan Outcome :=
  readInput sha root n a "registry.json" Registry.cap fun r =>
    match integrityOf r with
    | none => .pure (refusal [changedText "registry.json"])
    | some want =>
      readInput sha root n a "package.tgz" Start.archiveCap fun t =>
        if sha512 t == want then k want else .pure (refusal [changedText "package.tgz"])

/-- A10: `fvdep admit <tree> --base <base>` up to its writes, under `fvdep admit`'s own arguments
(`FvdepCore.Cli`'s route: the default limits, the verification profile). -/
def judgeOf (sha : ByteArray → String) (tree base : String) : Plan Admission.Judged :=
  Admission.judge sha {} FvdepCore.Judge.verification tree (some base)

/-- A5 past the admission (its result `j`): its stderr lines written at once, the clone removed,
R2 over the base's index + the archive's SHA-512 hex, then `committed` (the record's SHA-256). -/
def judged (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item) (d : Overview.Dirs)
    (dir : String) (j : Admission.Judged) : Plan Outcome :=
  progress j.text.2.1 <|
    Start.unstageThen dir <|
    committed root cfg n tip (Classify.classify a.target idx hex j) j.text.1
      (recordOf j.text.1 j.text.2.1) (sha (recordOf j.text.1 j.text.2.1)) items d

/-- G2 in the admission directory `dir`: R0's clone + its checkout (a failure = `io`, the
directory removed), the admission's cache (a fault = the same), the admission (A10), then
`judged`. -/
def cloned (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item) (d : Overview.Dirs)
    (dir : String) : Plan Outcome :=
  let gone := Start.unstageThen dir (.pure (refusal [internalText "git"]))
  gitRun root (cloneArgs root dir) updateCap cloneSecs gone fun o =>
    match gitDone o with
    | .error why => Start.unstageThen dir (.pure (refusal [cloneText why]))
    | .ok () =>
      gitRun root (checkoutArgs dir (toString tip)) updateCap cloneSecs gone fun o =>
        match gitDone o with
        | .error why => Start.unstageThen dir (.pure (refusal [cloneText why]))
        | .ok () =>
          ask (.admitCache (cacheOf root)) Response.written?
            (Start.unstageThen dir (.pure (refusal [internalText "the admission's cache"]))) fun
            | .ok () =>
              (judgeOf sha (treeOf dir) (toString a.base)).bind
                (judged sha root cfg n a tip idx hex items d dir)
            | .error why => Start.unstageThen dir (.pure (refusal [cacheText root why]))

/-- A5 past F1: the admission directory's answer (a fault = `io`; a name that is not plain =
internal), then `cloned`. -/
def staged (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item) (d : Overview.Dirs) :
    Except String String → Plan Outcome
  | .error why => .pure (refusal [admitDirText root why])
  | .ok u =>
    if Rank.plainName u then cloned sha root cfg n a tip idx hex items d (admitDir root u)
    else .pure (refusal [internalText "the admission directory"])

/-- A5 past the re-hash: F3's listings, R3's intake, F1's floor, one admission directory, then
`staged`. -/
def prepared (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) (idx : IndexFile) (hex : String) : Plan Outcome :=
  Overview.dirsOf root n fun d =>
    Drop.intake sha root n fun items =>
      floorThen root cfg.minFree .pure <|
        ask (.admitDir root n) Response.staged?
          (.pure (refusal [internalText "the admission directory"]))
          (staged sha root cfg n a tip idx hex items d)

/-- A5 past G3: the base's `index.json` (G2's reads at the attempt's base), the re-hash, then
`prepared`. -/
def checked (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) : Plan Outcome :=
  (Base.indexAt root "base" (toString a.base) fun _ i => i).bind fun
    | .error o => .pure o
    | .ok idx => rehash sha sha512 root n a (prepared sha root cfg n a tip idx)

/-- The listings a commit with no end reads none of. -/
def noDirs : Overview.Dirs := ⟨.absent, .absent, .absent⟩

/-- A5 under the admit lock: attempt `n`'s leftover admission directories' removal issued, R0, the
base an ancestor of R0, G3 (a refused path = R2's growth stop: the commit at once), then `checked`.
-/
def held (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt) :
    Plan Outcome :=
  let other := .pure (refusal [internalText "git"])
  .step (.grow (.reclaim root n)) fun _ =>
    gitRun root (Base.args root (tipArgs n)) Base.mainCap Base.secs other fun o =>
      match tipOf root n o with
      | .error l => .pure (refusal [l])
      | .ok tip =>
        gitRun root (Base.args root (ancestryArgs (toString a.base) (toString tip))) updateCap
          Base.secs other fun o =>
          match descends root n (toString a.base) (toString tip) o with
          | .error l => .pure (refusal [l])
          | .ok () =>
            gitRun root (Base.args root (deltaArgs (toString a.base) (toString tip))) deltaCap
              Base.secs other fun o =>
              match deltaOf root o with
              | .error l => .pure (refusal [l])
              | .ok (some p) =>
                committed root cfg n tip (.growth (Classify.stopText (Delta.text p))) []
                  ByteArray.empty "" [] noDirs
              | .ok none => checked sha sha512 root cfg n a tip

/-- S3 + A5: attempt `n`'s admit lock (held elsewhere = `busy`; a fault = its line), `held`
under it, the lock released on every path once held. -/
def locked (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) : Plan Outcome :=
  ask (.lock (Overview.pathOf root (lockRel n))) Response.lock?
    (.pure (refusal [internalText "the admit lock"])) fun
    | .busy => .pure (refusal [busyText (Overview.pathOf root (lockRel n))])
    | .fault why => .pure (refusal [lockText (Overview.pathOf root (lockRel n)) why])
    | .held =>
      (held sha sha512 root cfg n a).bind fun o =>
        .step (.grow (.unlock (Overview.pathOf root (lockRel n)))) fun _ => .pure o

/-- The preflight over the state `st`: S5's settings, the clock (B6), A4's fence at its reading (a
refusal = its line), then `locked`. -/
def fromState (sha sha512 : ByteArray → String) (root : String) (n : Nat) (st : State) :
    Plan Outcome :=
  withConfig root .pure fun cfg =>
    ask .now Response.now? (.pure (refusal [internalText "the clock"])) fun now =>
      match clockStop st now with
      | some m => .pure (refusal [m])
      | none =>
        match fence false st.attempts n now with
        | .error s => .pure (refusal [fenceText n s])
        | .ok a => locked sha sha512 root cfg n a

/-- Over the state root: S4's state (damaged = `io`; absent = the empty state), then
`fromState`. -/
def run (sha sha512 : ByteArray → String) (root : String) (n : Nat) : Plan Outcome :=
  .step (.file root "state.json" stateCap) fun
    | .file o =>
      match readState o with
      | .damaged why => .pure (refusal [damagedText root why])
      | .absent => fromState sha sha512 root n State.empty
      | .valid st => fromState sha sha512 root n st
    | _ => .pure (refusal [internalText "the state's read"])

/-- `fvdep-grow admit <n>` (A5): S1's root (created when absent), `run`, the writes. -/
def plan (sha sha512 : ByteArray → String) (n : Nat) : Plan UInt32 :=
  (rooted true).bind fun
    | .dir root => (run sha sha512 root n).bind emit
    | .absent _ => emit (refusal [internalText "the root"])
    | .stop o => emit o

end FvdepCore.Grow.Judging
