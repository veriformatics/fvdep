import FvdepCore.Grow.Next
import FvdepCore.Grow.Source

/-! `fvdep-grow start` (contract `docs/contracts/U13-growth.md` A2, A3, B2, B6, E5, E6, F1–F3, G1,
G2, I2, I3, I7): S1's root (created when absent), then at most two rounds. A round: S4's state (its
read = the round's premise; damaged = `io`), `next` = 2^31 = exhausted, S5's settings, S6's
snapshot, the clock (B6), E5's selection from the command's earlier answers — a live open attempt =
`busy`, B2's stop or an empty queue + snapshot = `NOTHING TO DO` —, then G2's base (`main`'s commit
+ its index), F1's floor, one staging directory holding each new registry answer (I5) + the pick's
archives (I3: the package, its SHA-512 checked against the registry's token; the source, or why it
is absent), the staging removed, then A2's commit (`commitOn`): the re-read state the same read as
the premise, else the second round over fresh reads from the first one's answers (E2's limit counts
them), whose own change = `busy`; under the lock `step`'s checks, the leftover `attempts/<n>/`
removed, the attempt's directories + stored inputs, its ref at the base, the state. Every time the
new attempt records = the commit's clock reading. -/

namespace FvdepCore.Grow.Start

open FvdepCore FvdepCore.Grow FvdepCore.Ids FvdepCore.Index

/-! ## The archives (I3, I7) -/

/-- I3: an archive's cap (256 MiB). -/
def archiveCap : Nat := 268435456

/-- I7: an archive's time (seconds). -/
def archiveSecs : Nat := 300

/-- I3: an archive request accepts HTTP 200 alone. -/
def archiveAccepts : List Nat := [200]

/-- I3 + I7: one archive request in the staging `dir` — curl (200), the answer's read (at most 256
MiB) → its bytes, else the cause. -/
def archive (dir url : String) : Plan (Except String ByteArray) :=
  ask (.http url archiveCap archiveSecs dir) Response.http? (.pure (.error (internalText "curl")))
    fun o =>
    match Rank.statusCause archiveAccepts o with
    | .error c => .pure (.error c)
    | .ok _ =>
      .step (.file dir Rank.answerName archiveCap) fun
        | .file fo => .pure (Rank.bodyCause archiveCap fo)
        | _ => .pure (.error (internalText "the answer's read"))

/-- One staged input: its name, its URL, its bytes + their SHA-256 (hex). -/
structure Got where
  name : String
  url : String
  bytes : ByteArray
  sha : String

/-- What `start` stages for its pick (I2 + I3): the registry document, the package archive, the
source archive or why it is absent (+ the URL tried, if any). -/
structure Staged where
  reg : Got
  pkg : Got
  src : Except (String × Option String) Got

/-- S4 `<input>` of a stored input at `now`. -/
def Got.input (g : Got) (now : Nat) : Input := .stored now g.bytes.size g.name g.sha g.url

/-- A3: the attempt's inputs at the commit's clock reading `now`, in I's order. -/
def Staged.inputs (s : Staged) (now : Nat) : List Input :=
  [s.reg.input now, s.pkg.input now] ++
    match s.src with
    | .ok g => [g.input now]
    | .error (why, u) => [.absent why now "source.tar.gz" u]

/-- A3: the stored inputs' files. -/
def Staged.files (s : Staged) : List Got :=
  [s.reg, s.pkg] ++
    match s.src with
    | .ok g => [g]
    | .error _ => []

def originText : String := "dist.tarball is not under " ++ Registry.origin

def integrityText : String := "integrity mismatch"

/-- I3 in the staging `dir` for the pick's request `r` + document `doc`: the package archive
(`dist.tarball`, checked again under the registry's origin) whose SHA-512 (`sha512`: hex) equals the
registry token's digest, then the source archive (`Source.urlOf`; a failed fetch or no URL = an
absent source naming why, never a stop); each stored input's SHA-256 (`sha`) computed here. -/
def archives (sha sha512 : ByteArray → String) (dir : String) (r : Req) (doc : Registry.Doc) :
    Plan (Except Outcome Staged) :=
  if (Text.afterPrefix Registry.origin.toList doc.tarball.toList).isNone then
    .pure (.error (refusal [Rank.fetchLine doc.tarball originText]))
  else
    (archive dir doc.tarball).bind fun
      | .error c => .pure (.error (refusal [Rank.fetchLine doc.tarball c]))
      | .ok pkg =>
        if sha512 pkg != doc.digest then
          .pure (.error (refusal [Rank.fetchLine doc.tarball integrityText]))
        else
          let reg : Got := ⟨"registry.json", Registry.url r, doc.bytes, sha doc.bytes⟩
          let got : Got := ⟨"package.tgz", doc.tarball, pkg, sha pkg⟩
          match Source.urlOf doc.members with
          | .error why => .pure (.ok ⟨reg, got, .error (why, none)⟩)
          | .ok u =>
            (archive dir u).bind fun
              | .error c => .pure (.ok ⟨reg, got, .error (Source.fetchText c, some u)⟩)
              | .ok b => .pure (.ok ⟨reg, got, .ok ⟨"source.tar.gz", u, b, sha b⟩⟩)

/-! ## The commit (A2, A3) -/

def exhaustedText : String := "attempt numbers are exhausted"

/-- A3 + E5: a live open attempt. -/
def liveText (a : Attempt) : String :=
  s!"busy: attempt {a.n} ({a.target}) is live until {Library.utcText a.lease}"

/-- A3: the state changed under the second round's commit too. -/
def changedText : String := "busy: the state changed during start"

/-- A2: B2 refused at the commit's clock reading (a changed premise named). -/
def budgetText : BudgetStop → String
  | .budget u d => s!"start stopped at its commit: budget ({u} of {d} minutes used today)"
  | .dayEnds => "start stopped at its commit: the UTC day ends in under a minute"

/-- G1: attempt `n`'s draft ref. -/
def refName (n : Nat) : String := "refs/heads/attempt/" ++ toString n

/-- A3's lines for the opened attempt `a`. -/
def attemptLines (root : String) (a : Attempt) : List String :=
  let dir := root ++ "/attempts/" ++ toString a.n
  [s!"ATTEMPT {a.n} {a.target}", s!"base {a.base}", s!"branch {refName a.n} in {Base.repo root}",
    s!"inputs {dir}/inputs", s!"drop {dir}/drop",
    s!"cutoff {Library.utcText a.lease} ({a.reserved} minutes)"]

/-- A3's files of attempt `n`: the leftover `attempts/<n>` removed, `inputs/`, `drop/` + `record/`
(mode 0700), each stored input in `inputs/` (mode 0600). -/
def ops (n : Nat) (s : Staged) : List Op :=
  let d := ["attempts", toString n]
  [.remove d, .mkdir (d ++ ["inputs"]), .mkdir (d ++ ["drop"]), .mkdir (d ++ ["record"])] ++
    s.files.map fun g => .put (d ++ ["inputs"]) g.name g.bytes

/-- A3 at the commit (the re-read state `st`, B6's reading `now`): `step`'s checks (`next`, no live
open attempt, B2 at `now`, the pick's premises) + the change; the attempt's files, its ref at the
base, the next state + A3's lines from the attempt the change opened (the last of the next
state's). -/
def decide (root : String) (cfg : Config) (p : Pick) (base : Commit) (s : Staged) (st : State)
    (now : Nat) : Choice :=
  match step cfg st now (.start p base (s.inputs now)) with
  | .error .attemptIds => .stop [exhaustedText] 2
  | .error (.live a) => .stop [liveText a] 2
  | .error (.budget b) => .stop [budgetText b] 2
  | .error _ => .stop [internalText "the pick"] 2
  | .ok next =>
    match next.attempts.getLast? with
    | some a =>
      .write next (ops st.next s) [.create (refName st.next) (toString base)] (attemptLines root a)
    | none => .stop [internalText "the opened attempt"] 2

/-- A3's premise: the state as the round read it — the same read again (absent again; bytes
equal). -/
def sameObs (s : FvdepCore.Project.FileObs) : FvdepCore.Project.FileObs → Bool
  | .absent =>
    match s with
    | .absent => true
    | _ => false
  | .bytes b =>
    match s with
    | .bytes a => a.data == b.data
    | _ => false
  | _ => false

/-! ## The rounds -/

/-- The command's registry answers so far (newest first). -/
abbrev Answers := List (Req × Answer Registry.Doc)

/-- A round's report past E5 (C3's lines without the expired attempt's: A3 prints none) — a fault =
its `fetch` line on stderr alone (exit 2), a live open attempt = `busy` (exit 2). -/
def report (now : Nat) (o : Out Registry.Doc) : Outcome :=
  match o.res with
  | .fault r c => refusal [Rank.fetchLine (Registry.url r) c]
  | .live a => refusal [liveText a]
  | res => ⟨o.skips.map Next.skipLine ++ [Next.resText now res], [], 0⟩

/-- The staging `dir` removed, then `k`. -/
def unstageThen (dir : String) (k : Plan Outcome) : Plan Outcome :=
  .step (.grow (.unstage dir)) fun _ => k

/-- A2 past the archives: a refusal as it stands; else the commit over the premise `s0` (another
read = `changed`) deciding A3 for the pick `p` at the base. -/
def committed (root : String) (cfg : Config) (s0 : FvdepCore.Project.FileObs) (base : Commit)
    (p : Pick) (changed : Plan Outcome) : Except Outcome Staged → Plan Outcome
  | .error o => .pure o
  | .ok s => commitOn root ⟨some cfg.minFree, true⟩ (sameObs s0) changed (decide root cfg p base s)

/-- A3 past the drive in the staging `dir` (`d` = the outcome + the round's answers): a pick = its
archives, the staging removed, then `committed` (a changed state = `onChanged` with the round's
answers); any other outcome = the staging removed, the round's report. -/
def picked (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (now : Nat) (dir : String)
    (onChanged : Answers → Plan Outcome) (d : Out Registry.Doc × Answers) : Plan Outcome :=
  match d.1.res with
  | .pick cand key _ doc =>
    (archives sha sha512 dir cand.req doc).bind fun r =>
      unstageThen dir (committed root cfg s0 base (cand.pick key) (onChanged d.2) r)
  | _ => unstageThen dir (.pure (report now d.1))

/-- A3 past the staging's answer: its fault = `io`; a name that is not plain = internal; else the
requests driven in it (`Next.drive`), then `picked`. -/
def stagedIn (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (b : IndexFile) (now : Nat)
    (sel : Sel Registry.Doc) (onChanged : Answers → Plan Outcome) :
    Except String String → Plan Outcome
  | .error why => .pure (refusal [Rank.stageText root why])
  | .ok u =>
    if Rank.plainName u then
      (Next.drive (Rank.stageDir root u) b sel []).bind
        (picked sha sha512 root cfg s0 base now (Rank.stageDir root u) onChanged)
    else .pure (refusal [internalText "the staging"])

/-- A3 past G2's base (`base`, `b`) with E5 waiting on registry answers or picked: F1's floor, one
staging directory, then `stagedIn`. -/
def staged (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (b : IndexFile) (now : Nat)
    (sel : Sel Registry.Doc) (onChanged : Answers → Plan Outcome) : Plan Outcome :=
  floorThen root cfg.minFree .pure <|
    ask (.stage root) Response.staged? (.pure (refusal [internalText "the staging"]))
      (stagedIn sha sha512 root cfg s0 base b now sel onChanged)

/-- A3 past G2's base read: a refusal as it stands; a commit `Commit.parse` refuses = internal; else
the selection waiting on the base handed `b`: decided without a pick = the report, else `staged`. -/
def based (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (now : Nat) (sel : Sel Registry.Doc)
    (onChanged : Answers → Plan Outcome) : Except Outcome (String × IndexFile) → Plan Outcome
  | .error o => .pure o
  | .ok (c, b) =>
    match Commit.parse c with
    | none => .pure (refusal [internalText "main's commit"])
    | some base =>
      match Next.withBase b sel with
      | .done o =>
        match o.res with
        | .pick .. => staged sha sha512 root cfg s0 base b now (.done o) onChanged
        | _ => .pure (report now o)
      | s' => staged sha sha512 root cfg s0 base b now s' onChanged

/-- A3 past the clock at `now` over the premise `s0` + its state `st`: E5 from `memo` — decided =
its report; else G2's base (`Base.readPair`), then `based`. -/
def selected (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : Answers) (onChanged : Answers → Plan Outcome) : Plan Outcome :=
  match select cfg st snap now memo with
  | .done o => .pure (report now o)
  | s => (Base.readPair root).bind (based sha sha512 root cfg s0 now s onChanged)

/-- A3's round over the state's read `s0` (its state `st`): `next` = 2^31 = exhausted (before any
other effect), S5's settings, S6's snapshot, the clock (B6), then `selected`. -/
def fromState (sha sha512 : ByteArray → String) (root : String) (memo : Answers)
    (onChanged : Answers → Plan Outcome) (s0 : FvdepCore.Project.FileObs) (st : State) :
    Plan Outcome :=
  if st.next < maxNext then
    withConfig root .pure fun cfg =>
      Next.withSnapshot sha root st fun snap =>
        ask .now Response.now? (.pure (refusal [internalText "the clock"])) fun now =>
          match clockStop st now with
          | some m => .pure (refusal [m])
          | none => selected sha sha512 root cfg s0 st snap now memo onChanged
  else .pure (refusal [exhaustedText])

/-- One round of A3 from the command's earlier answers `memo`: S4's state read (damaged = `io`;
absent = the empty state), then `fromState`; `onChanged` = what a changed state at its commit runs
(the second round, or `busy`). -/
def round (sha sha512 : ByteArray → String) (root : String) (memo : Answers)
    (onChanged : Answers → Plan Outcome) : Plan Outcome :=
  .step (.file root "state.json" stateCap) fun
    | .file o =>
      match readState o with
      | .damaged why => .pure (refusal [damagedText root why])
      | .absent => fromState sha sha512 root memo onChanged o State.empty
      | .valid st => fromState sha sha512 root memo onChanged o st
    | _ => .pure (refusal [internalText "the state's read"])

/-- `fvdep-grow start` (A3): S1's root (created when absent), the first round from no earlier
answer; a state changed under its commit = the second round from the first one's answers, whose own
change = `busy`; the writes. -/
def plan (sha sha512 : ByteArray → String) : Plan UInt32 :=
  (rooted true).bind fun
    | .dir root =>
      (round sha sha512 root [] fun ans =>
            round sha sha512 root ans fun _ => .pure (refusal [changedText])).bind
        emit
    | .absent _ => emit (refusal [internalText "the root"])
    | .stop o => emit o

end FvdepCore.Grow.Start
