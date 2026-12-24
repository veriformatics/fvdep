import FvdepCore.Doc.Answer
import FvdepCore.Grow.Move
import FvdepCore.Grow.Refs
import FvdepCore.Grow.Repo
import FvdepCore.Index.Command
import FvdepCore.Library

/-! `fvdep-grow`'s shared plan pieces (contract `docs/contracts/U13-growth.md` S1, S3–S5, S7, A2,
B6, C2, C5, F1, F3): one growth effect asked (`ask`), a command's outcome + its writes (`emit`:
stdout's lines, then stderr's — interface §1's line rule), the state root (S1:
`FVDEP_GROWTH_STATE`'s form + one `lstat`; a writing command creates an absent root), S5's settings
(`withConfig`), F1's floor (`floorThen`) + A2's commit step (the state lock, the re-read state,
the clock (B6), the command's decision, F1's floor, S7's capacity, the publish phase, the replace
(U3 F2), F3's sweep, the unlock). The effects = `FvdepIO.Grow` (residue `growth-io`). -/

namespace FvdepCore.Grow

open FvdepCore

/-- One growth effect + its response's payload (`proj`); a response of another kind (no fitting run
gets one) = `other`. -/
def ask {α β : Type} (e : Grow.Eff) (proj : Grow.Response → Option β) (other : Plan α)
    (k : β → Plan α) : Plan α :=
  .step (.grow e) fun
    | .grow r =>
      match proj r with
      | some x => k x
      | none => other
    | _ => other

/-- A command's whole result before its writes: stdout's lines, stderr's lines, the exit (C2) + a
report command's typed result (interface §6; the text writes ignore it). -/
structure Outcome where
  out : List String
  err : List String
  code : UInt32
  facts : List (String × FvdepCore.Json.Value)
  deriving BEq, Repr

/-- A refusal: its lines on stderr, stdout empty. -/
def refusal (ls : List String) (code : UInt32 := 2) : Outcome := ⟨[], ls, code, []⟩

/-- C5 + interface §1: stdout's lines (when any), then stderr's (when any), then the exit. -/
def emit (o : Outcome) : Plan UInt32 :=
  if o.out.isEmpty then Index.Command.stop o.err o.code
  else .step (.out (Index.Command.lines o.out)) fun _ => Index.Command.stop o.err o.code

/-! ## `--json` of the report commands (interface §6) -/

/-- A report command's envelope: its command word + its default result (a stop before the report).
-/
structure JsonAs where
  cmd : FvdepCore.Doc.Command
  empty : List (String × FvdepCore.Json.Value)

/-- A stop line's class word (C2) as §6's code; a line without one names a file = `io`. -/
def stopCode (l : String) : FvdepCore.Doc.PublicCode :=
  if l.startsWith "config: " then .schema
  else
    if l.startsWith "fetch: " then .fetchFailed
    else
      if l.startsWith "busy: " then .busy
      else
        if l.startsWith "internal: " then .internal
        else if l.startsWith "Usage: " then .usage else .io

/-- An outcome's envelope: exit 2 = a stop (its first stderr line's class + text), what the report
holds kept; else an answer; behind J2's layout check. -/
def JsonAs.envelope (j : JsonAs) (o : Outcome) : FvdepCore.Doc.Envelope :=
  let result := if o.facts.isEmpty then j.empty else o.facts
  let line := o.err.headD ""
  FvdepCore.Doc.Answer.sealed j.empty
    (if o.code = 0 then FvdepCore.Doc.Answer.answerOf j.cmd .ok none result
    else
      if o.code = 1 then FvdepCore.Doc.Answer.answerOf j.cmd .negative none result
      else FvdepCore.Doc.Answer.stopOf j.cmd result (stopCode line) (FvdepCore.Doc.clip line))

/-- C5's writes: `emit`'s text, or `--json`'s — stderr's lines, then the envelope. -/
def emitAs : Option JsonAs → Outcome → Plan UInt32
  | none, o => emit o
  | some j, o => FvdepCore.Doc.Answer.document o.err (j.envelope o)

/-- A response outside its effect's kind (no fitting run gets one). -/
def internalText (what : String) : String := s!"internal: {what} answered outside its kind"

/-! ## S1: the state root -/

/-- S1's default root (H2: the dataset `data/fvdep`'s `growth/`). -/
def defaultRoot : String := "/srv/data/fvdep/growth"

/-- S1: a plain component — nonempty, neither `.` nor `..` (either spelling direction). -/
def plainComp (c : List Char) : Bool := !c.isEmpty && c != ['.'] && c != ['.', '.']

/-- S1: the components after a `/` (`cur` = the current one, reversed), each plain. -/
def plainFrom : List Char → List Char → Bool
  | [], cur => plainComp cur
  | c :: cs, cur => if c == '/' then plainComp cur && plainFrom cs [] else plainFrom cs (c :: cur)

/-- S1: an absolute path of plain components, at most 1,024 bytes. -/
def rootOk (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 1024) &&
    match s.toList with
    | '/' :: rest => plainFrom rest []
    | _ => false

/-- S1: a root outside its form = usage (one stderr line, C1). -/
def rootUsage : String :=
  "Usage: FVDEP_GROWTH_STATE must be an absolute path of plain components, at most 1024 bytes"

def notDirText (root : String) : String := s!"io: {root} is not a directory"

def examineText (root why : String) : String := s!"io: {root} could not be examined: {why}"

def createText (root why : String) : String := s!"io: {root} could not be created: {why}"

/-- S1: the root as examined — a directory (present, or created by a writing command), absent for a
read-only command (the empty state, nothing created), or a stop. -/
inductive Rooted where
  | dir (root : String)
  | absent (root : String)
  | stop (o : Outcome)

/-- S1: `FVDEP_GROWTH_STATE` (unset = `defaultRoot`), its form (else `rootUsage`), one `lstat`: a
directory; absent = created (`writing`: one `mkdir`, mode 0750, its parent existing) or the empty
state (a read-only command); a link or another non-directory, a fault = `io`. -/
def rooted (writing : Bool) : Plan Rooted :=
  ask .setting Response.setting? (.pure (.stop (refusal [internalText "the setting"]))) fun v =>
    let root := v.getD defaultRoot
    if rootOk root then
      ask (.examine root) Response.examine? (.pure (.stop (refusal [internalText "the root"]))) fun
        | .dir => .pure (.dir root)
        | .other => .pure (.stop (refusal [notDirText root]))
        | .fault why => .pure (.stop (refusal [examineText root why]))
        | .absent =>
          if writing then
            ask (.mkroot root) Response.written?
              (.pure (.stop (refusal [internalText "the root's creation"]))) fun
              | .ok () => .pure (.dir root)
              | .error why => .pure (.stop (refusal [createText root why]))
          else .pure (.absent root)
    else .pure (.stop (refusal [rootUsage]))

/-- A writing command's answer to an absent root (`rooted true` creates it: none asks for one). -/
def noRoot (_ : String) : Plan Outcome := .pure (refusal [internalText "the root"])

/-- A command over S1's root (`writing`: created when absent): `run` under it, `absent`'s answer
when a read-only command finds none, then the writes (`json`: a report command's envelope). -/
def overRoot (writing : Bool) (absent run : String → Plan Outcome) (json : Option JsonAs := none) :
    Plan UInt32 :=
  (rooted writing).bind fun
    | .dir root => (run root).bind (emitAs json)
    | .absent root => (absent root).bind (emitAs json)
    | .stop o => emitAs json o

/-! ## A2: the commit step -/

/-- S3: the state lock. -/
def lockPath (root : String) : String := root ++ "/.fvdep-grow.lock"

/-- S4: the state document. -/
def statePath (root : String) : String := root ++ "/state.json"

def busyText (path : String) : String := s!"busy: {path}"

def lockText (path why : String) : String := s!"io: {path} could not be locked: {why}"

def damagedText (root why : String) : String :=
  s!"io: the growth state {statePath root} is damaged: {why}"

def beforeText (now t : Nat) : String :=
  s!"io: the clock reads {now}, before the state's latest time {t}"

def pastText (now : Nat) : String := s!"io: the clock reads {now}, past 9999-12-31T23:59:59Z"

def overCapText : String :=
  "io: the growth state would pass 16 MiB: archive old attempts (.agent/deferred.md)"

def headroomText (n : Nat) : String := s!"io: the growth state keeps 1 MiB for attempt {n}'s end"

def writeText (root why : String) : String :=
  s!"io: the growth state {statePath root} could not be written: {why}"

def encodeText (e : Doc.DocError) : String :=
  s!"internal: the growth state could not be encoded ({e.render})"

/-- A4's refusal lines (tested presentation): `no attempt <n>` | `attempt <n> is not live: …`. -/
def fenceText (n : Nat) : FenceStop → String
  | .unknown => s!"no attempt {n}"
  | .expired l => s!"attempt {n} is not live: expired at {Library.utcText l}"
  | .superseded => s!"attempt {n} is not live: superseded"
  | .ended r => s!"attempt {n} is not live: ended {r.text}"

/-! ## S4 + S5 + F1 -/

/-- S4: `state.json` read once (U5 S1, at most 16 MiB): the read + its state (absent = the empty
state) to `k`, else its refusal (damaged = `io`) to `stop`. -/
def withState {α : Type} (root : String) (stop : Outcome → Plan α)
    (k : FvdepCore.Project.FileObs → State → Plan α) : Plan α :=
  .step (.file root "state.json" stateCap) fun
    | .file o =>
      match readState o with
      | .damaged why => stop (refusal [damagedText root why])
      | .absent => k o State.empty
      | .valid st => k o st
    | _ => stop (refusal [internalText "the state's read"])

/-- S5: `config.toml` read (U5 S1, at most 64 KiB): the settings (absent = every default) to `k`,
else its refusal (`io: …` | `config: …`) to `stop`. -/
def withConfig {α : Type} (root : String) (stop : Outcome → Plan α) (k : Config → Plan α) :
    Plan α :=
  .step (.file root "config.toml" configCap) fun
    | .file o =>
      match readConfig (root ++ "/config.toml") o with
      | .ok c => k c
      | .io d => stop (refusal [s!"io: {d}"])
      | .refused d => stop (refusal [s!"config: {d}"])
    | _ => stop (refusal [internalText "the settings' read"])

/-- F1's unit: 1 MiB. -/
def mib : Nat := 1048576

def freeText (root why : String) : String :=
  s!"io: the free space of {root} could not be read: {why}"

def floorText (root : String) (f m : Nat) : String :=
  s!"io: {root} has {f} MiB free, below the floor of {m} MiB"

/-- F1: `statvfs(<state>)`'s free bytes against the floor of `m` MiB (`none` = it holds). -/
def floorStop (root : String) (m : Nat) : Except String Nat → Option String
  | .error why => some (freeText root why)
  | .ok f => if f < m * mib then some (floorText root (f / mib) m) else none

/-- F1 as one step: the free space of `root` against the floor of `m` MiB — below it (or unread)
= `stop`'s refusal, else `k`. -/
def floorThen {α : Type} (root : String) (m : Nat) (stop : Outcome → Plan α) (k : Plan α) :
    Plan α :=
  ask (.free root) Response.free? (stop (refusal [internalText "the free space"])) fun r =>
    match floorStop root m r with
    | some line => stop (refusal [line])
    | none => k

/-- B6: the commit's clock reading against the re-read state (`none` = it holds): earlier than the
state's latest time, or past S4's last `<t>`. -/
def clockStop (st : State) (now : Nat) : Option String :=
  if now < latest st then some (beforeText now (latest st))
  else if Text.maxTime < now then some (pastText now) else none

/-- B6 as one step: the clock read, `clockStop`'s refusal over `st` to `stop`, else its reading to
`k`. -/
def clockThen {α : Type} (st : State) (stop : Outcome → Plan α) (k : Nat → Plan α) : Plan α :=
  ask .now Response.now? (stop (refusal [internalText "the clock"])) fun now =>
    match clockStop st now with
    | some m => stop (refusal [m])
    | none => k now

/-- S7: the headroom an open attempt's end keeps (1 MiB). -/
def headroom : Nat := 1048576

/-- S7 over the next state + its encoding's size: past the cap; else, while an attempt of the next
state is open (no end), past the cap less 1 MiB (that attempt's end keeps the room). -/
def capacityStop (next : State) (size : Nat) : Option String :=
  if stateCap < size then some overCapText
  else
    match next.attempts.find? (·.ended.isNone) with
    | some a => if stateCap - headroom < size then some (headroomText a.n) else none
    | none => none

/-- A2's publish phase: one immutable file `<dir>/<name>` = `bytes` (written once; present with
the same bytes = nothing written, other bytes = `io`). -/
inductive Publish where
  | file (dir name : String) (bytes : ByteArray)

/-- A2: a commit's decision over the re-read state at the commit's clock reading — a refusal (its
stderr lines + exit), nothing to write (stdout's lines, exit 0), or the next state + the files
published before its replace + stdout's lines after it. -/
inductive Decision where
  | stop (ls : List String) (code : UInt32)
  | keep (out : List String)
  | write (next : State) (pubs : List Publish) (out : List String)

/-- A2's publish phase, every kind (U13-P4b): an immutable file (`Publish`), the path
`<root>/<rel>` removed (never through a link), the directories of `<root>/<rel>` ensured (mode
0700), a private file `<root>/<rel>/<name>` put (U3 F2's replace, mode 0600). -/
inductive Op where
  | pub (p : Publish)
  | remove (rel : List String)
  | mkdir (rel : List String)
  | put (rel : List String) (name : String) (bytes : ByteArray)

/-- A2's refs phase (G1): the ref `name` created at `oid` with the expected old value none — a
leftover at that name (one no attempt names) deleted first, with its listed value. -/
inductive RefOp where
  | create (name oid : String)

/-- A2: a commit's choice over the re-read state at the commit's clock reading — `Decision`'s
three, a write naming its files + refs (published in that order before the replace). -/
inductive Choice where
  | stop (ls : List String) (code : UInt32)
  | keep (out : List String)
  | write (next : State) (ops : List Op) (refs : List RefOp) (out : List String)

/-- A decision as a choice: its publishes, no ref. -/
def Decision.choice : Decision → Choice
  | .stop ls code => .stop ls code
  | .keep out => .keep out
  | .write next pubs out => .write next (pubs.map .pub) [] out

/-- A2's options per command: F1's floor at the commit in MiB (`none` = no floor: `queue`), F3's
sweep of stale staging after the replace. -/
structure Guard where
  floor : Option Nat := none
  sweep : Bool := false

/-- S3: the state lock released (whatever the release answers), then `k`. -/
def releaseThen {α : Type} (root : String) (k : Plan α) : Plan α :=
  .step (.grow (.unlock (lockPath root))) fun _ => k

/-- S3: the state lock released, then `o`. -/
def release (root : String) (o : Outcome) : Plan Outcome := releaseThen root (.pure o)

def otherBytesText (dir name : String) : String := s!"io: {dir}/{name} holds other bytes"

def publishText (dir name why : String) : String := s!"io: {dir}/{name} could not be written: {why}"

/-- A path below the root, as text. -/
def pathOf (root : String) (rel : List String) : String := "/".intercalate (root :: rel)

def removeText (path why : String) : String := s!"io: {path} could not be removed: {why}"

def mkdirText (path why : String) : String := s!"io: {path} could not be created: {why}"

/-- A2: what lies at a published name holds exactly `b`. -/
def samePublished (o : FvdepCore.Project.FileObs) (b : ByteArray) : Bool :=
  match o with
  | .bytes b' => b'.data == b.data
  | _ => false

/-- A2's publish phase: each op in order — a publish created, or present with the same bytes
(nothing written); a removal, a directory or a put done; other bytes or a fault = `io`, the lock
released — then `k`. -/
def opsThen (root : String) : List Op → Plan Outcome → Plan Outcome
  | [], k => k
  | .pub (.file d n b) :: ops, k =>
    ask (.publish d n b) Response.published? (release root (refusal [internalText "a publish"])) fun
      | .created => opsThen root ops k
      | .present o =>
        if samePublished o b then opsThen root ops k
        else release root (refusal [otherBytesText d n])
      | .fault why => release root (refusal [publishText d n why])
  | .remove rel :: ops, k =>
    ask (.remove root rel) Response.written? (release root (refusal [internalText "a removal"])) fun
      | .ok () => opsThen root ops k
      | .error why => release root (refusal [removeText (pathOf root rel) why])
  | .mkdir rel :: ops, k =>
    ask (.mkdir root rel) Response.written? (release root (refusal [internalText "a directory"]))
      fun
      | .ok () => opsThen root ops k
      | .error why => release root (refusal [mkdirText (pathOf root rel) why])
  | .put rel n b :: ops, k =>
    ask (.put root rel n b) Response.written? (release root (refusal [internalText "a put"])) fun
      | .ok () => opsThen root ops k
      | .error why => release root (refusal [publishText (pathOf root rel) n why])

def listingText : String := "git printed an unexpected ref listing"

/-- G1: a refs-phase listing's stdout cap (G4's). -/
def refCap : Nat := 16777216

/-- G1: an `update-ref`'s stdout cap (it prints nothing). -/
def updateCap : Nat := 4096

/-- G1: the listing of one name — its exact pattern lists the name + the names below it. -/
def refListArgs (name : String) : List String :=
  ["for-each-ref", "--format=%(objectname) %(refname)", "--end-of-options", name]

/-- G1: a leftover's deletion at its listed value (`--no-deref`: a symref is deleted itself). -/
def refDeleteArgs (name oid : String) : List String :=
  ["update-ref", "--no-deref", "-d", "--end-of-options", name, oid]

/-- G1: the expected old value none. -/
def zeroOid : String := String.ofList (List.replicate 40 '0')

/-- G1: the ref's creation at `oid`, the expected old value none. -/
def refCreateArgs (name oid : String) : List String :=
  ["update-ref", "--no-deref", "--end-of-options", name, oid, zeroOid]

/-- One growth git call of the commit step (G1's argv + time) → `k` with its observation; a
response of another kind = internal, the lock released. -/
def gitThen (root : String) (sub : List String) (cap : Nat) (k : Grow.GitObs → Plan Outcome) :
    Plan Outcome :=
  ask (.git (Base.repo root) (Base.args root sub) cap Base.secs) Response.git?
    (release root (refusal [internalText "git"])) k

/-- A git run's verdict in the refs phase: exit 0 = `k` with stdout; else the refusal `text why`
(git's first stderr line, else its exit; a run that did not end by itself = why), the lock
released. -/
def gitOk (root : String) (text : String → String) (o : Grow.GitObs)
    (k : ByteArray → Plan Outcome) : Plan Outcome :=
  match Base.ended o with
  | .error why => release root (refusal [text why])
  | .ok (0, out, _) => k out
  | .ok (n, _, err) => release root (refusal [text (Base.exitText n err)])

/-- A2's refs phase: each ref in order — its name listed (a leftover at exactly that name =
deleted at its listed value), then created with the expected old value none; a git failure or
another listing = `io`, the lock released — then `k`. -/
def refsThen (root : String) : List RefOp → Plan Outcome → Plan Outcome
  | [], k => k
  | .create name oid :: rs, k =>
    let create :=
      gitThen root (refCreateArgs name oid) updateCap fun o =>
        gitOk root (Base.writeText root) o fun _ => refsThen root rs k
    gitThen root (refListArgs name) refCap fun o =>
      gitOk root (Base.readText root) o fun out =>
        match Refs.read out with
        | none => release root (refusal [Base.readText root listingText])
        | some listed =>
          match listed.find? (·.name == name.toUTF8.data.toList) with
          | some r =>
            gitThen root (refDeleteArgs name (String.ofList (r.oid.map Library.charOf))) updateCap
              fun o => gitOk root (Base.writeText root) o fun _ => create
          | none => create

/-- F3 after the replace: the stale staging swept (`sweep`; its answer ignored), then `k`. -/
def sweepThen (root : String) (sweep : Bool) (k : Plan Outcome) : Plan Outcome :=
  if sweep then .step (.grow (.sweep root)) fun _ => k else k

/-- A2 after a `write` past F1: the encoding (a refusal = internal), S7, the publish phase, the
refs phase, the replace (F2), F3's sweep, the unlock. -/
def putOn (root : String) (sweep : Bool) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String) : Plan Outcome :=
  match encodeState next with
  | .error e => release root (refusal [encodeText e])
  | .ok b =>
    match capacityStop next b.size with
    | some m => release root (refusal [m])
    | none =>
      opsThen root ops <|
        refsThen root refs <|
        ask (.putState root b) Response.written?
          (release root (refusal [internalText "the replace"])) fun
          | .ok () => sweepThen root sweep (release root ⟨out, [], 0, []⟩)
          | .error why => release root (refusal [writeText root why])

/-- A2 after a `write`: F1's floor at the commit (`g.floor`), then `putOn`. -/
def writeOn (root : String) (g : Guard) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String) : Plan Outcome :=
  match g.floor with
  | none => putOn root g.sweep next ops refs out
  | some m => floorThen root m (release root) (putOn root g.sweep next ops refs out)

/-- A2 under the lock with the re-read state `st`: the clock (B6), the choice, then the write. -/
def decideOn (root : String) (g : Guard) (decide : State → Nat → Choice) (st : State) :
    Plan Outcome :=
  clockThen st (release root) fun now =>
    match decide st now with
    | .stop ls code => release root (refusal ls code)
    | .keep out => release root ⟨out, [], 0, []⟩
    | .write next ops refs out => writeOn root g next ops refs out

/-- A2's commit step: the state lock (held elsewhere = `busy`), the state re-read (S4: damaged =
`io`, whatever `same` says: a fault is no change); a read other than the command's premise (`same`)
= the lock released, then `changed` (A3's redo), else `decideOn`; once held, the lock is released on
every path. -/
def commitOn (root : String) (g : Guard) (same : FvdepCore.Project.FileObs → Bool)
    (changed : Plan Outcome) (decide : State → Nat → Choice) : Plan Outcome :=
  ask (.lock (lockPath root)) Response.lock? (.pure (refusal [internalText "the lock"])) fun
    | .busy => .pure (refusal [busyText (lockPath root)])
    | .fault why => .pure (refusal [lockText (lockPath root) why])
    | .held =>
      withState root (release root) fun o st =>
        if same o then decideOn root g decide st else releaseThen root changed

/-- A2's commit step for a command whose premises are the re-read state alone (`queue`, `rank`):
`commitOn` with every read the premise + each decision as a choice. -/
def commit (root : String) (g : Guard) (decide : State → Nat → Decision) : Plan Outcome :=
  commitOn root g (fun _ => true) (.pure (refusal [internalText "the state's read"])) fun st now =>
    (decide st now).choice

end FvdepCore.Grow
