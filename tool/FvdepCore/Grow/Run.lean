import FvdepCore.Grow.Move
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

/-- A command's whole result before its writes: stdout's lines, stderr's lines, the exit (C2). -/
structure Outcome where
  out : List String
  err : List String
  code : UInt32
  deriving DecidableEq, Repr

/-- A refusal: its lines on stderr, stdout empty. -/
def refusal (ls : List String) (code : UInt32 := 2) : Outcome := ⟨[], ls, code⟩

/-- C5 + interface §1: stdout's lines (when any), then stderr's (when any), then the exit. -/
def emit (o : Outcome) : Plan UInt32 :=
  if o.out.isEmpty then Index.Command.stop o.err o.code
  else .step (.out (Index.Command.lines o.out)) fun _ => Index.Command.stop o.err o.code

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

/-! ## S5 + F1 -/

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

/-- A2's options per command: F1's floor at the commit in MiB (`none` = no floor: `queue`), F3's
sweep of stale staging after the replace. -/
structure Guard where
  floor : Option Nat := none
  sweep : Bool := false

/-- S3: the state lock released (whatever the release answers), then `o`. -/
def release (root : String) (o : Outcome) : Plan Outcome :=
  .step (.grow (.unlock (lockPath root))) fun _ => .pure o

def otherBytesText (dir name : String) : String := s!"io: {dir}/{name} holds other bytes"

def publishText (dir name why : String) : String := s!"io: {dir}/{name} could not be written: {why}"

/-- A2: what lies at a published name holds exactly `b`. -/
def samePublished (o : FvdepCore.Project.FileObs) (b : ByteArray) : Bool :=
  match o with
  | .bytes b' => b'.data == b.data
  | _ => false

/-- A2's publish phase: each file in order — created, or present with the same bytes (nothing
written); other bytes or a fault = `io`, the lock released — then `k`. -/
def publishThen (root : String) : List Publish → Plan Outcome → Plan Outcome
  | [], k => k
  | .file d n b :: ps, k =>
    ask (.publish d n b) Response.published? (release root (refusal [internalText "a publish"])) fun
      | .created => publishThen root ps k
      | .present o =>
        if samePublished o b then publishThen root ps k
        else release root (refusal [otherBytesText d n])
      | .fault why => release root (refusal [publishText d n why])

/-- F3 after the replace: the stale staging swept (`sweep`; its answer ignored), then `k`. -/
def sweepThen (root : String) (sweep : Bool) (k : Plan Outcome) : Plan Outcome :=
  if sweep then .step (.grow (.sweep root)) fun _ => k else k

/-- A2 after a `write` past F1: the encoding (a refusal = internal), S7, the publish phase, the
replace (F2), F3's sweep, the unlock. -/
def putPhase (root : String) (sweep : Bool) (next : State) (pubs : List Publish)
    (out : List String) : Plan Outcome :=
  match encodeState next with
  | .error e => release root (refusal [encodeText e])
  | .ok b =>
    match capacityStop next b.size with
    | some m => release root (refusal [m])
    | none =>
      publishThen root pubs <|
        ask (.putState root b) Response.written?
          (release root (refusal [internalText "the replace"])) fun
          | .ok () => sweepThen root sweep (release root ⟨out, [], 0⟩)
          | .error why => release root (refusal [writeText root why])

/-- A2 after a `write`: F1's floor at the commit (`g.floor`), then `putPhase`. -/
def writeState (root : String) (g : Guard) (next : State) (pubs : List Publish)
    (out : List String) : Plan Outcome :=
  match g.floor with
  | none => putPhase root g.sweep next pubs out
  | some m => floorThen root m (release root) (putPhase root g.sweep next pubs out)

/-- A2 under the lock with the re-read state `st`: the clock (B6), the decision, then the write. -/
def decideAt (root : String) (g : Guard) (decide : State → Nat → Decision) (st : State) :
    Plan Outcome :=
  ask .now Response.now? (release root (refusal [internalText "the clock"])) fun now =>
    match clockStop st now with
    | some m => release root (refusal [m])
    | none =>
      match decide st now with
      | .stop ls code => release root (refusal ls code)
      | .keep out => release root ⟨out, [], 0⟩
      | .write next pubs out => writeState root g next pubs out

/-- A2's commit step: the state lock (held elsewhere = `busy`), `state.json` re-read (S4: U5 S1's
read; damaged = `io`), then `decideAt`; once held, the lock is released on every path. -/
def commit (root : String) (g : Guard) (decide : State → Nat → Decision) : Plan Outcome :=
  ask (.lock (lockPath root)) Response.lock? (.pure (refusal [internalText "the lock"])) fun
    | .busy => .pure (refusal [busyText (lockPath root)])
    | .fault why => .pure (refusal [lockText (lockPath root) why])
    | .held =>
      .step (.file root "state.json" stateCap) fun
        | .file o =>
          match readState o with
          | .damaged why => release root (refusal [damagedText root why])
          | .absent => decideAt root g decide State.empty
          | .valid st => decideAt root g decide st
        | _ => release root (refusal [internalText "the state's read"])

end FvdepCore.Grow
