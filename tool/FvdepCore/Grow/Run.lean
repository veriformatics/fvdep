import FvdepCore.Grow.Move
import FvdepCore.Index.Command
import FvdepCore.Library

/-! `fvdep-grow`'s shared plan pieces (contract `docs/contracts/U13-growth.md` S1, S3, S4, S7, A2,
B6, C2, C5): one growth effect asked (`ask`), a command's outcome + its writes (`emit`: stdout's
lines, then stderr's — interface §1's line rule), the state root (S1: `FVDEP_GROWTH_STATE`'s form +
one `lstat`; a writing command creates an absent root) + A2's commit step (the state lock, the
re-read state, the clock (B6), the command's decision, S7's capacity, the replace (U3 F2), the
unlock). The effects = `FvdepIO.Grow` (residue `growth-io`). -/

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

/-- A2: a commit's decision over the re-read state at the commit's clock reading — a refusal (its
stderr lines + exit), nothing to write (stdout's lines, exit 0), or the next state + stdout's lines
after its replace. -/
inductive Decision where
  | stop (ls : List String) (code : UInt32)
  | keep (out : List String)
  | write (next : State) (out : List String)

/-- S3: the state lock released (whatever the release answers), then `o`. -/
def release (root : String) (o : Outcome) : Plan Outcome :=
  .step (.grow (.unlock (lockPath root))) fun _ => .pure o

/-- A2 after a `write`: the encoding (a refusal = internal), S7, the replace (F2), the unlock. -/
def writeState (root : String) (next : State) (out : List String) : Plan Outcome :=
  match encodeState next with
  | .error e => release root (refusal [encodeText e])
  | .ok b =>
    match capacityStop next b.size with
    | some m => release root (refusal [m])
    | none =>
      ask (.putState root b) Response.written? (release root (refusal [internalText "the replace"]))
        fun
        | .ok () => release root ⟨out, [], 0⟩
        | .error why => release root (refusal [writeText root why])

/-- A2 under the lock with the re-read state `st`: the clock (B6), the decision, then the write. -/
def decideAt (root : String) (decide : State → Nat → Decision) (st : State) : Plan Outcome :=
  ask .now Response.now? (release root (refusal [internalText "the clock"])) fun now =>
    match clockStop st now with
    | some m => release root (refusal [m])
    | none =>
      match decide st now with
      | .stop ls code => release root (refusal ls code)
      | .keep out => release root ⟨out, [], 0⟩
      | .write next out => writeState root next out

/-- A2's commit step: the state lock (held elsewhere = `busy`), `state.json` re-read (S4: U5 S1's
read; damaged = `io`), then `decideAt`; once held, the lock is released on every path. -/
def commit (root : String) (decide : State → Nat → Decision) : Plan Outcome :=
  ask (.lock (lockPath root)) Response.lock? (.pure (refusal [internalText "the lock"])) fun
    | .busy => .pure (refusal [busyText (lockPath root)])
    | .fault why => .pure (refusal [lockText (lockPath root) why])
    | .held =>
      .step (.file root "state.json" stateCap) fun
        | .file o =>
          match readState o with
          | .damaged why => release root (refusal [damagedText root why])
          | .absent => decideAt root decide State.empty
          | .valid st => decideAt root decide st
        | _ => release root (refusal [internalText "the state's read"])

end FvdepCore.Grow
