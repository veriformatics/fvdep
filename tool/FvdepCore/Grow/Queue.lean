import FvdepCore.Grow.Run

/-! `fvdep-grow queue add|remove|list` as plans (contract `docs/contracts/U13-growth.md` Q2–Q4, S1,
S3, S5): `add` + `remove` = S1's root (created when absent), then A2's commit step under the state
lock (`queue` holds it for its whole run: it prepares nothing outside it); `list` = the root + the
state read, no lock, no clock. `queue` never reads `config.toml` (S5) and checks no free-space floor
(F1). -/

namespace FvdepCore.Grow.Queue

open FvdepCore FvdepCore.Grow

def queuedLine (t : String) : String := s!"Queued {t}"

def alreadyLine (t : String) : String := s!"Already queued {t}"

def removedLine (t : String) : String := s!"Removed {t}"

def notQueuedLine (t : String) : String := s!"{t} is not queued"

def exhaustedLine : String := "queue ids are exhausted"

/-- Q4: one entry's line — its target, two spaces, `queued` + its time as UTC text. -/
def listLine (e : QEntry) : String := s!"{e.target}  queued {Library.utcText e.added}"

/-- Q2 at the commit: an equal target queued = `Already queued` (no write); the queue ids
exhausted = exit 2; else the entry appended (U13-E's `step`, `enqueue`). -/
def addDecide (t : String) (st : State) (now : Nat) : Decision :=
  match step Config.defaults st now (.enqueue t) with
  | .ok next => .write next [] [queuedLine t]
  | .error .queued => .keep [alreadyLine t]
  | .error _ => .stop [exhaustedLine] 2

/-- Q3 at the commit: the equal entry removed (U13-E's `step`, `dequeue`), else exit 2. -/
def removeDecide (t : String) (st : State) (now : Nat) : Decision :=
  match step Config.defaults st now (.dequeue t) with
  | .ok next => .write next [] [removedLine t]
  | .error _ => .stop [notQueuedLine t] 2

/-- A writing queue command: S1's root (created when absent), then A2's commit step with
`decide`. -/
def edit (decide : State → Nat → Decision) : Plan UInt32 :=
  (rooted true).bind fun
    | .dir root => (commit root {} decide).bind emit
    | .absent _ => emit (refusal [internalText "the root"])
    | .stop o => emit o

/-- Q2: `queue add <t>`. -/
def addPlan (t : String) : Plan UInt32 := edit (addDecide t)

/-- Q3: `queue remove <t>`. -/
def removePlan (t : String) : Plan UInt32 := edit (removeDecide t)

/-- Q4: `queue list` — S1's root (absent = the empty state, nothing created), the state read (S4:
damaged = `io`), one line per entry in queue order; no lock (S3), no clock. -/
def listPlan : Plan UInt32 :=
  (rooted false).bind fun
    | .dir root =>
      .step (.file root "state.json" stateCap) fun
        | .file o =>
          match readState o with
          | .damaged why => emit (refusal [damagedText root why])
          | .absent => emit ⟨[], [], 0⟩
          | .valid st => emit ⟨st.queue.map listLine, [], 0⟩
        | _ => emit (refusal [internalText "the state's read"])
    | .absent _ => emit ⟨[], [], 0⟩
    | .stop o => emit o

end FvdepCore.Grow.Queue
