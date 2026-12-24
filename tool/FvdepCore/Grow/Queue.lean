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
  overRoot true noRoot fun root => commit root {} decide

/-- Q2: `queue add <t>`. -/
def addPlan (t : String) : Plan UInt32 := edit (addDecide t)

/-- Q3: `queue remove <t>`. -/
def removePlan (t : String) : Plan UInt32 := edit (removeDecide t)

open FvdepCore.Json (Value) in
/-- Interface §6's `fvdep-grow queue list` result: the entries in queue order. -/
def facts (es : List QEntry) : List (String × Value) :=
  [("queue",
      .arr
        (es.map fun e =>
          .obj [("added", .str (Library.utcText e.added)), ("target", .str e.target)]))]

/-- Q4: the listing — one line per entry in queue order. -/
def listed (es : List QEntry) : Outcome := ⟨es.map listLine, [], 0, facts es⟩

/-- Interface §6: `fvdep-grow queue list --json` (its default result = a stop's). -/
def asJson (json : Bool) : Option JsonAs := if json then some ⟨.growQueue, facts []⟩ else none

/-- Q4: `queue list` — S1's root (absent = the empty state, nothing created), the state read (S4:
damaged = `io`), one line per entry in queue order; no lock (S3), no clock. -/
def listPlan (json : Bool := false) : Plan UInt32 :=
  (rooted false).bind fun
    | .dir root =>
      withState root (emitAs (asJson json)) fun _ st => emitAs (asJson json) (listed st.queue)
    | .absent _ => emitAs (asJson json) (listed [])
    | .stop o => emitAs (asJson json) o

end FvdepCore.Grow.Queue
