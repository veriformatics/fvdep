import FvdepAudit.Grow.Run.Spec
import FvdepCore.Grow.Queue

/-! `fvdep-grow queue add|remove|list` written apart (contract `docs/contracts/U13-growth.md` Q2–Q4,
S1, S3, A2): Q2's + Q3's decisions at the commit (`addS`, `removeS`: the contract's rules, apart
from U13-E's `step`), a writing run = S1's root (created when absent) + A2's commit step
(`CommitRun`) + its writes (`EditRun`), `queue list` = the root + the state read, no lock, no clock
(`ListRun`), the effects a queue run may issue (`QueueAllowed`). The lines' texts = tested
presentation. -/

namespace FvdepAudit.Grow.Queue.Spec

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Queue
open FvdepAudit.Grow.Run.Spec

/-- Q2 at the commit: an equal target queued = nothing to write (`Already queued <t>`, exit 0); else
`qnext` = 2^31 = exit 2 (`queue ids are exhausted`); else the entry `{added: now, id: qnext,
target}` appended + `qnext` + 1 (`Queued <t>`). -/
def addS (t : String) (st : State) (now : Nat) : Decision :=
  if st.queue.any (·.target == t) then .keep [alreadyLine t]
  else
    if 2147483648 ≤ st.qnext then .stop [exhaustedLine] 2
    else
      .write
        { st with
          queue := st.queue ++ [⟨now, st.qnext, t⟩], qnext := st.qnext + 1 }
        [] [queuedLine t]

/-- Q3 at the commit: the equal entry removed (`Removed <t>`); none = exit 2 (`<t> is not
queued`). -/
def removeS (t : String) (st : State) (_now : Nat) : Decision :=
  if st.queue.any (·.target == t) then
    .write { st with queue := st.queue.filter (·.target != t) } [] [removedLine t]
  else .stop [notQueuedLine t] 2

/-- A complete run of a writing queue command: S1's root (created when absent: `RootedRun true`),
then A2's commit step under the state lock (`CommitRun`), then the outcome's writes. -/
def EditRun (decide : State → Nat → Decision) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun true evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o, evs₂ = evs₃ ++ evs₄ ∧ CommitRun root {} decide evs₃ o ∧ Emitted o evs₄ code
      | .absent _ => Emitted (refusal [internalText "the root"]) evs₂ code
      | .stop o => Emitted o evs₂ code

/-- Q4: a complete run of `queue list` — S1's root (absent = no output, exit 0, nothing created),
`state.json` read (S4: damaged = `io`; absent = no output), one line per entry in queue order; no
lock, no clock. -/
def ListRun (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun false evs₁ r ∧
      match r with
      | .dir root =>
        ∃ o rest,
          evs₂ = (.file root "state.json" stateCap, .file o) :: rest ∧
            match readState o with
            | .damaged why => Emitted (refusal [damagedText root why]) rest code
            | .absent => Emitted ⟨[], [], 0⟩ rest code
            | .valid st => Emitted ⟨st.queue.map listLine, [], 0⟩ rest code
      | .absent _ => Emitted ⟨[], [], 0⟩ evs₂ code
      | .stop o => Emitted o evs₂ code

/-- The state a `state.json` read leaves (absent = S4's empty state; a damaged read reaches no
write). -/
def readS (o : FvdepCore.Project.FileObs) : State :=
  match readState o with
  | .valid st => st
  | _ => State.empty

/-- The effects a queue run may issue: the setting, the root's `lstat` + `mkdir`, the state lock +
its release, `state.json`'s read + replace, the clock, an output. -/
def QueueAllowed (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .grow (.mkroot r)) ∨
    (∃ r, e = .grow (.lock (lockPath r))) ∨
    (∃ r, e = .grow (.unlock (lockPath r))) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    e = .grow .now ∨ (∃ r b, e = .grow (.putState r b)) ∨ (∃ s, e = .out s) ∨ ∃ s, e = .err s

end FvdepAudit.Grow.Queue.Spec
