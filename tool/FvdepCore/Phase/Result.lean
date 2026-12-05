import FvdepCore.Sandbox

/-! A step's observation as the supervisor reads it (contract `docs/contracts/U5-sandbox.md` R8,
P5): the child's status, the frame descriptor 4 delivered, the step's result. Apart from
`FvdepCore.Phase` so the effect plans (`FvdepCore.Plan`) can carry a step's observation. -/

namespace FvdepCore.Phase

open FvdepCore.Sandbox

/-- The step's child as the frame records it (R8). -/
inductive Child where
  | exited (code : Nat)
  | signaled (signal : Nat)
  | notStarted (reason : String)
  deriving DecidableEq, Repr

/-- The helper's exit code for its child's status (R8). -/
def Child.helperExit : Child → Nat
  | .exited c => c
  | .signaled n => 128 + n
  | .notStarted _ => 127

/-- What descriptor 4 delivered (R3, R8). -/
inductive Frame where
  | missing
  | invalid
  | overflow
  | ok (child : Child) (complete : Bool)
  deriving DecidableEq, Repr

/-- What the supervisor observed of one step: bwrap's outcome (R6), the frame, whether the step hit
a size cap (a tmpfs full in the helper's sample after the child, or the export over its cap), + the
step's first diagnostic (B1, presentation). -/
structure StepResult where
  outcome : Outcome
  frame : Frame
  exhausted : Bool
  diagnostic : String
  deriving DecidableEq, Repr

end FvdepCore.Phase
