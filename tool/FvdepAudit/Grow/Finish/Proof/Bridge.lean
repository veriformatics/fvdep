import FvdepAudit.Grow.Download.Proof.Bridge
import FvdepAudit.Grow.Drop.Proof
import FvdepAudit.Grow.Finish.Spec

/-! `fvdep-grow finish` + `attach`'s pieces against the spec (contract
`docs/contracts/U13-growth.md` A4, A6, A8, R3): the mode (`attaches` = `attachesS`, `move` =
`moveS`), the preflight's fence as `FenceS` names it, the commit's decision (`decide` =
`decideS`). -/

namespace FvdepAudit.Grow.Finish.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Finish.Spec FvdepAudit.Grow.Move.Spec
  FvdepAudit.Grow.Drop.Spec

/-- A4 + A8: the shipped fence mode = `attachesS`. -/
theorem attaches_eq (m : Finish.Mode) : m.attaches = attachesS m := by cases m <;> rfl

/-- A6 + A8: the shipped change = `moveS`. -/
theorem move_eq (n : Nat) (fs : List Rec) (m : Finish.Mode) : m.move n fs = moveS n fs m := by
  cases m <;> rfl

/-- A4: the fence's outcome, as `FenceS` names it. -/
theorem exists_fence (b : Bool) (as : List Attempt) (n now : Nat)
    (M : Except FenceStop Attempt → Prop) :
    (∃ r, FenceS b as n now r ∧ M r) ↔ M (fence b as n now) := by
  constructor
  · rintro ⟨r, hr, hm⟩
    rw [(FvdepAudit.Grow.Move.Proof.fence_iff b as n now r).mpr hr]
    exact hm
  · intro h
    exact ⟨_, (FvdepAudit.Grow.Move.Proof.fence_iff b as n now _).mp rfl, h⟩

/-- A6 + A8: the commit's decision = `decideS`. -/
theorem decide_eq (cfg : Config) (m : Finish.Mode) (n : Nat) (items : List Drop.Item) (d : Dirs)
    (st : State) (now : Nat) :
    Finish.decide cfg m n items d st now = decideS cfg m n items d st now := by
  simp only [Finish.decide, decideS, attaches_eq, move_eq, FvdepAudit.Grow.Drop.Proof.fresh_eq,
    FvdepAudit.Grow.Drop.Proof.recs_eq, FvdepAudit.Grow.Move.Proof.step_eq,
    FvdepAudit.Grow.Download.Proof.removals_eq, FvdepAudit.Grow.Drop.Proof.copies_eq]
  cases fence (attachesS m) st.attempts n now with
  | error s => rfl
  | ok a =>
    dsimp only
    cases freshS a.files items with
    | error l => rfl
    | ok new =>
      dsimp only
      cases stepS cfg st now (moveS n (recsS new) m) with
      | error e => cases e <;> rfl
      | ok next =>
        dsimp only
        cases next.attempts.find? (·.n == n) <;> rfl

end FvdepAudit.Grow.Finish.Proof
