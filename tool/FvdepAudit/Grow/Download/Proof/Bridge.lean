import FvdepAudit.Grow.Download.Spec
import FvdepAudit.Grow.Move.Proof.Step

/-! `fvdep-grow input`'s pieces against the spec (contract `docs/contracts/U13-growth.md` A4, A7,
F3): the preflight's check (`admits` = `AdmitsS`), the next input's position (`nextPosS`), F3's
removals (`removals` = `removalsS`), the commit's decision (`decide` = `decideS`). -/

namespace FvdepAudit.Grow.Download.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Download.Spec FvdepAudit.Grow.Move.Spec
  FvdepAudit.Grow.Overview.Spec

/-- A4 + A7: the preflight's check = `AdmitsS` (the attempt dropped). -/
theorem admits_iff (st : State) (n now : Nat) (r : Except String Unit) :
    (Download.admits st n now).map (fun _ => ()) = r ↔ AdmitsS st n now r := by
  unfold Download.admits AdmitsS
  cases hf : fence false st.attempts n now with
  | error
    s =>
    have hS := (FvdepAudit.Grow.Move.Proof.fence_iff false st.attempts n now (.error s)).mp hf
    dsimp only [Except.map]
    constructor
    · rintro rfl
      exact Or.inl ⟨s, hS, rfl⟩
    · rintro (⟨s', hS', rfl⟩ | ⟨a, hA, _⟩)
      · cases FvdepAudit.Grow.Move.Proof.fence_unique hS hS'
        rfl
      · cases FvdepAudit.Grow.Move.Proof.fence_unique hS hA
  | ok a =>
    have hS := (FvdepAudit.Grow.Move.Proof.fence_iff false st.attempts n now (.ok a)).mp hf
    by_cases hl : a.inputs.length < 16
    · simp only [hl, ↓reduceIte, Except.map]
      constructor
      · rintro rfl
        exact Or.inr ⟨a, hS, Or.inl ⟨hl, rfl⟩⟩
      · rintro (⟨s', hS', rfl⟩ | ⟨a', hA', (⟨_, rfl⟩ | ⟨hge, rfl⟩)⟩)
        · cases FvdepAudit.Grow.Move.Proof.fence_unique hS hS'
        · rfl
        · cases FvdepAudit.Grow.Move.Proof.fence_unique hS hA'
          exact absurd hl (Nat.not_lt.mpr hge)
    · simp only [hl, ↓reduceIte, Except.map]
      constructor
      · rintro rfl
        exact Or.inr ⟨a, hS, Or.inr ⟨Nat.le_of_not_lt hl, rfl⟩⟩
      · rintro (⟨s', hS', rfl⟩ | ⟨a', hA', (⟨hlt, rfl⟩ | ⟨_, rfl⟩)⟩)
        · cases FvdepAudit.Grow.Move.Proof.fence_unique hS hS'
        · cases FvdepAudit.Grow.Move.Proof.fence_unique hS hA'
          exact absurd hlt hl
        · rfl

/-- A4 + A7: the preflight's outcome, as `AdmitsS` names it. -/
theorem exists_admits (st : State) (n now : Nat) (M : Except String Unit → Prop) :
    (∃ r, AdmitsS st n now r ∧ M r) ↔ M ((Download.admits st n now).map fun _ => ()) := by
  constructor
  · rintro ⟨r, hr, hm⟩
    rw [(admits_iff st n now r).mpr hr]
    exact hm
  · intro h
    exact ⟨_, (admits_iff st n now _).mp rfl, h⟩

/-- A7: the shipped position of the next input = `nextPosS`. -/
theorem nextPos_eq (as : List Attempt) (n : Nat) :
    ((as.find? (·.n == n)).map (·.inputs.length)).getD 0 + 1 = nextPosS as n := by
  unfold nextPosS
  cases as.find? (·.n == n) <;> rfl

/-- F3: the shipped strays = the spec's (their texts agree by definition). -/
theorem strays_eq (a : Attempt) (d : Dirs) : Overview.attemptStrays a d = attemptStraysS a d := rfl

/-- F3 at the commit: the shipped removals = `removalsS`. -/
theorem removals_eq (a : Attempt) (d : Dirs) : Download.removals a d = removalsS a d := by
  unfold Download.removals removalsS
  rw [strays_eq]
  congr 1

/-- A7: the commit's decision = `decideS`. -/
theorem decide_eq (cfg : Config) (n : Nat) (url : String) (b : ByteArray) (h : String) (d : Dirs)
    (st : State) (now : Nat) :
    Download.decide cfg n url b h d st now = decideS cfg n url b h d st now := by
  simp only [Download.decide, nextPos_eq]
  simp only [decideS, FvdepAudit.Grow.Move.Proof.step_eq, removals_eq, opsS]
  cases
    stepS cfg st now
      (.input n (.stored now b.size (Download.nameOf (nextPosS st.attempts n) url) h url)) with
  | error e => cases e <;> rfl
  | ok next =>
    dsimp only
    cases next.attempts.find? (·.n == n) <;> rfl

end FvdepAudit.Grow.Download.Proof
