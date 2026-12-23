import FvdepAudit.Grow.Judging.Proof.Bridge

/-! `fvdep-grow admit`'s commit decision (contract `docs/contracts/U13-growth.md` A2, A4, A5, R1,
R3, R4, S7): a write = a stop's `stops` entry or an end with its record, copies + refs
(`growAdmitCommit`); a write follows the fence passing at the commit's reading (`fenceAdmit`:
A4's `fenceExact` for `admit`). -/

namespace FvdepAudit.Grow.Judging.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Ids (Commit)
open FvdepCore.Grow.Classify (Class)
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Judging.Spec FvdepAudit.Grow.Move.Spec
  FvdepAudit.Grow.Drop.Spec

/-- A5 + A2 (`growAdmitCommit`): a write decision of the commit = `GrowAdmitCommitS`. -/
theorem grow_admit_commit (cfg : Config) (n : Nat) (tip : Commit) (c : Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs) (st : State) (now : Nat)
    (next : State) (ops : List Op) (refs : List RefOp) (lines : List String)
    (hd : Judging.decide cfg n tip c out record rh items d st now = .write next ops refs lines) :
    GrowAdmitCommitS cfg n tip c out record rh items d st now next ops refs lines := by
  rw [decide_eq] at hd
  unfold decideS at hd
  split at hd
  · cases hd
  · rename_i a ha
    have hf := (FvdepAudit.Grow.Move.Proof.fence_iff _ _ _ _ _).mp ha
    split at hd
    · rename_i k t hk
      split at hd
      · cases hd
      · cases hd
      · cases hd
      · rename_i next' hs
        cases hd
        exact ⟨a, hf, rfl, Or.inl ⟨k, t, hk, hs, rfl, rfl⟩⟩
    · rename_i hk
      split at hd
      · cases hd
      · rename_i cl hcl
        split at hd
        · cases hd
        · rename_i new hn
          split at hd
          · cases hd
          · cases hd
          · cases hd
          · rename_i next' hs
            split at hd
            · rename_i a' ha'
              cases hd
              exact
                ⟨a, hf, rfl,
                  Or.inr
                    ⟨cl, new, a', hk, hcl, hn, hs,
                      (FvdepAudit.Grow.Move.Proof.find_iff _ _ _).mp ha', rfl, rfl⟩⟩
            · cases hd

/-- A4 (`fenceAdmit`: `fenceExact` for `admit`): a write decision of `admit`'s commit follows the
fence passing at the commit's reading — the first attempt numbered `n` open, its lease after
`now`. -/
theorem fence_admit (cfg : Config) (n : Nat) (tip : Commit) (c : Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs) (st : State) (now : Nat)
    (next : State) (ops : List Op) (refs : List RefOp) (lines : List String)
    (hd : Judging.decide cfg n tip c out record rh items d st now = .write next ops refs lines) :
    ∃ a, FirstN st.attempts n a ∧ a.ended = none ∧ now < a.lease := by
  obtain ⟨_, hS, _⟩ :=
    grow_admit_commit cfg n tip c out record rh items d st now next ops refs lines hd
  cases hS with
  | live hfa he hlt => exact ⟨_, hfa, he, hlt⟩
  | attached _ _ _ hat => cases hat

end FvdepAudit.Grow.Judging.Proof
