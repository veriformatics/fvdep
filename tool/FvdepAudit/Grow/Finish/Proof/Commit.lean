import FvdepAudit.Grow.Finish.Proof.Bridge

/-! `fvdep-grow finish` + `attach`'s commit decision (contract `docs/contracts/U13-growth.md` A2,
A4, A6, A8, R3): a write = the mode's change at the commit's clock reading over the new files, the
removals + copies, no ref (`finishCommit`); nothing written = an `attach` with no new file
(`attachKeep`); a write follows the fence passing at that reading (`fenceFinish`, `fenceAttach`:
A4's `fenceExact` for `finish` + `attach`). -/

namespace FvdepAudit.Grow.Finish.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Finish.Spec FvdepAudit.Grow.Move.Spec
  FvdepAudit.Grow.Drop.Spec

/-- A6 + A8 + A2 (`finishCommit`): a write decision of the commit = `FinishCommitS`. -/
theorem finish_commit (cfg : Config) (m : Finish.Mode) (n : Nat) (items : List Drop.Item) (d : Dirs)
    (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String)
    (hd : Finish.decide cfg m n items d st now = .write next ops refs out) :
    FinishCommitS cfg m n items d st now next ops refs out := by
  rw [decide_eq] at hd
  unfold decideS at hd
  split at hd
  · cases hd
  · rename_i a ha
    split at hd
    · cases hd
    · rename_i new hn
      split at hd
      · cases hd
      · cases hd
      · cases hd
      · rename_i next' hs
        split at hd
        · cases hd
        · rename_i hk
          split at hd
          · rename_i a' ha'
            cases hd
            refine
              ⟨a, new, a', (FvdepAudit.Grow.Move.Proof.fence_iff _ _ _ _ _).mp ha, hn, ?_, hs,
                (FvdepAudit.Grow.Move.Proof.find_iff _ _ _).mp ha', rfl, rfl, rfl⟩
            cases hm : attachesS m
            · exact Or.inl rfl
            · refine Or.inr fun he => ?_
              subst he
              simp [hm] at hk
          · cases hd

/-- A8 (`attachKeep`): nothing written at the commit = an `attach` whose items name no new file
of the attempt passing A4's `attach` exception; no line. -/
theorem attach_keep (cfg : Config) (m : Finish.Mode) (n : Nat) (items : List Drop.Item) (d : Dirs)
    (st : State) (now : Nat) (out : List String)
    (hd : Finish.decide cfg m n items d st now = .keep out) : KeepS m n items st now out := by
  rw [decide_eq] at hd
  unfold decideS at hd
  split at hd
  · cases hd
  · rename_i a ha
    split at hd
    · cases hd
    · rename_i new hn
      split at hd
      · cases hd
      · cases hd
      · cases hd
      · split at hd
        · rename_i hk
          cases hd
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hk
          obtain ⟨hm, rfl⟩ := hk
          rw [hm] at ha
          exact ⟨hm, rfl, a, (FvdepAudit.Grow.Move.Proof.fence_iff _ _ _ _ _).mp ha, hn⟩
        · split at hd <;> cases hd

/-- A4 (`fenceFinish`: `fenceExact` for `finish`): a write decision of `finish`'s commit
follows the fence passing at the commit's reading — the first attempt numbered `n` open, its lease
after `now`. -/
theorem fence_finish (cfg : Config) (why : String) (m : Finish.Mode) (n : Nat)
    (items : List Drop.Item) (d : Dirs) (st : State) (now : Nat) (next : State) (ops : List Op)
    (refs : List RefOp) (out : List String) (hm : m = .decline why ∨ m = .abandon why)
    (hd : Finish.decide cfg m n items d st now = .write next ops refs out) :
    ∃ a, FirstN st.attempts n a ∧ a.ended = none ∧ now < a.lease := by
  obtain ⟨_, _, _, hS, _⟩ := finish_commit cfg m n items d st now next ops refs out hd
  have hf : attachesS m = false := by rcases hm with rfl | rfl <;> rfl
  rw [hf] at hS
  cases hS with
  | live hfa he hlt => exact ⟨_, hfa, he, hlt⟩
  | attached _ _ _ hat => cases hat

/-- A4 + A8 (`fenceAttach`: `fenceExact` for `attach`): a write decision of `attach`'s commit
follows the fence passing at the commit's reading — the first attempt numbered `n` open with its
lease after `now`, or ended other than `superseded` (A8's exception). -/
theorem fence_attach (cfg : Config) (n : Nat) (items : List Drop.Item) (d : Dirs) (st : State)
    (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String)
    (hd : Finish.decide cfg .attach n items d st now = .write next ops refs out) :
    ∃ a,
      FirstN st.attempts n a ∧
        (a.ended = none ∧ now < a.lease ∨ ∃ e, a.ended = some e ∧ e.result ≠ .superseded) := by
  obtain ⟨_, _, _, hS, _⟩ := finish_commit cfg .attach n items d st now next ops refs out hd
  cases hS with
  | live hfa he hlt => exact ⟨_, hfa, Or.inl ⟨he, hlt⟩⟩
  | attached hfa he hr _ => exact ⟨_, hfa, Or.inr ⟨_, he, hr⟩⟩

end FvdepAudit.Grow.Finish.Proof
