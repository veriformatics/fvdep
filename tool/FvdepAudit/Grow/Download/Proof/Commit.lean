import FvdepAudit.Grow.Download.Proof.Bridge

/-! `fvdep-grow input`'s commit decision (contract `docs/contracts/U13-growth.md` A2, A4, A7): a
write = A7's change at the commit's clock reading, its files, no ref (`inputCommit`); a write
follows the fence passing at that reading (`fenceInput`: A4's `fenceExact` for `input`). -/

namespace FvdepAudit.Grow.Download.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Download.Spec FvdepAudit.Grow.Move.Spec
  FvdepAudit.Grow.State.Spec

/-- A7's change, as `stepS` states it: a successful `input` = the fence passing, a free slot, a new
name + the next state. -/
theorem stepS_input_ok {cfg : Config} {st : State} {now n : Nat} {i : Input} {next : State}
    (h : stepS cfg st now (.input n i) = .ok next) :
    ∃ a,
      fence false st.attempts n now = .ok a ∧
        a.inputs.length < 16 ∧
        inputNameS i ∉ a.inputs.map inputNameS ∧
        next =
          { st with
            attempts := atS n (fun b => { b with inputs := b.inputs ++ [i] }) st.attempts } := by
  simp only [stepS] at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i hn
        cases h
        exact ⟨a, ha, Nat.lt_of_not_le hl, hn, rfl⟩

/-- A4: the attempt `f` changes keeps the first place of its number. -/
theorem firstN_atS {as : List Attempt} {n : Nat} {a : Attempt} (f : Attempt → Attempt)
    (hf : ∀ b, (f b).n = b.n) (h : FirstN as n a) : FirstN (atS n f as) n (f a) := by
  obtain ⟨pre, post, rfl, ha, hpre⟩ := h
  have hp : pre.map (fun b => if b.n = n then f b else b) = pre := by
    conv =>
      rhs; rw [← List.map_id pre]
    exact List.map_congr_left fun b hb => by simp [hpre b hb]
  refine ⟨pre, post.map fun b => if b.n = n then f b else b, ?_, (hf a).trans ha, hpre⟩
  unfold atS
  rw [List.map_append, List.map_cons, hp]
  simp [ha]

/-- A7: the next state's first attempt numbered `n` = attempt `n` with the input appended. -/
theorem find_atS_input {as : List Attempt} {n : Nat} {a : Attempt} (i : Input) (h : FirstN as n a) :
    (atS n (fun b => { b with inputs := b.inputs ++ [i] }) as).find? (·.n == n) =
      some { a with inputs := a.inputs ++ [i] } :=
  (FvdepAudit.Grow.Move.Proof.find_iff _ n _).mpr (firstN_atS _ (fun _ => rfl) h)

/-- A7 + A2 (`inputCommit`): a write decision of `input`'s commit = `InputCommitS`. -/
theorem input_commit (cfg : Config) (n : Nat) (url : String) (b : ByteArray) (h : String) (d : Dirs)
    (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String)
    (hd : Download.decide cfg n url b h d st now = .write next ops refs out) :
    InputCommitS n url b h d st now next ops refs out := by
  rw [decide_eq] at hd
  unfold decideS at hd
  split at hd
  · cases hd
  · cases hd
  · cases hd
  · cases hd
  · rename_i next' hs
    obtain ⟨a, hf, hl, hn, rfl⟩ := stepS_input_ok hs
    have hS := (FvdepAudit.Grow.Move.Proof.fence_iff false st.attempts n now (.ok a)).mp hf
    have hfa : FirstN st.attempts n a := by
      cases hS with
      | live hfa _ _ => exact hfa
      | attached _ _ _ hat => cases hat
    have hpos : nextPosS st.attempts n = a.inputs.length + 1 := by
      unfold nextPosS
      rw [(FvdepAudit.Grow.Move.Proof.find_iff st.attempts n a).mpr hfa]
    simp only [find_atS_input _ hfa] at hd
    cases hd
    rw [hpos] at hn
    simp only [hpos]
    exact ⟨a, hS, hl, hn, rfl, rfl, rfl, rfl⟩

/-- A4 (`fenceInput`: `fenceExact` for `input`): a write decision of `input`'s commit follows the
fence passing at the commit's reading — the first attempt numbered `n` open, its lease after
`now`. -/
theorem fence_input (cfg : Config) (n : Nat) (url : String) (b : ByteArray) (h : String) (d : Dirs)
    (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String)
    (hd : Download.decide cfg n url b h d st now = .write next ops refs out) :
    ∃ a, FirstN st.attempts n a ∧ a.ended = none ∧ now < a.lease := by
  obtain ⟨_, hS, _⟩ := input_commit cfg n url b h d st now next ops refs out hd
  cases hS with
  | live hfa he hlt => exact ⟨_, hfa, he, hlt⟩
  | attached _ _ _ hat => cases hat

end FvdepAudit.Grow.Download.Proof
