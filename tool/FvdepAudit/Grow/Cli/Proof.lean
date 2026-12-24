import FvdepAudit.Grow.Cli.Spec
import FvdepAudit.Grow.Run.Proof
import FvdepAudit.Protocol.Proof.Val

/-! `fvdep-grow`'s command line against C1 written apart (contract `docs/contracts/U13-growth.md`
C1): `parse` accepts exactly `GrowLine`, `fixed` = `FixedS` on every line outside it, `plan` routes
each parsed command to its plan + every other line to `fixed`'s outcome. -/

namespace FvdepAudit.Grow.Cli.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Cli
open FvdepAudit.Grow.Cli.Spec

theorem parseNat_iff (cs : List Char) (n : Nat) : Ids.parseNat cs = some n ↔ Ids.decimal n = cs :=
  ⟨FvdepAudit.Protocol.Proof.decimal_of_parseNat, fun h => h ▸ Ids.parseNat_decimal n⟩

theorem attemptArg_iff (s : String) (n : Nat) : attemptArg s = some n ↔ AttemptS s n := by
  unfold attemptArg AttemptS maxNext
  cases h : Ids.parseNat s.toList with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hd
    rw [← hd, Ids.parseNat_decimal] at h
    cases h
  | some m =>
    have hm := (parseNat_iff _ _).mp h
    by_cases hr : 1 ≤ m ∧ m ≤ 2147483648
    · simp only [hr, and_self, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hm, hr.1, hr.2⟩
      · rintro ⟨hd, -, -⟩
        exact Ids.decimal_inj (hm.trans hd.symm)
    · simp only [hr, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hd h1 h2
      have : m = n := Ids.decimal_inj (hm.trans hd.symm)
      subst this
      exact hr ⟨h1, h2⟩

theorem attempt_bind {α : Type} {s : String} {f : Nat → Option α} {x : α}
    (h : (attemptArg s).bind f = some x) : ∃ n, AttemptS s n ∧ f n = some x := by
  cases ha : attemptArg s with
  | none =>
    rw [ha] at h
    cases h
  | some n =>
    rw [ha] at h
    exact ⟨n, (attemptArg_iff s n).mp ha, h⟩

theorem attempt_map {α : Type} {s : String} {f : Nat → α} {x : α}
    (h : (attemptArg s).map f = some x) : ∃ n, AttemptS s n ∧ f n = x := by
  cases ha : attemptArg s with
  | none =>
    rw [ha] at h
    cases h
  | some n =>
    rw [ha] at h
    exact ⟨n, (attemptArg_iff s n).mp ha, Option.some.inj h⟩

theorem operand_iff (f : String) : operand f = true ↔ ∃ x r, f.toList = x :: r ∧ x ≠ '-' := by
  unfold operand
  split <;> simp_all

theorem parse_sound (args : List String) (c : Cmd) (h : parse args = some c) : GrowLine args c := by
  unfold parse at h
  split at h
  · rename_i t
    split at h
    · rename_i ht
      cases h
      exact Or.inl ⟨t, rfl, ht, rfl⟩
    · cases h
  · rename_i t
    split at h
    · rename_i ht
      cases h
      exact Or.inr (Or.inl ⟨t, rfl, ht, rfl⟩)
    · cases h
  · cases h
    exact Or.inr (Or.inr (Or.inl ⟨false, rfl, rfl⟩))
  · cases h
    exact Or.inr (Or.inr (Or.inl ⟨true, rfl, rfl⟩))
  · cases h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · rename_i f
    split at h
    · rename_i hf
      cases h
      obtain ⟨x, r, hxr, hx⟩ := (operand_iff f).mp hf
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, x, r, rfl, hxr, hx, rfl⟩))))
    · cases h
  · cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl, rfl⟩)))))
  · cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨true, rfl, rfl⟩)))))
  · cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  · rename_i s u
    obtain ⟨n, hs, hf⟩ := attempt_bind h
    split at hf
    · rename_i hu
      cases hf
      exact
        Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, n, u, rfl, hs, hu, rfl⟩)))))))
    · cases hf
  · rename_i s
    obtain ⟨n, hs, rfl⟩ := attempt_map h
    exact
      Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, n, rfl, hs, rfl⟩))))))))
  · rename_i s r
    obtain ⟨n, hs, hf⟩ := attempt_bind h
    split at hf
    · rename_i hr
      cases hf
      exact
        Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, n, r, rfl, hs, hr, rfl⟩)))))))))
    · cases hf
  · rename_i s r
    obtain ⟨n, hs, hf⟩ := attempt_bind h
    split at hf
    · rename_i hr
      cases hf
      exact
        Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr
                  (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, n, r, rfl, hs, hr, rfl⟩))))))))))
    · cases hf
  · rename_i s
    obtain ⟨n, hs, rfl⟩ := attempt_map h
    exact
      Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, n, rfl, hs, rfl⟩)))))))))))
  · cases h
    exact
      Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, rfl, rfl⟩)))))))))))
  · cases h
    exact
      Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨true, rfl, rfl⟩)))))))))))
  · cases h

theorem parse_complete (args : List String) (c : Cmd) (h : GrowLine args c) :
    parse args = some c := by
  rcases h with ⟨t, rfl, ht, rfl⟩ | ⟨t, rfl, ht, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨f, x, r, rfl, hxr, hx, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s, n, u, rfl, hs, hu, rfl⟩ |
    ⟨s, n, rfl, hs, rfl⟩ | ⟨s, n, r, rfl, hs, hr, rfl⟩ | ⟨s, n, r, rfl, hs, hr, rfl⟩ |
    ⟨s, n, rfl, hs, rfl⟩ | ⟨j, rfl, rfl⟩
  · simp [parse, ht]
  · simp [parse, ht]
  · cases j <;> rfl
  · rfl
  · simp [parse, (operand_iff f).mpr ⟨x, r, hxr, hx⟩]
  · cases j <;> rfl
  · rfl
  · simp [parse, (attemptArg_iff s n).mpr hs, hu]
  · simp [parse, (attemptArg_iff s n).mpr hs]
  · simp [parse, (attemptArg_iff s n).mpr hs, hr]
  · simp [parse, (attemptArg_iff s n).mpr hs, hr]
  · simp [parse, (attemptArg_iff s n).mpr hs]
  · cases j <;> rfl

/-- C1: `parse` accepts exactly `GrowLine`. -/
theorem parse_iff (args : List String) (c : Cmd) : parse args = some c ↔ GrowLine args c :=
  ⟨parse_sound args c, parse_complete args c⟩

theorem commandHelp_mem (c : String) (h : c ∈ commandWords) : ∃ x, commandHelp c = some x := by
  simp only [commandWords, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem mem_of_commandHelp (c : String) (h : c ∈ commandWords → False) : commandHelp c = none := by
  unfold commandHelp
  split
  all_goals
    first
    | rfl
    | exact absurd (by simp [commandWords]) h

/-- C1: every line `fixed` answers = `FixedS`. -/
theorem fixed_exact (args : List String) : FixedS args (fixed args) := by
  unfold fixed
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)
  · rename_i c
    cases hc : commandHelp c with
    | some h =>
      refine Or.inr (Or.inr (Or.inl ⟨c, h, rfl, ?_, hc, rfl⟩))
      unfold commandHelp at hc
      split at hc <;> (try cases hc) <;> simp [commandWords]
    | none =>
      refine Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simp, ?_, rfl⟩))
      intro c' he hm
      simp only [List.cons.injEq, and_true] at he
      subst he
      obtain ⟨x, hx⟩ := commandHelp_mem c hm
      rw [hc] at hx
      cases hx
  · rename_i h1 h2 h3 h4
    refine Or.inr (Or.inr (Or.inr ⟨fun e => h1 e, fun e => h2 e, fun e => h3 e, ?_, rfl⟩))
    intro c he _
    exact h4 c he

/-- C1: the plan of a line = its command's plan (`queue`: Q2–Q4; `rank`: K over SHA-256; `next`:
C3 over SHA-256; `start`: A3 over SHA-256 + SHA-512; `input`: A7 over SHA-256; `finish`: A6 over
SHA-256, its mode = the end + the reason; `attach`: A8 over SHA-256; `status`: C4 over SHA-256;
`admit`: A5 over SHA-256 + SHA-512), every line outside the grammar = `fixed`'s outcome written. -/
theorem plan_routes (args : List String) :
    (∀ t, parse args = some (.queueAdd t) → plan args = Queue.addPlan t) ∧
      (∀ t, parse args = some (.queueRemove t) → plan args = Queue.removePlan t) ∧
      (∀ j, parse args = some (.queueList j) → plan args = Queue.listPlan j) ∧
      (∀ f, parse args = some (.rank f) → plan args = Rank.plan sha f) ∧
      (∀ j, parse args = some (.next j) → plan args = Next.plan sha j) ∧
      (parse args = some .start → plan args = Start.plan sha sha512) ∧
      (∀ n u, parse args = some (.input n u) → plan args = Download.plan sha n u) ∧
      (∀ n, parse args = some (.admit n) → plan args = Judging.plan sha sha512 n) ∧
      (∀ n r,
        parse args = some (.finish n .decline r) → plan args = Finish.plan sha (.decline r) n) ∧
      (∀ n r,
        parse args = some (.finish n .abandon r) → plan args = Finish.plan sha (.abandon r) n) ∧
      (∀ n, parse args = some (.attach n) → plan args = Finish.plan sha .attach n) ∧
      (∀ j, parse args = some (.status j) → plan args = Overview.plan sha j) ∧
      (parse args = none → plan args = emit (fixed args)) :=
  ⟨(fun t h => by simp [plan, h]), (fun t h => by simp [plan, h]), (fun j h => by simp [plan, h]),
    (fun f h => by simp [plan, h]), (fun j h => by simp [plan, h]), (fun h => by simp [plan, h]),
    (fun n u h => by simp [plan, h]), (fun n h => by simp [plan, h]),
    (fun n r h => by simp [plan, h, How.mode]), (fun n r h => by simp [plan, h, How.mode]),
    (fun n h => by simp [plan, h]), (fun j h => by simp [plan, h]), (fun h => by simp [plan, h])⟩

end FvdepAudit.Grow.Cli.Proof
