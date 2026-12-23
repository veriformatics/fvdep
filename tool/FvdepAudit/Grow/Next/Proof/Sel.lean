import FvdepAudit.Grow.Next.Proof.Drive
import FvdepAudit.Grow.Rank.Proof

/-! E5 driven past the clock (contract `docs/contracts/U13-growth.md` C3, E5, G2, I5): `selectRun` =
`SelRun` — the local result at once, else the base read, then the staging + the requests (none for a
selection decided by the base alone), the staging's removal issued. -/

namespace FvdepAudit.Grow.Next.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Next.Spec FvdepAudit.Grow.Select.Spec
  FvdepAudit.Grow.Select.Proof FvdepAudit.Grow.Run.Proof FvdepAudit.Grow.Rank.Spec
  FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec
open FvdepAudit.Index.Command.Proof (runs_fit)

theorem empty_iff (st : State) :
    (st.queue.isEmpty && st.ranking.isNone) = true ↔ st.queue = [] ∧ st.ranking = none := by
  simp [List.isEmpty_iff, Option.isNone_iff_eq_none]

/-- E5's local result = `select`'s decided value from any earlier answers; none = `select` waits
on the base. -/
theorem select_local (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer Registry.Doc)) :
    (∀ o, localS c st now = some o → select c st snap now memo = .done o) ∧
      (localS c st now = none →
        ∃ k : IndexFile → Sel Registry.Doc, select c st snap now memo = .base k) := by
  unfold select localS
  rw [live_eq, FvdepAudit.Grow.Budget.Proof.budget_eq, budget_settled]
  rcases liveS now st with _ | a
  · rcases budgetS c st.attempts now with s | r
    · exact
        ⟨fun o h => by
          cases h; rfl, fun h => nomatch h⟩
    · by_cases hq : st.queue = [] ∧ st.ranking = none
      · have hq' := (empty_iff st).mpr hq
        refine ⟨fun o h => ?_, fun h => ?_⟩
        · simp only [hq, and_self, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [hq', ↓reduceIte]
        · simp only [hq, and_self, ↓reduceIte, reduceCtorEq] at h
      · have hq' : (st.queue.isEmpty && st.ranking.isNone) = false := by
          cases e : (st.queue.isEmpty && st.ranking.isNone)
          · rfl
          · exact absurd ((empty_iff st).mp e) hq
        refine ⟨fun o h => ?_, fun _ => ?_⟩
        · simp only [hq, ↓reduceIte, reduceCtorEq] at h
        · simp only [hq', Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
  · exact
      ⟨fun o h => by
        cases h; rfl, fun h => nomatch h⟩

/-- `select`'s base continuation: a base-free selection for every base. -/
theorem select_base (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer Registry.Doc)) {k : IndexFile → Sel Registry.Doc}
    (hk : select c st snap now memo = .base k) : (∀ b, BaseFree (k b)) ∧ ∀ b, Fresh [] (k b) := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · rcases select_shape c st snap now memo with ⟨o, ho, _⟩ | ⟨_, _, _, k', hk', hbf⟩
    · rw [hk] at ho
      cases ho
    · rw [hk] at hk'
      cases hk'
      exact hbf b
  · have hf := select_fresh c st snap now memo
    rw [hk] at hf
    cases hf with
    | base _ _ h => exact h b

/-- The selection's spec over the base `b`: the trace of `select`'s base continuation. -/
theorem selectS_base {c : Config} {st : State} {snap : Option Snapshot} {now : Nat}
    {memo : List (Req × Answer Registry.Doc)} {k : IndexFile → Sel Registry.Doc}
    (hk : select c st snap now memo = .base k) (b : IndexFile) (ans : Req → Answer Registry.Doc)
    (asks : List Req) (o : Out Registry.Doc) :
    SelectS c st snap now memo b ans asks o ↔ (k b).trace b ans = (asks, o) := by
  rw [← select_iff, hk]
  rfl

theorem runs_out (o : Outcome) (rest : Evs) (res : Outcome) :
    Plan.Runs (Plan.pure o) rest (some res) ↔ rest = [] ∧ res = o := by
  simp only [Plan.runs_pure_iff, Option.some.injEq, eq_comm]

theorem plain_iff (u : String) : Rank.plainName u = true ↔ PlainS u :=
  FvdepAudit.Grow.Rank.Proof.plainName_iff u

/-- The staging + the requests of a selection waiting on request `r`: the staging asked (a fault =
io; a non-plain answer = internal), the drive in it, the staging's removal issued. -/
theorem runs_requests_ask (root : String) (b : IndexFile) (r : Req)
    (k : Answer Registry.Doc → Sel Registry.Doc) (evs : Evs)
    (x : Except Outcome (Out Registry.Doc)) :
    Plan.Runs (requests root b (.ask r k)) evs (some x) ↔
      Asked (.stage root) Grow.Response.staged evs fun s rest =>
        match s with
        | .error why => rest = [] ∧ x = .error (refusal [Rank.stageText root why])
        | .ok u =>
          ¬PlainS u ∧ rest = [] ∧ x = .error (refusal [internalText "the staging"]) ∨
            PlainS u ∧
              ∃ evsD w o acc',
                rest = evsD ++ [(.grow (.unstage (root ++ "/stage/" ++ u)), .grow (.written w))] ∧
                  Plan.Runs (drive (root ++ "/stage/" ++ u) b (.ask r k) []) evsD (some (o, acc')) ∧
                  x = .ok o := by
  show Plan.Runs (ask (.stage root) Grow.Response.staged? _ _) evs (some x) ↔ _
  refine runs_ask _ _ Grow.Response.staged (fit_stage _) (fun _ => rfl) _ _ evs x _ fun s rest => ?_
  cases s with
  | error why => simp only [Plan.runs_pure_iff, Option.some.injEq]
  | ok u =>
    dsimp only
    by_cases hp : Rank.plainName u = true
    · have hP : PlainS u := (plain_iff u).mp hp
      simp only [hp, ↓reduceIte, hP, not_true_eq_false, false_and, true_and, false_or]
      rw [Plan.runs_bind_some]
      constructor
      · rintro ⟨evsD, e', ⟨o, acc'⟩, rfl, hD, hU⟩
        rw [runs_fit (C := fun w => .grow (.written w))] at hU
        · obtain ⟨w, post, rfl, hU⟩ := hU
          rw [Plan.runs_pure_iff] at hU
          obtain ⟨rfl, hx⟩ := hU
          exact ⟨evsD, w, o, acc', rfl, hD, Option.some.inj hx⟩
        · intro resp
          rw [fits_grow]
          constructor
          · rintro ⟨r, rfl, hr⟩
            obtain ⟨y, rfl⟩ := (fit_unstage _ r).mp hr
            exact ⟨y, rfl⟩
          · rintro ⟨y, rfl⟩
            exact ⟨_, rfl, (fit_unstage _ _).mpr ⟨y, rfl⟩⟩
      · rintro ⟨evsD, w, o, acc', rfl, hD, rfl⟩
        refine
          ⟨evsD, [(.grow (.unstage (root ++ "/stage/" ++ u)), .grow (.written w))], (o, acc'), rfl,
            hD, ?_⟩
        exact
          Plan.Runs.step _ _ _ _ _ ((fits_grow _ _).mpr ⟨_, rfl, (fit_unstage _ _).mpr ⟨w, rfl⟩⟩)
            (.done _)
    · have hP : ¬PlainS u := fun h => hp ((plain_iff u).mpr h)
      have hf : Rank.plainName u = false := by simpa using hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hP, not_false_eq_true, true_and, false_and,
        or_false, Plan.runs_pure_iff, Option.some.injEq]

/-- The lines after the requests: a refusal as it stands, an outcome as `report`'s lines. -/
theorem runs_lines (st : State) (now : Nat) (x : Except Outcome (Out Registry.Doc)) (rest : Evs)
    (res : Outcome) :
    Plan.Runs
        ((fun
            | .error o => Plan.pure o
            | .ok o => Plan.pure (report st now o) :
            Except Outcome (Out Registry.Doc) → Plan Outcome)
          x)
        rest (some res) ↔
      rest = [] ∧
        res =
          (match x with
          | .error o => o
          | .ok o => report st now o) := by
  cases x <;> exact runs_out _ rest res

/-- C3 + E5 past the clock (`selectRun`) = `SelRun`. -/
theorem runs_selectRun (base : Plan (Except Outcome IndexFile)) (root : String) (cfg : Config)
    (st : State) (snap : Option Snapshot) (now : Nat) (evs : Evs) (res : Outcome) :
    Plan.Runs (selectRun base root cfg st snap now) evs (some res) ↔
      SelRun base root cfg st snap now evs res := by
  unfold selectRun SelRun
  rcases hloc : localS cfg st now with _ | o
  · obtain ⟨k, hk⟩ := (select_local cfg st snap now []).2 hloc
    obtain ⟨hbf, hfr⟩ := select_base cfg st snap now [] hk
    rw [hk]
    dsimp only
    rw [Plan.runs_bind_some]
    refine
      exists_congr fun evsB =>
        exists_congr fun rest =>
          exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => ?_
    cases r with
    | error o => exact runs_out o rest res
    | ok b =>
      dsimp only [withBase]
      simp only [selectS_base hk b]
      generalize hkb : k b = s at hbf hfr
      have hb := hbf b
      have hf := hfr b
      rw [hkb] at hb hf
      cases hb with
      | done o' =>
        show Plan.Runs (Plan.pure (report st now o')) rest (some res) ↔ _
        rw [runs_out]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨fun _ => .unavailable, [], o', rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · rintro ⟨ans, asks, o, ht, h⟩
          simp only [Sel.trace, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          rcases h with ⟨_, rfl, rfl⟩ | ⟨hne, _⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd rfl hne
      | ask r' k' _ =>
        rw [Plan.runs_bind_some]
        have hne : ∀ ans : Req → Answer Registry.Doc, ((Sel.ask r' k').trace b ans).1 ≠ [] :=
          fun _ => List.cons_ne_nil _ _
        constructor
        · rintro ⟨e₁, e₂, x, rfl, hreq, hg⟩
          rw [runs_requests_ask] at hreq
          obtain ⟨s, rest1, rfl, hs⟩ := hreq
          cases s with
          | error why =>
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨rfl, rfl⟩ := (runs_out _ e₂ res).mp hg
            exact ⟨fun _ => .unavailable, _, _, rfl, Or.inr ⟨hne _, .error why, [], rfl, rfl, rfl⟩⟩
          | ok u =>
            rcases hs with ⟨hnp, rfl, rfl⟩ | ⟨hP, evsD, w, o, acc', rfl, hD, rfl⟩
            · obtain ⟨rfl, rfl⟩ := (runs_out _ e₂ res).mp hg
              exact
                ⟨fun _ => .unavailable, _, _, rfl,
                  Or.inr ⟨hne _, .ok u, [], rfl, Or.inl ⟨hnp, rfl, rfl⟩⟩⟩
            · obtain ⟨rfl, rfl⟩ := (runs_out _ e₂ res).mp hg
              obtain ⟨ans, hreqs, hout⟩ := drive_sound _ b hf evsD [] o acc' hD
              refine
                ⟨ans, _, _, rfl,
                  Or.inr ⟨hne _, .ok u, evsD ++ [_], by simp, Or.inr ⟨hP, evsD, w, rfl, hreqs, ?_⟩⟩⟩
              rw [← hout]
              rfl
        · rintro ⟨ans, asks, o, ht, (⟨rfl, _, _⟩ | ⟨_, s, rest2, rfl, hs⟩)⟩
          · exact absurd (congrArg Prod.fst ht) (hne ans)
          · cases s with
            | error why =>
              obtain ⟨rfl, rfl⟩ := hs
              refine
                ⟨[(.grow (.stage root), .grow (.staged (.error why)))], [],
                  .error (refusal [Rank.stageText root why]), rfl, ?_, ?_⟩
              · rw [runs_requests_ask]
                exact ⟨.error why, [], rfl, rfl, rfl⟩
              · exact (runs_out _ _ _).mpr ⟨rfl, rfl⟩
            | ok u =>
              rcases hs with ⟨hnp, rfl, rfl⟩ | ⟨hP, evsR, w, rfl, hreqs, rfl⟩
              · refine
                  ⟨[(.grow (.stage root), .grow (.staged (.ok u)))], [],
                    .error (refusal [internalText "the staging"]), rfl, ?_, ?_⟩
                · rw [runs_requests_ask]
                  exact ⟨.ok u, [], rfl, Or.inl ⟨hnp, rfl, rfl⟩⟩
                · exact (runs_out _ _ _).mpr ⟨rfl, rfl⟩
              · obtain ⟨acc', hD⟩ :=
                  drive_complete (root ++ "/stage/" ++ u) b ans (.ask r' k') evsR []
                    (by
                      rw [ht]; exact hreqs)
                rw [ht] at hD
                refine
                  ⟨(.grow (.stage root), .grow (.staged (.ok u))) ::
                      (evsR ++ [(.grow (.unstage (root ++ "/stage/" ++ u)), .grow (.written w))]),
                    [], .ok o, by simp, ?_, ?_⟩
                · rw [runs_requests_ask]
                  exact ⟨.ok u, _, rfl, Or.inr ⟨hP, evsR, w, o, acc', rfl, hD, rfl⟩⟩
                · exact (runs_out _ _ _).mpr ⟨rfl, rfl⟩
  · rw [(select_local cfg st snap now []).1 o hloc]
    exact runs_out _ evs res

end FvdepAudit.Grow.Next.Proof
