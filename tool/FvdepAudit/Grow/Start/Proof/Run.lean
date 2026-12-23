import FvdepAudit.Grow.Next.Proof
import FvdepAudit.Grow.Start.Proof.Bridge

/-! `fvdep-grow start` against its relations (contract `docs/contracts/U13-growth.md` A2, A3, B6,
E5, E6, F1, F3, G2, I3, S1, S4–S6): a completed run = `StartRun`, an interrupted run a prefix of
one. -/

namespace FvdepAudit.Grow.Start.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Start FvdepCore.Ids FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Start.Spec FvdepAudit.Grow.Next.Spec
  FvdepAudit.Grow.Select.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Run.Proof
  FvdepAudit.Grow.Rank.Spec
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends)
open FvdepAudit.Grow.Next.Proof (runs_out plain_iff select_local select_base selectS_base
  runs_withSnapshot)

theorem runs_unstageThen (dir : String) (k : Plan Outcome) (evs : Evs) (res : Outcome)
    (Q : Evs → Prop) (hk : ∀ rest, Plan.Runs k rest (some res) ↔ Q rest) :
    Plan.Runs (unstageThen dir k) evs (some res) ↔
      ∃ w rest, evs = (.grow (.unstage dir), .grow (.written w)) :: rest ∧ Q rest := by
  unfold unstageThen
  rw [runs_fit (C := fun w => .grow (.written w))]
  · exact exists_congr fun w => exists_congr fun rest => and_congr_right fun _ => hk rest
  · intro resp
    rw [fits_grow]
    constructor
    · rintro ⟨r, rfl, hr⟩
      obtain ⟨y, rfl⟩ := (fit_unstage _ r).mp hr
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl, (fit_unstage _ _).mpr ⟨y, rfl⟩⟩

theorem runs_unstage_out (dir : String) (y : Outcome) (evs : Evs) (res : Outcome) :
    Plan.Runs (unstageThen dir (.pure y)) evs (some res) ↔
      ∃ w, evs = [(.grow (.unstage dir), .grow (.written w))] ∧ res = y := by
  rw [runs_unstageThen dir _ evs res (fun rest => rest = [] ∧ res = y) fun rest =>
      runs_out y rest res]
  constructor
  · rintro ⟨w, rest, rfl, rfl, rfl⟩
    exact ⟨w, rfl, rfl⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨w, [], rfl, rfl, rfl⟩

/-- A2 past the archives over the staged value of the spec's outcome. -/
theorem runs_committedOf (sha : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (cand : Cand) (key : String)
    (doc : Registry.Doc) (changed : Plan Outcome) (res : Outcome) (Changed : Evs → Prop)
    (hc : ∀ rest, Plan.Runs changed rest (some res) ↔ Changed rest)
    (x : Except Outcome (ByteArray × SrcS)) (evs : Evs) :
    Plan.Runs (committed root cfg s0 base (cand.pick key) changed (stagedOf sha cand.req doc x)) evs
        (some res) ↔
      match x with
      | .error y => evs = [] ∧ res = y
      | .ok (pkg, src) =>
        CommitOnRun root ⟨some cfg.minFree, true⟩ (sameS s0) Changed
          (decideS sha root cfg (candPickS cand key) base (candReqS cand) doc pkg src) evs res := by
  cases x with
  | error y => exact runs_out y evs res
  | ok ps =>
    obtain ⟨pkg, src⟩ := ps
    have hd :
      Start.decide root cfg (cand.pick key) base (stagedS sha cand.req doc pkg src) =
        decideS sha root cfg (candPickS cand key) base (candReqS cand) doc pkg src := by
      funext st now
      rw [decide_staged, (FvdepAudit.Grow.Select.Proof.cand_exact cand key).2.1,
        (FvdepAudit.Grow.Select.Proof.cand_exact cand key).2.2]
    have hs : sameObs s0 = sameS s0 := funext (sameObs_eq s0)
    show
      Plan.Runs
          (commitOn root ⟨some cfg.minFree, true⟩ (sameObs s0) changed
            (Start.decide root cfg (cand.pick key) base (stagedS sha cand.req doc pkg src)))
          evs (some res) ↔
        _
    rw [hd, runs_commitOn root _ (sameObs s0) changed _ evs res Changed hc, hs]

/-- A3 past the drive: a pick = its archives, the staging's removal issued, the commit; else the
staging's removal issued, the report. -/
theorem runs_picked (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (now : Nat) (dir : String)
    (onChanged : Answers → Plan Outcome)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (hc : ∀ ans rest res, Plan.Runs (onChanged ans) rest (some res) ↔ Changed ans rest res)
    (o : Out Registry.Doc) (memo : Answers) (evs : Evs) (res : Outcome) :
    Plan.Runs (picked sha sha512 root cfg s0 base now dir onChanged (o, memo)) evs (some res) ↔
      PickedS sha sha512 root cfg s0 base now dir memo Changed o evs res := by
  unfold picked PickedS
  dsimp only
  cases ho : o.res with
  | pick cand key m doc =>
    dsimp only
    rw [Plan.runs_bind_some]
    constructor
    · rintro ⟨evsA, e₂, y, rfl, hA, hU⟩
      obtain ⟨x, hx, rfl⟩ := (runs_archives sha sha512 dir cand.req doc evsA y).mp hA
      obtain ⟨w, rest4, rfl, hk⟩ := (runs_unstageThen dir _ e₂ res _ fun rest => Iff.rfl).mp hU
      exact
        ⟨evsA, w, rest4, x, rfl, hx,
          (runs_committedOf sha root cfg s0 base cand key doc _ res _ (hc memo · res) x rest4).mp
            hk⟩
    · rintro ⟨evsA, w, rest4, x, rfl, hx, hk⟩
      refine
        ⟨evsA, _, stagedOf sha cand.req doc x, rfl,
          (runs_archives sha sha512 dir cand.req doc evsA _).mpr ⟨x, hx, rfl⟩, ?_⟩
      exact
        (runs_unstageThen dir _ _ res _ fun rest => Iff.rfl).mpr
          ⟨w, rest4, rfl,
            (runs_committedOf sha root cfg s0 base cand key doc _ res _ (hc memo · res) x rest4).mpr
              hk⟩
  | live a => exact runs_unstage_out dir _ evs res
  | budget s => exact runs_unstage_out dir _ evs res
  | empty => exact runs_unstage_out dir _ evs res
  | limit k j => exact runs_unstage_out dir _ evs res
  | fault r c => exact runs_unstage_out dir _ evs res
  | none q r => exact runs_unstage_out dir _ evs res

/-! ## The existentials past the floor + the staging -/

theorem floorRun_exists3 {A B C : Type} (root : String) (m : Nat) (evs : Evs)
    (Stop : Outcome → Evs → Prop) (T : A → B → C → Prop) (Q : A → B → C → Evs → Prop)
    (hT : ∃ a b c, T a b c) :
    FloorRun root m evs Stop (fun rest => ∃ a b c, T a b c ∧ Q a b c rest) ↔
      ∃ a b c, T a b c ∧ FloorRun root m evs Stop (Q a b c) := by
  obtain ⟨a₀, b₀, c₀, h₀⟩ := hT
  unfold FloorRun Asked
  constructor
  · rintro ⟨x, rest, rfl, h⟩
    cases x with
    | error why => exact ⟨a₀, b₀, c₀, h₀, _, rest, rfl, h⟩
    | ok f =>
      rcases h with ⟨hf, a, b, c, hi, hq⟩ | ⟨hf, hs⟩
      · exact ⟨a, b, c, hi, _, rest, rfl, Or.inl ⟨hf, hq⟩⟩
      · exact ⟨a₀, b₀, c₀, h₀, _, rest, rfl, Or.inr ⟨hf, hs⟩⟩
  · rintro ⟨a, b, c, hi, x, rest, rfl, h⟩
    refine ⟨x, rest, rfl, ?_⟩
    cases x with
    | error why => exact h
    | ok f =>
      rcases h with ⟨hf, hq⟩ | ⟨hf, hs⟩
      · exact Or.inl ⟨hf, a, b, c, hi, hq⟩
      · exact Or.inr ⟨hf, hs⟩

theorem asked_exists3 {β A B C : Type} (e : Grow.Eff) (inj : β → Grow.Response) (evs : Evs)
    (T : A → B → C → Prop) (P : A → B → C → β → Evs → Prop) :
    Asked e inj evs (fun x rest => ∃ a b c, T a b c ∧ P a b c x rest) ↔
      ∃ a b c, T a b c ∧ Asked e inj evs (P a b c) := by
  unfold Asked
  constructor
  · rintro ⟨x, rest, he, a, b, c, ht, h⟩
    exact ⟨a, b, c, ht, x, rest, he, h⟩
  · rintro ⟨a, b, c, ht, x, rest, he, h⟩
    exact ⟨x, rest, he, a, b, c, ht, h⟩

/-- A3 past the staging's answer: the drive over the run's answers, then `picked`. -/
theorem runs_stagedIn (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (b : IndexFile) (now : Nat)
    (sel : Sel Registry.Doc) (hf : FvdepAudit.Grow.Select.Proof.Fresh [] sel)
    (onChanged : Answers → Plan Outcome)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (hc : ∀ ans rest res, Plan.Runs (onChanged ans) rest (some res) ↔ Changed ans rest res)
    (x : Except String String) (evs : Evs) (res : Outcome) :
    Plan.Runs (stagedIn sha sha512 root cfg s0 base b now sel onChanged x) evs (some res) ↔
      ∃ (ans : Req → Answer Registry.Doc) (asks : List Req) (o : Out Registry.Doc),
        sel.trace b ans = (asks, o) ∧
          StagingS sha sha512 root cfg s0 base now ans asks o Changed x evs res := by
  cases x with
  | error
    why =>
    show Plan.Runs (Plan.pure (refusal [Rank.stageText root why])) evs (some res) ↔ _
    rw [runs_out]
    constructor
    · intro h
      exact ⟨fun _ => .unavailable, _, _, rfl, h⟩
    · rintro ⟨_, _, _, _, h⟩
      exact h
  | ok u =>
    by_cases hp : Rank.plainName u = true
    · have hP : PlainS u := (plain_iff u).mp hp
      simp only [stagedIn, hp, ↓reduceIte, StagingS]
      rw [Plan.runs_bind_some]
      constructor
      · rintro ⟨evsD, e₂, ⟨o', acc'⟩, rfl, hD, hk⟩
        obtain ⟨ans, hreqs, hout, hacc⟩ := drive_sound_memo _ b hf evsD [] o' acc' hD
        rw [List.append_nil] at hacc
        subst hacc
        refine ⟨ans, _, _, rfl, Or.inr ⟨hP, evsD, e₂, rfl, hreqs, ?_⟩⟩
        rw [hout]
        exact (runs_picked sha sha512 root cfg s0 base now _ onChanged Changed hc o' _ e₂ res).mp hk
      · rintro ⟨ans, asks, o, ht, h⟩
        rcases h with ⟨hnp, _, _⟩ | ⟨_, evsR, rest3, rfl, hreqs, htail⟩
        · exact absurd hP hnp
        · have hD :=
            drive_complete_memo (root ++ "/stage/" ++ u) b ans sel evsR []
              (by
                rw [ht]; exact hreqs)
          rw [ht] at hD
          refine ⟨evsR, rest3, (o, memoS asks ans ++ []), rfl, hD, ?_⟩
          rw [List.append_nil]
          exact
            (runs_picked sha sha512 root cfg s0 base now _ onChanged Changed hc o _ rest3 res).mpr
              htail
    · have hP : ¬PlainS u := fun h => hp ((plain_iff u).mpr h)
      have hf' : Rank.plainName u = false := by simpa using hp
      simp only [stagedIn, hf', Bool.false_eq_true, ↓reduceIte, StagingS]
      rw [runs_out]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨fun _ => .unavailable, _, _, rfl, Or.inl ⟨hP, rfl, rfl⟩⟩
      · rintro ⟨_, _, _, _, h⟩
        rcases h with ⟨_, h1, h2⟩ | ⟨h, _⟩
        · exact ⟨h1, h2⟩
        · exact absurd h hP

/-- A3 past G2's base: F1's floor, the staging, then `stagedIn` = `StagedS` over its answers. -/
theorem runs_staged (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (b : IndexFile) (now : Nat)
    (sel : Sel Registry.Doc) (hf : FvdepAudit.Grow.Select.Proof.Fresh [] sel)
    (onChanged : Answers → Plan Outcome)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (hc : ∀ ans rest res, Plan.Runs (onChanged ans) rest (some res) ↔ Changed ans rest res)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (staged sha sha512 root cfg s0 base b now sel onChanged) evs (some res) ↔
      ∃ (ans : Req → Answer Registry.Doc) (asks : List Req) (o : Out Registry.Doc),
        sel.trace b ans = (asks, o) ∧
          StagedS sha sha512 root cfg s0 base now ans asks o Changed evs res := by
  have hT :
    ∃ (ans : Req → Answer Registry.Doc) (asks : List Req) (o : Out Registry.Doc),
      sel.trace b ans = (asks, o) :=
    ⟨fun _ => .unavailable, _, _, rfl⟩
  unfold staged StagedS
  rw [runs_floorThen root cfg.minFree .pure _ evs res (fun x rest => rest = [] ∧ res = x)
      (fun rest =>
        ∃ (ans : Req → Answer Registry.Doc) (asks : List Req) (o : Out Registry.Doc),
          sel.trace b ans = (asks, o) ∧
            Asked (.stage root) Grow.Response.staged rest fun s rest2 =>
              StagingS sha sha512 root cfg s0 base now ans asks o Changed s rest2 res)
      (fun o rest => runs_out o rest res) fun rest => ?_]
  · exact floorRun_exists3 root cfg.minFree evs _ _ _ hT
  · rw [runs_ask _ Grow.Response.staged? Grow.Response.staged (fit_stage _) (fun _ => rfl) _ _ rest
        res _ fun s rest2 =>
        runs_stagedIn sha sha512 root cfg s0 base b now sel hf onChanged Changed hc s rest2 res]
    exact asked_exists3 _ _ rest _ _

/-- A selection the base decided without a pick: its report, no floor, staging or request. -/
theorem based_nopick (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (now : Nat) (b : IndexFile)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop) (o' : Out Registry.Doc)
    (hnp : ∀ cand key m x, o'.res ≠ .pick cand key m x) (evs : Evs) (res : Outcome) :
    Plan.Runs (Plan.pure (Start.report now o')) evs (some res) ↔
      ∃ (ans : Req → Answer Registry.Doc) (asks : List Req) (o : Out Registry.Doc),
        (Sel.done o').trace b ans = (asks, o) ∧
          (asks = [] ∧
              (∀ cand key m x, o.res ≠ .pick cand key m x) ∧ evs = [] ∧ res = Start.report now o ∨
            (asks ≠ [] ∨ ∃ cand key m x, o.res = .pick cand key m x) ∧
              StagedS sha sha512 root cfg s0 base now ans asks o Changed evs res) := by
  rw [runs_out]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ => .unavailable, [], o', rfl, Or.inl ⟨rfl, hnp, rfl, rfl⟩⟩
  · rintro ⟨ans, asks, o, ht, (⟨_, _, rfl, rfl⟩ | ⟨hne, _⟩)⟩
    · simp only [Sel.trace, Prod.mk.injEq] at ht
      obtain ⟨_, rfl⟩ := ht
      exact ⟨rfl, rfl⟩
    · simp only [Sel.trace, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      rcases hne with hne | ⟨cand, key, m, x, h⟩
      · exact absurd rfl hne
      · exact absurd h (hnp cand key m x)

/-- A3 past G2's base read = `BasedS`. -/
theorem runs_based (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : Answers) {k : IndexFile → Sel Registry.Doc} (hk : select cfg st snap now memo = .base k)
    (onChanged : Answers → Plan Outcome)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (hc : ∀ ans rest res, Plan.Runs (onChanged ans) rest (some res) ↔ Changed ans rest res)
    (r : Except Outcome (String × IndexFile)) (evs : Evs) (res : Outcome) :
    Plan.Runs (based sha sha512 root cfg s0 now (.base k) onChanged r) evs (some res) ↔
      BasedS sha sha512 root cfg s0 st snap now memo Changed r evs res := by
  obtain ⟨hbf, hfr⟩ := select_base cfg st snap now memo hk
  cases r with
  | error y => exact runs_out y evs res
  | ok cb =>
    obtain ⟨c, b⟩ := cb
    unfold based BasedS
    dsimp only
    cases Commit.parse c with
    | none => exact runs_out _ evs res
    | some base =>
      dsimp only [Next.withBase]
      simp only [selectS_base hk b]
      generalize hkb : k b = s at hbf hfr
      have hb := hbf b
      have hf := hfr b
      rw [hkb] at hb hf
      cases hb with
      | done o' =>
        dsimp only
        cases ho : o'.res with
        | pick cand key m doc =>
          dsimp only
          rw [runs_staged sha sha512 root cfg s0 base b now (.done o') hf onChanged Changed hc evs
              res]
          constructor
          · rintro ⟨ans, asks, o, ht, h⟩
            refine ⟨ans, asks, o, ht, Or.inr ⟨Or.inr ?_, h⟩⟩
            simp only [Sel.trace, Prod.mk.injEq] at ht
            obtain ⟨_, rfl⟩ := ht
            exact ⟨cand, key, m, doc, ho⟩
          · rintro ⟨ans, asks, o, ht, (⟨_, hnp, _⟩ | ⟨_, h⟩)⟩
            · simp only [Sel.trace, Prod.mk.injEq] at ht
              obtain ⟨_, rfl⟩ := ht
              exact absurd ho (hnp cand key m doc)
            · exact ⟨ans, asks, o, ht, h⟩
        | live a =>
          dsimp only
          exact
            based_nopick sha sha512 root cfg s0 base now b Changed o'
              (by
                intro _ _ _ _ h; rw [ho] at h; cases h)
              evs res
        | budget s' =>
          dsimp only
          exact
            based_nopick sha sha512 root cfg s0 base now b Changed o'
              (by
                intro _ _ _ _ h; rw [ho] at h; cases h)
              evs res
        | empty =>
          dsimp only
          exact
            based_nopick sha sha512 root cfg s0 base now b Changed o'
              (by
                intro _ _ _ _ h; rw [ho] at h; cases h)
              evs res
        | limit q j =>
          dsimp only
          exact
            based_nopick sha sha512 root cfg s0 base now b Changed o'
              (by
                intro _ _ _ _ h; rw [ho] at h; cases h)
              evs res
        | fault q c =>
          dsimp only
          exact
            based_nopick sha sha512 root cfg s0 base now b Changed o'
              (by
                intro _ _ _ _ h; rw [ho] at h; cases h)
              evs res
        | none q j =>
          dsimp only
          exact
            based_nopick sha sha512 root cfg s0 base now b Changed o'
              (by
                intro _ _ _ _ h; rw [ho] at h; cases h)
              evs res
      | ask r' k'
        _ =>
        have hne : ∀ ans : Req → Answer Registry.Doc, ((Sel.ask r' k').trace b ans).1 ≠ [] :=
          fun _ => List.cons_ne_nil _ _
        show
          Plan.Runs (staged sha sha512 root cfg s0 base b now (.ask r' k') onChanged) evs
              (some res) ↔
            _
        rw [runs_staged sha sha512 root cfg s0 base b now (.ask r' k') hf onChanged Changed hc evs
            res]
        constructor
        · rintro ⟨ans, asks, o, ht, h⟩
          refine ⟨ans, asks, o, ht, Or.inr ⟨Or.inl ?_, h⟩⟩
          have := hne ans
          rw [ht] at this
          exact this
        · rintro ⟨ans, asks, o, ht, (⟨rfl, _⟩ | ⟨_, h⟩)⟩
          · exact absurd (congrArg Prod.fst ht) (hne ans)
          · exact ⟨ans, asks, o, ht, h⟩

/-- A3 past the clock = `SelS`. -/
theorem runs_selected (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : Answers) (onChanged : Answers → Plan Outcome)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (hc : ∀ ans rest res, Plan.Runs (onChanged ans) rest (some res) ↔ Changed ans rest res)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (selected sha sha512 root cfg s0 st snap now memo onChanged) evs (some res) ↔
      SelS sha sha512 root cfg s0 st snap now memo Changed evs res := by
  unfold selected SelS
  rcases hloc : localS cfg st now with _ | o
  · obtain ⟨k, hk⟩ := (select_local cfg st snap now memo).2 hloc
    rw [hk]
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evsB =>
        exists_congr fun rest =>
          exists_congr fun r =>
            and_congr_right fun _ =>
              and_congr_right fun _ =>
                runs_based sha sha512 root cfg s0 st snap now memo hk onChanged Changed hc r rest
                  res
  · rw [(select_local cfg st snap now memo).1 o hloc]
    exact runs_out _ evs res

/-- A3's round past the state read = `FromS`. -/
theorem runs_fromState (sha sha512 : ByteArray → String) (root : String) (memo : Answers)
    (onChanged : Answers → Plan Outcome)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (hc : ∀ ans rest res, Plan.Runs (onChanged ans) rest (some res) ↔ Changed ans rest res)
    (s0 : FvdepCore.Project.FileObs) (st : State) (evs : Evs) (res : Outcome) :
    Plan.Runs (fromState sha sha512 root memo onChanged s0 st) evs (some res) ↔
      FromS sha sha512 root memo Changed s0 st evs res := by
  unfold fromState FromS
  by_cases hn : st.next < 2147483648
  · have hn' : st.next < maxNext := hn
    have hge : ¬2147483648 ≤ st.next := Nat.not_le.mpr hn
    simp only [hn', ↓reduceIte, hge, false_and, hn, true_and, false_or]
    refine
      runs_withConfig root _ _ evs res _ _ (fun o rest => runs_out o rest res) fun cfg rest => ?_
    refine runs_withSnapshot sha root st _ rest res _ fun snap rest2 => ?_
    refine
      runs_ask _ Grow.Response.now? Grow.Response.now fit_now (fun _ => rfl) _ _ rest2 res _
        fun now rest3 => ?_
    cases clockStop st now with
    | some m => exact runs_out _ rest3 res
    | none =>
      exact runs_selected sha sha512 root cfg s0 st snap now memo onChanged Changed hc rest3 res
  · have hn' : ¬st.next < maxNext := hn
    have hge : 2147483648 ≤ st.next := Nat.le_of_not_lt hn
    simp only [hn', ↓reduceIte, hge, true_and, hn, false_and, or_false]
    exact runs_out _ evs res

/-- A3's round = `RoundS`. -/
theorem runs_round (sha sha512 : ByteArray → String) (root : String) (memo : Answers)
    (onChanged : Answers → Plan Outcome)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (hc : ∀ ans rest res, Plan.Runs (onChanged ans) rest (some res) ↔ Changed ans rest res)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (round sha sha512 root memo onChanged) evs (some res) ↔
      RoundS sha sha512 root memo Changed evs res := by
  unfold round RoundS
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  dsimp only
  cases readState o with
  | damaged why => exact runs_out _ rest res
  | absent => exact runs_fromState sha sha512 root memo onChanged Changed hc o State.empty rest res
  | valid st => exact runs_fromState sha sha512 root memo onChanged Changed hc o st rest res

/-- E5 + C2 (`startReport`): a round's lines = `startLinesS`. -/
theorem start_report (now : Nat) (o : Out Registry.Doc) :
    Start.report now o = FvdepAudit.Grow.Start.Spec.startLinesS now o := by
  rcases o with ⟨skips, res⟩
  cases res <;> rfl

/-- A3 (`startOrder`): a completed run of `start` = `StartRun`. -/
theorem start_exact (sha sha512 : ByteArray → String) (evs : Evs) (code : UInt32) :
    Plan.Runs (Start.plan sha sha512) evs (some code) ↔ StartRun sha sha512 evs code := by
  unfold Start.plan StartRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted true evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ =>
              and_congr
                (runs_round sha sha512 root [] _ _
                  (fun ans rest res =>
                    runs_round sha sha512 root ans _ _ (fun _ rest2 res2 => runs_out _ rest2 res2)
                      rest res)
                  evs₃ o)
                (runs_emit o evs₄ code)
  | absent _ => exact runs_emit _ evs₂ code
  | stop o => exact runs_emit o evs₂ code

/-- A3 (`startPrefix`): an interrupted run of `start` = a prefix of a completed one. -/
theorem start_prefix (sha sha512 : ByteArray → String) (evs : Evs)
    (h : Plan.Runs (Start.plan sha sha512) evs none) :
    ∃ rest code, StartRun sha sha512 (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := runs_extends h
  exact ⟨rest, code, (start_exact sha sha512 _ code).mp hc⟩

end FvdepAudit.Grow.Start.Proof
