import FvdepAudit.Grow.Move.Proof.Inv
import FvdepAudit.Grow.Select.Spec

/-! E1–E4 (contract `docs/contracts/U13-growth.md` E): the candidates (`candsOf_eq`), a key's
history over the settled state (`history_eq`), the listing (`listed_iff`) + a candidate's verdict
(`judge_eq`) = `FvdepAudit.Grow.Select.Spec`; what a pick's verdict holds (`judgeFound_pick`). -/

namespace FvdepAudit.Grow.Select.Proof

open Classical
open FvdepCore.Grow FvdepCore.Index FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
  FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Select.Spec

/-! ## E2 candidates -/

theorem cand_exact (c : Cand) (key : String) :
    c.target = candTargetS c ∧ c.req = candReqS c ∧ c.pick key = candPickS c key := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

theorem targetS_eq (s : String) : Text.Target.parse s = targetS s := by
  unfold targetS
  split
  · rename_i h
    exact (FvdepAudit.Grow.Text.Proof.parse_iff s _).mpr (Classical.choose_spec h)
  · rename_i h
    rcases hp : Text.Target.parse s with _ | t
    · rfl
    · exact absurd ⟨t, (FvdepAudit.Grow.Text.Proof.parse_iff s t).mp hp⟩ h

theorem target_of {s : String} {t : Text.Target} (h : targetS s = some t) :
    TargetWF t ∧ s = t.text :=
  (FvdepAudit.Grow.Text.Proof.parse_iff s t).mp
    (by
      rw [targetS_eq]; exact h)

theorem snapCands_eq (st : State) (snap : Option Snapshot) :
    snapCands st snap = snapCandsS st snap := by
  unfold snapCands snapCandsS
  match st.ranking, snap with
  | some _, some _ => rfl
  | some _, none => rfl
  | none, _ => rfl

theorem candsOf_eq (st : State) (snap : Option Snapshot) : candsOf st snap = candsS st snap := by
  simp only [candsOf, candsS, targetS_eq, snapCands_eq]

theorem mem_cands {st : State} {snap : Option Snapshot} {cand : Cand} (h : cand ∈ candsS st snap) :
    (∃ e t, cand = .queued e t ∧ e ∈ st.queue ∧ targetS e.target = some t) ∨
      ∃ p, cand = .ranked p ∧ st.ranking ≠ none := by
  unfold candsS at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, hm⟩ := List.mem_filterMap.mp h
    rcases ht : targetS e.target with _ | t
    · simp [ht] at hm
    · simp [ht] at hm
      exact Or.inl ⟨e, t, hm.symm, he, ht⟩
  · right
    unfold snapCandsS at h
    split at h
    · rename_i hr
      rcases snap with _ | s
      · simp at h
      · simp at h
        obtain ⟨y, _, hy⟩ := h
        exact ⟨y.pkg, hy.symm, by simp [hr]⟩
    · simp at h

/-! ## E1 history -/

theorem settled_target (now : Nat) (a : Attempt) : (settledS now a).target = a.target := by
  unfold settledS
  split <;> rfl

theorem add_settled (now : Nat) (h : History) (a : Attempt) : h.add (settledS now a) = h.add a := by
  unfold settledS
  split
  · rename_i hc
    simp only [History.add, superS, hc.1]
  · rfl

/-- The ends of an attempt list in order (`endsS` past its target filter). -/
def endsOf (as : List Attempt) : List (Nat × End) :=
  as.filterMap fun a => a.ended.map fun e => (a.n, e)

/-- E1's quantities over an end list, as a history. -/
def histOf (es : List (Nat × End)) : History :=
  ⟨lastWithS .admitted es, lastWithS .declined es, (countedS es).length,
    ((countedS es).map (·.time)).foldr max 0⟩

theorem histOf_admitted (es : List (Nat × End)) :
    (histOf es).admitted = lastWithS .admitted es := rfl

theorem histOf_declined (es : List (Nat × End)) :
    (histOf es).declined = lastWithS .declined es := rfl

theorem lastWith_snoc (r : Result) (es : List (Nat × End)) (p : Nat × End) :
    lastWithS r (es ++ [p]) = if p.2.result = r then some p.1 else lastWithS r es := by
  unfold lastWithS
  by_cases h : p.2.result = r
  · simp [h]
  · simp [h]

theorem since_snoc (es : List (Nat × End)) (p : Nat × End) :
    sinceAdmittedS (es ++ [p]) =
      if p.2.result = .admitted then [] else sinceAdmittedS es ++ [p] := by
  unfold sinceAdmittedS
  by_cases h : p.2.result = .admitted
  · simp [h]
  · simp [h]

theorem counted_admitted {es : List (Nat × End)} {p : Nat × End} (h : p.2.result = .admitted) :
    countedS (es ++ [p]) = [] := by simp [countedS, since_snoc, h]

theorem counted_counts {es : List (Nat × End)} {p : Nat × End}
    (h : p.2.result = .refused ∨ p.2.result = .drafted) :
    countedS (es ++ [p]) = countedS es ++ [p.2] := by
  have ha : p.2.result ≠ .admitted := by rcases h with h | h <;> simp [h]
  simp [countedS, since_snoc, ha, h]

theorem counted_other {es : List (Nat × End)} {p : Nat × End} (ha : p.2.result ≠ .admitted)
    (h : ¬(p.2.result = .refused ∨ p.2.result = .drafted)) :
    countedS (es ++ [p]) = countedS es := by simp [countedS, since_snoc, ha, h]

theorem foldr_max_snoc (xs : List Nat) (y : Nat) :
    (xs ++ [y]).foldr max 0 = max (xs.foldr max 0) y := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, Nat.max_assoc]

theorem add_hist (es : List (Nat × End)) (a : Attempt) :
    (histOf es).add a = histOf (es ++ endsOf [a]) := by
  cases he : a.ended with
  | none => simp [History.add, endsOf, he]
  | some e =>
    have hl : es ++ endsOf [a] = es ++ [(a.n, e)] := by simp [endsOf, he]
    rw [hl]
    simp only [History.add, he]
    split
    · rename_i hr
      simp [histOf, lastWith_snoc, counted_admitted (es := es) (p := (a.n, e)) hr, hr]
    · rename_i hr
      simp [histOf, lastWith_snoc, hr,
        counted_other (es := es) (p := (a.n, e)) (by simp [hr]) (by simp [hr])]
    · rename_i hr
      simp only [histOf, lastWith_snoc, hr, counted_counts (es := es) (p := (a.n, e)) (Or.inl hr),
        reduceCtorEq, ↓reduceIte, List.length_append, List.length_singleton, List.map_append,
        List.map_cons, List.map_nil, foldr_max_snoc]
    · rename_i hr
      simp only [histOf, lastWith_snoc, hr, counted_counts (es := es) (p := (a.n, e)) (Or.inr hr),
        reduceCtorEq, ↓reduceIte, List.length_append, List.length_singleton, List.map_append,
        List.map_cons, List.map_nil, foldr_max_snoc]
    · rename_i hr
      simp [histOf, lastWith_snoc, hr,
        counted_other (es := es) (p := (a.n, e)) (by simp [hr]) (by simp [hr])]
    · rename_i hr
      simp [histOf, lastWith_snoc, hr,
        counted_other (es := es) (p := (a.n, e)) (by simp [hr]) (by simp [hr])]

theorem endsOf_cons (a : Attempt) (l : List Attempt) :
    endsOf (a :: l) = endsOf [a] ++ endsOf l := by
  simp only [endsOf, ← List.filterMap_append, List.singleton_append]

theorem foldl_hist (es : List (Nat × End)) (l : List Attempt) :
    l.foldl History.add (histOf es) = histOf (es ++ endsOf l) := by
  induction l generalizing es with
  | nil => simp [endsOf]
  | cons a l ih => rw [List.foldl_cons, add_hist, ih, List.append_assoc, ← endsOf_cons]

theorem history_raw (key : String) (now : Nat) (as : List Attempt) :
    historyOf key (as.map (settledS now)) = historyOf key as := by
  simp only [historyOf, List.filter_map, List.foldl_map, add_settled, Function.comp_def,
    settled_target]

/-- E1: the code's history of `key` = the spec's quantities over the settled state's ends. -/
theorem history_eq (key : String) (now : Nat) (as : List Attempt) :
    historyOf key as = histOf (endsS key (as.map (settledS now))) := by
  rw [← history_raw key now as]
  unfold historyOf endsS
  rw [show (⟨none, none, 0, 0⟩ : History) = histOf [] from rfl, foldl_hist, List.nil_append]
  unfold endsOf
  congr 2

theorem ends_eq (c : Config) (es : List (Nat × End)) : (histOf es).ends c = backoffEndS c es := by
  simp only [History.ends, histOf, backoffEndS, FvdepAudit.Grow.Budget.Proof.backoff_eq]

/-! ## E3 listing + E4 verdicts -/

theorem listed_iff (b : IndexFile) (key : String) : listed b key = true ↔ ListedS b key := by
  simp [listed, ListedS]

theorem listed_ite {β : Type} (b : IndexFile) (key : String) (p q : β) :
    (if listed b key = true then p else q) = if ListedS b key then p else q := by
  by_cases hl : ListedS b key
  · simp only [eq_true ((listed_iff b key).mpr hl), hl, ↓reduceIte]
  · have hf : listed b key = false := by
      cases h : listed b key
      · rfl
      · exact absurd ((listed_iff b key).mp h) hl
    simp only [hl, hf, Bool.false_eq_true, ↓reduceIte]

theorem all_beq_iff (o : Option String) (v : String) :
    o.all (· == v) = true ↔ ¬∃ w, o = some w ∧ w ≠ v := by cases o <;> simp

theorem parse_self_iff (u : Text.Target) :
    (Text.Target.parse u.text == some u) = true ↔ TargetWF u := by
  rw [beq_iff_eq, FvdepAudit.Grow.Text.Proof.parse_iff]
  simp

/-- E4 past E2's answer: the code's verdict on a found version = `judgeFoundS`. -/
theorem judgeFound_eq {α : Type} (c : Config) (st : State) (b : IndexFile) (now : Nat) (cand : Cand)
    (v : String) (x : α) : judgeFound c st b now cand v x = judgeFoundS c st b now cand v x := by
  unfold judgeFound judgeFoundS
  simp only [history_eq _ now st.attempts, ends_eq, histOf_admitted, histOf_declined]
  generalize (⟨cand.target.eco, cand.target.pkg, some v, cand.target.variant⟩ : Text.Target) = u
  generalize endsS u.text (st.attempts.map (settledS now)) = es
  by_cases h1 : ∃ w, cand.target.ver = some w ∧ w ≠ v
  · have h1' : cand.target.ver.all (· == v) = false := by
      cases h : cand.target.ver.all (· == v)
      · rfl
      · exact absurd h1 ((all_beq_iff _ _).mp h)
    simp only [h1', h1, ↓reduceIte]
  · have h1' : cand.target.ver.all (· == v) = true := (all_beq_iff _ _).mpr h1
    simp only [h1', h1, ↓reduceIte]
    by_cases h2 : TargetWF u
    · have h2' : (Text.Target.parse u.text == some u) = true := (parse_self_iff u).mpr h2
      simp only [h2', h2, not_true_eq_false, ↓reduceIte]
      rcases lastWithS .admitted es with _ | _
      · cases cand with
        | queued =>
          rcases backoffEndS c es with _ | e
          · exact listed_ite b u.text _ _
          · by_cases hn : now < e
            · simp only [hn, ↓reduceIte]
            · simp only [hn, ↓reduceIte]
              exact listed_ite b u.text _ _
        | ranked =>
          rcases lastWithS .declined es with _ | _
          · rcases backoffEndS c es with _ | e
            · exact listed_ite b u.text _ _
            · by_cases hn : now < e
              · simp only [hn, ↓reduceIte]
              · simp only [hn, ↓reduceIte]
                exact listed_ite b u.text _ _
          · rfl
      · rfl
    · have h2' : (Text.Target.parse u.text == some u) = false := by
        cases h : (Text.Target.parse u.text == some u)
        · rfl
        · exact absurd ((parse_self_iff u).mp h) h2
      simp only [h2', h2, not_false_eq_true, ↓reduceIte]

/-- E2 + E4: the code's verdict on an answer = `judgeS`. -/
theorem judge_eq {α : Type} (c : Config) (st : State) (b : IndexFile) (now : Nat) (cand : Cand)
    (a : Answer α) : judge c st b now cand a = judgeS c st b now cand a := by
  cases a with
  | found v x => exact judgeFound_eq c st b now cand v x
  | unavailable => rfl
  | unsupported _ => rfl
  | fault _ => rfl

/-- A pick's verdict: the found version matches a pinned one, its target is well formed, the key
spells it. -/
theorem judgeFound_pick {α : Type} {c : Config} {st : State} {b : IndexFile} {now : Nat}
    {cand : Cand} {v : String} {y : α} {key : String} {x : α}
    (h : judgeFoundS c st b now cand v y = .pick key x) :
    (∀ w, cand.target.ver = some w → w = v) ∧
      TargetWF ⟨cand.target.eco, cand.target.pkg, some v, cand.target.variant⟩ ∧
      key =
        (⟨cand.target.eco, cand.target.pkg, some v, cand.target.variant⟩ : Text.Target).text := by
  unfold judgeFoundS at h
  dsimp only at h
  generalize (⟨cand.target.eco, cand.target.pkg, some v, cand.target.variant⟩ : Text.Target) =
    u at h ⊢
  by_cases h1 : ∃ w, cand.target.ver = some w ∧ w ≠ v
  · simp [h1] at h
  · have hv : ∀ w, cand.target.ver = some w → w = v := fun w hw =>
      Classical.byContradiction fun hne => h1 ⟨w, hw, hne⟩
    by_cases h2 : TargetWF u
    · refine ⟨hv, h2, ?_⟩
      simp only [h1, h2, not_true_eq_false, ↓reduceIte] at h
      repeat' split at h
      all_goals
        first
        | (cases h; done)
        | (cases h; rfl)
    · simp [h1, h2] at h

end FvdepAudit.Grow.Select.Proof
