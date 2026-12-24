import FvdepAudit.Judge.Graph.Proof.Stop
import FvdepDev.Work

/-! Proofs: the judge's sufficient work (contract `docs/contracts/U7-judge.md` X10). The potential
of a worklist = its length + the follow-ups its memo has not yet admitted; the charge laws
(`walk_charge`, `collect_charge`, `usesOf_charge`): each unit spent takes one pair, name or
expression off the potential. So a budget of at least the potential never runs out, whatever the
memo holds, + the potential at the start is at most `FvdepDev.Work`'s bound over the tables. -/

namespace FvdepAudit.Judge.Proof

open FvdepCore.Export FvdepCore.Judge FvdepDev.Work

/-! ## Weight left -/

/-- `w` summed over the elements of `K` not yet `done`. -/
def left {α : Type} (done : α → Bool) (w : α → Nat) (K : List α) : Nat :=
  (K.map fun k => if done k then 0 else w k).sum

theorem left_le {α : Type} (done : α → Bool) (w : α → Nat) (K : List α) :
    left done w K ≤ (K.map w).sum := by
  unfold left
  induction K with
  | nil => exact Nat.le_refl _
  | cons k K ih =>
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

theorem left_mono {α : Type} {d d' : α → Bool} (h : ∀ k, d k = true → d' k = true) (w : α → Nat)
    (K : List α) : left d' w K ≤ left d w K := by
  unfold left
  induction K with
  | nil => exact Nat.le_refl _
  | cons k K ih =>
    simp only [List.map_cons, List.sum_cons]
    have hk := h k
    cases hd : d k with
    | true =>
      rw [hk hd]
      simp only [↓reduceIte]
      omega
    | false => cases d' k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- An element done for the first time takes its weight off. -/
theorem left_drop {α : Type} {d d' : α → Bool} (h : ∀ k, d k = true → d' k = true) (w : α → Nat)
    {K : List α} {p : α} (hp : p ∈ K) (h0 : d p = false) (h1 : d' p = true) :
    left d' w K + w p ≤ left d w K := by
  induction K with
  | nil => exact absurd hp List.not_mem_nil
  | cons k K ih =>
    have hm := left_mono h w K
    have hk := h k
    unfold left at ih hm ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hp with rfl | hin
    · rw [h0, h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have hi := ih hin
      cases hd : d k with
      | true =>
        rw [hk hd]
        simp only [↓reduceIte]
        omega
      | false => cases d' k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## Pairs -/

/-- Every pair whose two indices are bound. -/
def tablePairs (t1 t2 : Tables) : List Pair :=
  ((List.range t1.rawNames.size).flatMap fun i =>
      (List.range t2.rawNames.size).map fun j => .name i j) ++
    (((List.range t1.rawLevels.size).flatMap fun i =>
        (List.range t2.rawLevels.size).map fun j => .level i j) ++
      (List.range t1.rawExprs.size).flatMap fun i =>
        (List.range t2.rawExprs.size).map fun j => .expr i j)

/-- The follow-ups of a pair = its left record's. -/
def pairKids (t1 : Tables) : Pair → Nat
  | .name i _ => (t1.rawNames[i]?.map nameKids).getD 0
  | .level i _ => (t1.rawLevels[i]?.map levelKids).getD 0
  | .expr i _ => (t1.rawExprs[i]?.map exprKids).getD 0

/-- The follow-ups the memo `seen` has not yet admitted. -/
def pairsLeft (t1 t2 : Tables) (seen : Std.HashSet Pair) : Nat :=
  left (fun p => seen.contains p) (pairKids t1) (tablePairs t1 t2)

theorem const_sum {α : Type} (g : α → Nat) (c : Nat) (h : ∀ x, g x = c) (L : List α) :
    (L.map g).sum = c * L.length := by
  induction L with
  | nil => rfl
  | cons x L
    ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, h x, ih, Nat.mul_succ]
    omega

theorem grid_sum (mk : Nat → Nat → Pair) (w : Pair → Nat) (f : Nat → Nat)
    (hw : ∀ i j, w (mk i j) = f i) (m : Nat) (L : List Nat) :
    ((L.flatMap fun i => (List.range m).map fun j => mk i j).map w).sum = (L.map f).sum * m := by
  induction L with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, Nat.zero_mul]
  | cons i L ih =>
    have hc := const_sum (fun j => w (mk i j)) (f i) (hw i) (List.range m)
    rw [List.length_range] at hc
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.sum_cons, Nat.add_mul, ih]
    rw [← hc]
    rfl

theorem range_total {α : Type} (f : α → Nat) (a : Array α) :
    ((List.range a.size).map fun i => (a[i]?.map f).getD 0).sum = total f a := by
  unfold total
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, Array.length_toList]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem?_eq_getElem h1, Option.map_some,
      Option.getD_some, Array.getElem_toList]

/-- Whatever the memo holds, at most the bound is left. -/
theorem pairsLeft_le (t1 t2 : Tables) (seen : Std.HashSet Pair) :
    pairsLeft t1 t2 seen ≤ pairWork t1 t2 := by
  refine Nat.le_trans (left_le _ _ _) (Nat.le_of_eq ?_)
  unfold tablePairs pairWork
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
    grid_sum .name (pairKids t1) (fun i => (t1.rawNames[i]?.map nameKids).getD 0) fun _ _ => rfl,
    grid_sum .level (pairKids t1) (fun i => (t1.rawLevels[i]?.map levelKids).getD 0) fun _ _ => rfl,
    grid_sum .expr (pairKids t1) (fun i => (t1.rawExprs[i]?.map exprKids).getD 0) fun _ _ => rfl,
    range_total, range_total, range_total]
  omega

theorem zipPairs_length {mk : Nat → Nat → Pair} :
    ∀ {as bs : List Nat} {l : List Pair}, zipPairs mk as bs = some l → l.length = as.length := by
  intro as
  induction as with
  | nil =>
    intro bs l h
    cases bs with
    | nil =>
      cases h; rfl
    | cons _ _ => cases h
  | cons a as ih =>
    intro bs l h
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [zipPairs, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      simp only [List.length_cons, ih hl']

theorem nameHeads_length {a b : Option NameF} {ks : List Pair} (h : nameHeads a b = some ks) :
    ks.length ≤ nameKids a := by
  unfold nameHeads at h
  split at h
  · cases h
    exact Nat.zero_le _
  · split at h
    · cases h
      exact Nat.le_refl 1
    · cases h
  · split at h
    · cases h
      exact Nat.le_refl 1
    · cases h
  · cases h

theorem levelHeads_length {a b : Option LevelF} {ks : List Pair} (h : levelHeads a b = some ks) :
    ks.length ≤ levelKids a := by
  unfold levelHeads at h
  split at h
  · cases h
    exact Nat.zero_le _
  · cases h
    exact Nat.le_refl 1
  · cases h
    exact Nat.le_refl 2
  · cases h
    exact Nat.le_refl 2
  · cases h
    exact Nat.le_refl 1
  · cases h

theorem exprHeads_length {a b : ExprF} {ks : List Pair} (h : exprHeads a b = some ks) :
    ks.length ≤ exprKids a := by
  unfold exprHeads at h
  split at h
  · split at h
    · cases h
      exact Nat.zero_le _
    · cases h
  · cases h
    exact Nat.le_refl 1
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [List.length_cons, zipPairs_length hl, exprKids]
    exact Nat.le_refl _
  · cases h
    exact Nat.le_refl 2
  · cases h
    exact Nat.le_refl 2
  · cases h
    exact Nat.le_refl 2
  · cases h
    exact Nat.le_refl 3
  · split at h
    · cases h
      exact Nat.le_refl 2
    · cases h
  · split at h
    · cases h
      exact Nat.zero_le _
    · cases h
  · split at h
    · cases h
      exact Nat.zero_le _
    · cases h
  · cases h

/-- An admitted pair is one of the tables' + adds at most its weight. -/
theorem heads_charge {t1 t2 : Tables} {p : Pair} {ks : List Pair} (h : heads t1 t2 p = some ks) :
    p ∈ tablePairs t1 t2 ∧ ks.length ≤ pairKids t1 p := by
  cases p with
  | name i j =>
    simp only [heads] at h
    split at h
    · rename_i a b h1 h2
      have hi := (Array.getElem?_eq_some_iff.1 h1).1
      have hj := (Array.getElem?_eq_some_iff.1 h2).1
      refine ⟨List.mem_append_left _ ?_, ?_⟩
      · exact
          List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
      · simp only [pairKids, h1, Option.map_some, Option.getD_some]
        exact nameHeads_length h
    · cases h
  | level i j =>
    simp only [heads] at h
    split at h
    · rename_i a b h1 h2
      have hi := (Array.getElem?_eq_some_iff.1 h1).1
      have hj := (Array.getElem?_eq_some_iff.1 h2).1
      refine ⟨List.mem_append_right _ (List.mem_append_left _ ?_), ?_⟩
      · exact
          List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
      · simp only [pairKids, h1, Option.map_some, Option.getD_some]
        exact levelHeads_length h
    · cases h
  | expr i j =>
    simp only [heads] at h
    split at h
    · rename_i a b h1 h2
      have hi := (Array.getElem?_eq_some_iff.1 h1).1
      have hj := (Array.getElem?_eq_some_iff.1 h2).1
      refine ⟨List.mem_append_right _ (List.mem_append_right _ ?_), ?_⟩
      · exact
          List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
      · simp only [pairKids, h1, Option.map_some, Option.getD_some]
        exact exprHeads_length h
    · cases h

theorem pairsLeft_insert {t1 t2 : Tables} {seen : Std.HashSet Pair} {p : Pair} {ks : List Pair}
    (h : heads t1 t2 p = some ks) (hs : seen.contains p = false) :
    pairsLeft t1 t2 (seen.insert p) + ks.length ≤ pairsLeft t1 t2 seen := by
  obtain ⟨hm, hl⟩ := heads_charge h
  have hd :=
    left_drop (d := fun q => seen.contains q) (d' := fun q => (seen.insert p).contains q)
      (fun k hk => by rw [Std.HashSet.contains_insert, hk, Bool.or_true]) (pairKids t1) hm hs
      (by
        show (seen.insert p).contains p = true
        rw [Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or])
  unfold pairsLeft
  omega

/-- The charge law of a comparison: every unit spent takes one pair off the worklist, + a pair's
follow-ups join once. -/
theorem walk_charge (t1 t2 : Tables) :
    ∀ (fuel : Nat) (ps : List Pair) (seen : Std.HashSet Pair) (f : Nat) (s : Std.HashSet Pair),
      walk t1 t2 fuel ps seen = (.equal, f, s) →
        fuel + pairsLeft t1 t2 s ≤ f + ps.length + pairsLeft t1 t2 seen := by
  intro fuel
  induction fuel with
  | zero =>
    intro ps seen f s h
    cases ps with
    | nil =>
      simp only [walk, Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_nil]
      omega
    | cons _ _ => simp only [walk, Prod.mk.injEq, reduceCtorEq, false_and] at h
  | succ fuel ih =>
    intro ps seen f s h
    cases ps with
    | nil =>
      simp only [walk, Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_nil]
      omega
    | cons p rest =>
      simp only [walk] at h
      split at h
      · have := ih rest seen f s h
        simp only [List.length_cons]
        omega
      · rename_i hs
        split at h
        · rename_i ks hk
          have := ih (ks ++ rest) (seen.insert p) f s h
          have hi := pairsLeft_insert hk (Bool.eq_false_iff.2 hs)
          simp only [List.length_append] at this
          simp only [List.length_cons]
          omega
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h

/-- A budget of at least the potential never runs out. -/
theorem walk_enough (t1 t2 : Tables) :
    ∀ (fuel : Nat) (ps : List Pair) (seen : Std.HashSet Pair),
      ps.length + pairsLeft t1 t2 seen ≤ fuel → (walk t1 t2 fuel ps seen).1 ≠ .exhausted := by
  intro fuel
  induction fuel with
  | zero =>
    intro ps seen h
    cases ps with
    | nil => simp only [walk, ne_eq, reduceCtorEq, not_false_eq_true]
    | cons _ _ =>
      simp only [List.length_cons] at h
      omega
  | succ fuel ih =>
    intro ps seen h
    cases ps with
    | nil => simp only [walk, ne_eq, reduceCtorEq, not_false_eq_true]
    | cons p rest =>
      simp only [List.length_cons] at h
      simp only [walk]
      split
      · exact ih rest seen (by omega)
      · rename_i hs
        split
        · rename_i ks hk
          have hi := pairsLeft_insert hk (Bool.eq_false_iff.2 hs)
          exact
            ih (ks ++ rest) (seen.insert p)
              (by
                simp only [List.length_append]; omega)
        · simp only [ne_eq, reduceCtorEq, not_false_eq_true]

theorem namePairs_length (as bs : List Nat) :
    (namePairs as bs).length = min as.length bs.length := by
  simp only [namePairs, List.length_map, List.length_zip]

theorem rulePairs_length (rs ss : List RuleF) :
    ((rs.zip ss).flatMap fun p => [Pair.name p.1.ctor p.2.ctor, .expr p.1.rhs p.2.rhs]).length =
      2 * min rs.length ss.length := by
  induction rs generalizing ss with
  | nil =>
    simp only [List.zip_nil_left, List.flatMap_nil, List.length_nil, Nat.zero_min, Nat.mul_zero]
  | cons r rs ih =>
    cases ss with
    | nil =>
      simp only [List.zip_nil_right, List.flatMap_nil, List.length_nil, Nat.min_zero, Nat.mul_zero]
    | cons s ss =>
      have := ih ss
      simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, this]
      omega

theorem pairsOf_length (e e' : Entry) : (pairsOf e e').length ≤ entryPairs e := by
  unfold pairsOf
  split <;>
    simp only [List.length_append, List.length_cons, List.length_nil, namePairs_length,
      rulePairs_length, entryPairs] <;>
    omega

/-- X7 `declEq` under the charge law. -/
theorem declEq_charge {t1 t2 : Tables} {e e' : Entry} {fuel : Nat} {seen : Std.HashSet Pair}
    {f : Nat} {s : Std.HashSet Pair} (h : declEq t1 e t2 e' fuel seen = (.equal, f, s)) :
    fuel + pairsLeft t1 t2 s ≤ f + entryPairs e + pairsLeft t1 t2 seen := by
  unfold declEq at h
  split at h
  · have := walk_charge t1 t2 fuel (pairsOf e e') seen f s h
    have := pairsOf_length e e'
    omega
  · simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h

theorem declEq_enough {t1 t2 : Tables} {e : Entry} {fuel : Nat} {seen : Std.HashSet Pair}
    (h : entryPairs e + pairsLeft t1 t2 seen ≤ fuel) (e' : Entry) :
    (declEq t1 e t2 e' fuel seen).1 ≠ .exhausted := by
  unfold declEq
  split
  · have := pairsOf_length e e'
    exact walk_enough t1 t2 fuel (pairsOf e e') seen (by omega)
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true]

/-! ## Expression scans -/

/-- The names + subexpressions of the expressions `seen` has not yet admitted. -/
def scansLeft (t : Tables) (seen : Std.HashSet Nat) : Nat :=
  left (fun i => seen.contains i) (fun i => (t.rawExprs[i]?.map scanKids).getD 0)
    (List.range t.rawExprs.size)

theorem scansLeft_le (t : Tables) (seen : Std.HashSet Nat) :
    scansLeft t seen ≤ total scanKids t.rawExprs :=
  Nat.le_trans (left_le _ _ _) (Nat.le_of_eq (range_total scanKids t.rawExprs))

theorem exprStep_length (t : Tables) (i : Nat) :
    (exprStep t i).1.length + (exprStep t i).2.length ≤ (t.rawExprs[i]?.map scanKids).getD 0 := by
  unfold exprStep
  rcases h : t.rawExprs[i]? with _ | x
  · exact Nat.le_refl 0
  · cases x <;> exact Nat.le_refl _

theorem scansLeft_insert {t : Tables} {seen : Std.HashSet Nat} {i : Nat}
    (hs : seen.contains i = false) :
    scansLeft t (seen.insert i) + ((exprStep t i).1.length + (exprStep t i).2.length) ≤
      scansLeft t seen := by
  have hl := exprStep_length t i
  have hsub :
    ∀ k, (fun j => seen.contains j) k = true → (fun j => (seen.insert i).contains j) k = true := by
    intro k hk
    show (seen.insert i).contains k = true
    rw [Std.HashSet.contains_insert, show seen.contains k = true from hk, Bool.or_true]
  by_cases hi : i < t.rawExprs.size
  · have hd :=
      left_drop hsub (fun i => (t.rawExprs[i]?.map scanKids).getD 0) (List.mem_range.2 hi) hs
        (by
          show (seen.insert i).contains i = true
          rw [Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or])
    unfold scansLeft
    omega
  · have hm :=
      left_mono hsub (fun i => (t.rawExprs[i]?.map scanKids).getD 0) (List.range t.rawExprs.size)
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at hl
    simp only [Option.map_none, Option.getD_none] at hl
    unfold scansLeft
    omega

/-- The charge law of a scan: every unit spent takes one expression off the worklist; the names
found join the account. -/
theorem collect_charge (t : Tables) :
    ∀ (fuel : Nat) (todo : List Nat) (seen : Std.HashSet Nat) (acc acc' : List Nat) (f : Nat)
      (s : Std.HashSet Nat),
      collect t fuel todo seen acc = some (acc', f, s) →
        fuel + acc'.length + scansLeft t s ≤ f + acc.length + todo.length + scansLeft t seen := by
  intro fuel
  induction fuel with
  | zero =>
    intro todo seen acc acc' f s h
    cases todo with
    | nil =>
      simp only [collect, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.length_nil]
      omega
    | cons _ _ => simp only [collect, reduceCtorEq] at h
  | succ fuel ih =>
    intro todo seen acc acc' f s h
    cases todo with
    | nil =>
      simp only [collect, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.length_nil]
      omega
    | cons i rest =>
      simp only [collect] at h
      simp only [List.length_cons]
      split at h
      · have := ih rest seen acc acc' f s h
        omega
      · rename_i hs
        have := ih _ _ _ acc' f s h
        have hi := scansLeft_insert (t := t) (Bool.eq_false_iff.2 hs)
        simp only [List.length_append] at this
        omega

theorem collect_enough (t : Tables) :
    ∀ (fuel : Nat) (todo : List Nat) (seen : Std.HashSet Nat) (acc : List Nat),
      todo.length + scansLeft t seen ≤ fuel → collect t fuel todo seen acc ≠ none := by
  intro fuel
  induction fuel with
  | zero =>
    intro todo seen acc h
    cases todo with
    | nil => simp only [collect, ne_eq, reduceCtorEq, not_false_eq_true]
    | cons _ _ =>
      simp only [List.length_cons] at h
      omega
  | succ fuel ih =>
    intro todo seen acc h
    cases todo with
    | nil => simp only [collect, ne_eq, reduceCtorEq, not_false_eq_true]
    | cons i rest =>
      simp only [List.length_cons] at h
      simp only [collect]
      split
      · exact ih rest seen acc (by omega)
      · rename_i hs
        have hi := scansLeft_insert (t := t) (Bool.eq_false_iff.2 hs)
        exact
          ih _ _ _
            (by
              simp only [List.length_append]; omega)

/-- G2's uses of one constant under the charge law. -/
theorem usesOf_charge {t : Tables} {e : Entry} {fuel : Nat} {seen : Std.HashSet Nat}
    {L : List Lean.Name} {f : Nat} {s : Std.HashSet Nat}
    (h : usesOf t e fuel seen = some (L, f, s)) :
    fuel + L.length + scansLeft t s ≤ f + entryScan e + scansLeft t seen := by
  unfold usesOf at h
  rcases hst : entryUses e with ⟨ns, roots⟩
  simp only [hst] at h
  rcases hc : collect t fuel roots seen [] with _ | ⟨found, f', s'⟩
  · simp only [hc, reduceCtorEq] at h
  · simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have := collect_charge t fuel roots seen [] found f' s' hc
    have hl := List.length_filterMap_le (t.names[·]?) (ns ++ found)
    simp only [List.length_append, List.length_nil] at hl this
    unfold entryScan
    rw [hst]
    simp only
    omega

theorem usesOf_enough {t : Tables} {e : Entry} {fuel : Nat} {seen : Std.HashSet Nat}
    (h : entryScan e + scansLeft t seen ≤ fuel) : usesOf t e fuel seen ≠ none := by
  unfold entryScan at h
  unfold usesOf
  rcases hst : entryUses e with ⟨ns, roots⟩
  rw [hst] at h
  simp only at h ⊢
  rcases hc : collect t fuel roots seen [] with _ | ⟨found, f', s'⟩
  · exact absurd hc (collect_enough t fuel roots seen [] (by omega))
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true]

/-! ## Constants -/

/-- `w` over the constants of `v` not yet checked. -/
def namesLeft (v : View) (w : Entry → Nat) (checked : Std.HashSet Lean.Name) : Nat :=
  left (fun x => checked.contains x.1) (fun x => w x.2) v.byName.toList

theorem namesLeft_le (v : View) (w : Entry → Nat) (checked : Std.HashSet Lean.Name) :
    namesLeft v w checked ≤ entryTotal w v := left_le _ _ _

theorem namesLeft_insert {v : View} (w : Entry → Nat) {checked : Std.HashSet Lean.Name}
    {c : Lean.Name} {e : Entry} (hv : v.byName[c]? = some e) (hc : checked.contains c = false) :
    namesLeft v w (checked.insert c) + w e ≤ namesLeft v w checked := by
  have hd :=
    left_drop (d := fun x : Lean.Name × Entry => checked.contains x.1) (d' := fun x =>
      (checked.insert c).contains x.1)
      (fun k hk => by
        show (checked.insert c).contains k.1 = true
        rw [Std.HashSet.contains_insert, show checked.contains k.1 = true from hk, Bool.or_true])
      (fun x => w x.2) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hv) hc
      (by
        show (checked.insert c).contains c = true
        rw [Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or])
  exact hd

/-- G3's potential: the names to take, the constants, pairs + expressions not yet admitted. -/
def graphLeft (v1 v2 : View) (w : Walk) : Nat :=
  w.todo.length + namesLeft v1 (fun e => entryPairs e + entryScan e) w.checked +
    pairsLeft v1.t v2.t w.memo +
    scansLeft v1.t w.seen

/-- G3: a budget of at least the potential never runs out, + a pass spends at most it. -/
theorem graphWalk_enough (v1 v2 : View) :
    ∀ (steps : Nat) (w : Walk) (o : Outcome) (w' : Walk),
      w.fuel < steps →
        graphLeft v1 v2 w ≤ w.fuel →
        graphWalk v1 v2 steps w = (o, w') →
        o ≠ .exhausted ∧ (o = .matched → w.fuel ≤ w'.fuel + graphLeft v1 v2 w) := by
  intro steps
  induction steps with
  | zero =>
    intro w _ _ hl
    omega
  | succ steps ih =>
    intro w o w' hl hb hg
    unfold graphLeft at hb ⊢
    rcases htd : w.todo with _ | ⟨c, rest⟩
    · simp only [graphWalk, htd, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨by simp only [ne_eq, reduceCtorEq, not_false_eq_true], fun _ => by omega⟩
    · rw [htd] at hb
      simp only [List.length_cons] at hb ⊢
      rcases hfu : w.fuel with _ | fuel
      · omega
      · simp only [graphWalk, htd, hfu] at hg
        rw [hfu] at hl hb
        by_cases hck : w.checked.contains c = true
        · simp only [hck, ↓reduceIte] at hg
          have hi :=
            ih _ o w'
              (by
                show fuel < steps; omega)
              (by
                unfold graphLeft
                simp only
                omega)
              hg
          refine ⟨hi.1, fun ho => ?_⟩
          have := hi.2 ho
          unfold graphLeft at this
          simp only at this
          omega
        · simp only [hck] at hg
          have hck' := Bool.eq_false_iff.2 hck
          rcases hv1 : v1.byName[c]? with _ | e1
          · simp only [hv1, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hg
            obtain ⟨rfl, rfl⟩ := hg
            exact ⟨by simp only [ne_eq, reduceCtorEq, not_false_eq_true], fun ho => nomatch ho⟩
          · have hn := namesLeft_insert (fun e => entryPairs e + entryScan e) hv1 hck'
            rcases hv2 : v2.byName[c]? with _ | e2
            · simp only [hv1, hv2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hg
              obtain ⟨rfl, rfl⟩ := hg
              exact ⟨by simp only [ne_eq, reduceCtorEq, not_false_eq_true], fun ho => nomatch ho⟩
            · rcases hd : declEq v1.t e1 v2.t e2 fuel w.memo with ⟨r, f, m⟩
              cases r with
              | differ =>
                simp only [hv1, hv2, hd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hg
                obtain ⟨rfl, rfl⟩ := hg
                exact ⟨by simp only [ne_eq, reduceCtorEq, not_false_eq_true], fun ho => nomatch ho⟩
              | exhausted =>
                have hne :=
                  declEq_enough (t1 := v1.t) (t2 := v2.t) (e := e1) (fuel := fuel) (seen := w.memo)
                    (by omega) e2
                rw [hd] at hne
                exact absurd rfl hne
              | equal =>
                have hc := declEq_charge hd
                rcases hu : usesOf v1.t e1 f w.seen with _ | ⟨ns, f', s'⟩
                · exact absurd hu (usesOf_enough (by omega))
                · have huc := usesOf_charge hu
                  have huf := usesOf_fuel hu
                  have hdf := (declEq_fuel v1.t v2.t e1 e2 fuel w.memo).1
                  rw [hd] at hdf
                  simp only at hdf
                  simp only [hv1, hv2, hd, hu, Bool.false_eq_true, ↓reduceIte] at hg
                  have hi :=
                    ih _ o w'
                      (by
                        show f' < steps; omega)
                      (by
                        unfold graphLeft
                        simp only [List.length_append]
                        omega)
                      hg
                  refine ⟨hi.1, fun ho => ?_⟩
                  have := hi.2 ho
                  unfold graphLeft at this
                  simp only [List.length_append] at this
                  omega

/-- G6's potential in e2. -/
def proofLeft (v2 : View) (w : ProofWalk) : Nat :=
  w.todo.length + namesLeft v2 entryScan w.checked + scansLeft v2.t w.seen

/-- G6 likewise. -/
theorem proofWalk_enough (v2 : View) :
    ∀ (steps : Nat) (w : ProofWalk),
      w.fuel < steps → proofLeft v2 w ≤ w.fuel → (proofWalk v2 steps w).1 ≠ .exhausted := by
  intro steps
  induction steps with
  | zero =>
    intro w hl
    omega
  | succ steps ih =>
    intro w hl hb
    unfold proofLeft at hb
    rcases htd : w.todo with _ | ⟨c, rest⟩
    · simp only [proofWalk, htd, ne_eq, reduceCtorEq, not_false_eq_true]
    · rw [htd] at hb
      simp only [List.length_cons] at hb
      rcases hfu : w.fuel with _ | fuel
      · omega
      · simp only [proofWalk, htd, hfu]
        rw [hfu] at hl hb
        by_cases hck : w.checked.contains c = true
        · simp only [hck, ↓reduceIte]
          exact
            ih _
              (by
                show fuel < steps; omega)
              (by
                unfold proofLeft
                simp only
                omega)
        · simp only [hck, Bool.false_eq_true, ↓reduceIte]
          rcases hv : v2.byName[c]? with _ | e
          · simp only [ne_eq, reduceCtorEq, not_false_eq_true]
          · have hn := namesLeft_insert entryScan hv (Bool.eq_false_iff.2 hck)
            rcases hu : usesOf v2.t e fuel w.seen with _ | ⟨ns, f, s⟩
            · exact absurd hu (usesOf_enough (by omega))
            · have huc := usesOf_charge hu
              have huf := usesOf_fuel hu
              simp only [hu]
              exact
                ih _
                  (by
                    show f < steps; omega)
                  (by
                    unfold proofLeft
                    simp only [List.length_append]
                    omega)

/-! ## The stages -/

/-- S under the charge law: the comparison adds one pair to the memo's follow-ups. -/
theorem statement_charge {v1 v2 : View} {r : Request} {fuel : Nat} {seen : Std.HashSet Pair}
    {f : Nat} {s : Std.HashSet Pair} (h : statement v1 v2 r fuel seen = (.matched, f, s)) :
    fuel + pairsLeft v1.t v2.t s ≤ f + 1 + pairsLeft v1.t v2.t seen := by
  unfold statement at h
  cases hf : front v1 r with
  | error e =>
    simp only [hf, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    omega
  | ok tT =>
    simp only [hf] at h
    repeat' split at h
    all_goals simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h
    · obtain ⟨rfl, rfl⟩ := h
      omega
    · obtain ⟨rfl, rfl⟩ := h
      rename_i hw
      have := walk_charge v1.t v2.t fuel _ seen _ _ hw
      simp only [List.length_cons, List.length_nil] at this
      omega

/-- U7 X10 `statementSufficient`: a budget of `statementWork` units never runs out in S. -/
theorem statement_enough (v1 v2 : View) (r : Request) (fuel : Nat) (seen : Std.HashSet Pair) :
    statementWork v1 v2 ≤ fuel → (statement v1 v2 r fuel seen).1 ≠ .exhausted := by
  intro hb he
  have hl := pairsLeft_le v1.t v2.t seen
  unfold statementWork at hb
  unfold statement at he
  cases hf : front v1 r with
  | error e =>
    simp only [hf] at he
    unfold front roots at hf
    repeat' split at hf
    all_goals simp_all
  | ok tT =>
    simp only [hf] at he
    repeat' split at he
    all_goals
      first
      | (cases he; done)
      | skip
    rename_i hw
    refine walk_enough v1.t v2.t fuel _ seen ?_ (congrArg (·.1) hw)
    simp only [List.length_cons, List.length_nil]
    omega

/-- G from any memo: its own names, expressions + what the memo leaves. -/
theorem graph_enough_from (v1 v2 : View) (r : Request) (opaques : List Lean.Name) (fuel : Nat)
    (seen : Std.HashSet Pair)
    (hb : graphWork v1 v2 r + pairsLeft v1.t v2.t seen ≤ fuel + pairWork v1.t v2.t) :
    (graph v1 v2 r opaques fuel seen).1 ≠ .exhausted := by
  unfold graphWork at hb
  have hs1 := scansLeft_le v1.t {}
  have hs2 := scansLeft_le v2.t {}
  have hn1 := namesLeft_le v1 (fun e => entryPairs e + entryScan e) {}
  have hn2 := namesLeft_le v2 entryScan {}
  have hstart : graphLeft v1 v2 (walkStart r fuel seen) ≤ fuel := by
    unfold graphLeft walkStart
    simp only
    omega
  unfold graph
  rcases hw : graphWalk v1 v2 (fuel + 1) (walkStart r fuel seen) with ⟨o1, w⟩
  have hg := graphWalk_enough v1 v2 (fuel + 1) _ o1 w (Nat.lt_succ_self fuel) hstart hw
  cases o1 with
  | matched =>
    simp only
    split
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · have hf := hg.2 rfl
      unfold graphLeft walkStart at hf
      simp only at hf
      have hp :=
        proofWalk_enough v2 (w.fuel + 1) (proofStart r w.fuel) (Nat.lt_succ_self _)
          (by
            unfold proofLeft proofStart
            simp only [List.length_cons, List.length_nil]
            omega)
      split
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true]
      · rename_i o p _ hpw
        rw [hpw] at hp
        exact hp
  | exhausted => exact absurd rfl hg.1
  | mismatch _ => simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  | infra _ => simp only [ne_eq, reduceCtorEq, not_false_eq_true]

/-- U7 X10 `graphSufficient`: a budget of `graphWork` units never runs out in G, whatever memo S
leaves. -/
theorem graph_enough (v1 v2 : View) (r : Request) (opaques : List Lean.Name) (fuel : Nat)
    (seen : Std.HashSet Pair) :
    graphWork v1 v2 r ≤ fuel → (graph v1 v2 r opaques fuel seen).1 ≠ .exhausted := by
  intro hb
  have := pairsLeft_le v1.t v2.t seen
  exact graph_enough_from v1 v2 r opaques fuel seen (by omega)

/-- U7 X10 `runSufficient`: under a budget of `runWork` units neither S nor G after it runs out. -/
theorem run_enough (v1 v2 : View) (r : Request) (opaques : List Lean.Name) (fuel : Nat) :
    runWork v1 v2 r ≤ fuel →
      (statement v1 v2 r fuel {}).1 ≠ .exhausted ∧
        ∀ (f : Nat) (memo : Std.HashSet Pair),
          statement v1 v2 r fuel {} = (.matched, f, memo) →
            (graph v1 v2 r opaques f memo).1 ≠ .exhausted := by
  intro hb
  unfold runWork at hb
  have hl := pairsLeft_le v1.t v2.t {}
  refine ⟨statement_enough v1 v2 r fuel {} ?_, fun f memo hs => ?_⟩
  · unfold statementWork
    unfold graphWork at hb
    omega
  · have := statement_charge hs
    exact graph_enough_from v1 v2 r opaques f memo (by omega)

end FvdepAudit.Judge.Proof
