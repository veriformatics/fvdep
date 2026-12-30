import FvdepAudit.Wasm.CText.Proof
import FvdepAudit.Wasm.Slice.Spec

/-! What a program reaches: `reach` over `graph` = the relation `ReachS` (contract
`docs/contracts/U21-wasm.md` S1, S2 d). -/

namespace FvdepAudit.Wasm.Slice.Proof

open Std
open FvdepAudit.Wasm.CText.Spec FvdepAudit.Wasm.Slice.Spec
open FvdepCore.Wasm.CText (Bytes Item Kind)
open FvdepCore.Wasm.Slice

theorem mem_ofList (l : List Bytes) (x : Bytes) : (HashSet.ofList l).contains x = true ↔ x ∈ l := by
  simp [HashSet.contains_ofList]

/-! ## The definitions -/

theorem uses_iff (d : Def) (u : Bytes) : u ∈ d.uses ↔ UsesS d u := by
  unfold Def.uses UsesS
  rw [List.mem_append, FvdepAudit.Wasm.CText.Proof.runs_iff]
  cases h : d.sets.isSome with
  | false => simp [Def.text]
  | true =>
    simp [Def.text, maker, makerS, Def.name, FvdepAudit.CLib.Spec.utf8S, FvdepCore.CLib.bytesOf]

theorem defs_eq (s : Source) : s.defs = defsOfS s := by
  unfold Source.defs defsOfS
  congr 1
  apply List.filter_congr
  intro i _
  cases h : i.kind <;> simp [FvdepCore.Wasm.CText.Item.defines, h]

theorem mine_eq (sources : List Source) (r : Row) :
    (sources.filter fun s => r.paths.contains s.path) = mineS sources r := by
  unfold mineS
  apply List.filter_congr
  intro s _
  rw [Bool.eq_iff_iff]
  simp

theorem rowDefs_eq (sources : List Source) (r : Row) : rowDefs sources r = defsS sources r := by
  unfold rowDefs defsS
  rw [mine_eq]
  congr 1
  funext s
  exact defs_eq s

/-! ## The graph -/

theorem graph_from (names : HashSet Bytes) (ds : List Def) (n u : Bytes) :
    u ∈
        (ds.foldr
              (fun d (g : Graph) =>
                g.insert d.name (d.uses.filter names.contains ++ g.getD d.name []))
              ∅).getD
          n [] ↔
      ∃ d ∈ ds, d.name = n ∧ u ∈ d.uses ∧ names.contains u = true := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldr_cons, HashMap.getD_insert]
    by_cases h : d.name = n
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter, ih, List.mem_cons,
        exists_eq_or_imp, true_and]
    · simp only [beq_iff_eq, h, ↓reduceIte, ih, List.mem_cons, exists_eq_or_imp, false_and,
        false_or]

theorem graph_iff (ds : List Def) (n u : Bytes) :
    u ∈ (graph ds).getD n [] ↔ ∃ d ∈ ds, d.name = n ∧ UsesS d u ∧ ∃ e ∈ ds, e.name = u := by
  unfold graph
  rw [graph_from]
  simp only [uses_iff, mem_ofList, List.mem_map]

/-! ## The search -/

/-- A way through the graph. -/
inductive PathG (g : Graph) (a : Bytes) : Bytes → Prop
  | start : PathG g a a
  | step {n m : Bytes} : PathG g a n → m ∈ g.getD n [] → PathG g a m

theorem PathG.trans {g : Graph} {a b c : Bytes} (h : PathG g a b) (k : PathG g b c) :
    PathG g a c := by
  induction k with
  | start => exact h
  | step _ hm ih => exact .step ih hm

theorem spread_fold (us : List Bytes) :
    ∀ (fr : List Bytes) (kn : HashSet Bytes) (x : Bytes),
      ((us.foldl
                  (fun (s : List Bytes × HashSet Bytes) u =>
                    if s.2.contains u then s else (u :: s.1, s.2.insert u))
                  (fr, kn)).2.contains
              x =
            true ↔
          kn.contains x = true ∨ x ∈ us) ∧
        (x ∈
            (us.foldl
                (fun (s : List Bytes × HashSet Bytes) u =>
                  if s.2.contains u then s else (u :: s.1, s.2.insert u))
                (fr, kn)).1 ↔
          x ∈ fr ∨ kn.contains x = false ∧ x ∈ us) := by
  induction us with
  | nil =>
    intro fr kn x; simp
  | cons u us ih =>
    intro fr kn x
    rw [List.foldl_cons]
    by_cases h : kn.contains u = true
    · simp only [h, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih fr kn x
      rw [h1, h2]
      by_cases e : x = u
      · subst e; simp [h]
      · simp [e]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (u :: fr) (kn.insert u) x
      rw [h1, h2]
      by_cases e : x = u
      · subst e; simp [Bool.eq_false_iff.mpr h]
      · have e' : ¬u = x := fun k => e k.symm
        simp [HashSet.contains_insert, e, e']

theorem close_exact (g : Graph) (a : Bytes) :
    ∀ (n : Nat) (fr : List Bytes) (kn r : HashSet Bytes),
      (∀ x, kn.contains x = true → PathG g a x) →
        (∀ x ∈ fr, kn.contains x = true) →
        (∀ x, kn.contains x = true → x ∉ fr → ∀ m ∈ g.getD x [], kn.contains m = true) →
        kn.contains a = true →
        close g n fr kn = some r → ∀ x, r.contains x = true ↔ PathG g a x := by
  have done :
    ∀ kn : HashSet Bytes,
      (∀ x, kn.contains x = true → PathG g a x) →
        (∀ x, kn.contains x = true → ∀ m ∈ g.getD x [], kn.contains m = true) →
        kn.contains a = true → ∀ x, kn.contains x = true ↔ PathG g a x := by
    intro kn h1 h2 ha x
    refine ⟨h1 x, fun h => ?_⟩
    induction h with
    | start => exact ha
    | step _ hm ih => exact h2 _ ih _ hm
  intro n
  induction n with
  | zero =>
    intro fr kn r h1 h0 h2 ha h
    cases fr with
    | nil =>
      simp only [close, Option.some.injEq] at h
      subst h
      exact done kn h1 (fun x hx => h2 x hx (by simp)) ha
    | cons b t => simp [close] at h
  | succ n ih =>
    intro fr kn r h1 h0 h2 ha h
    cases fr with
    | nil =>
      simp only [close, Option.some.injEq] at h
      subst h
      exact done kn h1 (fun x hx => h2 x hx (by simp)) ha
    | cons b t =>
      simp only [close] at h
      have hs := spread_fold ((b :: t).flatMap fun n => g.getD n []) [] kn
      simp only [List.not_mem_nil, false_or, List.mem_flatMap] at hs
      refine ih _ _ r ?_ ?_ ?_ ?_ h
      · intro x hx
        rcases ((hs x).1).mp hx with hk | ⟨m, hm, hx⟩
        · exact h1 x hk
        · exact .step (h1 m (h0 m hm)) hx
      · intro x hx
        exact ((hs x).1).mpr (.inr (((hs x).2).mp hx).2)
      · intro x hx hn m hm
        have hk : kn.contains x = true := by
          rcases ((hs x).1).mp hx with hk | hu
          · exact hk
          · cases hc : kn.contains x with
            | true => rfl
            | false => exact absurd (((hs x).2).mpr ⟨hc, hu⟩) hn
        refine ((hs m).1).mpr ?_
        by_cases hf : x ∈ b :: t
        · exact .inr ⟨x, hf, hm⟩
        · exact .inl (h2 x hk hf m hm)
      · exact ((hs a).1).mpr (.inl ha)

theorem reach_exact {g : Graph} {a : Bytes} {r : HashSet Bytes} (h : reach g a = some r)
    (x : Bytes) : r.contains x = true ↔ PathG g a x := by
  refine close_exact g a _ [a] (HashSet.ofList [a]) r ?_ ?_ ?_ ?_ h x
  · intro x hx
    rw [mem_ofList] at hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ .start
  · intro x hx
    exact (mem_ofList _ _).mpr hx
  · intro x hx hn
    exact absurd ((mem_ofList _ _).mp hx) hn
  · exact (mem_ofList _ _).mpr (by simp)

theorem path_iff (ds : List Def) (a x : Bytes) : PathG (graph ds) a x ↔ ReachS ds a x := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ hm ih =>
      obtain ⟨d, hd, rfl, hu, e, he, rfl⟩ := (graph_iff ds _ _).mp hm
      exact .step ih hd hu he
  · intro h
    induction h with
    | start => exact .start
    | step _ hd hu he ih => exact .step ih ((graph_iff ds _ _).mpr ⟨_, hd, rfl, hu, _, he, rfl⟩)

theorem reach_defined {ds : List Def} {a x : Bytes} (ha : ∃ d ∈ ds, d.name = a)
    (h : ReachS ds a x) : ∃ d ∈ ds, d.name = x := by
  cases h with
  | start => exact ha
  | step _ _ _ he => exact ⟨_, he, rfl⟩

end FvdepAudit.Wasm.Slice.Proof
