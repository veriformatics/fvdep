import FvdepAudit.Scan.Model.Spec
import FvdepCore.Scan.Graph

/-! `scopeExact`: the shipped walk's occurrences = L5 + L7's (`Spec.OccS`). -/

namespace FvdepAudit.Scan.Model.Proof

open FvdepCore.Scan FvdepAudit.Scan.Model.Spec

/-- `s[i]`, `false` outside `s`. -/
def bit (s : Array Bool) (i : Nat) : Bool := s[i]?.getD false

theorem bit_lt {s : Array Bool} {i : Nat} (h : bit s i = true) : i < s.size := by
  unfold bit at h
  by_cases hi : i < s.size
  · exact hi
  · simp [hi] at h

theorem bit_get {s : Array Bool} {i : Nat} (h : i < s.size) : bit s i = s[i] := by simp [bit, h]

theorem bit_set {s : Array Bool} {b : Nat} (hb : b < s.size) (i : Nat) :
    bit (s.set b true hb) i = (i == b || bit s i) := by
  unfold bit
  by_cases hi : i = b
  · subst hi
    simp [hb]
  · have hne : b ≠ i := fun h => hi h.symm
    simp [hne, hi]

theorem bit_setIfInBounds (s : Array Bool) (b i : Nat) :
    bit (s.setIfInBounds b true) i = ((i == b && decide (b < s.size)) || bit s i) := by
  unfold bit
  by_cases hi : i = b
  · subst hi
    by_cases hb : i < s.size
    · simp [hb]
    · simp [hb]
  · have hne : b ≠ i := fun h => hi h.symm
    simp [Array.getElem?_setIfInBounds_ne hne, hi]

theorem bit_replicate (n i : Nat) : bit (Array.replicate n false) i = false := by
  unfold bit
  by_cases hi : i < n
  · simp [hi]
  · simp [hi]

/-! ## `mark` -/

theorem mark_size : ∀ (s : Array Bool) (w bs : List Nat), (Lock.mark s w bs).1.size = s.size
  | _, _, [] => rfl
  | s, w, b :: bs => by
    simp only [Lock.mark]
    split
    · split
      · exact mark_size s w bs
      · rw [mark_size]
        simp
    · exact mark_size s w bs

theorem mark_mono :
    ∀ (s : Array Bool) (w bs : List Nat) (i : Nat),
      bit s i = true → bit (Lock.mark s w bs).1 i = true
  | _, _, [], _, h => h
  | s, w, b :: bs, i, h => by
    simp only [Lock.mark]
    split
    · rename_i hb
      split
      · exact mark_mono s w bs i h
      · apply mark_mono
        rw [bit_set hb]
        simp [h]
    · exact mark_mono s w bs i h

theorem mark_sup : ∀ (s : Array Bool) (w bs : List Nat) (x : Nat), x ∈ w → x ∈ (Lock.mark s w bs).2
  | _, _, [], _, h => h
  | s, w, b :: bs, x, h => by
    simp only [Lock.mark]
    split
    · split
      · exact mark_sup s w bs x h
      · exact mark_sup _ _ bs x (List.mem_cons_of_mem _ h)
    · exact mark_sup s w bs x h

theorem mark_hit :
    ∀ (s : Array Bool) (w bs : List Nat) (b : Nat),
      b ∈ bs → b < s.size → bit (Lock.mark s w bs).1 b = true
  | _, _, [], _, h, _ => absurd h List.not_mem_nil
  | s, w, c :: bs, b, h, hb => by
    simp only [Lock.mark]
    rw [List.mem_cons] at h
    split
    · rename_i hc
      split
      · rename_i hs
        rcases h with rfl | h
        · apply mark_mono
          rw [bit_get hc]
          exact hs
        · exact mark_hit s w bs b h hb
      · rcases h with rfl | h
        · apply mark_mono
          rw [bit_set hc]
          simp
        · exact mark_hit _ _ bs b h (by simpa using hb)
    · rename_i hc
      rcases h with rfl | h
      · exact absurd hb hc
      · exact mark_hit s w bs b h hb

theorem mark_new :
    ∀ (s : Array Bool) (w bs : List Nat) (i : Nat),
      bit (Lock.mark s w bs).1 i = true → bit s i = true ∨ i ∈ (Lock.mark s w bs).2
  | _, _, [], _, h => Or.inl h
  | s, w, b :: bs, i, h => by
    simp only [Lock.mark] at h ⊢
    split at h
    · rename_i hb
      split at h
      · rename_i hs
        simp only [hb, hs, dite_true, ite_true]
        exact mark_new s w bs i h
      · rename_i hs
        simp only [hb, hs, dite_true, Bool.false_eq_true, ite_false]
        rcases mark_new _ _ bs i h with h' | h'
        · rw [bit_set hb] at h'
          by_cases hi : i = b
          · subst hi
            exact Or.inr (mark_sup _ _ bs i (List.mem_cons_self))
          · simp [hi] at h'
            exact Or.inl h'
        · exact Or.inr h'
    · rename_i hb
      simp only [hb, dite_false]
      exact mark_new s w bs i h

theorem mark_work :
    ∀ (s : Array Bool) (w bs : List Nat) (x : Nat),
      x ∈ (Lock.mark s w bs).2 → x ∈ w ∨ (x ∈ bs ∧ bit (Lock.mark s w bs).1 x = true)
  | _, _, [], _, h => Or.inl h
  | s, w, b :: bs, x, h => by
    simp only [Lock.mark] at h ⊢
    split at h
    · rename_i hb
      split at h
      · rename_i hs
        simp only [hb, hs, dite_true, ite_true]
        rcases mark_work s w bs x h with h' | ⟨h1, h2⟩
        · exact Or.inl h'
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rename_i hs
        simp only [hb, hs, dite_true, Bool.false_eq_true, ite_false]
        rcases mark_work _ _ bs x h with h' | ⟨h1, h2⟩
        · rw [List.mem_cons] at h'
          rcases h' with rfl | h'
          · refine Or.inr ⟨List.mem_cons_self, ?_⟩
            apply mark_mono
            rw [bit_set hb]
            simp
          · exact Or.inl h'
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rename_i hb
      simp only [hb, dite_false]
      rcases mark_work s w bs x h with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem mark_count :
    ∀ (s : Array Bool) (w bs : List Nat),
      (Lock.mark s w bs).1.count false + (Lock.mark s w bs).2.length = s.count false + w.length
  | _, _, [] => rfl
  | s, w, b :: bs => by
    simp only [Lock.mark]
    split
    · rename_i hb
      split
      · exact mark_count s w bs
      · rename_i hs
        rw [mark_count]
        have hf : s[b] = false := by simpa using hs
        have h1 : (if s[b] == false then 1 else 0) ≤ s.count false :=
          Array.boole_getElem_le_count hb
        rw [Array.count_set hb]
        simp only [hf, beq_self_eq_true, ite_true, Bool.true_beq, Bool.false_eq_true, ite_false,
          Nat.add_zero, List.length_cons] at h1 ⊢
        omega
    · exact mark_count s w bs

/-! ## The walk -/

/-- The walk's invariant: every marked identity is reached; every one off the worklist has its
in-range targets marked; every root is marked. -/
structure Inv (g : Lock) (s : Array Bool) (w : List Nat) : Prop where
  size : s.size = g.ids.size
  sound : ∀ i, bit s i = true → Reach g i
  work : ∀ x ∈ w, bit s x = true
  closed : ∀ i, bit s i = true → i ∈ w ∨ ∀ b ∈ g.deps i, b < g.ids.size → bit s b = true
  roots : ∀ i, Root g i → bit s i = true

theorem deps_edge {g : Lock} {a b : Nat} (h : b ∈ g.deps a) (hb : b < g.ids.size) : Edge g a b := by
  unfold Lock.deps at h
  split at h
  · rename_i x hx
    exact ⟨x, hx, h, hb⟩
  · exact absurd h List.not_mem_nil

theorem edge_deps {g : Lock} {a b : Nat} (h : Edge g a b) : b ∈ g.deps a ∧ b < g.ids.size := by
  obtain ⟨x, hx, hm, hb⟩ := h
  refine ⟨?_, hb⟩
  simp [Lock.deps, hx, hm]

theorem walk_inv (g : Lock) :
    ∀ (fuel : Nat) (s : Array Bool) (w : List Nat),
      Inv g s w → s.count false + w.length < fuel → Inv g (g.walk fuel s w) []
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, s, [], hi, _ => by simpa only [Lock.walk] using hi
  | k + 1, s, a :: w, hi, hc => by
    simp only [Lock.walk]
    have hsz := mark_size s w (g.deps a)
    have hmono := mark_mono s w (g.deps a)
    have hhit := mark_hit s w (g.deps a)
    have hnew := mark_new s w (g.deps a)
    have hwork := mark_work s w (g.deps a)
    have hsup := mark_sup s w (g.deps a)
    have hcnt := mark_count s w (g.deps a)
    rcases hm : Lock.mark s w (g.deps a) with ⟨s', w'⟩
    simp only [hm] at hsz hmono hhit hnew hwork hsup hcnt
    apply walk_inv g k s' w'
    · have ha : bit s a = true := hi.work a List.mem_cons_self
      refine ⟨by rw [hsz, hi.size], ?_, ?_, ?_, ?_⟩
      · intro i h
        rcases hnew i h with h' | h'
        · exact hi.sound i h'
        · rcases hwork i h' with h'' | ⟨h1, h2⟩
          · exact hi.sound i (hi.work i (List.mem_cons_of_mem _ h''))
          · exact
              Reach.step (hi.sound a ha)
                (deps_edge h1
                  (by
                    rw [← hi.size, ← hsz]; exact bit_lt h2))
      · intro x hx
        rcases hwork x hx with h' | ⟨_, h2⟩
        · exact hmono x (hi.work x (List.mem_cons_of_mem _ h'))
        · exact h2
      · intro i h
        rcases hnew i h with h' | h'
        · rcases hi.closed i h' with h'' | h''
          · rw [List.mem_cons] at h''
            rcases h'' with rfl | h''
            · refine Or.inr fun b hb hlt => hhit b hb ?_
              rw [hi.size]
              exact hlt
            · exact Or.inl (hsup i h'')
          · exact Or.inr fun b hb hlt => hmono b (h'' b hb hlt)
        · exact Or.inl h'
      · intro i h
        exact hmono i (hi.roots i h)
    · simp only [List.length_cons] at hc
      omega

theorem root_iff (g : Lock) (i : Nat) : Root g i ↔ g.isRoot i = true := by
  unfold Root Lock.isRoot
  cases h : g.ids[i]? with
  | none => simp
  | some x => simp

theorem root_lt {g : Lock} {i : Nat} (h : Root g i) : i < g.ids.size := by
  obtain ⟨x, hx, _⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hx).1

theorem count_filter (p : Nat → Bool) :
    ∀ l : List Nat, (l.map p).count false + (l.filter p).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := count_filter p l
    cases h : p a <;> simp [h] <;> omega

theorem init_inv (g : Lock) : Inv g ((List.range g.ids.size).map g.isRoot).toArray g.roots := by
  have hb : ∀ i, bit ((List.range g.ids.size).map g.isRoot).toArray i = true ↔ Root g i := by
    intro i
    unfold bit
    rw [root_iff]
    by_cases hi : i < g.ids.size
    · simp [hi]
    · have hn : g.isRoot i = false := by
        unfold Lock.isRoot
        simp [hi]
      simp [hi, hn]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · intro i h
    exact Reach.root ((hb i).mp h)
  · intro x hx
    unfold Lock.roots at hx
    rw [List.mem_filter, List.mem_range] at hx
    exact (hb x).mpr ((root_iff g x).mpr hx.2)
  · intro i h
    refine Or.inl ?_
    unfold Lock.roots
    have hr := (hb i).mp h
    rw [List.mem_filter, List.mem_range]
    exact ⟨root_lt hr, (root_iff g i).mp hr⟩
  · intro i h
    exact (hb i).mpr h

theorem reach_iff (g : Lock) (i : Nat) : bit g.reach i = true ↔ Reach g i := by
  have hf :=
    walk_inv g (g.ids.size + 1) _ _ (init_inv g)
      (by
        unfold Lock.roots
        have := count_filter g.isRoot (List.range g.ids.size)
        simp only [List.length_range] at this
        simp only [List.count_toArray]
        omega)
  constructor
  · exact hf.sound i
  · intro h
    induction h with
    | root hr => exact hf.roots _ hr
    | step _ he ih =>
      have ⟨hd, hlt⟩ := edge_deps he
      rcases hf.closed _ ih with h' | h'
      · exact absurd h' List.not_mem_nil
      · exact h' _ hd hlt

/-! ## Direct -/

theorem directFrom_size (g : Lock) :
    ∀ (d : Array Bool) (bs : List Nat), (g.directFrom d bs).size = d.size
  | _, [] => rfl
  | d, b :: bs => by
    unfold Lock.directFrom
    rw [List.foldl_cons]
    have := directFrom_size g (if g.isRoot b then d else d.setIfInBounds b true) bs
    unfold Lock.directFrom at this
    rw [this]
    split <;> simp

theorem directFrom_bit (g : Lock) :
    ∀ (d : Array Bool) (bs : List Nat) (i : Nat),
      bit (g.directFrom d bs) i = true ↔ bit d i = true ∨ (i ∈ bs ∧ g.isRoot i = false ∧ i < d.size)
  | d, [], i => by simp [Lock.directFrom]
  | d, b :: bs, i => by
    unfold Lock.directFrom
    rw [List.foldl_cons]
    have ih := directFrom_bit g (if g.isRoot b then d else d.setIfInBounds b true) bs i
    unfold Lock.directFrom at ih
    rw [ih]
    by_cases hr : g.isRoot b = true
    · simp only [hr, ite_true, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2, h3⟩
      · rintro (h | ⟨h1 | h1, h2, h3⟩)
        · exact Or.inl h
        · subst h1
          rw [hr] at h2
          exact absurd h2 Bool.noConfusion
        · exact Or.inr ⟨h1, h2, h3⟩
    · have hr' : g.isRoot b = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, ite_false, Array.size_setIfInBounds, List.mem_cons,
        bit_setIfInBounds]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · by_cases hi : i = b
          · subst hi
            simp at h
            exact Or.inr ⟨Or.inl rfl, hr', h.elim id (fun h => bit_lt h)⟩
          · simp [hi] at h
            exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2, h3⟩
      · rintro (h | ⟨h1 | h1, h2, h3⟩)
        · simp [h]
        · subst h1
          simp [h3]
        · exact Or.inr ⟨h1, h2, h3⟩

theorem directs_fold (g : Lock) :
    ∀ (rs : List Nat) (d : Array Bool) (i : Nat),
      d.size = g.ids.size →
        (bit (rs.foldl (fun d r => g.directFrom d (g.deps r)) d) i = true ↔
          bit d i = true ∨ ∃ r ∈ rs, i ∈ g.deps r ∧ g.isRoot i = false ∧ i < g.ids.size)
  | [], d, i, _ => by simp
  | r :: rs, d, i, hd => by
    rw [List.foldl_cons,
      directs_fold g rs _ i
        (by
          rw [directFrom_size]; exact hd),
      directFrom_bit, hd]
    constructor
    · rintro ((h | h) | ⟨r', hr', h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, List.mem_cons_self, h⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', h⟩
    · rintro (h | ⟨r', hr', h⟩)
      · exact Or.inl (Or.inl h)
      · rw [List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨r', hr', h⟩

theorem directs_iff (g : Lock) (i : Nat) : bit g.directs i = true ↔ Direct g i := by
  unfold Lock.directs
  rw [directs_fold g _ _ i (by simp), bit_replicate]
  simp only [Bool.false_eq_true, false_or]
  unfold Direct
  constructor
  · rintro ⟨r, hr, hd, hn, hlt⟩
    unfold Lock.roots at hr
    rw [List.mem_filter, List.mem_range] at hr
    refine
      ⟨fun h => by
        rw [(root_iff g i).mp h] at hn; exact Bool.noConfusion hn, r, (root_iff g r).mpr hr.2,
        deps_edge hd hlt⟩
  · rintro ⟨hn, r, hr, he⟩
    have ⟨hd, hlt⟩ := edge_deps he
    refine ⟨r, ?_, hd, ?_, hlt⟩
    · unfold Lock.roots
      rw [List.mem_filter, List.mem_range]
      exact ⟨root_lt hr, (root_iff g r).mp hr⟩
    · cases h : g.isRoot i
      · rfl
      · exact absurd ((root_iff g i).mpr h) hn

/-! ## `scopeExact` -/

theorem occurrences_iff (g : Lock) (o : Occurrence) : o ∈ g.occurrences ↔ OccS g o := by
  unfold Lock.occurrences OccS
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · rename_i x hx
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        rw [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        refine ⟨i, x, bit g.directs i, hx, hc.1, (reach_iff g i).mp hc.2, directs_iff g i, ?_⟩
        rw [← h]
        rfl
      · simp at h
    · simp at h
  · rintro ⟨i, x, d, hx, hc, hr, hd, rfl⟩
    refine ⟨i, (Array.getElem?_eq_some_iff.mp hx).1, ?_⟩
    rw [hx]
    have hb : (g.reach[i]?.getD false) = true := (reach_iff g i).mpr hr
    have hdd : d = bit g.directs i := by
      cases hdv : d <;> cases hbv : bit g.directs i
      · rfl
      · exact absurd ((hd.mpr ((directs_iff g i).mp hbv))) (by simp [hdv])
      · exact absurd ((directs_iff g i).mpr (hd.mp hdv)) (by simp [hbv])
      · rfl
    have hcl : (x.cls != .localTree) = true := by simpa using hc
    simp only [hcl, hb, Bool.and_self, ite_true, hdd]
    rfl

end FvdepAudit.Scan.Model.Proof
