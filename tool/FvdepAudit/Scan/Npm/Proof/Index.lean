import FvdepAudit.Scan.Npm.Proof.Trie
import FvdepAudit.Scan.Npm.Proof.Walk
import Std.Data.TreeMap

/-! F2's index over the trie: each entry's node (`nodesOf_inv`), the keys + present hop children per
node (`keysOf_spec`), the walk parents + answers in id order = the reference walk (`answers_eq`). -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan.Npm FvdepAudit.Scan.Npm.Spec

theorem empty_inv : TrieInv Trie.empty := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro j p hj hp
    have : (#[0] : Array Nat)[j]? = none := by
      rw [Array.getElem?_eq_none]
      simp
      omega
    rw [show Trie.empty.par = #[0] from rfl, this] at hp
    cases hp
  · intro i l j
    have hn : Trie.empty.next[(i, l)]? = none := by simp [Trie.empty]
    rw [hn]
    constructor
    · intro h
      cases h
    · rintro ⟨hj, hp, -⟩
      have : (#[0] : Array Nat)[j]? = none := by
        rw [Array.getElem?_eq_none]
        simp
        omega
      rw [show Trie.empty.par = #[0] from rfl, this] at hp
      cases hp

/-- The fold's invariant over the entries placed so far (`done`). -/
def NodesInv (t : Trie) (ids : Array Nat) (done : List Entry) : Prop :=
  TrieInv t ∧
    (∀ a < t.par.size, LocP (path t a)) ∧
    ids.size = done.length ∧
    ∀ (j : Nat) (e : Entry),
      done[j]? = some e → ∃ c, ids[j]? = some c ∧ c < t.par.size ∧ path t c = labelsOf e.key e.kind

theorem nodeStep_inv {t : Trie} {ids : Array Nat} {done : List Entry} (h : NodesInv t ids done)
    {e : Entry} (he : KindS e.key e.kind) :
    NodesInv (nodeStep (t, ids) e).1 (nodeStep (t, ids) e).2 (done ++ [e]) := by
  obtain ⟨hi, hl, hs, hd⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    insertFrom_spec (labelsOf e.key e.kind) t 0 hi (lt_of_some hi.root)
  rw [path_zero, List.nil_append] at h3
  simp only [nodeStep]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro a ha
    by_cases hb : a < t.par.size
    · rw [h5 a hb]
      exact hl a hb
    · obtain ⟨q, hq, he'⟩ := h6 a (by omega) ha
      rw [he', path_zero, List.nil_append]
      exact locP_prefix (labels_loc he) hq
  · simp [hs]
  · intro j x hx
    rw [List.getElem?_append] at hx
    split at hx
    · rename_i hj
      obtain ⟨c, hc, hct, hcp⟩ := hd j x hx
      have hne : j ≠ ids.size := by omega
      refine ⟨c, ?_, Nat.lt_of_lt_of_le hct h4, ?_⟩
      · simp only [Array.getElem?_push, hne, ↓reduceIte]
        exact hc
      · rw [h5 c hct]
        exact hcp
    · rename_i hj
      have hjd : j = done.length := by
        rcases hk : j - done.length with _ | k
        · omega
        · rw [hk] at hx
          simp at hx
      subst hjd
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, ?_, h2, h3⟩
      rw [Array.getElem?_push, hs]
      simp

theorem nodes_fold :
    ∀ (es : List Entry) (t : Trie) (ids : Array Nat) (done : List Entry),
      NodesInv t ids done →
        (∀ e ∈ es, KindS e.key e.kind) →
        NodesInv (es.foldl nodeStep (t, ids)).1 (es.foldl nodeStep (t, ids)).2 (done ++ es)
  | [], t, ids, done, h, _ => by simpa using h
  | e :: es, t, ids, done, h, hk => by
    have h' := nodeStep_inv h (hk e (by simp))
    have := nodes_fold es _ _ (done ++ [e]) h' (fun x hx => hk x (by simp [hx]))
    simp only [List.foldl_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact this

theorem nodesOf_inv (es : List Entry) (hk : ∀ e ∈ es, KindS e.key e.kind) :
    NodesInv (nodesOf es).1 (nodesOf es).2 es := by
  have h0 : NodesInv Trie.empty #[] [] := by
    refine ⟨empty_inv, ?_, rfl, ?_⟩
    · intro a ha
      have : a = 0 := by
        have : Trie.empty.par.size = 1 := rfl
        omega
      subst this
      rw [path_zero]
      exact ⟨[], [], [], by simp, HopsS.nil, rfl⟩
    · intro j e he
      simp at he
  have := nodes_fold es Trie.empty #[] [] h0 hk
  simpa [nodesOf] using this

/-! ## Keys + present hop children per node -/

theorem set_getD (has : Array Bool) (i c : Nat) :
    (has.set! i true).getD c false = true ↔ has.getD c false = true ∨ (i = c ∧ i < has.size) := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases hi : i = c
  · subst hi
    by_cases hs : i < has.size
    · simp [hs]
    · simp [hs]
  · simp [hi]

theorem modify_mem (inst : Array (List (String × String))) (p q : Nat) (x y : String × String) :
    y ∈ (inst.modify p (x :: ·)).getD q [] ↔
      y ∈ inst.getD q [] ∨ (p = q ∧ q < inst.size ∧ y = x) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hp : p = q
  · subst hp
    by_cases hs : p < inst.size
    · simp [hs, or_comm]
    · simp [hs]
  · simp [hp]

theorem keyStep_spec (t : Trie) (has : Array Bool) (inst : Array (List (String × String)))
    (x : Entry × Nat) :
    (keyStep t (has, inst) x).1.size = has.size ∧
      (keyStep t (has, inst) x).2.size = inst.size ∧
      (∀ c,
        (keyStep t (has, inst) x).1.getD c false = true ↔
          has.getD c false = true ∨ (x.2 = c ∧ x.2 < has.size)) ∧
      (∀ q y,
        y ∈ (keyStep t (has, inst) x).2.getD q [] ↔
          y ∈ inst.getD q [] ∨
            ∃ n,
              t.lab.getD x.2 default = .hop n ∧
                t.par.getD x.2 0 = q ∧ q < inst.size ∧ y = (n, x.1.key)) := by
  cases hl : t.lab.getD x.2 default with
  | hop
    n =>
    rw [show
        keyStep t (has, inst) x =
          (has.set! x.2 true, inst.modify (t.par.getD x.2 0) ((n, x.1.key) :: ·))
        by simp [keyStep, hl]]
    refine ⟨by simp [Array.set!_eq_setIfInBounds], by simp, fun c => set_getD has x.2 c, ?_⟩
    intro q y
    rw [modify_mem]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, rfl, h1, h2, h3⟩
    · rintro (h | ⟨n', h0, h1, h2, h3⟩)
      · exact Or.inl h
      · cases h0
        exact Or.inr ⟨h1, h2, h3⟩
  | loc c =>
    rw [show keyStep t (has, inst) x = (has.set! x.2 true, inst) by simp [keyStep, hl]]
    refine ⟨by simp [Array.set!_eq_setIfInBounds], rfl, fun c => set_getD has x.2 c, ?_⟩
    intro q y
    constructor
    · exact Or.inl
    · rintro (h | ⟨n', h0, -⟩)
      · exact h
      · cases h0

theorem keys_fold (t : Trie) :
    ∀ (L : List (Entry × Nat)) (has : Array Bool) (inst : Array (List (String × String))),
      (L.foldl (keyStep t) (has, inst)).1.size = has.size ∧
        (L.foldl (keyStep t) (has, inst)).2.size = inst.size ∧
        (∀ c,
          (L.foldl (keyStep t) (has, inst)).1.getD c false = true ↔
            has.getD c false = true ∨ ∃ x ∈ L, x.2 = c ∧ c < has.size) ∧
        (∀ q y,
          y ∈ (L.foldl (keyStep t) (has, inst)).2.getD q [] ↔
            y ∈ inst.getD q [] ∨
              ∃ x ∈ L,
                ∃ n,
                  t.lab.getD x.2 default = .hop n ∧
                    t.par.getD x.2 0 = q ∧ q < inst.size ∧ y = (n, x.1.key))
  | [], has, inst => by simp
  | x :: L, has, inst => by
    obtain ⟨s1, s2, s3, s4⟩ := keyStep_spec t has inst x
    have ih := keys_fold t L (keyStep t (has, inst) x).1 (keyStep t (has, inst) x).2
    simp only [List.foldl_cons]
    rw [show keyStep t (has, inst) x = ((keyStep t (has, inst) x).1, (keyStep t (has, inst) x).2)
        from rfl]
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨i1.trans s1, i2.trans s2, ?_, ?_⟩
    · intro c
      rw [i3, s3, s1]
      constructor
      · rintro ((h | ⟨h1, h2⟩) | ⟨y, hy, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self, h1, h1 ▸ h2⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
      · rintro (h | ⟨y, hy, h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inl (Or.inr ⟨h1, h1 ▸ h2⟩)
          · exact Or.inr ⟨y, hy, h1, h2⟩
    · intro q y
      rw [i4, s4, s2]
      constructor
      · rintro ((h | h) | ⟨z, hz, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self, h⟩
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h⟩
      · rintro (h | ⟨z, hz, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨z, hz, h⟩

theorem keysOf_spec (t : Trie) (es : List Entry) (ids : Array Nat) :
    (keysOf t es ids).1.size = t.par.size ∧
      (keysOf t es ids).2.size = t.par.size ∧
      (∀ c,
        (keysOf t es ids).1.getD c false = true ↔
          ∃ x ∈ es.zip ids.toList, x.2 = c ∧ c < t.par.size) ∧
      (∀ q y,
        y ∈ (keysOf t es ids).2.getD q [] ↔
          ∃ x ∈ es.zip ids.toList,
            ∃ n,
              t.lab.getD x.2 default = .hop n ∧
                t.par.getD x.2 0 = q ∧ q < t.par.size ∧ y = (n, x.1.key)) := by
  rw [show
      keysOf t es ids =
        (es.zip ids.toList).foldl (keyStep t)
          (Array.replicate t.par.size false, Array.replicate t.par.size [])
      from rfl]
  obtain ⟨h1, h2, h3, h4⟩ :=
    keys_fold t (es.zip ids.toList) (Array.replicate t.par.size false)
      (Array.replicate t.par.size [])
  simp only [Array.size_replicate] at h1 h2 h3 h4
  refine ⟨h1, h2, ?_, ?_⟩
  · intro c
    rw [h3]
    constructor
    · rintro (h | h)
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
        split at h <;> simp at h
      · exact h
    · exact Or.inr
  · intro q y
    rw [h4]
    constructor
    · rintro (h | h)
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
        split at h <;> simp at h
      · exact h
    · exact Or.inr

/-! ## Entries ↔ nodes -/

theorem mem_zip_ids {es : List Entry} {ids : Array Nat} {x : Entry × Nat} :
    x ∈ es.zip ids.toList ↔ ∃ j : Nat, es[j]? = some x.1 ∧ ids[j]? = some x.2 := by
  rw [List.mem_iff_getElem?]
  simp only [List.getElem?_zip_eq_some, Array.getElem?_toList]

theorem has_iff {es : List Entry} {t : Trie} {ids : Array Nat} (hn : NodesInv t ids es) {c : Nat}
    (hc : c < t.par.size) :
    (keysOf t es ids).1.getD c false = true ↔ ∃ e ∈ es, labelsOf e.key e.kind = path t c := by
  rw [(keysOf_spec t es ids).2.2.1]
  constructor
  · rintro ⟨x, hx, rfl, -⟩
    obtain ⟨j, hj1, hj2⟩ := mem_zip_ids.mp hx
    obtain ⟨c', hc1, -, hc3⟩ := hn.2.2.2 j x.1 hj1
    rw [hj2] at hc1
    cases hc1
    exact ⟨x.1, List.mem_of_getElem? hj1, hc3.symm⟩
  · rintro ⟨e, he, hl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨c', hc1, hc2, hc3⟩ := hn.2.2.2 j e hj
    have : c' = c := path_inj hn.1 c' c hc2 hc (hc3.trans hl)
    subst this
    exact ⟨(e, c'), mem_zip_ids.mpr ⟨j, hj, hc1⟩, rfl, hc⟩

theorem inst_iff {es : List Entry} {t : Trie} {ids : Array Nat} (hn : NodesInv t ids es) {p : Nat}
    (hp : p < t.par.size) (n k : String) :
    (n, k) ∈ (keysOf t es ids).2.getD p [] ↔
      ∃ e ∈ es, labelsOf e.key e.kind = path t p ++ [.hop n] ∧ k = e.key := by
  rw [(keysOf_spec t es ids).2.2.2]
  constructor
  · rintro ⟨x, hx, n', hl, hpar, -, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨j, hj1, hj2⟩ := mem_zip_ids.mp hx
    obtain ⟨c, hc1, hc2, hc3⟩ := hn.2.2.2 j x.1 hj1
    rw [hj2] at hc1
    cases hc1
    have hc0 : 0 < x.2 := by
      rcases Nat.eq_zero_or_pos x.2 with h0 | h0
      · rw [h0, getD_some hn.1.lab0] at hl
        cases hl
      · exact h0
    obtain ⟨p', l', hp', hl'⟩ := some_of_lt hn.1 hc2
    rw [getD_some hl'] at hl
    subst hl
    rw [getD_some hp'] at hpar
    subst hpar
    exact ⟨x.1, List.mem_of_getElem? hj1, hc3.symm.trans (path_pos hn.1 hc0 hp' hl'), rfl⟩
  · rintro ⟨e, he, hl, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨c, hc1, hc2, hc3⟩ := hn.2.2.2 j e hj
    rw [hl] at hc3
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        rw [path_zero] at hc3
        simp at hc3
      · exact h0
    obtain ⟨p', l', hp', hl'⟩ := some_of_lt hn.1 hc2
    rw [path_pos hn.1 hc0 hp' hl'] at hc3
    obtain ⟨e1, e2⟩ := List.append_inj' hc3 rfl
    simp only [List.cons.injEq, and_true] at e2
    subst e2
    have hpc := hn.1.lt c p' hc0 hp'
    have := path_inj hn.1 p' p (by omega) hp e1
    subst this
    exact ⟨(e, c), mem_zip_ids.mpr ⟨j, hj, hc1⟩, n, getD_some hl', getD_some hp', hp, rfl⟩

/-! ## Answers (TreeMap lookups) -/

theorem insertMany_none (m : Std.TreeMap String String) :
    ∀ (L : List (String × String)) (n : String), (∀ k, (n, k) ∉ L) → (m.insertMany L)[n]? = m[n]?
  | [], n, _ => by rw [Std.TreeMap.insertMany_nil]
  | x :: L, n, h => by
    rw [show x :: L = (x.1, x.2) :: L from rfl, Std.TreeMap.insertMany_cons,
      insertMany_none _ L n (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      Std.TreeMap.getElem?_insert]
    have : compare x.1 n ≠ .eq := by
      rw [ne_eq, Std.compare_eq_iff_eq]
      rintro rfl
      exact h x.2 List.mem_cons_self
    simp [this]

theorem insertMany_some (m : Std.TreeMap String String) :
    ∀ (L : List (String × String)) (n k : String),
      (n, k) ∈ L → (∀ k', (n, k') ∈ L → k' = k) → (m.insertMany L)[n]? = some k
  | [], _, _, h, _ => by simp at h
  | x :: L, n, k, h, hu => by
    rw [show x :: L = (x.1, x.2) :: L from rfl, Std.TreeMap.insertMany_cons]
    by_cases hL : ∃ k', (n, k') ∈ L
    · obtain ⟨k', hk'⟩ := hL
      have := hu k' (List.mem_cons_of_mem _ hk')
      subst this
      exact insertMany_some _ L n k' hk' (fun k'' hk'' => hu k'' (List.mem_cons_of_mem _ hk''))
    · have hx : x = (n, k) := by
        rcases List.mem_cons.mp h with h | h
        · exact h.symm
        · exact absurd ⟨k, h⟩ hL
      subst hx
      rw [insertMany_none _ L n (fun k' hk' => hL ⟨k', hk'⟩), Std.TreeMap.getElem?_insert]
      simp

/-! ## The walk over the answers (P5) -/

theorem hops_names {hs : List (List Char)} {ns : List String} (h : HopsS hs ns) :
    ∀ m ∈ ns, nmS ∉ m.toList.splitOn '/' := by
  induction h with
  | nil => simp
  | @plain c rest ns' hc _ _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [String.toList_ofList, split_one hc.1]
      simp only [List.mem_singleton]
      exact fun he => compS_ne_nm hc he.symm
    · exact ih m hm
  | @scope s n rest ns' _ hs hn _ _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have h1 : '/' ∉ '@' :: s := by simp [hs]
      rw [String.toList_ofList, split_two h1 hn.1]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨nm_ne_at s, fun he => compS_ne_nm hn he.symm⟩
    · exact ih m hm

theorem hop_name_nm {q : List Label} {m : String} (h : LocP (q ++ [.hop m])) :
    nmS ∉ m.toList.splitOn '/' := by
  obtain ⟨pre, hs, ns, -, hh, he⟩ := h
  have hm : Label.hop m ∈ pre.map locLabel ++ ns.map Label.hop := by
    rw [← he]
    simp
  rcases List.mem_append.mp hm with hm | hm
  · simp [locLabel] at hm
  · obtain ⟨m', hm', he'⟩ := List.mem_map.mp hm
    cases he'
    exact hops_names hh m hm'

theorem loc_all {q : List Label} {c : String} (h : LocP (q ++ [.loc c])) :
    ∃ pre : List (List Char), (∀ x ∈ pre, CompS x) ∧ q ++ [.loc c] = pre.map locLabel := by
  obtain ⟨pre, hs, ns, hpre, -, he⟩ := h
  refine ⟨pre, hpre, ?_⟩
  rcases List.eq_nil_or_concat ns with rfl | ⟨ns', m, rfl⟩
  · simpa using he
  · rw [List.concat_eq_append, List.map_append, ← List.append_assoc] at he
    obtain ⟨-, e2⟩ := List.append_inj' he rfl
    simp at e2

theorem path_flat_ne {t : Trie} (h : TrieInv t) {c : Nat} (hc : c < t.par.size) (h0 : 0 < c) :
    flat (path t c) ≠ [] := by
  intro he
  have := (path_nil h hc).mp (flat_nil he)
  omega

theorem keys_has {es : List Entry} {t : Trie} {ids : Array Nat} (hn : NodesInv t ids es)
    (hk : ∀ e ∈ es, KindS e.key e.kind) {c : Nat} (hc : c < t.par.size) :
    KeyS es (keyText (flat (path t c))) ↔ (keysOf t es ids).1.getD c false = true := by
  rw [has_iff hn hc]
  constructor
  · rintro ⟨e, he, hkey⟩
    exact ⟨e, he, (key_labels (hn.2.1 c hc) (hk e he)).mp hkey⟩
  · rintro ⟨e, he, hl⟩
    exact ⟨e, he, (key_labels (hn.2.1 c hc) (hk e he)).mpr hl⟩

theorem keys_child {es : List Entry} {t : Trie} {ids : Array Nat} (hn : NodesInv t ids es)
    (hk : ∀ e ∈ es, KindS e.key e.kind) {j : Nat} (hj : j < t.par.size) {n : String} (hnm : NameS n)
    (k : String) :
    (n, k) ∈ (keysOf t es ids).2.getD j [] ↔
      KeyS es (keyText (flat (path t j) ++ nmS :: n.toList.splitOn '/')) ∧
        k = keyText (flat (path t j) ++ nmS :: n.toList.splitOn '/') := by
  rw [inst_iff hn hj]
  constructor
  · rintro ⟨e, he, hl, rfl⟩
    have := (child_key (hn.2.1 j hj) hnm (hk e he)).mpr hl
    exact ⟨⟨e, he, this⟩, this⟩
  · rintro ⟨⟨e, he, hkey⟩, rfl⟩
    exact ⟨e, he, (child_key (hn.2.1 j hj) hnm (hk e he)).mp hkey, hkey.symm⟩

theorem resolveGo_fuel (present : String → Bool) (n : String) {f f' : Nat} {l : List (List Char)}
    (hf : l.length < f) (hf' : l.length < f') :
    resolveGo present n f l = resolveGo present n f' l := by
  have h1 := resolveGo_spec present n f l hf
  have h2 := resolveGo_spec present n f' l hf'
  cases e : resolveGo present n f l with
  | none => exact (h2.2.mpr (h1.2.mp e)).symm
  | some k => exact ((h2.1 k).mpr ((h1.1 k).mp e)).symm

/-- ParentS over a local location grown by one component, the grown prefix no key. -/
theorem parentS_grow {keys : String → Prop} {L : List (List Char)} {x : List Char}
    {q : List (List Char)} (hn : nmS ∉ L ++ [x]) (hk : ¬keys (keyText L)) (h : ParentS keys L q) :
    ParentS keys (L ++ [x]) q := by
  have hL : nmS ∉ L := fun hm => hn (List.mem_append_left _ hm)
  rcases h with ⟨a, b, he, -, -⟩ | ⟨-, ⟨k, h0, h1, h2, rfl, h3⟩ | ⟨h1, rfl⟩⟩
  · exact absurd (he ▸ List.mem_append_right _ List.mem_cons_self) hL
  · refine
      Or.inr
        ⟨hn,
          Or.inl
            ⟨k, h0, by
              simp; omega, ?_, ?_, ?_⟩⟩
    · rw [List.take_append_of_le_length (by omega)]
      exact h2
    · rw [List.take_append_of_le_length (by omega)]
    · intro k' hk1 hk2
      simp only [List.length_append, List.length_singleton] at hk2
      by_cases hk3 : k' < L.length
      · rw [List.take_append_of_le_length (by omega)]
        exact h3 k' hk1 hk3
      · have : k' = L.length := by omega
        subst this
        rw [List.take_left]
        exact hk
  · refine Or.inr ⟨hn, Or.inr ⟨fun k hk1 hk2 => ?_, rfl⟩⟩
    simp only [List.length_append, List.length_singleton] at hk2
    by_cases hk3 : k < L.length
    · rw [List.take_append_of_le_length (by omega)]
      exact h1 k hk1 hk3
    · have : k = L.length := by omega
      subst this
      rw [List.take_left]
      exact hk

/-- The answers loop's invariant over the nodes done (`w.size` of them): each one's walk parent +
answers = the walk's. -/
def AnsInv (t : Trie) (present : String → Bool) (w : Array Nat)
    (a : Array (Std.TreeMap String String)) : Prop :=
  w.size = a.size ∧
    0 < w.size ∧
    w.size ≤ t.par.size ∧
    ∀ j < w.size,
      ∃ wj,
        w[j]? = some wj ∧
          (j = 0 → wj = 0) ∧
          (0 < j → wj < j ∧ flat (path t wj) = parent present (flat (path t j))) ∧
          ∀ n,
            NameS n →
              (a.getD j ∅)[n]? =
                resolveGo present n ((flat (path t j)).length + 1) (flat (path t j))

theorem walkPar_spec {es : List Entry} {t : Trie} {ids : Array Nat} (hn : NodesInv t ids es)
    (hk : ∀ e ∈ es, KindS e.key e.kind) {present : String → Bool}
    (hpr : ∀ s, present s = true ↔ KeyS es s) {w : Array Nat}
    {a : Array (Std.TreeMap String String)} (hi : AnsInv t present w a) (hm : w.size < t.par.size) :
    walkPar t (keysOf t es ids).1 w w.size < w.size ∧
      flat (path t (walkPar t (keysOf t es ids).1 w w.size)) =
        parent present (flat (path t w.size)) := by
  obtain ⟨-, h0, -, hj⟩ := hi
  obtain ⟨p, l, hp, hl⟩ := some_of_lt hn.1 hm
  have hpm : p < w.size := hn.1.lt w.size p h0 hp
  have hpath : path t w.size = path t p ++ [l] := path_pos hn.1 h0 hp hl
  have hlocP : LocP (path t w.size) := hn.2.1 w.size hm
  have hps : p < t.par.size := by omega
  unfold walkPar
  rw [getD_some hp, getD_some hl]
  cases l with
  | hop n' =>
    refine ⟨hpm, ?_⟩
    have hb := hop_name_nm (hpath ▸ hlocP)
    have hfl : flat (path t w.size) = flat (path t p) ++ nm :: n'.toList.splitOn '/' := by
      rw [hpath, flat_append]
      simp [flat, comps, nm_eq]
    rw [hfl]
    unfold parent
    have hc : (flat (path t p) ++ nm :: n'.toList.splitOn '/').contains nm = true := by simp
    simp only [hc, ↓reduceIte]
    exact (beforeLast_eq _ _ hb).symm
  | loc c =>
    obtain ⟨pre, hpre, hpe⟩ := loc_all (hpath ▸ hlocP)
    have hnm : nmS ∉ flat (path t w.size) := by
      rw [hpath, hpe, flat_locs]
      exact fun h => compS_ne_nm (hpre _ h) rfl
    have hfl : flat (path t w.size) = flat (path t p) ++ [c.toList] := by
      rw [hpath, flat_append]
      simp [flat, comps]
    suffices h :
      ∃ r,
        (if (p == 0 || (keysOf t es ids).1.getD p false) = true then p else w.getD p 0) = r ∧
          r < w.size ∧ ParentS (Keys present) (flat (path t w.size)) (flat (path t r))
      by
      obtain ⟨r, hr, hrl, hrp⟩ := h
      simp only
      rw [hr]
      exact ⟨hrl, parentS_eq present _ _ hrp⟩
    by_cases hp0 : p = 0
    · subst hp0
      refine
        ⟨0, by simp, h0,
          Or.inr
            ⟨hnm,
              Or.inr
                ⟨fun k hk1 hk2 => ?_, by
                  rw [path_zero]; rfl⟩⟩⟩
      rw [hfl, path_zero] at hk2
      simp [flat] at hk2
      omega
    · have hp0' : 0 < p := Nat.pos_of_ne_zero hp0
      have hpne := path_flat_ne hn.1 hps hp0'
      by_cases hh : (keysOf t es ids).1.getD p false = true
      · refine
          ⟨p, by simp [hh], hpm,
            Or.inr
              ⟨hnm,
                Or.inl
                  ⟨(flat (path t p)).length, List.length_pos_iff.mpr hpne, by
                    rw [hfl]; simp, ?_, ?_, ?_⟩⟩⟩
        · rw [hfl, List.take_left]
          exact (hpr _).mpr ((keys_has hn hk hps).mpr hh)
        · rw [hfl, List.take_left]
        · intro k' hk1 hk2
          rw [hfl] at hk2
          simp at hk2
          omega
      · have hh' : (keysOf t es ids).1.getD p false = false := by simpa using hh
        obtain ⟨wp, hwp, -, hwp2, -⟩ := hj p hpm
        obtain ⟨hwl, hwe⟩ := hwp2 hp0'
        refine ⟨wp, by simp [hp0, hh', getD_some hwp], by omega, ?_⟩
        have hps' : ParentS (Keys present) (flat (path t p)) (flat (path t wp)) := by
          rw [hwe]
          exact parent_spec present _
        rw [hfl]
        refine parentS_grow (hfl ▸ hnm) ?_ hps'
        intro hkey
        exact hh ((keys_has hn hk hps).mp ((hpr _).mp hkey))

theorem ans_step {es : List Entry} {t : Trie} {ids : Array Nat} (hn : NodesInv t ids es)
    (hk : ∀ e ∈ es, KindS e.key e.kind) {present : String → Bool}
    (hpr : ∀ s, present s = true ↔ KeyS es s) {w : Array Nat}
    {a : Array (Std.TreeMap String String)} (hi : AnsInv t present w a) (hm : w.size < t.par.size) :
    AnsInv t present (w.push (walkPar t (keysOf t es ids).1 w w.size))
      (a.push
        ((a.getD (walkPar t (keysOf t es ids).1 w w.size) ∅).insertMany
          ((keysOf t es ids).2.getD w.size []))) := by
  have hW := walkPar_spec hn hk hpr hi hm
  obtain ⟨hs, h0, hle, hj⟩ := hi
  have hA :
    ∀ n,
      NameS n →
        ((a.getD (walkPar t (keysOf t es ids).1 w w.size) ∅).insertMany
              ((keysOf t es ids).2.getD w.size []))[n]? =
          resolveGo present n ((flat (path t w.size)).length + 1) (flat (path t w.size)) := by
    intro n hnm
    have hLne : flat (path t w.size) ≠ [] := path_flat_ne hn.1 hm h0
    have hunf :
      resolveGo present n ((flat (path t w.size)).length + 1) (flat (path t w.size)) =
        if present (keyOf (flat (path t w.size) ++ nm :: n.toList.splitOn '/')) then
          some (keyOf (flat (path t w.size) ++ nm :: n.toList.splitOn '/'))
        else
          if (flat (path t w.size)).isEmpty then none
          else
            resolveGo present n (flat (path t w.size)).length
              (parent present (flat (path t w.size))) :=
      rfl
    rw [hunf]
    by_cases hx : ∃ k, (n, k) ∈ (keysOf t es ids).2.getD w.size []
    · obtain ⟨k, hkm⟩ := hx
      obtain ⟨hkey, rfl⟩ := (keys_child hn hk hm hnm k).mp hkm
      rw [insertMany_some _ _ n _ hkm (fun k' hk' => ((keys_child hn hk hm hnm k').mp hk').2)]
      have hp : present (keyOf (flat (path t w.size) ++ nm :: n.toList.splitOn '/')) = true :=
        (hpr _).mpr hkey
      rw [hp]
      rfl
    · rw [insertMany_none _ _ n (fun k hk' => hx ⟨k, hk'⟩)]
      have hnp : present (keyOf (flat (path t w.size) ++ nm :: n.toList.splitOn '/')) = false := by
        cases e : present (keyOf (flat (path t w.size) ++ nm :: n.toList.splitOn '/')) with
        | false => rfl
        | true => exact absurd ⟨_, (keys_child hn hk hm hnm _).mpr ⟨(hpr _).mp e, rfl⟩⟩ hx
      have hne : (flat (path t w.size)).isEmpty = false := by simpa using hLne
      simp only [hnp, hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨wj', hwj', -, -, hans⟩ := hj _ hW.1
      rw [hans n hnm, hW.2]
      exact resolveGo_fuel present n (Nat.lt_succ_self _) (parent_lt present hLne)
  refine
    ⟨by simp [hs], by simp, by
      simp; omega, ?_⟩
  intro j hjm
  simp only [Array.size_push] at hjm
  by_cases hjlt : j < w.size
  · obtain ⟨wj, h1, h2, h3, h4⟩ := hj j hjlt
    refine ⟨wj, ?_, h2, h3, ?_⟩
    · rw [Array.getElem?_push]
      simp [Nat.ne_of_lt hjlt, h1]
    · intro n hnm
      rw [getD_push_lt a _ ∅ (hs ▸ hjlt)]
      exact h4 n hnm
  · have hjm' : j = w.size := by omega
    subst hjm'
    refine
      ⟨walkPar t (keysOf t es ids).1 w w.size, by simp, fun h => absurd h (by omega), fun _ => hW,
        ?_⟩
    intro n hnm
    have :
      (a.push
              ((a.getD (walkPar t (keysOf t es ids).1 w w.size) ∅).insertMany
                ((keysOf t es ids).2.getD w.size []))).getD
          w.size ∅ =
        (a.getD (walkPar t (keysOf t es ids).1 w w.size) ∅).insertMany
          ((keysOf t es ids).2.getD w.size []) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hs]
      simp
    rw [this]
    exact hA n hnm

theorem answersGo_inv {es : List Entry} {t : Trie} {ids : Array Nat} (hn : NodesInv t ids es)
    (hk : ∀ e ∈ es, KindS e.key e.kind) {present : String → Bool}
    (hpr : ∀ s, present s = true ↔ KeyS es s) :
    ∀ (k : Nat) (w : Array Nat) (a : Array (Std.TreeMap String String)),
      AnsInv t present w a →
        w.size + k = t.par.size →
        AnsInv t present (answersGo t (keysOf t es ids).1 (keysOf t es ids).2 k (w, a)).1
            (answersGo t (keysOf t es ids).1 (keysOf t es ids).2 k (w, a)).2 ∧
          (answersGo t (keysOf t es ids).1 (keysOf t es ids).2 k (w, a)).1.size = t.par.size
  | 0, w, a, hi, hs => by
    refine ⟨hi, ?_⟩
    show w.size = t.par.size
    omega
  | k + 1, w, a, hi, hs => by
    have h' := ans_step hn hk hpr hi (by omega)
    exact
      answersGo_inv hn hk hpr k _ _ h'
        (by
          simp; omega)

/-- P5 over the index: each node's answer to a declared name = the walk's from its location. -/
theorem answers_eq {es : List Entry} (hk : ∀ e ∈ es, KindS e.key e.kind) {present : String → Bool}
    (hpr : ∀ s, present s = true ↔ KeyS es s) {c : Nat} (hc : c < (nodesOf es).1.par.size)
    {n : String} (hnm : NameS n) :
    ((answers (nodesOf es).1 (keysOf (nodesOf es).1 es (nodesOf es).2).1
              (keysOf (nodesOf es).1 es (nodesOf es).2).2).getD
          c ∅)[n]? =
      resolveGo present n ((flat (path (nodesOf es).1 c)).length + 1)
        (flat (path (nodesOf es).1 c)) := by
  have hn := nodesOf_inv es hk
  have h0 : 0 < (nodesOf es).1.par.size := lt_of_some hn.1.root
  have hinit :
    AnsInv (nodesOf es).1 present #[0]
      #[(∅ : Std.TreeMap String String).insertMany
          ((keysOf (nodesOf es).1 es (nodesOf es).2).2.getD 0 [])] := by
    refine
      ⟨rfl, by simp, by
        simp only [List.size_toArray, List.length_singleton]; omega, ?_⟩
    intro j hj
    simp only [List.size_toArray, List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    refine ⟨0, rfl, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
    intro n hnm
    rw [path_zero]
    show
      (((∅ : Std.TreeMap String String).insertMany
            ((keysOf (nodesOf es).1 es (nodesOf es).2).2.getD 0 []))[n]?) =
        _
    have hunf :
      resolveGo present n ((flat []).length + 1) (flat []) =
        if present (keyOf ([] ++ nm :: n.toList.splitOn '/')) then
          some (keyOf ([] ++ nm :: n.toList.splitOn '/'))
        else none := by
      simp [resolveGo, flat]
    rw [hunf]
    have hp0 := path_zero (nodesOf es).1
    by_cases hx : ∃ k, (n, k) ∈ (keysOf (nodesOf es).1 es (nodesOf es).2).2.getD 0 []
    · obtain ⟨k, hkm⟩ := hx
      obtain ⟨hkey, rfl⟩ := (keys_child hn hk h0 hnm k).mp hkm
      rw [insertMany_some _ _ n _ hkm (fun k' hk' => ((keys_child hn hk h0 hnm k').mp hk').2)]
      rw [hp0] at hkey
      have hp : present (keyOf ([] ++ nm :: n.toList.splitOn '/')) = true := (hpr _).mpr hkey
      rw [hp, hp0]
      rfl
    · rw [insertMany_none _ _ n (fun k hk' => hx ⟨k, hk'⟩), Std.TreeMap.getElem?_emptyc]
      have hnp : present (keyOf ([] ++ nm :: n.toList.splitOn '/')) = false := by
        cases e : present (keyOf ([] ++ nm :: n.toList.splitOn '/')) with
        | false => rfl
        | true =>
          refine absurd ⟨_, (keys_child hn hk h0 hnm _).mpr ⟨?_, rfl⟩⟩ hx
          rw [hp0]
          exact (hpr _).mp e
      rw [hnp]
      rfl
  obtain ⟨hf, hfs⟩ :=
    answersGo_inv hn hk hpr ((nodesOf es).1.par.size - 1) _ _ hinit
      (by
        simp; omega)
  obtain ⟨-, -, -, hj⟩ := hf
  obtain ⟨-, -, -, -, hans⟩ := hj c (by omega)
  exact hans n hnm

end FvdepAudit.Scan.Npm.Proof
