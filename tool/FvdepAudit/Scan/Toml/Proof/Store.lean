import FvdepAudit.Scan.Toml.Spec

/-! The reader's table store (`Tab`, `Store`: `step`, `walk`, `defineTable`, `appendAot`,
`header`, `build`) against the spec's table rules (`stepS`, `walkS`, `defineS`, `appendS`,
`headerS`, `treeOf`): under the store invariant (each table's keys unique, its index exact) each
operation's result abstracts to the spec's (an error to none) + keeps the invariant. -/

namespace FvdepAudit.Scan.Toml.Proof

open FvdepCore.Scan.Toml
open FvdepAudit.Scan.Toml.Spec

/-! ## The abstraction -/

/-- A slot as the spec's entry. -/
def absSlot : Slot → Spec.Entry
  | .tab id => .tab id
  | .aot ids => .aot ids.toList
  | .val v => .val v

/-- A table as the spec's table. -/
def absTab (t : Tab) : Spec.Table := ⟨t.slots.toList.map fun e => (e.1, absSlot e.2), t.explicit⟩

/-- The store as the spec's tables. -/
def absStore (st : Store) : List Spec.Table := st.toList.map absTab

/-! ## Keyed lists -/

theorem lookup_map {β γ : Type} (f : β → γ) (k : String) :
    ∀ l : List (String × β), (l.map fun e => (e.1, f e.2)).lookup k = (l.lookup k).map f
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    cases k == a with
    | true => rfl
    | false => exact lookup_map f k l

theorem lookup_none {β : Type} {k : String} :
    ∀ {l : List (String × β)}, k ∉ l.map Prod.fst → l.lookup k = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    have hb : (k == a) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      subst e
      exact h (by simp)
    simp only [List.lookup_cons, hb]
    exact lookup_none fun hm => h (List.mem_cons_of_mem _ hm)

theorem lookup_eq {β : Type} {k : String} {b : β} :
    ∀ {l : List (String × β)} {i : Nat},
      (l.map Prod.fst).Nodup → l[i]? = some (k, b) → l.lookup k = some b
  | [], _, _, h => by simp at h
  | (a, c) :: l, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | (a, c) :: l, i + 1, hn, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, List.nodup_cons] at hn
    have hk : k ∈ l.map Prod.fst := List.mem_map.2 ⟨(k, b), List.mem_of_getElem? h, rfl⟩
    have hb : (k == a) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      subst e
      exact hn.1 hk
    simp only [List.lookup_cons, hb]
    exact lookup_eq hn.2 h

theorem keys_map {β γ : Type} {ab : String × β → String × γ} (hab : ∀ e, (ab e).1 = e.1) :
    ∀ l : List (String × β), (l.map ab).map Prod.fst = l.map Prod.fst
  | [] => rfl
  | a :: l => by simp only [List.map_cons, hab, keys_map hab l]

theorem map_ite_none {γ : Type} {k : String} {Y : γ} :
    ∀ {l : List (String × γ)},
      k ∉ l.map Prod.fst → (l.map fun e => if e.1 = k then (k, Y) else e) = l
  | [], _ => rfl
  | a :: l, h => by
    have ha : a.1 ≠ k := by
      intro e
      apply h
      rw [← e]
      exact List.mem_map_of_mem (List.mem_cons_self ..)
    simp only [List.map_cons, ha, ↓reduceIte, map_ite_none fun hm => h (List.mem_cons_of_mem _ hm)]

theorem map_fst_modify {β : Type} {g : String × β → String × β} (hg : ∀ e, (g e).1 = e.1) :
    ∀ (l : List (String × β)) (i : Nat), (l.modify i g).map Prod.fst = l.map Prod.fst
  | [], _ => by simp
  | a :: l, 0 => by simp [hg]
  | a :: l, i + 1 => by simp [map_fst_modify hg l i]

/-- `[[p]]`'s update of one key's entry (`Tab.pushAot`) seen through the abstraction: with unique
keys, modifying the key's position = rewriting every entry of that key. -/
theorem map_modify_key {β γ : Type} {ab : String × β → String × γ} {g : String × β → String × β}
    (hab : ∀ e, (ab e).1 = e.1) {k : String} {Y : γ} :
    ∀ {l : List (String × β)} {i : Nat} {e : String × β},
      (l.map Prod.fst).Nodup →
        l[i]? = some e →
        e.1 = k →
        ab (g e) = (k, Y) →
        (l.modify i g).map ab = (l.map ab).map fun e' => if e'.1 = k then (k, Y) else e'
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, 0, e, hn, h, he, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.map_cons, List.nodup_cons] at hn
    have hk : k ∉ (l.map ab).map Prod.fst := by
      rw [keys_map hab, ← he]
      exact hn.1
    simp only [List.modify_zero_cons, List.map_cons, hab, he, ↓reduceIte, hg, map_ite_none hk]
  | a :: l, i + 1, e, hn, h, he, hg => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, List.nodup_cons] at hn
    have ha : a.1 ≠ k := by
      intro e'
      apply hn.1
      rw [e', ← he]
      exact List.mem_map_of_mem (List.mem_of_getElem? h)
    simp only [List.modify_succ_cons, List.map_cons, hab, ha, ↓reduceIte,
      map_modify_key hab hn.2 h he hg]

theorem map_modify {α β : Type} {f : α → α} {g : α → β} {h : β → β} :
    ∀ (l : List α) (i : Nat),
      (∀ x, l[i]? = some x → g (f x) = h (g x)) → (l.modify i f).map g = (l.map g).modify i h
  | [], _, _ => by simp
  | a :: l, 0, hx => by simp [hx a rfl]
  | a :: l, i + 1, hx => by simp [map_modify l i fun x h' => hx x (by simpa using h')]

/-! ## The table invariant -/

/-- A table's keys are unique + its index gives each key's position. -/
structure TabInv (t : Tab) : Prop where
  nodup : (t.slots.toList.map Prod.fst).Nodup
  index : ∀ (k : String) (i : Nat), t.index[k]? = some i ↔ Option.map Prod.fst t.slots[i]? = some k

theorem find?_eq {t : Tab} (hi : TabInv t) (k : String) : t.find? k = t.slots.toList.lookup k := by
  unfold Tab.find?
  cases h : t.index[k]? with
  | some i =>
    have hk := (hi.index k i).1 h
    cases hs : t.slots[i]? with
    | none => simp [hs] at hk
    | some e =>
      have h1 : e.1 = k := by simpa [hs] using hk
      have hl : t.slots.toList.lookup k = some e.2 :=
        lookup_eq (i := i) hi.nodup (by rw [Array.getElem?_toList, hs, ← h1])
      simp [hs, hl]
  | none =>
    have hl : t.slots.toList.lookup k = none := by
      apply lookup_none
      intro hm
      obtain ⟨e, hm, he⟩ := List.mem_map.1 hm
      obtain ⟨i, hi', hei⟩ := List.getElem_of_mem hm
      have hs : t.slots[i]? = some e := by
        rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi', hei]
      have := (hi.index k i).2 (by simp [hs, he])
      rw [h] at this
      cases this
    simp [hl]

theorem tabInv_empty (e : Bool) : TabInv (Tab.empty e) where
  nodup := List.nodup_nil
  index k i := by simp [Tab.empty]

theorem tabInv_add {t : Tab} (hi : TabInv t) {k : String} (hk : t.find? k = none) (s : Slot) :
    TabInv (t.add k s) := by
  have hm : k ∉ t.slots.toList.map Prod.fst := by
    intro hm
    obtain ⟨e, hm, he⟩ := List.mem_map.1 hm
    obtain ⟨i, hi', hei⟩ := List.getElem_of_mem hm
    rw [find?_eq hi,
      lookup_eq (k := k) (b := e.2) (i := i) hi.nodup
        (by rw [List.getElem?_eq_getElem hi', hei, ← he])] at hk
    cases hk
  have hn : ∀ j : Nat, Option.map Prod.fst t.slots[j]? ≠ some k := by
    intro j hj
    cases hs : t.slots[j]? with
    | none => simp [hs] at hj
    | some x =>
      have hx : x.1 = k := by simpa [hs] using hj
      apply hm
      rw [← hx]
      exact
        List.mem_map_of_mem
          (List.mem_of_getElem? (i := j)
            (by
              rw [Array.getElem?_toList]; exact hs))
  have hsz : t.slots[t.slots.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
  refine ⟨?_, fun k' i => ?_⟩
  · simp only [Tab.add, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨hi.nodup, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb e
    rw [List.mem_singleton] at hb
    subst hb
    subst e
    exact hm ha
  · show
      (t.index.insert k t.slots.size)[k']? = some i ↔
        Option.map Prod.fst (t.slots.push (k, s))[i]? = some k'
    rw [Std.HashMap.getElem?_insert, Array.getElem?_push]
    split
    · next hb =>
        have e : k = k' := by simpa using hb
        subst e
        split
        · next ei =>
            subst ei
            exact iff_of_true rfl rfl
        · next ei =>
            apply iff_of_false
            · intro h
              exact ei (Option.some.inj h).symm
            · exact hn i
    · next hb =>
        have e : k ≠ k' := by simpa using hb
        split
        · next ei =>
            subst ei
            apply iff_of_false
            · intro h
              have := (hi.index k' t.slots.size).1 h
              rw [hsz] at this
              cases this
            · intro h
              exact e (Option.some.inj h)
        · next ei => exact hi.index k' i

theorem fst_modify {β : Type} {g : String × β → String × β} (hg : ∀ e, (g e).1 = e.1)
    (xs : Array (String × β)) (i j : Nat) :
    Option.map Prod.fst (xs.modify i g)[j]? = Option.map Prod.fst xs[j]? := by
  rw [Array.getElem?_modify]
  split
  · cases xs[j]? with
    | none => rfl
    | some e => simp [hg]
  · rfl

theorem tabInv_pushAot {t : Tab} (hi : TabInv t) (k : String) (n : Nat) :
    TabInv (t.pushAot k n) := by
  unfold Tab.pushAot
  cases t.index[k]? with
  | none => exact hi
  | some i =>
    refine ⟨?_, fun k' j => ?_⟩
    · dsimp only
      rw [Array.toList_modify, map_fst_modify]
      · exact hi.nodup
      · intro e
        rfl
    · dsimp only
      rw [fst_modify]
      · exact hi.index k' j
      · intro e
        rfl

theorem tabInv_explicit {t : Tab} (hi : TabInv t) : TabInv { t with explicit := true } :=
  ⟨hi.nodup, hi.index⟩

/-! ## The store invariant + the abstraction's laws -/

/-- Every table of the store (an id past the end reads the empty table) keeps the table
invariant. -/
def StoreInv (st : Store) : Prop := ∀ t, TabInv (tabAt st t)

theorem tableAt_abs (st : Store) (t : Nat) : tableAt (absStore st) t = absTab (tabAt st t) := by
  unfold tableAt tabAt absStore
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases st[t]? <;> rfl

theorem entryAt_abs {st : Store} (hi : StoreInv st) (t : Nat) (k : String) :
    entryAt (absStore st) t k = ((tabAt st t).find? k).map absSlot := by
  rw [entryAt, tableAt_abs, find?_eq (hi t)]
  exact lookup_map absSlot k _

theorem absTab_empty (e : Bool) : absTab (Tab.empty e) = ⟨[], e⟩ := rfl

theorem absTab_explicit (x : Tab) : (absTab x).explicit = x.explicit := rfl

theorem absSlot_aot1 (n : Nat) : absSlot (.aot #[n]) = .aot [n] := rfl

theorem abs_push (st : Store) (x : Tab) : absStore (st.push x) = absStore st ++ [absTab x] := by
  simp [absStore]

theorem abs_length (st : Store) : (absStore st).length = st.size := by simp [absStore]

theorem abs_modify {st : Store} {t : Nat} {f : Tab → Tab} {h : Spec.Table → Spec.Table}
    (hx : ∀ x, st[t]? = some x → absTab (f x) = h (absTab x)) :
    absStore (st.modify t f) = (absStore st).modify t h := by
  unfold absStore
  rw [Array.toList_modify]
  exact
    map_modify _ _ fun x hx' =>
      hx x
        (by
          rw [← Array.getElem?_toList]; exact hx')

theorem abs_add (st : Store) (t : Nat) (k : String) (s : Slot) :
    absStore (st.modify t (·.add k s)) = addEntry (absStore st) t k (absSlot s) := by
  rw [addEntry]
  exact abs_modify fun x _ => by simp [absTab, Tab.add]

theorem abs_explicit (st : Store) (t : Nat) :
    absStore (st.modify t fun x => { x with explicit := true }) =
      (absStore st).modify t fun x => { x with explicit := true } := abs_modify fun _ _ => rfl

theorem tabAt_some {st : Store} {t : Nat} {x : Tab} (h : st[t]? = some x) : tabAt st t = x := by
  simp [tabAt, h]

theorem storeInv_modify {st : Store} (hi : StoreInv st) {t : Nat} {f : Tab → Tab}
    (hf : TabInv (f (tabAt st t))) : StoreInv (st.modify t f) := by
  intro j
  unfold tabAt
  rw [Array.getElem?_modify]
  split
  · next e =>
      subst e
      cases h : st[t]? with
      | none => exact tabInv_empty false
      | some x =>
        rw [tabAt_some h] at hf
        exact hf
  · exact hi j

theorem storeInv_push {st : Store} (hi : StoreInv st) {x : Tab} (hx : TabInv x) :
    StoreInv (st.push x) := by
  intro j
  unfold tabAt
  rw [Array.getElem?_push]
  split
  · exact hx
  · exact hi j

theorem storeInv_init : StoreInv #[Tab.empty true] := by
  intro j
  unfold tabAt
  rcases j with _ | j
  · exact tabInv_empty true
  · have : (#[Tab.empty true] : Store)[j + 1]? = none := by simp
    rw [this]
    exact tabInv_empty false

theorem absStore_init : absStore #[Tab.empty true] = [⟨[], true⟩] := rfl

theorem absTab_pushAot {x : Tab} (hi : TabInv x) {k : String} {ids : Array Nat}
    (hf : x.find? k = some (.aot ids)) (n : Nat) :
    absTab (x.pushAot k n) =
      { absTab x with
        entries :=
          (absTab x).entries.map fun e =>
            if e.1 = k then (k, .aot (ids.toList ++ [n])) else e } := by
  unfold Tab.find? at hf
  unfold Tab.pushAot
  cases h : x.index[k]? with
  | none => simp [h] at hf
  | some i =>
    cases hs : x.slots[i]? with
    | none => simp [h, hs] at hf
    | some e =>
      have h2 : e.2 = .aot ids := by simpa [h, hs] using hf
      have h1 : e.1 = k := by simpa [hs] using (hi.index k i).1 h
      simp only [absTab]
      congr 1
      rw [Array.toList_modify]
      refine map_modify_key ?_ hi.nodup (i := i) ?_ h1 ?_
      · intro _
        rfl
      · rw [Array.getElem?_toList]
        exact hs
      · obtain ⟨e1, e2⟩ := e
        simp only at h1 h2
        subst h1
        subst h2
        simp [absSlot]

/-! ## The operations -/

/-- A store operation's result against the spec's: an error = none, a result = the spec's under
the abstraction, the invariant kept. -/
def Refines : Except String (Store × Nat) → Option (List Spec.Table × Nat) → Prop
  | .ok p, o => o = some (absStore p.1, p.2) ∧ StoreInv p.1
  | .error _, o => o = none

theorem refines_ok {p : Store × Nat} {o : Option (List Spec.Table × Nat)} :
    Refines (.ok p) o ↔ o = some (absStore p.1, p.2) ∧ StoreInv p.1 := Iff.rfl

theorem refines_error {e : String} {o : Option (List Spec.Table × Nat)} :
    Refines (.error e) o ↔ o = none := Iff.rfl

theorem back?_eq (ids : Array Nat) : ids.back? = ids.toList.getLast? := by
  rcases ids with ⟨l⟩
  exact List.back?_toArray l

theorem step_refines {st : Store} (hi : StoreInv st) (t : Nat) (k : String) :
    Refines (step st t k) (stepS (absStore st) t k) := by
  have he := entryAt_abs hi t k
  unfold step stepS
  rw [he]
  cases h : (tabAt st t).find? k with
  | none =>
    refine
      refines_ok.2
        ⟨?_, storeInv_push (storeInv_modify hi (tabInv_add (hi t) h _)) (tabInv_empty false)⟩
    simp only [Option.map_none, abs_push, abs_add, abs_length, absTab_empty, absSlot]
  | some s =>
    cases s with
    | tab id => exact refines_ok.2 ⟨rfl, hi⟩
    | aot ids =>
      simp only [Option.map_some, absSlot, back?_eq]
      cases ids.toList.getLast? with
      | none => exact refines_error.2 rfl
      | some id => exact refines_ok.2 ⟨rfl, hi⟩
    | val v => exact refines_error.2 rfl

theorem walk_refines :
    ∀ {st : Store} (t : Nat) (ks : List String),
      StoreInv st → Refines (walk st t ks) (walkS (absStore st) t ks)
  | _, _, [], hi => refines_ok.2 ⟨rfl, hi⟩
  | st, t, k :: ks, hi => by
    have hs := step_refines hi t k
    simp only [walk, walkS]
    cases h : step st t k with
    | error e =>
      rw [h, refines_error] at hs
      rw [hs]
      exact refines_error.2 rfl
    | ok p =>
      rw [h] at hs
      obtain ⟨st', t'⟩ := p
      obtain ⟨hs, hi'⟩ := refines_ok.1 hs
      rw [hs]
      exact walk_refines t' ks hi'

theorem define_refines {st : Store} (hi : StoreInv st) (t : Nat) (k name : String) :
    Refines (defineTable st t k name) (defineS (absStore st) t k) := by
  have he := entryAt_abs hi t k
  unfold defineTable defineS
  rw [he]
  cases h : (tabAt st t).find? k with
  | none =>
    refine
      refines_ok.2
        ⟨?_, storeInv_push (storeInv_modify hi (tabInv_add (hi t) h _)) (tabInv_empty true)⟩
    simp only [Option.map_none, abs_push, abs_add, abs_length, absTab_empty, absSlot]
  | some s =>
    cases s with
    | tab id =>
      simp only [Option.map_some, absSlot, tableAt_abs, absTab_explicit]
      cases hx : (tabAt st id).explicit with
      | true => exact refines_error.2 rfl
      | false =>
        exact
          refines_ok.2
            ⟨by simp only [Bool.false_eq_true, ↓reduceIte, abs_explicit],
              storeInv_modify hi (tabInv_explicit (hi id))⟩
    | aot ids => exact refines_error.2 rfl
    | val v => exact refines_error.2 rfl

theorem append_refines {st : Store} (hi : StoreInv st) (t : Nat) (k name : String) :
    Refines (appendAot st t k name) (appendS (absStore st) t k) := by
  have he := entryAt_abs hi t k
  unfold appendAot appendS
  rw [he]
  cases h : (tabAt st t).find? k with
  | none =>
    refine
      refines_ok.2
        ⟨?_, storeInv_push (storeInv_modify hi (tabInv_add (hi t) h _)) (tabInv_empty true)⟩
    simp only [Option.map_none, abs_push, abs_add, abs_length, absTab_empty, absSlot_aot1]
  | some s =>
    cases s with
    | aot
      ids =>
      have hm :
        absStore (st.modify t (·.pushAot k st.size)) =
          (absStore st).modify t fun x =>
            { x with
              entries :=
                x.entries.map fun e =>
                  if e.1 = k then (k, .aot (ids.toList ++ [st.size])) else e } := by
        apply abs_modify
        intro x hx
        rw [tabAt_some hx] at h
        exact absTab_pushAot (tabAt_some hx ▸ hi t) h st.size
      refine
        refines_ok.2
          ⟨?_, storeInv_push (storeInv_modify hi (tabInv_pushAot (hi t) k _)) (tabInv_empty true)⟩
      simp only [Option.map_some, absSlot, abs_push, hm, abs_length, absTab_empty]
    | tab id => exact refines_error.2 rfl
    | val v => exact refines_error.2 rfl

theorem header_refines {st : Store} (hi : StoreInv st) (path : List String)
    {final : Store → Nat → String → String → Except String (Store × Nat)}
    {last : List Spec.Table → Nat → String → Option (List Spec.Table × Nat)}
    (hf : ∀ st t k name, StoreInv st → Refines (final st t k name) (last (absStore st) t k)) :
    Refines (header st path final) (headerS (absStore st) path last) := by
  unfold header headerS
  cases path.reverse with
  | nil => exact refines_error.2 rfl
  | cons k pre =>
    have hw := walk_refines 0 pre.reverse hi
    simp only
    cases h : walk st 0 pre.reverse with
    | error e =>
      rw [h, refines_error] at hw
      rw [hw]
      exact refines_error.2 rfl
    | ok p =>
      rw [h] at hw
      obtain ⟨st', t'⟩ := p
      obtain ⟨hw, hi'⟩ := refines_ok.1 hw
      rw [hw]
      exact hf st' t' k _ hi'

/-! ## The tree -/

theorem build_eq (st : Store) : ∀ f t, build st f t = treeOf (absStore st) f t
  | 0, _ => rfl
  | f + 1, t => by
    have ih : build st f = treeOf (absStore st) f := funext (build_eq st f)
    simp only [build, treeOf, tableAt_abs, absTab, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    obtain ⟨k, s⟩ := e
    cases s with
    | tab id => simp [absSlot, ih]
    | aot ids => simp [absSlot, ih]
    | val v => rfl

end FvdepAudit.Scan.Toml.Proof
