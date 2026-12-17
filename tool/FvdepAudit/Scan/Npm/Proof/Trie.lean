import FvdepAudit.Scan.Npm.Proof.Key
import Std.Data.HashMap

/-! F2's location trie (P5 over location ids): a key's labels ↔ its location (`child_key`,
`key_labels`), the trie's invariant under insertion (`child_spec`, `insertFrom_spec`). -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan.Npm FvdepAudit.Scan.Npm.Spec

/-- A label's components. -/
def comps : Label → List (List Char)
  | .loc c => [c.toList]
  | .hop n => nmS :: n.toList.splitOn '/'

/-- A label path's location: its components in order. -/
def flat (p : List Label) : List (List Char) := p.flatMap comps

/-- A location's labels: local components (P2), then hops (`HopsS`'s names). -/
def LocP (p : List Label) : Prop :=
  ∃ (pre hs : List (List Char)) (ns : List String),
    (∀ c ∈ pre, CompS c) ∧ HopsS hs ns ∧ p = pre.map locLabel ++ ns.map Label.hop

theorem nm_eq : nm = nmS := rfl

theorem locOf_eq' (key : String) : locOf key = locS key := by
  unfold locOf locS
  by_cases h : key = ""
  · subst h
    rfl
  · have : key.isEmpty = false := by simpa using h
    simp [this, h]

theorem flat_append (p q : List Label) : flat (p ++ q) = flat p ++ flat q := by
  simp [flat, List.flatMap_append]

theorem flat_locs (pre : List (List Char)) : flat (pre.map locLabel) = pre := by
  induction pre with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, flat, List.flatMap_cons] at ih ⊢
    rw [ih]
    simp [comps, locLabel, String.toList_ofList]

theorem split_one {c : List Char} (h : '/' ∉ c) : c.splitOn '/' = [c] := by
  have := join_split (cs := [c]) (by simpa using h) (by simp)
  simpa using this

theorem split_two {s r : List Char} (hs : '/' ∉ s) (hr : '/' ∉ r) :
    (s ++ '/' :: r).splitOn '/' = [s, r] := by
  have := join_split (cs := [s, r]) (by simp [hs, hr]) (by simp)
  simpa [List.intercalate_cons_cons] using this

theorem flat_hops {hs : List (List Char)} {ns : List String} (h : HopsS hs ns) :
    flat (ns.map Label.hop) = hs := by
  induction h with
  | nil => rfl
  | @plain c rest ns hc _ _
    ih =>
    simp only [List.map_cons, flat, List.flatMap_cons] at ih ⊢
    rw [ih]
    simp [comps, String.toList_ofList, split_one hc.1]
  | @scope s n rest ns _ hs hn _ _
    ih =>
    simp only [List.map_cons, flat, List.flatMap_cons] at ih ⊢
    rw [ih]
    have h1 : '/' ∉ '@' :: s := by simp [hs]
    have := split_two h1 hn.1
    simp only [List.cons_append] at this
    simp [comps, String.toList_ofList, this]

theorem locS_keyText {X : List (List Char)} (hf : ∀ c ∈ X, '/' ∉ c) (hn : ∀ c ∈ X, c ≠ [])
    (hX : X ≠ []) : locS (keyText X) = X := by
  unfold locS keyText
  simp only [intercalate_ne hX hn, ↓reduceIte, String.toList_ofList]
  exact join_split hf hX

theorem flat_labels {key : String} {k : Kind} (hk : KindS key k) :
    flat (labelsOf key k) = locS key := by
  cases hk with
  | root => rfl
  | @loc cs hne hall =>
    have hf : ∀ c ∈ cs, '/' ∉ c := fun c hc => (hall c hc).1
    have hn : ∀ c ∈ cs, c ≠ [] := fun c hc => (hall c hc).2.1
    have hl := locS_keyText hf hn hne
    unfold keyText at hl
    simp only [labelsOf, locOf_eq', hl]
    exact flat_locs cs
  | @install pre hs ns hpre hh hne =>
    obtain ⟨r, hr⟩ := hopsS_head hh hne
    have hf : ∀ c ∈ pre ++ hs, '/' ∉ c := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (hpre c hc).1
      · exact hopsS_free hh c hc
    have hn : ∀ c ∈ pre ++ hs, c ≠ [] := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (hpre c hc).2.1
      · exact hopsS_nonempty hh c hc
    have hX : pre ++ hs ≠ [] := by simp [hr]
    have hl := locS_keyText hf hn hX
    unfold keyText at hl
    simp only [labelsOf, locOf_eq', hl, (takeWhile_pre hpre ⟨r, hr⟩).1]
    rw [flat_append, flat_locs, flat_hops hh]

theorem key_flat {key : String} {k : Kind} (hk : KindS key k) :
    key = keyText (flat (labelsOf key k)) := by
  rw [flat_labels hk]
  unfold locS keyText
  by_cases h : key = ""
  · subst h
    rfl
  · simp only [h, ↓reduceIte]
    exact (key_join key).symm

theorem labels_loc {key : String} {k : Kind} (hk : KindS key k) : LocP (labelsOf key k) := by
  cases hk with
  | root => exact ⟨[], [], [], by simp, HopsS.nil, rfl⟩
  | @loc cs hne hall =>
    have hf : ∀ c ∈ cs, '/' ∉ c := fun c hc => (hall c hc).1
    have hn : ∀ c ∈ cs, c ≠ [] := fun c hc => (hall c hc).2.1
    have hl := locS_keyText hf hn hne
    unfold keyText at hl
    refine ⟨cs, [], [], hall, HopsS.nil, ?_⟩
    simp [labelsOf, locOf_eq', hl]
  | @install pre hs ns hpre hh hne =>
    obtain ⟨r, hr⟩ := hopsS_head hh hne
    have hf : ∀ c ∈ pre ++ hs, '/' ∉ c := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (hpre c hc).1
      · exact hopsS_free hh c hc
    have hn : ∀ c ∈ pre ++ hs, c ≠ [] := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (hpre c hc).2.1
      · exact hopsS_nonempty hh c hc
    have hX : pre ++ hs ≠ [] := by simp [hr]
    have hl := locS_keyText hf hn hX
    unfold keyText at hl
    refine ⟨pre, hs, ns, hpre, hh, ?_⟩
    simp only [labelsOf, locOf_eq', hl, (takeWhile_pre hpre ⟨r, hr⟩).1]

theorem hops_append :
    ∀ {hs : List (List Char)} {ns : List String},
      HopsS hs ns →
        ∀ {rest : List (List Char)} {ns' : List String},
          HopsS (hs ++ rest) ns' → ∃ ns2, ns' = ns ++ ns2 ∧ HopsS rest ns2 := by
  intro hs ns h
  induction h with
  | nil =>
    intro rest ns' h'
    exact ⟨ns', rfl, h'⟩
  | @plain c rest1 ns1 _ ha _ ih =>
    intro rest ns' h'
    simp only [List.cons_append] at h'
    generalize hx : rest1 ++ rest = X at h'
    cases h' with
    | @plain c' rest' ns'' _ _ h'' =>
      subst hx
      obtain ⟨ns2, rfl, h2⟩ := ih h''
      exact ⟨ns2, rfl, h2⟩
    | @scope s n rest' ns'' _ _ _ _ _ => exact absurd rfl ha
  | @scope s n rest1 ns1 _ _ _ _ _ ih =>
    intro rest ns' h'
    simp only [List.cons_append] at h'
    generalize hx : rest1 ++ rest = X at h'
    cases h' with
    | @plain c' rest' ns'' _ ha' _ => exact absurd rfl ha'
    | @scope s' n' rest' ns'' _ _ _ _ h'' =>
      subst hx
      obtain ⟨ns2, rfl, h2⟩ := ih h''
      exact ⟨ns2, rfl, h2⟩

theorem name_hop {n : String} (hn : NameS n) {ns : List String}
    (h : HopsS (nmS :: n.toList.splitOn '/') ns) : ns = [n] := by
  rcases hn with ⟨hc, _⟩ | ⟨s, r, he, hs, hr⟩
  · rw [split_one hc.1] at h
    generalize hx : n.toList = c at h
    cases h with
    | @plain c' rest ns' _ _ h' =>
      cases h'
      rw [← hx, ofList_toList]
  · have h1 : '/' ∉ '@' :: s := by simp [hs.1]
    rw [he, split_two h1 hr.1] at h
    cases h with
    | @plain c rest ns' _ ha _ => exact absurd rfl ha
    | @scope s' n' rest ns' _ _ _ _ h' =>
      cases h'
      rw [← he, ofList_toList]

theorem install_parts {pre hs : List (List Char)} {ns : List String} (hpre : ∀ c ∈ pre, CompS c)
    (hh : HopsS hs ns) (hne : ns ≠ []) :
    locS (String.ofList (['/'].intercalate (pre ++ hs))) = pre ++ hs ∧
      labelsOf (String.ofList (['/'].intercalate (pre ++ hs))) (.install ns) =
        pre.map locLabel ++ ns.map .hop := by
  obtain ⟨r, hr⟩ := hopsS_head hh hne
  have hf : ∀ c ∈ pre ++ hs, '/' ∉ c := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (hpre c hc).1
    · exact hopsS_free hh c hc
  have hn : ∀ c ∈ pre ++ hs, c ≠ [] := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (hpre c hc).2.1
    · exact hopsS_nonempty hh c hc
  have hX : pre ++ hs ≠ [] := by simp [hr]
  have hl := locS_keyText hf hn hX
  unfold keyText at hl
  refine ⟨hl, ?_⟩
  simp only [labelsOf, locOf_eq', hl, (takeWhile_pre hpre ⟨r, hr⟩).1]

theorem hops_nm {hs : List (List Char)} {ns : List String} (h : HopsS hs ns)
    (rest : List (List Char)) : ∃ r, hs ++ nmS :: rest = nmS :: r := by
  cases h with
  | nil => exact ⟨rest, rfl⟩
  | plain => exact ⟨_, rfl⟩
  | scope => exact ⟨_, rfl⟩

theorem name_comps {n : String} (hn : NameS n) : ∀ c ∈ n.toList.splitOn '/', '/' ∉ c ∧ c ≠ [] := by
  rcases hn with ⟨hc, _⟩ | ⟨s, r, he, hs, hr⟩
  · rw [split_one hc.1]
    simp only [List.mem_singleton, forall_eq]
    exact ⟨hc.1, hc.2.1⟩
  · have h1 : '/' ∉ '@' :: s := by simp [hs.1]
    rw [he, split_two h1 hr.1]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1, by simp⟩
    · exact ⟨hr.1, hr.2.1⟩

/-- P5's child at the label level: the key at `l/node_modules/n` (`l` a location's components, `n`
a declared name) = the key whose labels are `l`'s + the hop `n` (a declared name no hop spells,
`@s/@r`, reaches neither). -/
theorem child_key {p : List Label} (hp : LocP p) {n : String} (hn : NameS n) {key : String}
    {k : Kind} (hk : KindS key k) :
    key = keyText (flat p ++ nmS :: n.toList.splitOn '/') ↔ labelsOf key k = p ++ [.hop n] := by
  constructor
  · intro he
    obtain ⟨pre, hs, ns, hpre, hh, rfl⟩ := hp
    have hfp : flat (pre.map locLabel ++ ns.map Label.hop) = pre ++ hs := by
      rw [flat_append, flat_locs, flat_hops hh]
    rw [hfp] at he
    have hf : ∀ c ∈ pre ++ hs ++ nmS :: n.toList.splitOn '/', '/' ∉ c ∧ c ≠ [] := by
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with (hc | hc) | rfl | hc
      · exact ⟨(hpre c hc).1, (hpre c hc).2.1⟩
      · exact ⟨hopsS_free hh c hc, hopsS_nonempty hh c hc⟩
      · exact ⟨nm_free, by simp [nmS]⟩
      · exact name_comps hn c hc
    have hX : locS key = pre ++ hs ++ nmS :: n.toList.splitOn '/' := by
      rw [he]
      exact locS_keyText (fun c hc => (hf c hc).1) (fun c hc => (hf c hc).2) (by simp)
    have hnm : nmS ∈ pre ++ hs ++ nmS :: n.toList.splitOn '/' := by simp
    cases hk with
    | root => simp [locS] at hX
    | @loc cs hne
      hall =>
      have hl :=
        locS_keyText (X := cs) (fun c hc => (hall c hc).1) (fun c hc => (hall c hc).2.1) hne
      unfold keyText at hl
      rw [hl] at hX
      rw [← hX] at hnm
      exact absurd rfl (compS_ne_nm (hall _ hnm))
    | @install pre' hs' ns' hpre' hh'
      hne' =>
      obtain ⟨hl, hlab⟩ := install_parts hpre' hh' hne'
      rw [hl] at hX
      obtain ⟨r', hr'⟩ := hopsS_head hh' hne'
      obtain ⟨r, hr⟩ := hops_nm hh (n.toList.splitOn '/')
      have t1 := takeWhile_pre hpre' ⟨r', hr'⟩
      have t2 := takeWhile_pre hpre ⟨r, hr⟩
      rw [hX, List.append_assoc] at t1
      rw [t1.1] at t2
      have hpe : pre' = pre := t2.1
      subst hpe
      have hse : hs' = hs ++ nmS :: n.toList.splitOn '/' := by
        have := List.append_cancel_left (hX.trans (List.append_assoc _ _ _))
        exact this
      rw [hse] at hh'
      obtain ⟨ns2, rfl, h2⟩ := hops_append hh hh'
      have h3 := name_hop hn h2
      subst h3
      rw [hlab]
      simp
  · intro hl
    rw [key_flat hk, hl, flat_append]
    simp [flat, comps]

/-! ## The trie (P5's location ids) -/

/-- The trie's invariant: each non-root node's parent precedes it; `next` maps exactly each
non-root node's (parent, label) to it. -/
structure TrieInv (t : Trie) : Prop where
  size : t.lab.size = t.par.size
  root : t.par[0]? = some 0
  lab0 : t.lab[0]? = some (.loc "")
  lt : ∀ j p, 0 < j → t.par[j]? = some p → p < j
  next : ∀ i l j, t.next[(i, l)]? = some j ↔ 0 < j ∧ t.par[j]? = some i ∧ t.lab[j]? = some l

/-- A node's labels from the root. -/
def path (t : Trie) (j : Nat) : List Label :=
  if _h : 0 < j ∧ t.par.getD j 0 < j then path t (t.par.getD j 0) ++ [t.lab.getD j default] else []
termination_by j
decreasing_by exact _h.2

theorem getD_some {α : Type} {a : Array α} {j : Nat} {d x : α} (h : a[j]? = some x) :
    a.getD j d = x := by
  rw [Array.getD_eq_getD_getElem?, h]
  rfl

theorem path_zero (t : Trie) : path t 0 = [] := by
  rw [path]
  simp

theorem path_pos {t : Trie} (h : TrieInv t) {j p : Nat} {l : Label} (hj : 0 < j)
    (hp : t.par[j]? = some p) (hl : t.lab[j]? = some l) : path t j = path t p ++ [l] := by
  rw [path.eq_def t j]
  have hlt := h.lt j p hj hp
  rw [getD_some hp, getD_some hl]
  simp [hj, hlt]

theorem some_of_lt {t : Trie} (h : TrieInv t) {j : Nat} (hj : j < t.par.size) :
    ∃ p l, t.par[j]? = some p ∧ t.lab[j]? = some l := by
  refine ⟨t.par[j], t.lab[j]'(h.size ▸ hj), ?_, ?_⟩
  · simp [hj]
  · have : j < t.lab.size := h.size ▸ hj
    simp [this]

theorem lt_of_some {α : Type} {a : Array α} {j : Nat} {x : α} (h : a[j]? = some x) :
    j < a.size := by
  rcases Nat.lt_or_ge j a.size with hj | hj
  · exact hj
  · rw [Array.getElem?_eq_none hj] at h
    cases h

theorem path_nil {t : Trie} (h : TrieInv t) {j : Nat} (hj : j < t.par.size) :
    path t j = [] ↔ j = 0 := by
  constructor
  · intro he
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact h0
    · obtain ⟨p, l, hp, hl⟩ := some_of_lt h hj
      rw [path_pos h h0 hp hl] at he
      simp at he
  · rintro rfl
    exact path_zero t

theorem path_inj {t : Trie} (h : TrieInv t) :
    ∀ i j, i < t.par.size → j < t.par.size → path t i = path t j → i = j := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro j hi hj he
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [path_zero] at he
      exact ((path_nil h hj).mp he.symm).symm
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [path_zero] at he
        exact (path_nil h hi).mp he
      · obtain ⟨p, l, hp, hl⟩ := some_of_lt h hi
        obtain ⟨p', l', hp', hl'⟩ := some_of_lt h hj
        rw [path_pos h hi0 hp hl, path_pos h hj0 hp' hl'] at he
        obtain ⟨he1, he2⟩ := List.append_inj' he rfl
        simp only [List.cons.injEq, and_true] at he2
        subst he2
        have hpi := h.lt i p hi0 hp
        have hpj := h.lt j p' hj0 hp'
        have := ih p hpi p' (by omega) (by omega) he1
        subst this
        have e1 := (h.next p l i).mpr ⟨hi0, hp, hl⟩
        have e2 := (h.next p l j).mpr ⟨hj0, hp', hl'⟩
        rw [e1] at e2
        exact Option.some.inj e2

theorem next_path {t : Trie} (h : TrieInv t) {i : Nat} (hi : i < t.par.size) (l : Label) (c : Nat) :
    t.next[(i, l)]? = some c ↔ c < t.par.size ∧ path t c = path t i ++ [l] := by
  constructor
  · intro hc
    obtain ⟨hc0, hp, hl⟩ := (h.next i l c).mp hc
    exact ⟨lt_of_some hp, path_pos h hc0 hp hl⟩
  · rintro ⟨hc, he⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · rw [path_zero] at he
      simp at he
    · obtain ⟨p, l', hp, hl'⟩ := some_of_lt h hc
      rw [path_pos h hc0 hp hl'] at he
      obtain ⟨he1, he2⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, and_true] at he2
      subst he2
      have hpc := h.lt c p hc0 hp
      have := path_inj h p i (by omega) hi he1
      subst this
      exact (h.next p l' c).mpr ⟨hc0, hp, hl'⟩

theorem path_agree {t t' : Trie} {n : Nat} (hp : ∀ a < n, t.par.getD a 0 = t'.par.getD a 0)
    (hl : ∀ a < n, t.lab.getD a default = t'.lab.getD a default) :
    ∀ a < n, path t a = path t' a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    rw [path.eq_def t a, path.eq_def t' a, hp a ha, hl a ha]
    by_cases hc : 0 < a ∧ t'.par.getD a 0 < a
    · simp only [hc, and_self, ↓reduceDIte, ih _ hc.2 (by omega)]
    · simp only [hc, ↓reduceDIte]

theorem getD_push_lt {α : Type} (a : Array α) (x : α) {j : Nat} (d : α) (hj : j < a.size) :
    (a.push x).getD j d = a.getD j d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  simp [Nat.ne_of_lt hj]

theorem child_some {next : Std.HashMap (Nat × Label) Nat} {par : Array Nat} {lab : Array Label}
    {i j : Nat} {l : Label} (hc : next[(i, l)]? = some j) :
    Trie.child ⟨next, par, lab⟩ i l = (⟨next, par, lab⟩, j) := by simp [Trie.child, hc]

theorem child_none {next : Std.HashMap (Nat × Label) Nat} {par : Array Nat} {lab : Array Label}
    {i : Nat} {l : Label} (hc : next[(i, l)]? = none) :
    Trie.child ⟨next, par, lab⟩ i l =
      (⟨next.insert (i, l) par.size, par.push i, lab.push l⟩, par.size) := by
  simp [Trie.child, hc]

theorem child_spec {t : Trie} (h : TrieInv t) {i : Nat} (hi : i < t.par.size) (l : Label) :
    TrieInv (t.child i l).1 ∧
      (t.child i l).2 < (t.child i l).1.par.size ∧
      path (t.child i l).1 (t.child i l).2 = path t i ++ [l] ∧
      t.par.size ≤ (t.child i l).1.par.size ∧
      (∀ a < t.par.size, path (t.child i l).1 a = path t a) ∧
      (∀ a,
        t.par.size ≤ a →
          a < (t.child i l).1.par.size → path (t.child i l).1 a = path t i ++ [l]) := by
  obtain ⟨next, par, lab⟩ := t
  have hsz : lab.size = par.size := h.size
  have hrt : par[0]? = some 0 := h.root
  have hl0 : lab[0]? = some (.loc "") := h.lab0
  have hlt : ∀ j p, 0 < j → par[j]? = some p → p < j := h.lt
  have hnx : ∀ i l j, next[(i, l)]? = some j ↔ 0 < j ∧ par[j]? = some i ∧ lab[j]? = some l := h.next
  have hi' : i < par.size := hi
  cases hc : next[(i, l)]? with
  | some j =>
    rw [child_some hc]
    obtain ⟨hj, hp⟩ := (next_path h hi l j).mp hc
    exact ⟨h, hj, hp, Nat.le_refl _, fun _ _ => rfl, fun _ h1 h2 => absurd h1 (Nat.not_le.mpr h2)⟩
  | none =>
    rw [child_none hc]
    have h0 : 0 < par.size := lt_of_some hrt
    have hinv : TrieInv ⟨next.insert (i, l) par.size, par.push i, lab.push l⟩ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Array.size_push, hsz]
      · simp only [Array.getElem?_push, Nat.ne_of_lt h0, ↓reduceIte]
        exact hrt
      · have : 0 ≠ lab.size := by
          rw [hsz]; exact Nat.ne_of_lt h0
        simp only [Array.getElem?_push, this, ↓reduceIte]
        exact hl0
      · intro j p hj hp
        simp only [Array.getElem?_push] at hp
        by_cases hjn : j = par.size
        · simp only [hjn, ↓reduceIte, Option.some.injEq] at hp
          omega
        · simp only [hjn, ↓reduceIte] at hp
          exact hlt j p hj hp
      · intro i' l' j
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq, Array.getElem?_push]
        by_cases he : (i, l) = (i', l')
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            simp [h0, hsz]
          · rintro ⟨hj, hp, hl⟩
            by_cases hjn : j = par.size
            · exact hjn.symm
            · have hjl : ¬j = lab.size := by
                rw [hsz]; exact hjn
              simp only [hjn, hjl, ↓reduceIte] at hp hl
              have := (hnx i l j).mpr ⟨hj, hp, hl⟩
              rw [hc] at this
              cases this
        · simp only [he, ↓reduceIte]
          rw [hnx]
          constructor
          · rintro ⟨hj, hp, hl⟩
            have hjs := lt_of_some hp
            have hjn : ¬j = par.size := Nat.ne_of_lt hjs
            have hjl : ¬j = lab.size := by
              rw [hsz]; exact hjn
            simp only [hjn, hjl, ↓reduceIte]
            exact ⟨hj, hp, hl⟩
          · rintro ⟨hj, hp, hl⟩
            by_cases hjn : j = par.size
            · have hjl : j = lab.size := by
                rw [hsz]; exact hjn
              simp only [hjn, ↓reduceIte, Option.some.injEq] at hp
              simp only [hjl, ↓reduceIte, Option.some.injEq] at hl
              exact absurd (by rw [hp, hl]) he
            · have hjl : ¬j = lab.size := by
                rw [hsz]; exact hjn
              simp only [hjn, hjl, ↓reduceIte] at hp hl
              exact ⟨hj, hp, hl⟩
    have hold :
      ∀ a < par.size,
        path ⟨next.insert (i, l) par.size, par.push i, lab.push l⟩ a = path ⟨next, par, lab⟩ a := by
      intro a ha
      refine (path_agree (n := par.size) (fun b hb => ?_) (fun b hb => ?_) a ha).symm
      · exact (getD_push_lt par i 0 hb).symm
      · exact (getD_push_lt lab l default (hsz ▸ hb)).symm
    have hnew :
      path ⟨next.insert (i, l) par.size, par.push i, lab.push l⟩ par.size =
        path ⟨next, par, lab⟩ i ++ [l] := by
      rw [path_pos hinv h0 (p := i) (l := l) (by simp)
          (by
            rw [← hsz]; simp),
        hold i hi']
    refine ⟨hinv, by simp, hnew, by simp, hold, fun a h1 h2 => ?_⟩
    simp only [Array.size_push] at h2
    have : a = par.size := by
      have : par.size ≤ a := h1
      omega
    rw [this, hnew]

theorem insertFrom_cons (t : Trie) (i : Nat) (l : Label) (ls : List Label) :
    t.insertFrom i (l :: ls) = (t.child i l).1.insertFrom (t.child i l).2 ls := by
  simp only [Trie.insertFrom, List.foldl_cons, Trie.step]

theorem insertFrom_spec :
    ∀ (p : List Label) (t : Trie) (i : Nat),
      TrieInv t →
        i < t.par.size →
        TrieInv (t.insertFrom i p).1 ∧
          (t.insertFrom i p).2 < (t.insertFrom i p).1.par.size ∧
          path (t.insertFrom i p).1 (t.insertFrom i p).2 = path t i ++ p ∧
          t.par.size ≤ (t.insertFrom i p).1.par.size ∧
          (∀ a < t.par.size, path (t.insertFrom i p).1 a = path t a) ∧
          (∀ a,
            t.par.size ≤ a →
              a < (t.insertFrom i p).1.par.size →
              ∃ q, q <+: p ∧ path (t.insertFrom i p).1 a = path t i ++ q)
  | [], t, i, h, hi => by
    rw [show t.insertFrom i [] = (t, i) from rfl]
    exact
      ⟨h, hi, (List.append_nil _).symm, Nat.le_refl _, fun _ _ => rfl, fun _ h1 h2 =>
        absurd h1 (Nat.not_le.mpr h2)⟩
  | l :: ls, t, i, h, hi => by
    rw [insertFrom_cons]
    obtain ⟨h1, hi1, hp1, hs1, ho1, hn1⟩ := child_spec h hi l
    obtain ⟨h2, hi2, hp2, hs2, ho2, hn2⟩ := insertFrom_spec ls _ _ h1 hi1
    refine ⟨h2, hi2, ?_, Nat.le_trans hs1 hs2, ?_, ?_⟩
    · rw [hp2, hp1, List.append_assoc]
      rfl
    · intro a ha
      rw [ho2 a (Nat.lt_of_lt_of_le ha hs1), ho1 a ha]
    · intro a ha1 ha2
      by_cases hb : a < (t.child i l).1.par.size
      · refine ⟨[l], ?_, ?_⟩
        · exact List.prefix_cons_inj l |>.mpr (List.nil_prefix)
        · rw [ho2 a hb, hn1 a ha1 hb]
      · obtain ⟨q, hq, he⟩ := hn2 a (by omega) ha2
        refine ⟨l :: q, (List.prefix_cons_inj l).mpr hq, ?_⟩
        rw [he, hp1, List.append_assoc]
        rfl

theorem split_loc {pre hs : List (List Char)} {ns : List String} (hpre : ∀ c ∈ pre, CompS c)
    (hh : HopsS hs ns) :
    (pre ++ hs).takeWhile (· != nm) = pre ∧ (pre ++ hs).dropWhile (· != nm) = hs := by
  cases hh with
  | nil =>
    rw [List.append_nil]
    exact takeWhile_all hpre
  | plain => exact takeWhile_pre hpre ⟨_, rfl⟩
  | scope => exact takeWhile_pre hpre ⟨_, rfl⟩

theorem hops_det {hs : List (List Char)} {ns ns' : List String} (h : HopsS hs ns)
    (h' : HopsS hs ns') : ns' = ns := by
  rw [← List.append_nil hs] at h'
  obtain ⟨ns2, rfl, h2⟩ := hops_append h h'
  cases h2
  rw [List.append_nil]

theorem flat_inj {p q : List Label} (hp : LocP p) (hq : LocP q) (he : flat p = flat q) : p = q := by
  obtain ⟨pre, hs, ns, hpre, hh, rfl⟩ := hp
  obtain ⟨pre', hs', ns', hpre', hh', rfl⟩ := hq
  rw [flat_append, flat_locs, flat_hops hh, flat_append, flat_locs, flat_hops hh'] at he
  have t1 := split_loc hpre hh
  have t2 := split_loc hpre' hh'
  rw [he] at t1
  have e1 : pre = pre' := t1.1.symm.trans t2.1
  have e2 : hs = hs' := t1.2.symm.trans t2.2
  subst e1
  subst e2
  rw [hops_det hh hh']

theorem flat_nil {p : List Label} (h : flat p = []) : p = [] := by
  cases p with
  | nil => rfl
  | cons x xs => cases x <;> simp [flat, comps] at h

theorem locP_comps {q : List Label} (hq : LocP q) : ∀ c ∈ flat q, '/' ∉ c ∧ c ≠ [] := by
  obtain ⟨pre, hs, ns, hpre, hh, rfl⟩ := hq
  rw [flat_append, flat_locs, flat_hops hh]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact ⟨(hpre c hc).1, (hpre c hc).2.1⟩
  · exact ⟨hopsS_free hh c hc, hopsS_nonempty hh c hc⟩

theorem locS_flat {q : List Label} (hq : LocP q) : locS (keyText (flat q)) = flat q := by
  by_cases h : flat q = []
  · rw [h]
    rfl
  · exact locS_keyText (fun c hc => (locP_comps hq c hc).1) (fun c hc => (locP_comps hq c hc).2) h

/-- P2's keys ↔ their labels: the key whose location a location's labels spell. -/
theorem key_labels {q : List Label} (hq : LocP q) {key : String} {k : Kind} (hk : KindS key k) :
    key = keyText (flat q) ↔ labelsOf key k = q := by
  constructor
  · intro he
    have h1 := flat_labels hk
    have h2 : locS key = flat q := by
      rw [he]
      exact locS_flat hq
    rw [h2] at h1
    exact flat_inj (labels_loc hk) hq h1
  · intro hl
    rw [key_flat hk, hl]

theorem hops_take {hs : List (List Char)} {ns : List String} (h : HopsS hs ns) :
    ∀ k, ∃ hs', HopsS hs' (ns.take k) := by
  induction h with
  | nil => exact fun _ => ⟨[], by simp [HopsS.nil]⟩
  | plain hc ha _ ih =>
    intro k
    cases k with
    | zero => exact ⟨[], HopsS.nil⟩
    | succ k =>
      obtain ⟨hs', h'⟩ := ih k
      exact ⟨_, HopsS.plain hc ha h'⟩
  | scope h1 h2 h3 h4 _ ih =>
    intro k
    cases k with
    | zero => exact ⟨[], HopsS.nil⟩
    | succ k =>
      obtain ⟨hs', h'⟩ := ih k
      exact ⟨_, HopsS.scope h1 h2 h3 h4 h'⟩

theorem locP_prefix {p q : List Label} (hq : LocP q) (hp : p <+: q) : LocP p := by
  obtain ⟨pre, hs, ns, hpre, hh, rfl⟩ := hq
  obtain ⟨r, hr⟩ := hp
  by_cases hk : p.length ≤ pre.length
  · have hp' : p = (pre.map locLabel ++ ns.map Label.hop).take p.length := by
      rw [← hr, List.take_left]
    rw [List.take_append_of_le_length (by simpa using hk), ← List.map_take] at hp'
    refine ⟨pre.take p.length, [], [], fun c hc => hpre c (List.mem_of_mem_take hc), HopsS.nil, ?_⟩
    rw [hp']
    simp
  · have hp' : p = (pre.map locLabel ++ ns.map Label.hop).take p.length := by
      rw [← hr, List.take_left]
    rw [List.take_append,
      List.take_of_length_le
        (by
          simp; omega),
      ← List.map_take] at hp'
    obtain ⟨hs', h'⟩ := hops_take hh (p.length - (pre.map locLabel).length)
    exact ⟨pre, hs', _, hpre, h', hp'⟩

end FvdepAudit.Scan.Npm.Proof
