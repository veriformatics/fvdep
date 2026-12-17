import FvdepAudit.Scan.Pnpm.Proof.Graph
import FvdepAudit.Scan.Trie.Proof

/-! F1's N6 links: a `link:` path's walk over the trie of importer paths = its normalization from
the importer's directory (`walk_norm`), the trie's marked nodes = the importers' paths
(`marks_inv`), so the reader's target = `LinkToS`'s importer (`linkTarget_iff`). -/

namespace FvdepAudit.Scan.Pnpm.Proof

open FvdepCore.Scan FvdepCore.Scan.Pnpm FvdepAudit.Scan.Pnpm.Spec FvdepAudit.Scan.Trie.Proof

/-! ## Components -/

/-- A normalized component: nonempty, not `.` or `..`, no `/`. -/
def Good (c : List Char) : Prop := c ≠ [] ∧ c ≠ ['.'] ∧ c ≠ ['.', '.'] ∧ '/' ∉ c

theorem norm_good :
    ∀ (cs st : List (List Char)),
      (∀ c ∈ st, Good c) → (∀ c ∈ cs, '/' ∉ c) → ∀ st', normS st cs = some st' → ∀ c ∈ st', Good c
  | [], st, hs, _, st', h => by
    simp only [normS, Option.some.injEq] at h
    subst h
    exact hs
  | c :: cs, st, hs, hc, st', h => by
    have hc' : ∀ c ∈ cs, '/' ∉ c := fun c' h' => hc c' (List.mem_cons_of_mem _ h')
    simp only [normS] at h
    by_cases h1 : c = [] ∨ c = ['.']
    · simp only [h1, ↓reduceIte] at h
      exact norm_good cs st hs hc' st' h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : c = ['.', '.']
      · simp only [h2, ↓reduceIte] at h
        cases st with
        | nil => simp at h
        | cons x st0 =>
          simp only at h
          exact norm_good cs st0 (fun c' h' => hs c' (List.mem_cons_of_mem _ h')) hc' st' h
      · simp only [h2, ↓reduceIte] at h
        refine norm_good cs (c :: st) (fun c' h' => ?_) hc' st' h
        rcases List.mem_cons.mp h' with rfl | h'
        · exact ⟨fun e => h1 (Or.inl e), fun e => h1 (Or.inr e), h2, hc c' List.mem_cons_self⟩
        · exact hs c' h'

theorem ofList_isEmpty (c : List Char) : (String.ofList c).isEmpty = true ↔ c = [] := by
  rw [String.isEmpty_iff, ofList_eq_iff]
  rfl

theorem ofList_dot (c : List Char) : (String.ofList c == ".") = true ↔ c = ['.'] := by
  rw [beq_iff_eq, ofList_eq_iff]
  rfl

theorem ofList_dots (c : List Char) : (String.ofList c == "..") = true ↔ c = ['.', '.'] := by
  rw [beq_iff_eq, ofList_eq_iff]
  rfl

theorem bool_false {b : Bool} {P : Prop} (h : b = true ↔ P) (hn : ¬P) : b = false := by
  cases hb : b with
  | false => rfl
  | true => exact absurd (h.mp hb) hn

/-! ## The walk -/

/-- A walk state represents a normalized stack (its last component first): the node's path, then
`k` components the trie does not continue with. -/
def Rep (t : Trie String) (st : List (List Char)) : Option (Nat × Nat) → Prop
  | none => False
  | some (j, k) =>
    j < t.par.size ∧
      ∃ extra : List String,
        st.reverse.map String.ofList = path t j ++ extra ∧
          extra.length = k ∧ ∀ e, extra.head? = some e → t.next[(j, e)]? = none

theorem walk_cons (t : Trie String) (pos : Option (Nat × Nat)) (c : String) (cs : List String) :
    walk t pos (c :: cs) = walk t (walkStep t pos c) cs := rfl

theorem walk_none (t : Trie String) (cs : List String) : walk t none cs = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [walk_cons]
    exact ih

/-- N6: the walk over the trie follows the normalization, step by step. -/
theorem walk_norm (t : Trie String) (h : TrieInv "" t) :
    ∀ (cs st : List (List Char)) (pos : Option (Nat × Nat)),
      Rep t st pos →
        (normS st cs = none → walk t pos (cs.map String.ofList) = none) ∧
          ∀ st', normS st cs = some st' → Rep t st' (walk t pos (cs.map String.ofList))
  | [], st, pos, hr => by
    refine ⟨fun h' => by simp [normS] at h', fun st' h' => ?_⟩
    simp only [normS, Option.some.injEq] at h'
    subst h'
    exact hr
  | c :: cs, st, none, hr => absurd hr id
  | c :: cs, st, some (j, k), hr => by
    obtain ⟨hj, extra, he, hk, hh⟩ := hr
    rw [List.map_cons, walk_cons]
    simp only [normS]
    by_cases h1 : c = [] ∨ c = ['.']
    · have hb : ((String.ofList c).isEmpty || String.ofList c == ".") = true := by
        rcases h1 with h1 | h1
        · simp [(ofList_isEmpty c).mpr h1]
        · simp [(ofList_dot c).mpr h1]
      have hs : walkStep t (some (j, k)) (String.ofList c) = some (j, k) := by
        simp only [walkStep, hb, ↓reduceIte]
      simp only [h1, ↓reduceIte, hs]
      exact walk_norm t h cs st (some (j, k)) ⟨hj, extra, he, hk, hh⟩
    · have e1 : (String.ofList c).isEmpty = false :=
        bool_false (ofList_isEmpty c) fun e => h1 (Or.inl e)
      have e2 : (String.ofList c == ".") = false := bool_false (ofList_dot c) fun e => h1 (Or.inr e)
      simp only [h1, ↓reduceIte]
      by_cases h2 : c = ['.', '.']
      · have e3 : (String.ofList c == "..") = true := (ofList_dots c).mpr h2
        simp only [eq_true h2, ↓reduceIte]
        cases st with
        | nil =>
          simp only [List.reverse_nil, List.map_nil] at he
          have hp : path t j = [] := (List.append_eq_nil_iff.mp he.symm).1
          have hx : extra = [] := (List.append_eq_nil_iff.mp he.symm).2
          have hj0 : j = 0 := (path_nil h hj).mp hp
          subst hj0
          subst hx
          simp only [List.length_nil] at hk
          subst hk
          have hs : walkStep t (some (0, 0)) (String.ofList c) = none := by
            simp only [walkStep, e1, e2, e3, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true]
          rw [hs, walk_none]
          simp
        | cons x st0 =>
          simp only
          cases k with
          | zero =>
            have hx : extra = [] := List.length_eq_zero_iff.mp hk
            subst hx
            rw [List.append_nil, List.reverse_cons, List.map_append] at he
            have hj0 : j ≠ 0 := fun e => by
              subst e
              rw [path_zero] at he
              simp at he
            obtain ⟨p, l, hp, hl⟩ := some_of_lt h hj
            have hpos : 0 < j := Nat.pos_of_ne_zero hj0
            rw [path_pos h hpos hp hl] at he
            have hpe := (List.append_inj' he (by simp)).1
            have hb0 : (j == 0) = false := by simpa using hj0
            have hs : walkStep t (some (j, 0)) (String.ofList c) = some (p, 0) := by
              simp only [walkStep, e1, e2, e3, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hb0,
                getD_some hp]
            rw [hs]
            exact
              walk_norm t h cs st0 (some (p, 0))
                ⟨Nat.lt_trans (h.lt j p hpos hp) hj, [], by rw [hpe, List.append_nil], rfl, by simp⟩
          | succ k' =>
            rcases List.eq_nil_or_concat extra with hx | ⟨L, b, hx⟩
            · subst hx
              simp at hk
            · rw [List.concat_eq_append] at hx
              subst hx
              rw [List.reverse_cons, List.map_append, ← List.append_assoc] at he
              have hpe := (List.append_inj' he (by simp)).1
              have hs : walkStep t (some (j, k' + 1)) (String.ofList c) = some (j, k') := by
                simp only [walkStep, e1, e2, e3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              rw [hs]
              refine walk_norm t h cs st0 (some (j, k')) ⟨hj, L, hpe, ?_, fun e he' => ?_⟩
              · simp only [List.length_append, List.length_singleton] at hk
                omega
              · apply hh e
                cases L with
                | nil => simp at he'
                | cons a L => simpa using he'
      · have e3 : (String.ofList c == "..") = false := bool_false (ofList_dots c) h2
        simp only [h2, ↓reduceIte]
        have hg :
          (c :: st).reverse.map String.ofList =
            st.reverse.map String.ofList ++ [String.ofList c] := by
          simp
        cases k with
        | zero =>
          have hx : extra = [] := List.length_eq_zero_iff.mp hk
          subst hx
          rw [List.append_nil] at he
          cases hn : t.next[(j, String.ofList c)]? with
          | some
            j' =>
            have hs : walkStep t (some (j, 0)) (String.ofList c) = some (j', 0) := by
              simp only [walkStep, e1, e2, e3, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hn]
            rw [hs]
            obtain ⟨hj', hpj⟩ := (next_path h hj _ j').mp hn
            exact
              walk_norm t h cs (c :: st) (some (j', 0))
                ⟨hj', [], by rw [hg, he, hpj, List.append_nil], rfl, by simp⟩
          | none =>
            have hs : walkStep t (some (j, 0)) (String.ofList c) = some (j, 1) := by
              simp only [walkStep, e1, e2, e3, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hn]
            rw [hs]
            refine
              walk_norm t h cs (c :: st) (some (j, 1))
                ⟨hj, [String.ofList c], by rw [hg, he], rfl, ?_⟩
            intro e he'
            simp only [List.head?_cons, Option.some.injEq] at he'
            subst he'
            exact hn
        | succ
          k' =>
          have hs : walkStep t (some (j, k' + 1)) (String.ofList c) = some (j, k' + 2) := by
            simp only [walkStep, e1, e2, e3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [hs]
          refine
            walk_norm t h cs (c :: st) (some (j, k' + 2))
              ⟨hj, extra ++ [String.ofList c], by rw [hg, he, List.append_assoc], by simp [hk], ?_⟩
          intro e he'
          apply hh e
          cases extra with
          | nil => simp at hk
          | cons a L => simpa using he'

/-! ## The marked importer paths -/

theorem comps_ne (s : String) : comps s ≠ [] := by
  unfold comps
  simp

theorem map_ofList_inj {xs ys : List (List Char)}
    (h : xs.map String.ofList = ys.map String.ofList) : xs = ys := by
  have := congrArg (List.map String.toList) h
  simpa [List.map_map, Function.comp_def] using this

theorem idComps_inj {a b : String} (h : idComps a = idComps b) : a = b := by
  unfold idComps at h
  by_cases ha : a = "."
  · by_cases hb : b = "."
    · rw [ha, hb]
    · simp only [ha, beq_self_eq_true, ↓reduceIte] at h
      have hb' : (b == ".") = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h.symm (comps_ne b)
  · have ha' : (a == ".") = false := by simpa using ha
    by_cases hb : b = "."
    · simp only [hb, beq_self_eq_true, ↓reduceIte, ha', Bool.false_eq_true] at h
      exact absurd h (comps_ne a)
    · have hb' : (b == ".") = false := by simpa using hb
      simp only [ha', hb', Bool.false_eq_true, ↓reduceIte, comps] at h
      have e := map_ofList_inj h
      rw [← String.toList_inj]
      rw [← List.intercalate_splitOn (xs := a.toList) '/', ←
        List.intercalate_splitOn (xs := b.toList) '/', e]

/-- The importer paths marked so far: the trie's invariant, each marked node = a processed
importer's path (no `..`), each such importer's path a node. -/
def MarkInv (zs : List (Imp × Nat)) (tm : Trie String × Std.HashMap Nat Nat) : Prop :=
  TrieInv "" tm.1 ∧
    (∀ j i,
      tm.2[j]? = some i ↔
        j < tm.1.par.size ∧
          ∃ im, (im, i) ∈ zs ∧ ".." ∉ idComps im.id ∧ path tm.1 j = idComps im.id) ∧
    ∀ im i,
      (im, i) ∈ zs → ".." ∉ idComps im.id → ∃ j, j < tm.1.par.size ∧ path tm.1 j = idComps im.id

theorem markStep_inv (zs : List (Imp × Nat)) (t : Trie String) (m : Std.HashMap Nat Nat) (im0 : Imp)
    (i0 : Nat) (hinv : MarkInv zs (t, m)) (hid : ∀ y ∈ zs, y.1.id ≠ im0.id) :
    MarkInv (zs ++ [(im0, i0)]) (markStep (t, m) (im0, i0)) := by
  obtain ⟨ht, hm, hx⟩ := hinv
  simp only at hm hx
  have hmem : ∀ im i, (im, i) ∈ zs ++ [(im0, i0)] ↔ (im, i) ∈ zs ∨ im = im0 ∧ i = i0 := by
    intro im i
    simp
  unfold markStep
  by_cases hd : ".." ∈ idComps im0.id
  · have hc : (idComps im0.id).contains ".." = true := List.contains_iff_mem.mpr hd
    simp only [hc, ↓reduceIte]
    refine ⟨ht, fun j i => ?_, fun im i hmi hnd => ?_⟩
    · rw [hm j i]
      constructor
      · rintro ⟨hj, im, hmi, hnd, hp⟩
        exact ⟨hj, im, List.mem_append_left _ hmi, hnd, hp⟩
      · rintro ⟨hj, im, hmi, hnd, hp⟩
        rcases (hmem im i).mp hmi with hmi | ⟨rfl, rfl⟩
        · exact ⟨hj, im, hmi, hnd, hp⟩
        · exact absurd hd hnd
    · rcases (hmem im i).mp hmi with hmi | ⟨rfl, rfl⟩
      · exact hx im i hmi hnd
      · exact absurd hd hnd
  · have hc : (idComps im0.id).contains ".." = false := bool_false List.contains_iff_mem hd
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ht', hj0, hp0, hsz, hold, -⟩ :=
      insertFrom_spec (idComps im0.id) t 0 ht (lt_of_some ht.root)
    generalize hti : t.insertFrom 0 (idComps im0.id) = ti at ht' hj0 hp0 hsz hold
    obtain ⟨t', j0⟩ := ti
    simp only at ht' hj0 hp0 hsz hold ⊢
    rw [path_zero, List.nil_append] at hp0
    refine ⟨ht', fun j i => ?_, fun im i hmi hnd => ?_⟩
    · rw [Std.HashMap.getElem?_insert]
      by_cases hjj : j0 = j
      · subst hjj
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨hj0, im0, by simp, hd, hp0⟩
        · rintro ⟨-, im, hmi, -, hp⟩
          rcases (hmem im i).mp hmi with hmi | ⟨rfl, rfl⟩
          · exact absurd (idComps_inj (hp.symm.trans hp0)) (hid _ hmi)
          · rfl
      · have hb : (j0 == j) = false := by simpa using hjj
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [hm j i]
        constructor
        · rintro ⟨hj, im, hmi, hnd, hp⟩
          exact
            ⟨Nat.lt_of_lt_of_le hj hsz, im, List.mem_append_left _ hmi, hnd, by rw [hold j hj, hp]⟩
        · rintro ⟨hj, im, hmi, hnd, hp⟩
          rcases (hmem im i).mp hmi with hmi | ⟨rfl, rfl⟩
          · obtain ⟨jim, hjim, hpim⟩ := hx im i hmi hnd
            have hjim' : jim < t'.par.size := Nat.lt_of_lt_of_le hjim hsz
            have e : j = jim := path_inj ht' j jim hj hjim' (by rw [hp, hold jim hjim, hpim])
            subst e
            exact ⟨hjim, im, hmi, hnd, hpim⟩
          · exact absurd (path_inj ht' j0 j hj0 hj (by rw [hp0, hp])) hjj
    · rcases (hmem im i).mp hmi with hmi | ⟨rfl, rfl⟩
      · obtain ⟨jim, hjim, hpim⟩ := hx im i hmi hnd
        exact ⟨jim, Nat.lt_of_lt_of_le hjim hsz, by rw [hold jim hjim, hpim]⟩
      · exact ⟨j0, hj0, hp0⟩

theorem marks_fold :
    ∀ (zs ws : List (Imp × Nat)) (tm : Trie String × Std.HashMap Nat Nat),
      MarkInv ws tm → ((ws ++ zs).map (·.1.id)).Nodup → MarkInv (ws ++ zs) (zs.foldl markStep tm)
  | [], ws, tm, h, _ => by simpa using h
  | z :: zs, ws, tm, h, hn => by
    obtain ⟨t, m⟩ := tm
    obtain ⟨im0, i0⟩ := z
    rw [List.foldl_cons]
    have hid : ∀ y ∈ ws, y.1.id ≠ im0.id := by
      intro y hy
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ (List.mem_map.mpr ⟨y, hy, rfl⟩) _ (by simp)
    have h1 := markStep_inv ws t m im0 i0 h hid
    have e : ws ++ (im0, i0) :: zs = (ws ++ [(im0, i0)]) ++ zs := by simp
    rw [e] at hn ⊢
    exact marks_fold zs (ws ++ [(im0, i0)]) _ h1 hn

/-- The trie of the importer paths + each importer's node, over unique importer ids. -/
theorem marks_inv (is : List Imp) (hn : (is.map (·.id)).Nodup) : MarkInv is.zipIdx (trieOf is) := by
  have h0 : MarkInv [] (Trie.empty "", ({} : Std.HashMap Nat Nat)) := by
    refine ⟨empty_inv "", fun j i => ?_, fun im i h => by simp at h⟩
    simp
  have hz : ((([] : List (Imp × Nat)) ++ is.zipIdx).map (·.1.id)).Nodup := by
    rw [List.nil_append]
    have e : is.zipIdx.map (·.1.id) = is.map (·.id) := by
      calc
        is.zipIdx.map (·.1.id) = ((List.zipIdx is 0).map (·.1)).map (·.id) := by
          rw [List.map_map]
          rfl
        _ = is.map (·.id) := by rw [zipIdx_fst is 0]
    rw [e]
    exact hn
  have := marks_fold is.zipIdx [] _ h0 hz
  unfold trieOf
  simpa using this

/-! ## A link's importer -/

theorem nodots (st : List (List Char)) (hg : ∀ c ∈ st, Good c) :
    ".." ∉ st.reverse.map String.ofList := by
  intro h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  have : c = ['.', '.'] := (ofList_dots c).mp (by simp [he])
  exact (hg c (List.mem_reverse.mp hc)).2.2.1 this

/-- A normalized stack's text = an importer id exactly when the id's components = the stack's. -/
theorem idComps_text (st : List (List Char)) (hg : ∀ c ∈ st, Good c) (id : String) :
    idComps id = st.reverse.map String.ofList ↔ id = pathTextS st := by
  unfold pathTextS idComps
  by_cases hst : st = []
  · subst hst
    simp only [List.reverse_nil, List.map_nil, ↓reduceIte]
    by_cases hid : id = "."
    · simp [hid]
    · have hb : (id == ".") = false := by simpa using hid
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hid, iff_false]
      exact comps_ne id
  · simp only [hst, ↓reduceIte]
    have hrne : st.reverse ≠ [] := by simpa using hst
    have hfree : ∀ c ∈ st.reverse, '/' ∉ c := fun c hc => (hg c (List.mem_reverse.mp hc)).2.2.2
    have hsplit : (['/'].intercalate st.reverse).splitOn '/' = st.reverse :=
      List.splitOn_intercalate '/' hfree hrne
    constructor
    · intro h
      by_cases hid : id = "."
      · simp only [hid, beq_self_eq_true, ↓reduceIte] at h
        exact absurd (by simpa using h.symm) hst
      · have hb : (id == ".") = false := by simpa using hid
        simp only [hb, Bool.false_eq_true, ↓reduceIte, comps] at h
        have e := map_ofList_inj h
        rw [← String.toList_inj, String.toList_ofList, ← e, List.intercalate_splitOn]
    · intro h
      have hid : id ≠ "." := by
        intro e
        rw [e] at h
        have h' : ['/'].intercalate st.reverse = ['.'] := by
          have := congrArg String.toList h
          simpa using this.symm
        rw [h'] at hsplit
        have hm : ['.'] ∈ st := by
          rw [← List.mem_reverse, ← hsplit]
          decide
        exact (hg _ hm).2.1 rfl
      have hb : (id == ".") = false := by simpa using hid
      simp only [hb, Bool.false_eq_true, ↓reduceIte, comps]
      rw [h, String.toList_ofList, hsplit]

theorem comps_map (I : String) : idComps I = (idCompsS I).map String.ofList := by
  unfold idComps idCompsS comps
  by_cases h : I = "."
  · simp [h]
  · have hb : (I == ".") = false := by simpa using h
    simp [hb, h]

/-- N6: the reader's link target from importer `I` = the importer `LinkToS` names. -/
theorem linkTarget_iff (is : List Imp) (hn : (is.map (·.id)).Nodup) (I p : String) (idx : Nat) :
    linkTarget (trieOf is).1 (trieOf is).2 (walk (trieOf is).1 (some (0, 0)) (idComps I)) p =
        some idx ↔
      ∃ J, is[idx]? = some J ∧ LinkToS I p J.id := by
  have hz : ∀ im i, (im, i) ∈ is.zipIdx ↔ is[i]? = some im := fun im i => by
    rw [mem_zipIdx]
    simp
  obtain ⟨ht, hm, hx⟩ := marks_inv is hn
  generalize hT : trieOf is = T at ht hm hx
  obtain ⟨t, m⟩ := T
  simp only at ht hm hx ⊢
  unfold linkTarget
  by_cases hp : pre "/" p = true
  · simp only [hp, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
    intro J _ hl
    exact hl.1 ((pre_iff "/" p).mp hp)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    have hpre : ¬PrefixS "/" p := fun h' => hp ((pre_iff "/" p).mpr h')
    have hw :
      walk t (walk t (some (0, 0)) (idComps I)) (comps p) =
        walk t (some (0, 0)) ((idCompsS I ++ p.toList.splitOn '/').map String.ofList) := by
      rw [List.map_append, ← comps_map]
      show
        List.foldl (walkStep t) (List.foldl (walkStep t) (some (0, 0)) (idComps I)) (comps p) =
          List.foldl (walkStep t) (some (0, 0))
            (idComps I ++ (p.toList.splitOn '/').map String.ofList)
      rw [List.foldl_append]
      rfl
    rw [hw]
    have hcs : ∀ c ∈ idCompsS I ++ p.toList.splitOn '/', '/' ∉ c := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · unfold idCompsS at hc
        split at hc
        · simp at hc
        · exact split_free '/' I.toList c hc
      · exact split_free '/' p.toList c hc
    have h0 : Rep t [] (some (0, 0)) := ⟨lt_of_some ht.root, [], by simp [path_zero], rfl, by simp⟩
    obtain ⟨hnone, hsome⟩ := walk_norm t ht _ [] (some (0, 0)) h0
    cases hns : normS [] (idCompsS I ++ p.toList.splitOn '/') with
    | none =>
      rw [hnone hns]
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro J _ hl
      obtain ⟨-, st, hst, -⟩ := hl
      rw [hns] at hst
      cases hst
    | some st =>
      have hgood := norm_good _ [] (by simp) hcs st hns
      have hrep := hsome st hns
      generalize hwk :
        walk t (some (0, 0)) ((idCompsS I ++ p.toList.splitOn '/').map String.ofList) = w at hrep
      cases w with
      | none => exact absurd hrep id
      | some jk =>
        obtain ⟨j, k⟩ := jk
        obtain ⟨hj, extra, he, hk, hh⟩ := hrep
        cases k with
        | zero =>
          have hx0 : extra = [] := List.length_eq_zero_iff.mp hk
          subst hx0
          rw [List.append_nil] at he
          simp only
          rw [hm j idx]
          constructor
          · rintro ⟨-, im, hmi, -, hpi⟩
            refine ⟨im, (hz im idx).mp hmi, hpre, st, hns, ?_⟩
            exact ((idComps_text st hgood im.id).mp (by rw [← hpi, he])).symm
          · rintro ⟨J, hJ, -, st', hst', hpt⟩
            rw [hns, Option.some.injEq] at hst'
            subst hst'
            have hc : idComps J.id = st.reverse.map String.ofList :=
              (idComps_text st hgood J.id).mpr hpt.symm
            refine ⟨hj, J, (hz J idx).mpr hJ, ?_, by rw [hc, he]⟩
            rw [hc]
            exact nodots st hgood
        | succ k' =>
          simp only [reduceCtorEq, false_iff, not_exists, not_and]
          intro J hJ hl
          obtain ⟨-, st', hst', hpt⟩ := hl
          rw [hns, Option.some.injEq] at hst'
          subst hst'
          have hc : idComps J.id = st.reverse.map String.ofList :=
            (idComps_text st hgood J.id).mpr hpt.symm
          obtain ⟨jJ, hjJ, hpJ⟩ :=
            hx J idx ((hz J idx).mpr hJ)
              (by
                rw [hc]; exact nodots st hgood)
          cases extra with
          | nil => simp at hk
          | cons e
            rest =>
            have hpre' : path t j ++ [e] <+: path t jJ := by
              rw [hpJ, hc, he]
              exact ⟨rest, by simp⟩
            obtain ⟨b, hb, hpb⟩ := path_prefix ht (jJ + 1) jJ (Nat.lt_succ_self _) hjJ _ hpre'
            have hnx := (next_path ht hj e b).mpr ⟨hb, hpb⟩
            rw [hh e rfl] at hnx
            cases hnx

end FvdepAudit.Scan.Pnpm.Proof
