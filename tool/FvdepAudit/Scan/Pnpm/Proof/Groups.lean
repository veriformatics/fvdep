import FvdepAudit.Scan.Pnpm.Proof.Slot

/-! F1's N5 + N6 syntax: a snapshot key's groups stripped from the end (`stripGroups_iff`: the key's
reversed characters scanned by depth = the spec's decomposition into a base + balanced groups), a
reference's key (`refKey_iff`), a patch group (`isPatch_iff`). -/

namespace FvdepAudit.Scan.Pnpm.Proof

open FvdepCore.Scan FvdepCore.Scan.Pnpm FvdepAudit.Scan.Pnpm.Spec

/-! ## N5: groups -/

/-- A group's characters read backward: every prefix closes at least what it opens (`)` before `(`),
as many of each. -/
def RevBal (q : List Char) : Prop :=
  q.count '(' = q.count ')' ∧ ∀ q1 q2, q = q1 ++ q2 → q1.count '(' ≤ q1.count ')'

theorem balS_iff (g : List Char) : BalS g ↔ RevBal g.reverse := by
  unfold BalS RevBal
  simp only [List.count_reverse]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun q1 q2 he => ?_⟩
    have : g = q2.reverse ++ q1.reverse := by rw [← List.reverse_append, ← he, List.reverse_reverse]
    have := h2 _ _ this
    simpa [List.count_reverse] using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun p s he => ?_⟩
    have : g.reverse = s.reverse ++ p.reverse := by rw [he, List.reverse_append]
    have := h2 _ _ this
    simpa [List.count_reverse] using this

/-- The scan over a chunk `y` from depth `k` (≥ 1) whose every prefix keeps the depth ≥ 1:
the chunk is read whole, its characters onto the group, the depth moved by its counts. -/
theorem scan (L : List Char) (gs : List String) :
    ∀ (y : List Char) (k : Nat) (acc : List Char),
      1 ≤ k →
        (∀ q1 q2, y = q1 ++ q2 → q1.count '(' + 1 ≤ k + q1.count ')') →
        groupsGo (y ++ L) k acc gs =
          groupsGo L (k + y.count ')' - y.count '(') (y.reverse ++ acc) gs
  | [], k, acc, _, _ => by simp
  | c :: y, k, acc, hk, hp => by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    have e1 : ('(' == ')') = false := by decide
    have e2 : (')' == '(') = false := by decide
    have hp' : ∀ q1 q2, y = q1 ++ q2 → (c :: q1).count '(' + 1 ≤ d + 1 + (c :: q1).count ')' :=
      fun q1 q2 he =>
      hp (c :: q1) q2
        (by
          rw [he]; rfl)
    have hc := hp [c] y rfl
    have hrev : (c :: y).reverse ++ acc = y.reverse ++ c :: acc := by simp
    rw [hrev]
    by_cases h1 : c = '('
    · subst h1
      simp only [List.count_cons, List.count_nil, e1, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true] at hc hp' ⊢
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have e :
        groupsGo ('(' :: (y ++ L)) (d' + 1 + 1) acc gs =
          groupsGo (y ++ L) (d' + 1) ('(' :: acc) gs := by
        simp [groupsGo]
      rw [List.cons_append, e,
        scan L gs y (d' + 1) ('(' :: acc) (by omega)
          (fun q1 q2 he => by
            have := hp' q1 q2 he
            omega)]
      congr 1
      omega
    · by_cases h2 : c = ')'
      · subst h2
        simp only [List.count_cons, List.count_nil, e2, beq_self_eq_true, ↓reduceIte,
          Bool.false_eq_true] at hc hp' ⊢
        have e :
          groupsGo (')' :: (y ++ L)) (d + 1) acc gs =
            groupsGo (y ++ L) (d + 2) (')' :: acc) gs := by
          simp [groupsGo]
        rw [List.cons_append, e,
          scan L gs y (d + 2) (')' :: acc) (by omega)
            (fun q1 q2 he => by
              have := hp' q1 q2 he
              omega)]
        congr 1
        omega
      · have b1 : (c == '(') = false := by simpa using h1
        have b2 : (c == ')') = false := by simpa using h2
        simp only [List.count_cons, b1, b2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp' ⊢
        have e :
          groupsGo (c :: (y ++ L)) (d + 1) acc gs = groupsGo (y ++ L) (d + 1) (c :: acc) gs := by
          simp [groupsGo, b1, b2]
        rw [List.cons_append, e,
          scan L gs y (d + 1) (c :: acc) (by omega)
            (fun q1 q2 he => by
              have := hp' q1 q2 he
              omega)]

/-- Inside a group (depth `k` ≥ 1), a successful scan stops at the `(` that closes it: the
characters before it keep the depth ≥ 1 + close the group exactly, + the rest is read from depth 0
with the group pushed. -/
theorem inner_sound (gs : List String) (out : List Char × List String) :
    ∀ (y : List Char) (k : Nat) (acc : List Char),
      1 ≤ k →
        groupsGo y k acc gs = some out →
        ∃ q rest,
          y = q ++ '(' :: rest ∧
            (∀ q1 q2, q = q1 ++ q2 → q1.count '(' + 1 ≤ k + q1.count ')') ∧
            k + q.count ')' = q.count '(' + 1 ∧
            groupsGo rest 0 [] (String.ofList (q.reverse ++ acc) :: gs) = some out
  | [], k, acc, hk, h => by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    simp [groupsGo] at h
  | c :: y, k, acc, hk, h => by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    have e1 : ('(' == ')') = false := by decide
    have e2 : (')' == '(') = false := by decide
    by_cases h1 : c = '('
    · subst h1
      by_cases hd : d = 0
      · subst hd
        have e :
          groupsGo ('(' :: y) (0 + 1) acc gs = groupsGo y 0 [] (String.ofList acc :: gs) := by
          simp [groupsGo]
        rw [e] at h
        refine ⟨[], y, rfl, fun q1 q2 he => ?_, by simp, by simpa using h⟩
        cases q1 with
        | nil => simp
        | cons x q1 => simp at he
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have e : groupsGo ('(' :: y) (d + 1 + 1) acc gs = groupsGo y (d + 1) ('(' :: acc) gs := by
          simp [groupsGo]
        rw [e] at h
        obtain ⟨q, rest, rfl, hp, hc, hr⟩ := inner_sound gs out y (d + 1) ('(' :: acc) (by omega) h
        refine ⟨'(' :: q, rest, rfl, fun q1 q2 he => ?_, ?_, by simpa using hr⟩
        · cases q1 with
          | nil => simp
          | cons x q1 =>
            simp only [List.cons_append, List.cons.injEq] at he
            obtain ⟨rfl, he⟩ := he
            have := hp q1 q2 he
            simp only [List.count_cons, e1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
            omega
        · simp only [List.count_cons, e1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
          omega
    · by_cases h2 : c = ')'
      · subst h2
        have e : groupsGo (')' :: y) (d + 1) acc gs = groupsGo y (d + 2) (')' :: acc) gs := by
          simp [groupsGo]
        rw [e] at h
        obtain ⟨q, rest, rfl, hp, hc, hr⟩ := inner_sound gs out y (d + 2) (')' :: acc) (by omega) h
        refine ⟨')' :: q, rest, rfl, fun q1 q2 he => ?_, ?_, by simpa using hr⟩
        · cases q1 with
          | nil => simp
          | cons x q1 =>
            simp only [List.cons_append, List.cons.injEq] at he
            obtain ⟨rfl, he⟩ := he
            have := hp q1 q2 he
            simp only [List.count_cons, e2, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
            omega
        · simp only [List.count_cons, e2, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
          omega
      · have b1 : (c == '(') = false := by simpa using h1
        have b2 : (c == ')') = false := by simpa using h2
        have e : groupsGo (c :: y) (d + 1) acc gs = groupsGo y (d + 1) (c :: acc) gs := by
          simp [groupsGo, b1, b2]
        rw [e] at h
        obtain ⟨q, rest, rfl, hp, hc, hr⟩ := inner_sound gs out y (d + 1) (c :: acc) (by omega) h
        refine ⟨c :: q, rest, rfl, fun q1 q2 he => ?_, ?_, by simpa using hr⟩
        · cases q1 with
          | nil => simp
          | cons x q1 =>
            simp only [List.cons_append, List.cons.injEq] at he
            obtain ⟨rfl, he⟩ := he
            have := hp q1 q2 he
            simp only [List.count_cons, b1, b2, Bool.false_eq_true, ↓reduceIte]
            omega
        · simp only [List.count_cons, b1, b2, Bool.false_eq_true, ↓reduceIte]
          omega

/-- Groups read backward from depth 0: each `)` + a balanced group's characters reversed + `(`
pushes the group, + a rest not led by `)` ends the scan. -/
theorem outer_complete (rb : List Char) (hrb : rb.head? ≠ some ')') :
    ∀ (hs : List (List Char)) (g0 : List Char) (acc : List String),
      (∀ g ∈ hs, BalS g) →
        groupsGo ((hs.map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb) 0 g0 acc =
          some (rb, (hs.map String.ofList).reverse ++ acc)
  | [], g0, acc, _ => by
    cases rb with
    | nil => simp [groupsGo]
    | cons c r =>
      have b : (c == ')') = false := by simpa using hrb
      simp [groupsGo, b]
  | g :: hs, g0, acc, hb => by
    obtain ⟨hg1, hg2⟩ := (balS_iff g).mp (hb g List.mem_cons_self)
    have e2 :
      ((g :: hs).map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb =
        ')' ::
          (g.reverse ++ '(' :: ((hs.map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb)) := by
      simp
    have e1 :
      groupsGo
          (')' :: (g.reverse ++ '(' :: ((hs.map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb)))
          0 g0 acc =
        groupsGo (g.reverse ++ '(' :: ((hs.map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb)) 1
          [] acc := by
      simp [groupsGo]
    rw [e2, e1,
      scan _ acc g.reverse 1 [] (Nat.le_refl _)
        (fun q1 q2 he => by
          have := hg2 q1 q2 he
          omega)]
    have e3 : 1 + g.reverse.count ')' - g.reverse.count '(' = 0 + 1 := by
      rw [hg1]
      omega
    rw [e3, List.reverse_reverse, List.append_nil]
    have e4 :
      groupsGo ('(' :: ((hs.map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb)) (0 + 1) g acc =
        groupsGo ((hs.map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb) 0 []
          (String.ofList g :: acc) := by
      simp [groupsGo]
    rw [e4,
      outer_complete rb hrb hs [] (String.ofList g :: acc)
        (fun g' hg' => hb g' (List.mem_cons_of_mem _ hg'))]
    simp

/-- A successful scan from depth 0 = groups read backward, each balanced, then a rest not led by
`)`. -/
theorem outer_sound :
    ∀ (n : Nat) (input g0 : List Char) (acc : List String) (rb : List Char) (out : List String),
      input.length ≤ n →
        groupsGo input 0 g0 acc = some (rb, out) →
        ∃ hs : List (List Char),
          input = (hs.map fun g => ')' :: g.reverse ++ ['(']).flatten ++ rb ∧
            (∀ g ∈ hs, BalS g) ∧ rb.head? ≠ some ')' ∧ out = (hs.map String.ofList).reverse ++ acc
  | _, [], g0, acc, rb, out, _, h => by
    simp only [groupsGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, by simp, by simp⟩
  | 0, _ :: _, _, _, _, _, hn, _ => by simp at hn
  | m + 1, c :: r, g0, acc, rb, out, hn, h => by
    by_cases hc : c = ')'
    · subst hc
      have e : groupsGo (')' :: r) 0 g0 acc = groupsGo r 1 [] acc := by simp [groupsGo]
      rw [e] at h
      obtain ⟨q, rest, rfl, hp, hcnt, hr⟩ := inner_sound acc (rb, out) r 1 [] (Nat.le_refl _) h
      obtain ⟨hs, h1, h2, h3, h4⟩ :=
        outer_sound m rest [] _ rb out
          (by
            simp at hn; omega)
          hr
      refine ⟨q.reverse :: hs, by simp [h1], fun g hg => ?_, h3, by simp [h4]⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [balS_iff, List.reverse_reverse]
        unfold RevBal
        exact
          ⟨by omega, fun q1 q2 he => by
            have := hp q1 q2 he
            omega⟩
      · exact h2 g hg
    · have b : (c == ')') = false := by simpa using hc
      simp only [groupsGo, b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp, by simpa using hc, by simp⟩

theorem rev_groups (hs : List (List Char)) :
    ((hs.map fun g => ')' :: g.reverse ++ ['(']).flatten).reverse =
      (hs.reverse.map fun g => '(' :: g ++ [')']).flatten := by
  induction hs with
  | nil => rfl
  | cons g hs
    ih =>
    rw [List.map_cons, List.flatten_cons, List.reverse_append, ih, List.reverse_cons,
      List.map_append, List.flatten_append]
    simp

/-- N5: the reader's groups = the spec's decomposition of a snapshot key. -/
theorem stripGroups_iff (key base : String) (gs : List String) :
    stripGroups key = some (base, gs) ↔ GroupsS key base gs := by
  unfold stripGroups GroupsS
  constructor
  · intro h
    rcases hg : groupsGo key.toList.reverse 0 [] [] with _ | ⟨rb, out⟩
    · simp [hg] at h
    · simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hs, h1, h2, h3, h4⟩ := outer_sound _ _ _ _ _ _ (Nat.le_refl _) hg
      subst h4
      refine ⟨?_, fun g hg' => ?_, ?_⟩
      · rw [← List.reverse_reverse key.toList, h1, List.reverse_append, rev_groups]
        simp [Function.comp_def]
      · simp only [List.append_nil, List.mem_reverse, List.mem_map] at hg'
        obtain ⟨g', hg', rfl⟩ := hg'
        rw [String.toList_ofList]
        exact h2 g' hg'
      · rw [String.toList_ofList, List.getLast?_reverse]
        exact h3
  · rintro ⟨h1, h2, h3⟩
    have e :
      key.toList.reverse =
        ((gs.reverse.map String.toList).map fun g => ')' :: g.reverse ++ ['(']).flatten ++
          base.toList.reverse := by
      have e' :
        (((gs.reverse.map String.toList).map fun g => ')' :: g.reverse ++ ['(']).flatten ++
              base.toList.reverse).reverse =
          key.toList := by
        rw [List.reverse_append, rev_groups, List.reverse_reverse, h1]
        simp [Function.comp_def]
      rw [← e', List.reverse_reverse]
    rw [e,
      outer_complete base.toList.reverse (by rwa [List.head?_reverse]) _ [] []
        (fun g hg => by
          simp only [List.mem_map, List.mem_reverse] at hg
          obtain ⟨g', hg', rfl⟩ := hg
          exact h2 g' hg')]
    simp [Function.comp_def]

/-- N5: a patch group. -/
theorem isPatch_iff (g : String) : isPatch g = true ↔ PatchS g := pre_iff "patch_hash=" g

/-! ## N6: references -/

theorem atFirst_iff : ∀ cs : List Char, atFirst cs = true ↔ AtFirstS cs
  | [] => by
    simp only [atFirst, Bool.false_eq_true, false_iff]
    rintro ⟨p, q, he, -⟩
    cases p <;> simp at he
  | c :: r => by
    have ih := atFirst_iff r
    by_cases h : c = '@'
    · subst h
      simp only [atFirst, beq_self_eq_true, Bool.true_or, true_iff]
      exact ⟨[], r, rfl, by simp, by simp, by simp⟩
    · have b : (c == '@') = false := by simpa using h
      simp only [atFirst, b, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, ih]
      constructor
      · rintro ⟨⟨h1, h2⟩, p, q, rfl, hp1, hp2, hp3⟩
        refine ⟨c :: p, q, rfl, ?_, ?_, ?_⟩ <;> simp only [List.mem_cons, not_or]
        · exact ⟨fun e => h e.symm, hp1⟩
        · exact ⟨fun e => h1 e.symm, hp2⟩
        · exact ⟨fun e => h2 e.symm, hp3⟩
      · rintro ⟨p, q, he, hp1, hp2, hp3⟩
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          exact absurd he.1 h
        | cons x p =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [List.mem_cons, not_or] at hp1 hp2 hp3
          exact ⟨⟨fun e => hp2.1 e.symm, fun e => hp3.1 e.symm⟩, p, q, rfl, hp1.2, hp2.2, hp3.2⟩

/-- N6: a `link:` reference has no snapshot key. -/
theorem refKey_none (alias ref : String) : refKey alias ref = none ↔ PrefixS "link:" ref := by
  unfold refKey
  rw [← pre_iff]
  by_cases hp : pre "link:" ref = true
  · simp [hp]
  · by_cases ha : atFirst ref.toList = true <;> simp [hp, ha]

/-- N6: a non-link reference's snapshot key. -/
theorem refKey_some (alias ref k : String) : refKey alias ref = some k ↔ RefKeyS alias ref k := by
  unfold refKey RefKeyS
  rw [← pre_iff, ← atFirst_iff]
  by_cases hp : pre "link:" ref = true
  · simp [hp]
  · by_cases ha : atFirst ref.toList = true
    · simp only [hp, ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, not_false_eq_true,
        true_and, not_true_eq_false, false_and, or_false]
      exact eq_comm
    · simp only [hp, ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, not_false_eq_true,
        true_and, false_and, false_or]
      exact eq_comm

theorem link_len : "link:".toList.length = 5 := by rfl

/-- N6: a `link:<p>` reference's path = its text after the prefix. -/
theorem link_iff (ref p : String) :
    LinkS ref p ↔ PrefixS "link:" ref ∧ p = String.ofList (ref.toList.drop 5) := by
  unfold LinkS
  constructor
  · intro h
    subst h
    refine ⟨⟨p, rfl⟩, ?_⟩
    rw [String.toList_append, List.drop_left' link_len, String.ofList_toList]
  · rintro ⟨⟨u, rfl⟩, rfl⟩
    rw [String.toList_append, List.drop_left' link_len, String.ofList_toList]

end FvdepAudit.Scan.Pnpm.Proof
