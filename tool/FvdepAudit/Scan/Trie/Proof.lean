import FvdepCore.Scan.Trie
import Std.Data.HashMap

/-! The label trie (`FvdepCore.Scan.Trie`): its invariant under insertion — each non-root node's
parent precedes it, `next` maps exactly each non-root node's (parent, label) to it — + each node's
path of labels from the root (`path_inj`, `next_path`, `child_spec`, `insertFrom_spec`). -/

namespace FvdepAudit.Scan.Trie.Proof

open FvdepCore.Scan
variable {L : Type} [BEq L] [Hashable L] [LawfulBEq L] [Inhabited L] {r : L}

/-! ## The trie's invariant -/

/-- The trie's invariant: each non-root node's parent precedes it; `next` maps exactly each
non-root node's (parent, label) to it. -/
structure TrieInv (r : L) (t : Trie L) : Prop where
  size : t.lab.size = t.par.size
  root : t.par[0]? = some 0
  lab0 : t.lab[0]? = some r
  lt : ∀ j p, 0 < j → t.par[j]? = some p → p < j
  next : ∀ i l j, t.next[(i, l)]? = some j ↔ 0 < j ∧ t.par[j]? = some i ∧ t.lab[j]? = some l

/-- A node's labels from the root. -/
def path (t : Trie L) (j : Nat) : List L :=
  if _h : 0 < j ∧ t.par.getD j 0 < j then path t (t.par.getD j 0) ++ [t.lab.getD j default] else []
termination_by j
decreasing_by exact _h.2

theorem getD_some {α : Type} {a : Array α} {j : Nat} {d x : α} (h : a[j]? = some x) :
    a.getD j d = x := by
  rw [Array.getD_eq_getD_getElem?, h]
  rfl

omit [LawfulBEq L] in
theorem path_zero (t : Trie L) : path t 0 = [] := by
  rw [path]
  simp

omit [LawfulBEq L] in
theorem path_pos {t : Trie L} (h : TrieInv r t) {j p : Nat} {l : L} (hj : 0 < j)
    (hp : t.par[j]? = some p) (hl : t.lab[j]? = some l) : path t j = path t p ++ [l] := by
  rw [path.eq_def t j]
  have hlt := h.lt j p hj hp
  rw [getD_some hp, getD_some hl]
  simp [hj, hlt]

omit [LawfulBEq L] [Inhabited L] in
theorem some_of_lt {t : Trie L} (h : TrieInv r t) {j : Nat} (hj : j < t.par.size) :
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

omit [LawfulBEq L] in
theorem path_nil {t : Trie L} (h : TrieInv r t) {j : Nat} (hj : j < t.par.size) :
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

omit [LawfulBEq L] in
theorem path_inj {t : Trie L} (h : TrieInv r t) :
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

omit [LawfulBEq L] in
theorem next_path {t : Trie L} (h : TrieInv r t) {i : Nat} (hi : i < t.par.size) (l : L) (c : Nat) :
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

omit [LawfulBEq L] in
theorem path_agree {t t' : Trie L} {n : Nat} (hp : ∀ a < n, t.par.getD a 0 = t'.par.getD a 0)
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

omit [LawfulBEq L] [Inhabited L] in
theorem child_some {next : Std.HashMap (Nat × L) Nat} {par : Array Nat} {lab : Array L} {i j : Nat}
    {l : L} (hc : next[(i, l)]? = some j) :
    Trie.child ⟨next, par, lab⟩ i l = (⟨next, par, lab⟩, j) := by simp [Trie.child, hc]

omit [LawfulBEq L] [Inhabited L] in
theorem child_none {next : Std.HashMap (Nat × L) Nat} {par : Array Nat} {lab : Array L} {i : Nat}
    {l : L} (hc : next[(i, l)]? = none) :
    Trie.child ⟨next, par, lab⟩ i l =
      (⟨next.insert (i, l) par.size, par.push i, lab.push l⟩, par.size) := by
  simp [Trie.child, hc]

theorem child_spec {t : Trie L} (h : TrieInv r t) {i : Nat} (hi : i < t.par.size) (l : L) :
    TrieInv r (t.child i l).1 ∧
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
  have hl0 : lab[0]? = some r := h.lab0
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
    have hinv : TrieInv r ⟨next.insert (i, l) par.size, par.push i, lab.push l⟩ := by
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
        simp only [Std.HashMap.getElem?_insert, Array.getElem?_push]
        by_cases hb : ((i, l) == (i', l')) = true
        · have he : (i, l) = (i', l') := eq_of_beq hb
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [hb, ↓reduceIte, Option.some.injEq]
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
        · have he : ¬(i, l) = (i', l') := fun e => hb (beq_iff_eq.mpr e)
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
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

omit [LawfulBEq L] [Inhabited L] in
theorem insertFrom_cons (t : Trie L) (i : Nat) (l : L) (ls : List L) :
    t.insertFrom i (l :: ls) = (t.child i l).1.insertFrom (t.child i l).2 ls := by
  simp only [Trie.insertFrom, List.foldl_cons, Trie.step]

theorem insertFrom_spec :
    ∀ (p : List L) (t : Trie L) (i : Nat),
      TrieInv r t →
        i < t.par.size →
        TrieInv r (t.insertFrom i p).1 ∧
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

omit [LawfulBEq L] [Inhabited L] in
/-- The trie of the root alone meets the invariant. -/
theorem empty_inv (r : L) : TrieInv r (Trie.empty r) where
  size := rfl
  root := rfl
  lab0 := rfl
  lt := fun j p hj hp => by
    have : j < 1 := lt_of_some hp
    omega
  next := fun i l j => by
    constructor
    · intro h
      simp [Trie.empty] at h
    · rintro ⟨hj, hp, -⟩
      have : j < 1 := lt_of_some hp
      omega

omit [LawfulBEq L] in
/-- Paths are prefix-closed: each prefix of a node's path is a node's path. -/
theorem path_prefix {t : Trie L} (h : TrieInv r t) :
    ∀ n a, a < n → a < t.par.size → ∀ q, q <+: path t a → ∃ b, b < t.par.size ∧ path t b = q
  | 0, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, hn, ha, q, hq => by
    by_cases h0 : a = 0
    · subst h0
      rw [path_zero, List.prefix_nil] at hq
      subst hq
      exact ⟨0, ha, path_zero t⟩
    · obtain ⟨p, l, hp, hl⟩ := some_of_lt h ha
      have hpos : 0 < a := Nat.pos_of_ne_zero h0
      have hpa := h.lt a p hpos hp
      rw [path_pos h hpos hp hl, List.prefix_concat_iff] at hq
      rcases hq with hq | hq
      · exact ⟨a, ha, by rw [path_pos h hpos hp hl, hq]⟩
      · exact path_prefix h n p (by omega) (by omega) q hq

end FvdepAudit.Scan.Trie.Proof
