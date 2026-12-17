import FvdepAudit.Scan.Npm.Proof.Key
import FvdepAudit.Scan.Npm.Proof.Ref

/-! F2's walk (P5, Arborist's `resolve`) over the reference (`Ref.lean`): `parent` computes
`ParentS`'s parent, each step shortens a nonempty location, and `resolveGo` with fuel
`l.length + 1` returns the walk's key (`WalkS`) or none exactly on a miss (`MissS`); the shipped
answers equal it (`Index.lean`'s `answers_eq`). -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan.Npm FvdepAudit.Scan.Npm.Spec

theorem keyOf_eq (l : List (List Char)) : keyOf l = keyText l := rfl

theorem last_split : ∀ {l : List (List Char)}, nm ∈ l → ∃ a b, l = a ++ nm :: b ∧ nm ∉ b
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : nm ∈ xs
    · obtain ⟨a, b, rfl, hb⟩ := last_split hx
      exact ⟨x :: a, b, rfl, hb⟩
    · have e : x = nm := by
        rw [List.mem_cons] at h
        rcases h with h | h
        · exact h.symm
        · exact absurd h hx
      subst e
      exact ⟨[], xs, rfl, hx⟩

theorem beforeLast_eq (a b : List (List Char)) (hb : nm ∉ b) : beforeLast (a ++ nm :: b) = a := by
  unfold beforeLast
  have hfree : ∀ x ∈ b.reverse, (x != nm) = true := by
    intro x hx
    have : x ≠ nm := fun e => hb (List.mem_reverse.mp (e ▸ hx))
    simpa using this
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    List.dropWhile_append_of_pos hfree]
  simp

theorem split_unique {a b a' b' : List (List Char)} (h : a ++ nm :: b = a' ++ nm :: b')
    (hb : nm ∉ b) (hb' : nm ∉ b') : a = a' := by
  have e := congrArg beforeLast h
  rwa [beforeLast_eq a b hb, beforeLast_eq a' b' hb'] at e

theorem find_range (p : Nat → Bool) :
    ∀ (m k : Nat),
      (List.range m).reverse.find? p = some k ↔
        k < m ∧ p k = true ∧ ∀ k', k < k' → k' < m → p k' = false
  | 0, k => by simp
  | m + 1, k => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases hm : p m with
    | true =>
      simp only [List.find?_cons, hm, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, hm, fun k' h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_ge k m with hk | hk
        · have := h3 m hk (by omega)
          rw [hm] at this
          cases this
        · omega
    | false =>
      simp only [List.find?_cons, hm]
      rw [find_range p m k]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun k' a b => ?_⟩
        by_cases hk : k' = m
        · subst hk
          exact hm
        · exact h3 k' a (by omega)
      · rintro ⟨h1, h2, h3⟩
        have hkm : k ≠ m := fun e => by
          rw [e, hm] at h2
          cases h2
        exact ⟨by omega, h2, fun k' a b => h3 k' a (by omega)⟩

theorem find_range_none (p : Nat → Bool) :
    ∀ m : Nat, (List.range m).reverse.find? p = none ↔ ∀ k, k < m → p k = false
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases hm : p m with
    | true =>
      simp only [List.find?_cons, hm, reduceCtorEq, false_iff]
      intro h
      have := h m (by omega)
      rw [hm] at this
      cases this
    | false =>
      simp only [List.find?_cons, hm]
      rw [find_range_none p m]
      constructor
      · intro h k hk
        by_cases e : k = m
        · subst e
          exact hm
        · exact h k (by omega)
      · intro h k hk
        exact h k (by omega)

/-- The parent the walk climbs to, as `ParentS` reads it over the keys `present` holds. -/
abbrev Keys (present : String → Bool) : String → Prop := fun s => present s = true

theorem contains_nm (l : List (List Char)) : l.contains nm = true ↔ nm ∈ l := List.contains_iff_mem

theorem parent_spec (present : String → Bool) (l : List (List Char)) :
    ParentS (Keys present) l (parent present l) := by
  unfold parent
  by_cases h : nm ∈ l
  · rw [(contains_nm l).mpr h]
    simp only [↓reduceIte]
    obtain ⟨a, b, rfl, hb⟩ := last_split h
    exact Or.inl ⟨a, b, rfl, hb, beforeLast_eq a b hb⟩
  · have hc : l.contains nm = false := by
      cases e : l.contains nm
      · rfl
      · exact absurd ((contains_nm l).mp e) h
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine Or.inr ⟨h, ?_⟩
    unfold nearest
    cases hf :
      (List.range (l.length - 1)).reverse.find? fun k => present (keyOf (l.take (k + 1))) with
    | some k =>
      obtain ⟨h1, h2, h3⟩ := (find_range _ _ _).mp hf
      refine Or.inl ⟨k + 1, by omega, by omega, h2, rfl, fun k' a b => ?_⟩
      have := h3 (k' - 1) (by omega) (by omega)
      have e : k' - 1 + 1 = k' := by omega
      rw [e] at this
      simp [Keys, keyOf_eq] at this ⊢
      exact this
    | none =>
      have h1 := (find_range_none _ _).mp hf
      refine Or.inr ⟨fun k a b => ?_, rfl⟩
      have := h1 (k - 1) (by omega)
      have e : k - 1 + 1 = k := by omega
      rw [e] at this
      simp [Keys, keyOf_eq] at this ⊢
      exact this

theorem parentS_eq (present : String → Bool) (l p : List (List Char))
    (h : ParentS (Keys present) l p) : p = parent present l := by
  have hs := parent_spec present l
  rcases h with ⟨a, b, rfl, hb, rfl⟩ | ⟨hn, ⟨k, h0, h1, h2, rfl, h3⟩ | ⟨h1, rfl⟩⟩
  · rcases hs with ⟨a', b', e, hb', he⟩ | ⟨hn, -⟩
    · rw [he]
      exact split_unique e hb hb'
    · exact absurd (List.mem_append_right _ List.mem_cons_self) hn
  · rcases hs with ⟨a', b', e, -, -⟩ | ⟨-, ⟨k', -, h1', h2', he, h3'⟩ | ⟨h1', -⟩⟩
    · exact absurd (e ▸ List.mem_append_right _ List.mem_cons_self) hn
    · rw [he]
      rcases Nat.lt_trichotomy k k' with hk | hk | hk
      · exact absurd h2' (h3 k' hk h1')
      · rw [hk]
      · exact absurd h2 (h3' k hk h1)
    · exact absurd h2 (h1' k h0 h1)
  · rcases hs with ⟨a', b', e, -, -⟩ | ⟨-, ⟨k', h0', h1', h2', -, -⟩ | ⟨-, he⟩⟩
    · exact absurd (e ▸ List.mem_append_right _ List.mem_cons_self) hn
    · exact absurd h2' (h1 k' h0' h1')
    · exact he.symm

theorem parent_lt (present : String → Bool) {l : List (List Char)} (hl : l ≠ []) :
    (parent present l).length < l.length := by
  rcases parent_spec present l with ⟨a, b, e, -, he⟩ | ⟨-, ⟨k, -, h1, -, he, -⟩ | ⟨-, he⟩⟩
  · rw [he, e]
    simp
  · rw [he, List.length_take]
    omega
  · rw [he]
    exact List.length_pos_iff.mpr hl

theorem resolveGo_spec (present : String → Bool) (n : String) :
    ∀ (fuel : Nat) (l : List (List Char)),
      l.length < fuel →
        (∀ k, resolveGo present n fuel l = some k ↔ WalkS (Keys present) n l k) ∧
          (resolveGo present n fuel l = none ↔ MissS (Keys present) n l)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, l, h => by
    simp only [resolveGo]
    by_cases hp : present (keyOf (l ++ nm :: n.toList.splitOn '/')) = true
    · simp only [hp, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
      constructor
      · intro k
        constructor
        · rintro rfl
          exact WalkS.here hp
        · intro hw
          cases hw with
          | here _ => rfl
          | up _ hn _ _ => exact absurd hp hn
      · intro hm
        cases hm with
        | top hn => exact hn hp
        | up _ hn _ _ => exact hn hp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hl : l = []
      · subst hl
        simp only [List.isEmpty_nil, ↓reduceIte, reduceCtorEq, false_iff, true_iff]
        constructor
        · intro k hw
          cases hw with
          | here h' => exact hp h'
          | up hne _ _ _ => exact hne rfl
        · exact MissS.top hp
      · have hle : l.isEmpty = false := by simpa using hl
        simp only [hle, Bool.false_eq_true, ↓reduceIte]
        have hlt : (parent present l).length < fuel := by
          have := parent_lt present hl
          omega
        obtain ⟨ih1, ih2⟩ := resolveGo_spec present n fuel (parent present l) hlt
        have hps := parent_spec present l
        constructor
        · intro k
          rw [ih1 k]
          constructor
          · intro hw
            exact WalkS.up hl hp hps hw
          · intro hw
            cases hw with
            | here h' => exact absurd h' hp
            | up _ _ hp' hw' =>
              rw [parentS_eq present _ _ hp'] at hw'
              exact hw'
        · rw [ih2]
          constructor
          · intro hm
            exact MissS.up hl hp hps hm
          · intro hm
            cases hm with
            | top _ => exact absurd rfl hl
            | up _ _ hp' hm' =>
              rw [parentS_eq present _ _ hp'] at hm'
              exact hm'

end FvdepAudit.Scan.Npm.Proof
