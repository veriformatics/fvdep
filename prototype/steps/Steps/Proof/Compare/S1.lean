import Steps.Semver.Compare.S1
import Steps.Semver.Statement

namespace Steps.Proof.Compare.S1

open Steps.Semver Steps.Semver.Compare.S1
open Fvdep.Semver.Version.V1_0_0 (Ident Version)

/-- What the proof needs of a comparison of elements. -/
structure Agrees {α : Type} (c : α → α → Ordering) (Lower : α → α → Prop) : Prop where
  lt : ∀ x y, c x y = .lt ↔ Lower x y
  eq : ∀ x y, c x y = .eq ↔ x = y
  swap : ∀ x y, c x y = (c y x).swap

theorem before_cons {α : Type} (R : α → α → Prop) (x y : α) (p q : List α) :
    Before R (x :: p) (y :: q) ↔ R x y ∨ x = y ∧ Before R p q := by
  constructor
  · rintro ⟨same, restP, restQ, hp, hq, h⟩
    cases same with
    | nil =>
      simp only [List.nil_append] at hp hq
      subst hp hq
      exact .inl h
    | cons z same =>
      simp only [List.cons_append, List.cons.injEq] at hp hq
      exact .inr ⟨hp.1.trans hq.1.symm, same, restP, restQ, hp.2, hq.2, h⟩
  · rintro (h | ⟨rfl, same, restP, restQ, rfl, rfl, h⟩)
    · exact ⟨[], x :: p, y :: q, rfl, rfl, h⟩
    · exact ⟨x :: same, restP, restQ, rfl, rfl, h⟩

theorem before_nil {α : Type} (R : α → α → Prop) (p : List α) : ¬Before R p [] := by
  rintro ⟨same, restP, restQ, -, hq, h⟩
  have : restQ = [] := (List.append_eq_nil_iff.mp hq.symm).2
  subst this
  cases restP <;> exact h

theorem nil_before {α : Type} (R : α → α → Prop) (y : α) (q : List α) : Before R [] (y :: q) :=
  ⟨[], [], y :: q, rfl, rfl, trivial⟩

theorem then_lt (o p : Ordering) : o.then p = .lt ↔ o = .lt ∨ o = .eq ∧ p = .lt := by
  cases o <;> cases p <;> decide

theorem then_eq (o p : Ordering) : o.then p = .eq ↔ o = .eq ∧ p = .eq := by
  cases o <;> cases p <;> decide

theorem then_swap (o p : Ordering) : (o.then p).swap = o.swap.then p.swap := by
  cases o <;> cases p <;> rfl

theorem agrees_lists {α : Type} {c : α → α → Ordering} {R : α → α → Prop} (h : Agrees c R) :
    Agrees (lists c) (Before R) where
  lt p := by
    induction p with
    | nil => intro q; cases q <;> simp [lists, before_nil, nil_before]
    | cons x p ih =>
      intro q
      cases q with
      | nil => simp [lists, before_nil]
      | cons y q => rw [lists, then_lt, before_cons, h.lt, h.eq, ih]
  eq p := by
    induction p with
    | nil => intro q; cases q <;> simp [lists]
    | cons x p ih =>
      intro q
      cases q with
      | nil => simp [lists]
      | cons y q => rw [lists, then_eq, h.eq, ih, List.cons.injEq]
  swap p := by
    induction p with
    | nil => intro q; cases q <;> rfl
    | cons x p ih =>
      intro q
      cases q with
      | nil => rfl
      | cons y q => rw [lists, lists, then_swap, ← h.swap, ← ih]

theorem agrees_number : Agrees number (· < ·) where
  lt x y := by
    unfold number
    by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : x = y <;> simp [h1, h2]
  eq x y := by
    unfold number
    split
    · simp; omega
    · split <;> simp [*]
  swap x y := by
    unfold number
    rcases Nat.lt_trichotomy x y with h | h | h
    · simp [h, Nat.lt_asymm h, Nat.ne_of_gt h]
    · simp [h]
    · simp [h, Nat.lt_asymm h, Nat.ne_of_gt h]

theorem agrees_char : Agrees (fun x y : Char => number x.toNat y.toNat)
    (fun x y => x.toNat < y.toNat) where
  lt _ _ := agrees_number.lt _ _
  eq _ _ := (agrees_number.eq _ _).trans ⟨fun h => Char.toNat_inj.mp h, fun h => h ▸ rfl⟩
  swap _ _ := agrees_number.swap _ _

theorem agrees_ident : Agrees ident LowerIdent where
  lt x y := by
    cases x <;> cases y <;> simp only [ident, LowerIdent, reduceCtorEq]
    · exact agrees_number.lt _ _
    · exact (agrees_lists agrees_char).lt _ _
  eq x y := by
    cases x <;> cases y <;> simp only [ident, reduceCtorEq, Ident.num.injEq, Ident.alnum.injEq]
    · exact agrees_number.eq _ _
    · exact (agrees_lists agrees_char).eq _ _
  swap x y := by
    cases x <;> cases y <;> simp only [ident, Ordering.swap]
    · exact agrees_number.swap _ _
    · exact (agrees_lists agrees_char).swap _ _

theorem pre_lt (p q : List Ident) :
    pre p q = .lt ↔ p ≠ [] ∧ (q = [] ∨ Before LowerIdent p q) := by
  cases p <;> cases q <;> simp [pre, (agrees_lists agrees_ident).lt]

theorem pre_swap (p q : List Ident) : pre p q = (pre q p).swap := by
  cases p <;> cases q <;> first | rfl | exact (agrees_lists agrees_ident).swap _ _

theorem compare_eq (a b : Version) : Compare.S1.compare a b =
    (lists number [a.major, a.minor, a.patch] [b.major, b.minor, b.patch]).then
      (pre a.pre b.pre) := by
  simp only [Compare.S1.compare, lists]
  cases number a.major b.major <;> cases number a.minor b.minor <;>
    cases number a.patch b.patch <;> rfl

theorem compare_lt (a b : Version) : Compare.S1.compare a b = .lt ↔ Precedes a b := by
  rw [compare_eq, then_lt, (agrees_lists agrees_number).lt, (agrees_lists agrees_number).eq, pre_lt]
  rfl

theorem compare_swap (a b : Version) :
    Compare.S1.compare a b = (Compare.S1.compare b a).swap := by
  rw [compare_eq, compare_eq, then_swap, ← (agrees_lists agrees_number).swap, ← pre_swap]

theorem correct : CorrectCompare Compare.S1.compare := by
  intro a b
  refine ⟨compare_lt a b, ?_⟩
  rw [← compare_lt b a, compare_swap a b]
  cases Compare.S1.compare b a <;> simp

/-- A program is correct exactly when it always gives the result of step 1. -/
theorem only (f : Version → Version → Ordering) :
    CorrectCompare f ↔ f = Compare.S1.compare := by
  constructor
  · intro h
    funext a b
    have h1 := h a b
    have h2 := correct a b
    rw [← h2.1, ← h2.2] at h1
    cases e : f a b <;> cases e' : Compare.S1.compare a b <;> simp [e, e'] at h1 ⊢
  · rintro rfl
    exact correct

end Steps.Proof.Compare.S1
