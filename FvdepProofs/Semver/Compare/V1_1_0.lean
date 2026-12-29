import Fvdep.Semver.Compare.V1_1_0
import FvdepProofs.Semver.Compare.V1_0_0

/-! Obligations of `Fvdep.Semver.Compare.V1_1_0`, and its equality with 1.0.0. -/

namespace FvdepProofs.Semver.Compare.V1_1_0

open Fvdep.Semver.Version.V1_0_0 Fvdep.Semver.Compare.V1_1_0

/-- What the proof needs of a comparison of elements. -/
structure Agrees {α : Type} (c : α → α → Ordering) (Lower : α → α → Prop) : Prop where
  lt : ∀ x y, c x y = .lt ↔ Lower x y
  eq : ∀ x y, c x y = .eq ↔ x = y
  swap : ∀ x y, c x y = (c y x).swap

theorem agrees_ord {α : Type} [Ord α] [LT α] [Std.LawfulEqOrd α] [Std.OrientedOrd α]
    (h : ∀ x y : α, Ord.compare x y = .lt ↔ x < y) : Agrees (Ord.compare : α → α → Ordering) (· < ·)
    where
  lt := h
  eq _ _ := Std.LawfulEqOrd.compare_eq_iff_eq
  swap _ _ := Std.OrientedOrd.eq_swap

theorem agrees_nat : Agrees (Ord.compare : Nat → Nat → Ordering) (· < ·) :=
  agrees_ord fun _ _ => Nat.compare_eq_lt

theorem agrees_char : Agrees (Ord.compare : Char → Char → Ordering) (· < ·) :=
  agrees_ord fun x y => by
    simp only [Ord.compare, compareOfLessAndEq]
    split
    · simp [*]
    · split <;> simp [*]

theorem agrees_lists {α : Type} {c : α → α → Ordering} {R : α → α → Prop} (h : Agrees c R) :
    Agrees (List.compareLex c) (List.Lex R)
    where
  lt p := by
    induction p with
    | nil =>
      intro q; cases q <;> simp [List.compareLex_nil_nil, List.compareLex_nil_cons]
    | cons x p ih =>
      intro q
      cases q with
      | nil => simp [List.compareLex_cons_nil]
      | cons y q =>
        rw [List.compareLex_cons_cons, List.cons_lex_cons_iff, Ordering.then_eq_lt, h.lt, h.eq, ih]
  eq p := by
    induction p with
    | nil =>
      intro q; cases q <;> simp [List.compareLex_nil_nil, List.compareLex_nil_cons]
    | cons x p ih =>
      intro q
      cases q with
      | nil => simp [List.compareLex_cons_nil]
      | cons y q => rw [List.compareLex_cons_cons, Ordering.then_eq_eq, h.eq, ih, List.cons.injEq]
  swap p := by
    induction p with
    | nil =>
      intro q;
      cases q <;> simp [List.compareLex_nil_nil, List.compareLex_nil_cons, List.compareLex_cons_nil]
    | cons x p ih =>
      intro q
      cases q with
      | nil => simp [List.compareLex_nil_cons, List.compareLex_cons_nil]
      | cons y q =>
        rw [List.compareLex_cons_cons, List.compareLex_cons_cons, Ordering.swap_then, ← h.swap, ←
          ih]

theorem agrees_ident : Agrees ident LowerIdent where
  lt x y := by
    cases x <;> cases y <;> simp only [ident, LowerIdent, reduceCtorEq]
    · exact agrees_nat.lt _ _
    · exact (agrees_lists agrees_char).lt _ _
  eq x y := by
    cases x <;> cases y <;> simp only [ident, reduceCtorEq, Ident.num.injEq, Ident.alnum.injEq]
    · exact agrees_nat.eq _ _
    · exact (agrees_lists agrees_char).eq _ _
  swap x y := by
    cases x <;> cases y <;> simp only [ident, Ordering.swap]
    · exact agrees_nat.swap _ _
    · exact (agrees_lists agrees_char).swap _ _

theorem pre_lt (p q : List Ident) :
    pre p q = .lt ↔ p ≠ [] ∧ (q = [] ∨ List.Lex LowerIdent p q) := by
  cases p <;> cases q <;> simp [pre, (agrees_lists agrees_ident).lt]

theorem pre_swap (p q : List Ident) : pre p q = (pre q p).swap := by
  cases p <;> cases q <;>
    first
    | rfl
    | exact (agrees_lists agrees_ident).swap _ _

theorem compare_lt (a b : Version) : compare a b = .lt ↔ Precedes a b := by
  rw [Fvdep.Semver.Compare.V1_1_0.compare, Ordering.then_eq_lt, pre_lt]
  exact
    or_congr ((agrees_lists agrees_nat).lt _ _)
      (and_congr ((agrees_lists agrees_nat).eq _ _) Iff.rfl)

theorem compare_swap (a b : Version) : compare a b = (compare b a).swap := by
  rw [Fvdep.Semver.Compare.V1_1_0.compare, Fvdep.Semver.Compare.V1_1_0.compare, Ordering.swap_then,
    ← pre_swap]
  exact congrArg (Ordering.then · _) ((agrees_lists agrees_nat).swap _ _)

theorem correct : Correct compare := by
  intro a b
  refine ⟨compare_lt a b, ?_⟩
  rw [← compare_lt b a, compare_swap a b]
  cases compare b a <;> simp

theorem oneResult : Fvdep.Semver.Compare.V1_1_0.oneResult := by
  intro f
  constructor
  · intro h
    funext a b
    have h1 := h a b
    have h2 := correct a b
    rw [← h2.1, ← h2.2] at h1
    cases e : f a b <;> cases e' : compare a b <;> simp [e, e'] at h1 ⊢
  · rintro rfl
    exact correct

/-- The 1.0.0 program is the same function. -/
theorem same : compare = Fvdep.Semver.Compare.V1_0_0.compare := by
  have char (x y : Char) : Ord.compare x y = Fvdep.Semver.Compare.V1_0_0.nat x.toNat y.toNat := by
    have less : x < y ↔ x.toNat < y.toNat := UInt32.lt_iff_toNat_lt
    simp only [Ord.compare, compareOfLessAndEq, Fvdep.Semver.Compare.V1_0_0.nat, less,
      Char.toNat_inj]
  have chars : ∀ p q : List Char, Ord.compare p q = Fvdep.Semver.Compare.V1_0_0.chars p q := by
    intro p
    induction p with
    | nil =>
      intro q; cases q <;> rfl
    | cons x p ih =>
      intro q
      cases q with
      | nil => rfl
      | cons y q =>
        show List.compareLex Ord.compare (x :: p) (y :: q) = _
        rw [List.compareLex_cons_cons, Fvdep.Semver.Compare.V1_0_0.chars, ← ih q, char]
        rfl
  have nat (x y : Nat) : Ord.compare x y = Fvdep.Semver.Compare.V1_0_0.nat x y := rfl
  have ids (x y : Ident) : ident x y = Fvdep.Semver.Compare.V1_0_0.ident x y := by
    cases x <;> cases y <;>
      first
      | rfl
      | exact chars _ _
  have lists :
    ∀ p q : List Ident, List.compareLex ident p q = Fvdep.Semver.Compare.V1_0_0.idents p q := by
    intro p
    induction p with
    | nil =>
      intro q; cases q <;> rfl
    | cons x p ih =>
      intro q
      cases q with
      | nil => rfl
      | cons y q => rw [List.compareLex_cons_cons, Fvdep.Semver.Compare.V1_0_0.idents, ← ih q, ids]
  funext a b
  have tail : pre a.pre b.pre = Fvdep.Semver.Compare.V1_0_0.pre a.pre b.pre := by
    cases a.pre <;> cases b.pre <;>
      first
      | rfl
      | exact lists _ _
  rw [Fvdep.Semver.Compare.V1_1_0.compare, Fvdep.Semver.Compare.V1_0_0.compare, tail]
  show (List.compareLex Ord.compare _ _).then _ = _
  simp only [List.compareLex_cons_cons, List.compareLex_nil_nil, nat, Ordering.then_assoc,
    Ordering.eq_then]

end FvdepProofs.Semver.Compare.V1_1_0
