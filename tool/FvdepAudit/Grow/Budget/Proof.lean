import FvdepAudit.Grow.Budget.Spec

/-! B1, B2, B4 + E1's backoff: the code = `FvdepAudit.Grow.Budget.Spec`. -/

namespace FvdepAudit.Grow.Budget.Proof

open FvdepCore.Grow FvdepAudit.Grow.Budget.Spec

theorem cost_eq (a : Attempt) : a.cost = (a.ended.map (·.charged)).getD a.reserved := by
  cases e : a.ended <;> simp [Attempt.cost, e]

theorem usedGo_eq (d acc : Nat) (as : List Attempt) : usedGo d acc as = acc + usedS d as := by
  induction as generalizing acc with
  | nil => simp [usedGo, usedS]
  | cons a as ih =>
    by_cases h : a.started / 86400 = d
    · have h' : day a.started = d := h
      simp only [usedGo, h', ↓reduceIte, ih, usedS, List.filter_cons, h, decide_true, List.map_cons,
        List.sum_cons, cost_eq]
      simp only [usedS] at ih
      omega
    · have h' : ¬day a.started = d := h
      simp only [usedGo, h', ↓reduceIte, ih, usedS, List.filter_cons, h, decide_false]
      simp

/-- B1: `usedOn` = used(d). -/
theorem used_eq (d : Nat) (as : List Attempt) : usedOn d as = usedS d as := by
  simp [usedOn, usedGo_eq]

theorem reservation_eq (c : Config) (now : Nat) : reservation c now = reservedS c now := rfl

/-- B2: `budgetCheck` = `budgetS`. -/
theorem budget_eq (c : Config) (as : List Attempt) (now : Nat) :
    budgetCheck c as now = budgetS c as now := by
  have hd : day now = now / 86400 := rfl
  simp only [budgetCheck, budgetS, reservation_eq, used_eq, hd]
  by_cases h0 : reservedS c now = 0
  · simp [h0]
  · by_cases h1 : usedS (now / 86400) as + reservedS c now ≤ c.daily
    · have h2 : ¬c.daily < usedS (now / 86400) as + reservedS c now := by omega
      simp [h0, h1, h2]
    · have h2 : c.daily < usedS (now / 86400) as + reservedS c now := by omega
      simp [h0, h1, h2]

theorem capDouble_eq (m : Nat) : ∀ (x j : Nat), capDouble m x j = min (x * 2 ^ j) m
  | x, 0 => by simp [capDouble]
  | x, j + 1 => by
    simp only [capDouble]
    split
    · rename_i h
      have : x ≤ x * 2 ^ (j + 1) := Nat.le_mul_of_pos_right x (Nat.two_pow_pos (j + 1))
      omega
    · rw [capDouble_eq m (2 * x) j, Nat.pow_succ]
      congr 1
      rw [Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm x 2]

/-- E1: the capped doubling = `min (backoff_hours · 2^(k − 1)) backoff_max_hours`. -/
theorem backoff_eq (c : Config) (k : Nat) : backoffHours c k = backoffS c k := by
  simp [backoffHours, backoffS, capDouble_eq]

end FvdepAudit.Grow.Budget.Proof
