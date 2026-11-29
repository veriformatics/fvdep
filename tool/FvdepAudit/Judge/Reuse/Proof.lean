import FvdepAudit.Judge.Reuse.Spec
import FvdepCore.Judge.Reuse

/-! Proofs: K5's memo (contract `docs/contracts/U7-judge.md` Part B K5) — a lookup answers exactly
with the first recordable answer a command's run events gave under that very key. -/

namespace FvdepAudit.Judge.Proof

open FvdepCore.Judge FvdepAudit.Judge.Reuse.Spec

theorem lookup_append (m : Memo) (k k' : ReuseKey) (a : Answer) :
    Memo.lookup (m ++ [(k', a)]) k = (m.lookup k).or (if k' == k then some a else none) := by
  unfold Memo.lookup
  rw [List.find?_append]
  cases h : m.find? (·.1 == k) with
  | some x => simp
  | none =>
    by_cases hk : k' == k
    · simp [hk]
    · simp [hk]

theorem lookup_record (m : Memo) (k k' : ReuseKey) (a : Answer) :
    (m.record k' a).lookup k =
      (m.lookup k).or (if k' == k && recordable a.1 then some a else none) := by
  unfold Memo.record
  by_cases hr : recordable a.1 = true
  · cases hl : m.lookup k' with
    | none =>
      simp only [hr, Option.isNone_none, Bool.and_self, ↓reduceIte, Bool.and_true]
      exact lookup_append m k k' a
    | some
      b =>
      simp only [hr, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_true]
      by_cases hk : k' == k
      · have : k' = k := by simpa using hk
        subst this
        simp [hl]
      · simp [hk]
  · simp [hr]

theorem recordable_eq : recordable = recordableS := by
  funext r
  cases r with
  | infra _ _ => rfl
  | status s => cases s <;> rfl

/-- U7 part B K5 `reuseExact` (its eligibility = the spec's own `recordableS`). -/
theorem reuse_exact (es : List (ReuseKey × Answer)) (k : ReuseKey) :
    (Memo.ofEvents es).lookup k = (es.find? fun e => e.1 == k && recordableS e.2.1).map (·.2) := by
  rw [← recordable_eq]
  have h :
    ∀ (m : Memo) (es : List (ReuseKey × Answer)),
      (es.foldl (fun m e => m.record e.1 e.2) m).lookup k =
        (m.lookup k).or ((es.find? fun e => e.1 == k && recordable e.2.1).map (·.2)) := by
    intro m es
    induction es generalizing m with
    | nil => simp
    | cons e es ih =>
      simp only [List.foldl_cons, List.find?_cons]
      rw [ih, lookup_record, Option.or_assoc]
      by_cases hc : (e.1 == k && recordable e.2.1) = true
      · simp [hc]
      · simp [hc]
  simpa [Memo.ofEvents, Memo.lookup] using h [] es

/-- U7 part B K5 `recordStep`: the command's memo after one more run event = that event recorded
into the memo of the earlier ones (`kernelPhaseMemo` records each miss in turn ⇒ its memo =
`Memo.ofEvents` of its runs so far, the trace `reuseExact` judges). -/
theorem record_step (es : List (ReuseKey × Answer)) (e : ReuseKey × Answer) :
    Memo.ofEvents (es ++ [e]) = (Memo.ofEvents es).record e.1 e.2 := by
  simp [Memo.ofEvents, List.foldl_append]

end FvdepAudit.Judge.Proof
