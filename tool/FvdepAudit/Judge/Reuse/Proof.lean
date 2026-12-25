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

/-! ## K5b: one kept file answers one key -/

open FvdepCore.Evidence FvdepCore.Sandbox

theorem num_inj {a b : Nat} (h : num a = num b) : a = b :=
  FvdepCore.Ids.decimal_inj (String.ofList_injective h)

theorem opt_inj : ∀ {o o' : Option Nat}, o.toList.map num = o'.toList.map num → o = o'
  | none, none, _ => rfl
  | none, some _, h => by simp at h
  | some _, none, h => by simp at h
  | some a, some b, h => by
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rw [num_inj h]

theorem pairs_inj {β : Type} {f : β → String} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {xs ys : List (String × β)},
      (xs.flatMap fun p => [p.1, f p.2]) = (ys.flatMap fun p => [p.1, f p.2]) → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, x) :: xs, (b, y) :: ys, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, hx, h⟩ := h
    rw [hf x y hx, pairs_inj hf h]

theorem path_inj (a b : Mount) (h : a.path = b.path) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact absurd h (by decide)

theorem kernelBin_inj (a b : Kernel) (h : kernelBin a = kernelBin b) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact absurd h (by decide)

theorem tables_inj {k k' : ReuseKey} (h : k.tables = k'.tables) : k = k' := by
  obtain ⟨⟨pr, f, p, ⟨ro, env, wb, tb, argv⟩, ⟨d, w, t, dg, fr, fb, eb⟩, c, i⟩, kn, e⟩ := k
  obtain
    ⟨⟨pr', f', p', ⟨ro', env', wb', tb', argv'⟩, ⟨d', w', t', dg', fr', fb', eb'⟩, c', i'⟩, kn',
      e'⟩ :=
    k'
  simp only [ReuseKey.tables, List.cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hk, rfl, h1, h2, h3, h4, h5, h6, h7⟩, hf, he, hr, hv, rfl⟩ := h
  obtain rfl := kernelBin_inj _ _ hk
  obtain rfl := num_inj h1
  obtain rfl := num_inj h2
  obtain rfl := num_inj h3
  obtain rfl := num_inj h4
  obtain rfl := num_inj h5
  obtain rfl := num_inj h6
  obtain rfl := num_inj h7
  obtain rfl := opt_inj hf
  obtain rfl := opt_inj he
  obtain rfl := pairs_inj path_inj hr
  obtain rfl := pairs_inj (f := id) (fun _ _ h => h) hv
  rfl

theorem keptRead_some {k : ReuseKey} {b : ByteArray} {o : FvaRecheck.Observation}
    (h : keptRead k b = some o) :
    ∃ t a key c out,
      FvdepCore.Hash.unframe b = some (t, [(a, key), (c, out)]) ∧
        tablesOf key = some k.tables ∧ o = keptAccept out ∧ k.judge o = .status .accept := by
  unfold keptRead at h
  split at h
  · rename_i t a key c out hu
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨t, a, key, c, out, hu, hc.2.2.2.2.1, rfl, hc.2.2.2.2.2⟩
    · cases h
  · cases h

/-- U7 part B K5b `keptLocal`. -/
theorem kept_local (k k' : ReuseKey) (b : ByteArray) (o o' : FvaRecheck.Observation)
    (h : keptRead k b = some o) (h' : keptRead k' b = some o') : k = k' := by
  obtain ⟨t, a, key, c, out, hu, hk, _, _⟩ := keptRead_some h
  obtain ⟨t', a', key', c', out', hu', hk', _, _⟩ := keptRead_some h'
  rw [hu] at hu'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hu'
  obtain ⟨_, ⟨_, rfl⟩, _⟩ := hu'
  rw [hk] at hk'
  exact tables_inj (Option.some.inj hk')

/-- U7 part B K5b `keptAccepts`. -/
theorem kept_accepts (k : ReuseKey) (b : ByteArray) (o : FvaRecheck.Observation)
    (h : keptRead k b = some o) :
    kernelStatus k.kernel k.invocation.limits.deadline o = .status .accept := by
  obtain ⟨_, _, _, _, _, _, _, _, hj⟩ := keptRead_some h
  exact hj

/-- U7 part B K5b `keptWritten`. -/
theorem kept_written (k : ReuseKey) (o : FvaRecheck.Observation) (b : ByteArray)
    (h : keptWrite k o = some b) :
    kernelStatus k.kernel k.invocation.limits.deadline o = .status .accept ∧
      ∃ o', keptRead k b = some o' := by
  unfold keptWrite at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hc.1, Option.isSome_iff_exists.mp hc.2⟩
  · cases h

end FvdepAudit.Judge.Proof
