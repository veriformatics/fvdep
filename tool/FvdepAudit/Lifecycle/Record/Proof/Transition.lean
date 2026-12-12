import FvdepAudit.Lifecycle.Record.Proof.Claims

/-! L4's transition (contract U11 L4 + L7): `mergeObserved` = the prior list, then each new notice
once (core's `eraseDups`), so the prior observed list is a prefix of the new one
(`observedMonotone`) and every notice of the fetched document is observed (`observedCovers`); over
a valid prior record, a well-formed document, a digest key + a UTC time the transition = the record
written apart with its canonical bytes, or the cap's refusal (`transitionExact`). -/

namespace FvdepAudit.Lifecycle.Record.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle
open FvdepAudit.Doc.Spec FvdepAudit.Lifecycle.Spec FvdepAudit.Lifecycle.Record.Spec

theorem merge_eq :
    ∀ (acc ns : List Notice),
      mergeObserved acc ns = acc ++ (ns.filter fun m => decide (m ∉ acc)).eraseDups
  | acc, [] => by simp [mergeObserved]
  | acc, n :: ns => by
    by_cases h : n ∈ acc
    · have e : mergeObserved acc (n :: ns) = mergeObserved acc ns := by simp [mergeObserved, h]
      rw [e, merge_eq acc ns, List.filter_cons_of_neg (by simpa using h)]
    · have e : mergeObserved acc (n :: ns) = mergeObserved (acc ++ [n]) ns := by
        simp [mergeObserved, h]
      have hf :
        (ns.filter fun m => decide (m ∉ acc ++ [n])) =
          ns.filter fun a => (!a == n) && decide (a ∉ acc) := by
        apply List.filter_congr
        intro a _
        by_cases ha : a = n
        · subst ha
          simp [h]
        · simp [ha]
      rw [e, merge_eq (acc ++ [n]) ns, List.filter_cons_of_pos (by simpa using h),
        List.eraseDups_cons, List.filter_filter, List.append_assoc, List.singleton_append, hf]

theorem nodup_eraseDups (l : List Notice) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  |
  a ::
      as =>
    have hlen : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups _⟩
    intro hm
    rw [List.mem_eraseDups, List.mem_filter] at hm
    simp at hm
termination_by l.length

/-- L4 `observedMonotone`: the prior observed notices (none: `[]`) are a prefix of the new
record's. -/
theorem observed_monotone (key : String) (prev : Option Record) (doc : Feed) (c : Commit)
    (t : String) : (prev.map (·.observed)).getD [] <+: (afterFetch key prev doc c t).observed := by
  simp only [afterFetch, merge_eq]
  exact List.prefix_append _ _

/-- L4 `observedCovers`: every notice of the fetched document is in the new record's observed
list. -/
theorem observed_covers (key : String) (prev : Option Record) (doc : Feed) (c : Commit)
    (t : String) : ∀ n ∈ doc.notices, n ∈ (afterFetch key prev doc c t).observed := by
  intro n hn
  simp only [afterFetch, merge_eq, List.mem_append, List.mem_eraseDups, List.mem_filter,
    decide_eq_true_eq]
  by_cases h : n ∈ (prev.map (·.observed)).getD []
  · exact .inl h
  · exact .inr ⟨hn, h⟩

theorem afterFetch_eq (key : String) (prev : Option Record) (doc : Feed) (c : Commit) (t : String) :
    afterFetch key prev doc c t = afterFetchS key prev doc c t := by
  simp only [afterFetch, afterFetchS, merge_eq]

/-- The record after a fetch is well formed for the store. -/
theorem afterFetch_wf (key : String) (prev : Option Record) (doc : Feed) (c : Commit) (t : String)
    (hp : ∀ p, prev = some p → RecordWF key p) (hd : LifecycleWF doc) (hk : DigestText key)
    (ht : UtcText t) : RecordWF key (afterFetchS key prev doc c t) := by
  have hacc :
    (∀ n ∈ (prev.map (·.observed)).getD [], NoticeNodeWF n ∧ NoticeAlone n) ∧
      ((prev.map (·.observed)).getD []).Nodup := by
    cases prev with
    | none => simp
    | some p =>
      obtain ⟨-, -, hobs, hnd, -, -, -⟩ := hp p rfl
      exact ⟨hobs, hnd⟩
  obtain ⟨hacc1, hacc2⟩ := hacc
  have hdoc : ∀ n ∈ doc.notices, NoticeNodeWF n ∧ NoticeAlone n := fun n hn =>
    ⟨hd.1.2.1 n hn, fun v hv => ((hd.2.1 n hn).2 v hv).1⟩
  refine ⟨hd, ht, ?_, ?_, ?_, hk, rfl⟩
  · intro n hn
    simp only [afterFetchS, List.mem_append, List.mem_eraseDups, List.mem_filter] at hn
    rcases hn with hn | ⟨hn, -⟩
    · exact hacc1 n hn
    · exact hdoc n hn
  · refine List.nodup_append.mpr ⟨hacc2, nodup_eraseDups _, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_eraseDups, List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2 ha
  · intro n hn
    simp only [afterFetchS, List.mem_append, List.mem_eraseDups, List.mem_filter, decide_eq_true_eq]
    by_cases h : n ∈ (prev.map (·.observed)).getD []
    · exact .inl h
    · exact .inr ⟨hn, h⟩

/-- L4 `transitionExact`: over a prior record well formed for the store (or none), a well-formed
document, a digest key + a UTC time, the transition = the record written apart (`afterFetchS`) with
its canonical bytes, or the cap's refusal when those bytes pass 4 MiB. -/
theorem transition_exact (key : String) (prev : Option Record) (doc : Feed) (c : Commit)
    (t : String) (hp : ∀ p, prev = some p → RecordWF key p) (hd : LifecycleWF doc)
    (hk : DigestText key) (ht : UtcText t) :
    transition key prev doc c t =
      if (recordBytes (afterFetchS key prev doc c t)).size ≤ 4194304 then
        .write (afterFetchS key prev doc c t) (recordBytes (afterFetchS key prev doc c t))
      else .overCap := by
  have hwf := afterFetch_wf key prev doc c t hp hd hk ht
  have henc :
    encodeRecord (afterFetchS key prev doc c t) =
      .ok (recordBytes (afterFetchS key prev doc c t)) :=
    (encode_record_iff _ _).mpr ⟨hwf, rfl⟩
  simp only [transition, afterFetch_eq, henc, recordCap]

end FvdepAudit.Lifecycle.Record.Proof
