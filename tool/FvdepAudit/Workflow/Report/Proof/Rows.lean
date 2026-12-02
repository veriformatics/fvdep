import FvdepAudit.Index.Proof.Claims
import FvdepAudit.Index.Statuses.Proof.Basic
import FvdepAudit.Workflow.Report.Spec

/-! R2's rows (contract `docs/contracts/U8-workflow.md` R2): over the decoded index's operations —
ascending by (id text, version) (U4 C6: `OpsAscend`, which `decodeIndex` guarantees) — `rows` =
`RowsS`: ids strictly ascending, every id present, each row = its id's operation that no operation
of its id exceeds, with that operation's counts. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Index
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Index.Spec (OpsAscend IndexWF)
open FvdepAudit.Doc.Spec (IdVersionBefore VersionBefore)
open FvdepAudit.Index.Statuses.Proof (str_lt_irrefl str_lt_trans)
open FvdepCore.Workflow.Report (latest rowOf)

theorem le_of_before {x y : EntryVersion} (h : VersionBefore x y) : x.le y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  unfold VersionBefore at h
  unfold EntryVersion.le
  simp only at *
  omega

theorem le_refl' (x : EntryVersion) : x.le x := (EntryVersion.le_total x x).elim id id

theorem before_ops {a b : Operation}
    (h :
      IdVersionBefore (toString a.id) (toString a.version) (toString b.id) (toString b.version)) :
    toString a.id < toString b.id ∨
      toString a.id = toString b.id ∧ VersionBefore a.version b.version := by
  unfold IdVersionBefore at h
  rw [EntryVersion.parse_toString, EntryVersion.parse_toString] at h
  exact h

/-- In an ascending list the head's id text is at most every member's. -/
theorem head_le :
    ∀ {a : Operation} {rest : List Operation},
      OpsAscend (a :: rest) →
        ∀ o ∈ a :: rest, toString a.id < toString o.id ∨ toString a.id = toString o.id
  | a, [], _, o, ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact .inr rfl
  | a, b :: rest, h, o, ho => by
    obtain ⟨hab, hrest⟩ := h
    rw [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact .inr rfl
    · have hb := head_le hrest o ho
      rcases before_ops hab with hlt | ⟨heq, _⟩
      · rcases hb with hb | hb
        · exact .inl (str_lt_trans hlt hb)
        · exact
            .inl
              (by
                rw [← hb]
                exact hlt)
      · rw [heq]
        exact hb

theorem latest_eq_same {a b : Operation} {rest : List Operation}
    (h : toString a.id = toString b.id) : latest (a :: b :: rest) = latest (b :: rest) := by
  simp [latest, h]

theorem latest_eq_new {a b : Operation} {rest : List Operation}
    (h : ¬toString a.id = toString b.id) : latest (a :: b :: rest) = a :: latest (b :: rest) := by
  simp [latest, h]

theorem latest_sub : ∀ (ops : List Operation), ∀ o ∈ latest ops, o ∈ ops
  | [], o, h => by simp [latest] at h
  | [a], o, h => by simpa [latest] using h
  | a :: b :: rest, o, h => by
    by_cases hab : toString a.id = toString b.id
    · rw [latest_eq_same hab] at h
      exact List.mem_cons_of_mem _ (latest_sub (b :: rest) o h)
    · rw [latest_eq_new hab, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (latest_sub (b :: rest) o h)

theorem latest_covers :
    ∀ (ops : List Operation), ∀ o ∈ ops, ∃ r ∈ latest ops, toString r.id = toString o.id
  | [], o, h => by simp at h
  | [a], o, h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact ⟨o, by simp [latest], rfl⟩
  | a :: b :: rest, o, h => by
    rw [List.mem_cons] at h
    by_cases hab : toString a.id = toString b.id
    · rw [latest_eq_same hab]
      rcases h with rfl | h
      · obtain ⟨r, hr, ht⟩ := latest_covers (b :: rest) b (by simp)
        exact ⟨r, hr, ht.trans hab.symm⟩
      · exact latest_covers (b :: rest) o h
    · rw [latest_eq_new hab]
      rcases h with rfl | h
      · exact ⟨o, by simp, rfl⟩
      · obtain ⟨r, hr, ht⟩ := latest_covers (b :: rest) o h
        exact ⟨r, List.mem_cons_of_mem _ hr, ht⟩

theorem lt_of_new {a b : Operation} {rest : List Operation} (h : OpsAscend (a :: b :: rest))
    (hab : ¬toString a.id = toString b.id) : toString a.id < toString b.id := by
  rcases before_ops h.1 with h1 | ⟨h1, _⟩
  · exact h1
  · exact absurd h1 hab

theorem latest_sorted :
    ∀ (ops : List Operation),
      OpsAscend ops → ((latest ops).map fun o => toString o.id).Pairwise (· < ·)
  | [], _ => by simp [latest]
  | [a], _ => by simp [latest]
  | a :: b :: rest, h => by
    have hrest : OpsAscend (b :: rest) := h.2
    by_cases hab : toString a.id = toString b.id
    · rw [latest_eq_same hab]
      exact latest_sorted (b :: rest) hrest
    · rw [latest_eq_new hab, List.map_cons, List.pairwise_cons]
      refine ⟨?_, latest_sorted (b :: rest) hrest⟩
      intro t ht
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
      have hlt := lt_of_new h hab
      rcases head_le hrest o (latest_sub _ o ho) with h2 | h2
      · exact str_lt_trans hlt h2
      · rw [← h2]
        exact hlt

theorem latest_max :
    ∀ (ops : List Operation),
      OpsAscend ops →
        ∀ o ∈ latest ops, ∀ o' ∈ ops, toString o'.id = toString o.id → o'.version.le o.version
  | [], _, o, ho, _, _, _ => by simp [latest] at ho
  | [a], _, o, ho, o', ho', _ => by
    simp only [latest, List.mem_cons, List.not_mem_nil, or_false] at ho ho'
    subst ho
    subst ho'
    exact le_refl' _
  | a :: b :: rest, h, o, ho, o', ho', ht => by
    have hrest : OpsAscend (b :: rest) := h.2
    by_cases hab : toString a.id = toString b.id
    · rw [latest_eq_same hab] at ho
      rw [List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · have hb : b.version.le o.version :=
          latest_max (b :: rest) hrest o ho b (by simp) (hab.symm.trans ht)
        have hv : VersionBefore o'.version b.version := by
          rcases before_ops h.1 with h1 | ⟨_, h1⟩
          · rw [hab] at h1
            exact absurd h1 (str_lt_irrefl _)
          · exact h1
        exact EntryVersion.le_trans _ _ _ (le_of_before hv) hb
      · exact latest_max (b :: rest) hrest o ho o' ho' ht
    · have hlt := lt_of_new h hab
      rw [latest_eq_new hab, List.mem_cons] at ho
      rw [List.mem_cons] at ho'
      rcases ho with rfl | ho
      · rcases ho' with rfl | ho'
        · exact le_refl' _
        · exfalso
          rcases head_le hrest o' ho' with h2 | h2
          · rw [ht] at h2
            exact str_lt_irrefl _ (str_lt_trans hlt h2)
          · rw [ht] at h2
            rw [h2] at hlt
            exact str_lt_irrefl _ hlt
      · rcases ho' with rfl | ho'
        · exfalso
          rcases head_le hrest o (latest_sub _ o ho) with h2 | h2
          · rw [← ht] at h2
            exact str_lt_irrefl _ (str_lt_trans hlt h2)
          · rw [← ht] at h2
            rw [h2] at hlt
            exact str_lt_irrefl _ hlt
        · exact latest_max (b :: rest) hrest o ho o' ho' ht

/-- R2's rows over an ascending operation list = `RowsS`. -/
theorem rows_ascend (ops : List Operation) (h : OpsAscend ops) :
    RowsS ops (FvdepCore.Workflow.Report.rows ops) := by
  unfold RowsS FvdepCore.Workflow.Report.rows
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    exact latest_sorted ops h
  · intro o ho
    obtain ⟨r, hr, ht⟩ := latest_covers ops o ho
    exact ⟨rowOf r, List.mem_map_of_mem hr, ht⟩
  · intro r hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
    refine ⟨o, latest_sub ops o ho, rfl, rfl, ?_, rfl, latest_max ops h o ho⟩
    rfl

/-- U8 R2 `listRows`: over the index `decodeIndex` returns, `rows` = R2 written apart (`RowsS`). -/
theorem rows_exact (b : ByteArray) (i : IndexFile) (h : FvdepCore.Index.decodeIndex b = .ok i) :
    RowsS i.operations (FvdepCore.Workflow.Report.rows i.operations) :=
  rows_ascend _ ((FvdepAudit.Index.Proof.index_bytes_ok b i).mp h).2.1.2.2.1

end FvdepAudit.Workflow.Report.Proof
