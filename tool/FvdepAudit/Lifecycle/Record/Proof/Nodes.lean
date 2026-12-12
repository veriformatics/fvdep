import FvdepAudit.Lifecycle.Proof.Nodes
import FvdepAudit.Lifecycle.Proof.Valid
import FvdepAudit.Lifecycle.Record.Spec

/-! The record's nodes against its schema data (contract U11 L2): the layout of a well-formed node
tree has no violation, a value with none is such a layout (the document: the feed's lemmas at the
path `document`), and such a layout is a J1-valid value. -/

namespace FvdepAudit.Lifecycle.Record.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle
open FvdepAudit.Doc.Spec FvdepAudit.Doc.Proof FvdepAudit.Lifecycle.Spec
  FvdepAudit.Lifecycle.Record.Spec
open FvdepAudit.Lifecycle.Proof (notice_layout_ok notice_of_ok feed_layout_at feed_of_at)
open FvdepAudit.Index.Proof (keys_of_mem digest_ok elems_ok_of elems_inv_of)
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

/-- `RecordSchemaExact`'s layout half: a well-formed node tree has no violation. -/
theorem record_layout_ok (r : Record) (h : RecordNodeWF r) :
    violations "" recordTy [] (recordLayout r) = [] := by
  rcases r with ⟨c, d, t, obs, s⟩
  obtain ⟨hd, ht, hobs, hs⟩ := h
  have e1 : violations "" (.scalar [.str] .commit) [.key "commit"] (.str (toString c)) = [] := by
    have hc : ruleHolds .commit (.str (toString c)) := ⟨c, rfl⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hc]
  have e2 : violations "" lifecycleTy [.key "document"] (feedLayout d) = [] :=
    feed_layout_at [.key "document"] d hd
  have e3 : violations "" (.scalar [.str] .utc) [.key "fetched"] (.str t) = [] := by
    have hu : ruleHolds .utc (.str t) := ⟨t, rfl, ht⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hu]
  have e4 :
    violations "" (.arr [.arr] noticeTy noticeTy .any) [.key "observed"]
        (.arr (obs.map noticeLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of noticeTy noticeLayout NoticeNodeWF (fun _ _ n hn => notice_layout_ok n hn) "" _ 0
          obs hobs]
  have hmv :
    memberViolations ""
        [("commit", .scalar [.str] .commit), ("document", lifecycleTy),
          ("fetched", .scalar [.str] .utc), ("observed", .arr [.arr] noticeTy noticeTy .any),
          ("source", .scalar [.str] .digest)]
        []
        [("commit", .str (toString c)), ("document", feedLayout d), ("fetched", .str t),
          ("observed", .arr (obs.map noticeLayout)), ("schema", .int 1), ("source", .str s)] =
      [] := by
    simp [memberViolations, List.lookup, e1, e2, e3, e4, digest_ok hs]
  simp only [violations, recordTy, resolveSpec, recordLayout, discSpec, List.lookup]
  simp [kindOf, unknownSpec, missingSpec, hmv]

/-- `RecordSchemaExact`'s hard half: a value with no violation is a well-formed node tree's
layout. -/
theorem record_of_ok {v : Value} (hk : keysAscend v = true) (h : violations "" recordTy [] v = []) :
    ∃ r, RecordNodeWF r ∧ v = recordLayout r := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := recordTy) rfl h
  obtain ⟨hsch, rfl, rfl⟩ := disc_ok_int hd
  obtain ⟨hasc, hkm⟩ := keysAscend_obj hk
  have hkeys :
    ms.map (·.1) = ["commit", "document", "fetched", "observed", "schema", "source"] := by
    refine obj_keys ?_ hunk hmiss _ (by decide) ?_ hasc
    · intro k hk'
      simp only [List.mem_singleton] at hk'
      subst hk'
      simp [hsch]
    · intro k
      simp only [List.map, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      constructor <;> intro hk' <;> rcases hk' with h' | h' | h' | h' | h' | h' <;> subst h' <;>
        simp
  clear hunk hmiss hd hasc
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain ⟨a5, r5, rfl, h5⟩ := map_fst_cons h4
  obtain ⟨a6, r6, rfl, h6⟩ := map_fst_cons h5
  obtain rfl : r6 = [] := List.map_eq_nil_iff.mp h6
  simp [List.lookup] at hsch
  subst hsch
  have k2 := keys_of_mem hkm (k := "document") (v := a2) (by simp)
  have k4 := keys_of_mem hkm (k := "observed") (v := a4) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4, g6⟩ := hmem
  have c1 := scalar_ok (t := .scalar [.str] .commit) rfl g1
  simp only [ruleHolds] at c1
  obtain ⟨c, rfl⟩ := c1
  obtain ⟨d, hd, rfl⟩ := feed_of_at k2 g2
  have c3 := scalar_ok (t := .scalar [.str] .utc) rfl g3
  simp only [ruleHolds] at c3
  obtain ⟨t, rfl, ht⟩ := c3
  obtain ⟨xs4, rfl, hel4, -⟩ := viol_arr (t := .arr [.arr] noticeTy noticeTy .any) rfl g4
  obtain ⟨obs, rfl, hobs⟩ :=
    elems_inv_of noticeTy noticeLayout NoticeNodeWF (fun _ _ v hk h => notice_of_ok hk h) _ _ 0 xs4
      (by simpa [keysAscend] using k4) hel4
  have c6 := scalar_ok (t := .scalar [.str] .digest) rfl g6
  simp only [ruleHolds] at c6
  obtain ⟨s, rfl, hs⟩ := c6
  exact ⟨⟨c, d, t, obs, s⟩, ⟨hd, ht, hobs, hs⟩, rfl⟩

/-! ## J1 validity -/

open FvdepAudit.Json.Spec in
theorem feed_depth (f : Feed) : depth (feedLayout f) ≤ 4 := by
  have h1 :=
    FvdepAudit.Index.Proof.depth_map noticeLayout 1 FvdepAudit.Lifecycle.Proof.notice_depth
      f.notices
  have h2 :=
    FvdepAudit.Index.Proof.depth_map opLayout 2 FvdepAudit.Lifecycle.Proof.op_depth f.operations
  have h3 :=
    FvdepAudit.Index.Proof.depth_map profileLayout 1 FvdepAudit.Lifecycle.Proof.profile_depth
      f.profiles
  have h4 :=
    FvdepAudit.Index.Proof.depth_map removedLayout 1 FvdepAudit.Lifecycle.Proof.removed_depth
      f.removed
  simp only [feedLayout, depth, depthMembers]
  omega

open FvdepAudit.Json.Spec in
/-- L2: a well-formed node tree's layout is a J1-valid value. -/
theorem record_valid_layout (r : Record) (h : RecordNodeWF r) :
    FvdepAudit.Json.Spec.Valid (recordLayout r) := by
  rcases r with ⟨c, d, t, obs, s⟩
  obtain ⟨hd, ht, hobs, hs⟩ := h
  have hv := FvdepAudit.Lifecycle.Proof.feed_valid_layout d hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [recordLayout, intsFit, intsFitMembers, hv.1,
      FvdepAudit.Index.Proof.ints_map noticeLayout FvdepAudit.Lifecycle.Proof.notice_ints,
      FvdepAudit.Json.Spec.maxInt]
  · simp +decide [recordLayout, FvdepAudit.Json.Spec.stringsFit,
      FvdepAudit.Json.Spec.stringsFitMembers, hv.2.1,
      FvdepAudit.Index.Proof.strings_map noticeLayout NoticeNodeWF
          FvdepAudit.Lifecycle.Proof.notice_fit obs hobs,
      commit_size, utc_size ht, digest_size hs]
  · have h1 := feed_depth d
    have h2 :=
      FvdepAudit.Index.Proof.depth_map noticeLayout 1 FvdepAudit.Lifecycle.Proof.notice_depth obs
    simp only [recordLayout, depth, depthMembers, FvdepAudit.Json.Spec.maxDepth]
    omega
  · simp [recordLayout, keysAscend, keysAscendMembers, hv.2.2.2,
      FvdepAudit.Index.Proof.keys_map noticeLayout FvdepAudit.Lifecycle.Proof.notice_keys]

end FvdepAudit.Lifecycle.Record.Proof
