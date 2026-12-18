import FvdepAudit.Grow.Ranking.Spec
import FvdepAudit.Grow.State.Proof.Claims

/-! S6 `rankings/<sha256>.json` (contract `docs/contracts/U13-growth.md` S6, N2 `GrowCodecClaims`):
the relations (shipped lists = the spec's; empty ⇔ `SnapshotWF`), the nodes against `rankingTy`,
extraction, J1 validity, the document + byte claims, the typed read. -/

namespace FvdepAudit.Grow.Ranking.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Grow FvdepAudit.Doc.Spec
  FvdepAudit.Doc.Proof FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
  FvdepAudit.Grow.Ranking.Spec
open FvdepAudit.Grow.State.Proof (clause_eq clauseS_nil dups_empty dupsS_nil leaf_ok time_ok time_of
  natAt_int jmax if_obj if_arr if_str if_int if_mem_cons if_mem_nil ints_on name_size text_size)
open FvdepCore.Index (IndexError dropFinalLF arrAt)
open FvdepAudit.Index.Spec (withoutFinalLF)
open FvdepAudit.Index.Proof (first_none_iff dropFinalLF_eq dropFinalLF_push keys_of_mem elems_ok_of
  elems_inv_of)
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

/-! ## Relations -/

theorem entryBefore_iff (a b : Entry) : entryBefore a b = true ↔ BeforeS a b := by
  simp [entryBefore, BeforeS]

theorem misorders_eq :
    ∀ (i : Nat) (prev : Option Entry) (es : List Entry), misorders i prev es = misordersS i prev es
  | _, _, [] => rfl
  | i, prev, e :: es => by
    simp only [misorders, misordersS]
    have hc : (prev.all fun p => entryBefore p e) = true ↔ ∀ p, prev = some p → BeforeS p e := by
      cases prev <;> simp [entryBefore_iff]
    rw [clause_eq hc, misorders_eq (i + 1) (some e) es]
    rfl

theorem sixDays_eq (a b : String) : FvdepCore.Grow.Text.sixDays a b = true ↔ SixDaysS a b :=
  FvdepAudit.Grow.Text.Proof.sixDays_iff a b

theorem snapshotViolations_eq (s : Snapshot) : snapshotViolations s = snapshotViolationsS s := by
  simp only [snapshotViolations, snapshotViolationsS]
  have h1 :
    (decide (1 ≤ s.entries.length) && decide (s.entries.length ≤ 10000)) = true ↔
      1 ≤ s.entries.length ∧ s.entries.length ≤ 10000 := by
    simp
  rw [clause_eq h1, clause_eq (sixDays_eq _ _), misorders_eq, dups_empty]

theorem chain_cons (e : Entry) (es : List Entry) :
    ChainS (e :: es) ↔ (∀ x, es.head? = some x → BeforeS e x) ∧ ChainS es := by
  cases es with
  | nil => simp [ChainS]
  | cons x rest =>
    simp only [ChainS, List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => hy ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1 x rfl, h2⟩

theorem misordersS_nil :
    ∀ (i : Nat) (prev : Option Entry) (es : List Entry),
      misordersS i prev es = [] ↔
        (∀ p, prev = some p → ∀ x, es.head? = some x → BeforeS p x) ∧ ChainS es
  | _, _, [] => by simp [misordersS, ChainS]
  | i, prev, e :: es => by
    simp only [misordersS, List.append_eq_nil_iff, clauseS_nil, misordersS_nil (i + 1) (some e) es,
      chain_cons, List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun p hp x hx => hx ▸ h1 p hp, fun x hx => h2 e rfl x hx, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun p hp => h1 p hp e rfl, fun p hp x hx => hp ▸ h2 x hx, h3⟩

/-- S6: a snapshot is well formed exactly when its nodes are + its spec violation list is empty. -/
theorem snapshotWF_iff (s : Snapshot) :
    SnapshotWF s ↔ SnapshotNodeWF s ∧ snapshotViolationsS s = [] := by
  simp only [SnapshotWF, snapshotViolationsS, List.append_eq_nil_iff, clauseS_nil, misordersS_nil,
    dupsS_nil, reduceCtorEq, false_implies, implies_true, true_and, List.not_mem_nil,
    not_false_eq_true, and_true, and_assoc]

/-! ## Nodes -/

theorem entry_ok (tag : String) (p : List PathSeg) (e : Entry) (h : EntryNodeWF e) :
    violations tag entryTy p (entryLayout e) = [] := by
  obtain ⟨hd, hp⟩ := h
  have e1 :
    violations tag (.scalar [.int] (.range 0 FvdepCore.Json.maxInt)) (p ++ [.key "downloads"])
        (.int e.downloads) =
      [] :=
    leaf_ok (by simp [kindOf])
      ⟨e.downloads, rfl, Nat.zero_le _, by
        rw [maxInt_eq]; exact hd⟩
  have e2 : violations tag (.scalar [.str] .growPkg) (p ++ [.key "pkg"]) (.str e.pkg) = [] :=
    leaf_ok (by simp [kindOf]) ⟨e.pkg, rfl, hp⟩
  simp only [violations, entryTy, resolveSpec, entryLayout, discSpec]
  simp [unknownSpec, missingSpec, memberViolations, List.lookup, e1, e2]

theorem entry_of {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag entryTy p v = []) : ∃ e, EntryNodeWF e ∧ v = entryLayout e := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := entryTy) rfl h
  simp only [discSpec, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨hasc, -⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["downloads", "pkg"] := by
    refine obj_keys (by simp) hunk hmiss _ (by decide) ?_ hasc
    intro k
    simp
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain rfl : r2 = [] := List.map_eq_nil_iff.mp h2
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2⟩ := hmem
  obtain ⟨d, rfl, -, hd⟩ := scalar_ok (t := .scalar [.int] (.range 0 FvdepCore.Json.maxInt)) rfl g1
  obtain ⟨n, rfl, hn⟩ := scalar_ok (t := .scalar [.str] .growPkg) rfl g2
  rw [maxInt_eq] at hd
  exact ⟨⟨d, n⟩, ⟨hd, hn⟩, rfl⟩

theorem period_ok (tag : String) (a b : String) (ha : DateText a) (hb : DateText b) :
    violations tag periodTy [.key "period"] (.obj [("end", .str a), ("start", .str b)]) = [] := by
  have e1 : violations tag (.scalar [.str] .date) [.key "period", .key "end"] (.str a) = [] :=
    leaf_ok (by simp [kindOf]) ⟨a, rfl, ha⟩
  have e2 : violations tag (.scalar [.str] .date) [.key "period", .key "start"] (.str b) = [] :=
    leaf_ok (by simp [kindOf]) ⟨b, rfl, hb⟩
  simp only [violations, periodTy, resolveSpec, discSpec]
  simp [unknownSpec, missingSpec, memberViolations, List.lookup, e1, e2]

theorem period_of {tag : String} {v : Value} (hk : keysAscend v = true)
    (h : violations tag periodTy [.key "period"] v = []) :
    ∃ a b, DateText a ∧ DateText b ∧ v = .obj [("end", .str a), ("start", .str b)] := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := periodTy) rfl h
  simp only [discSpec, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨hasc, -⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["end", "start"] := by
    refine obj_keys (by simp) hunk hmiss _ (by decide) ?_ hasc
    intro k
    simp
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain rfl : r2 = [] := List.map_eq_nil_iff.mp h2
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2⟩ := hmem
  obtain ⟨a, rfl, ha⟩ := scalar_ok (t := .scalar [.str] .date) rfl g1
  obtain ⟨b, rfl, hb⟩ := scalar_ok (t := .scalar [.str] .date) rfl g2
  exact ⟨a, b, ha, hb, rfl⟩

theorem snapshot_layout_ok (s : Snapshot) (h : SnapshotNodeWF s) :
    violations "" rankingTy [] (snapshotLayout s) = [] := by
  obtain ⟨hes, hf, he, hs, hsrc⟩ := h
  have e1 :
    violations "" (.arr [.arr] entryTy entryTy .any) [.key "entries"]
        (.arr (s.entries.map entryLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of entryTy entryLayout EntryNodeWF (fun _ _ e he => entry_ok _ _ e he) "" _ 0
          s.entries hes]
  have e4 : violations "" (.scalar [.str] .label) [.key "source"] (.str s.source) = [] :=
    leaf_ok (by simp [kindOf]) ⟨s.source, rfl, hsrc⟩
  simp only [violations, rankingTy, resolveSpec, snapshotLayout, discSpec, List.lookup]
  simp [kindOf, unknownSpec, missingSpec, memberViolations, List.lookup, e1, time_ok hf,
    period_ok "" _ _ he hs, e4]

theorem snapshot_of_ok {v : Value} (hk : keysAscend v = true)
    (h : violations "" rankingTy [] v = []) : ∃ s, SnapshotNodeWF s ∧ v = snapshotLayout s := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := rankingTy) rfl h
  obtain ⟨hsch, rfl, rfl⟩ := disc_ok_int hd
  obtain ⟨hasc, hkm⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["entries", "fetched", "period", "schema", "source"] := by
    refine obj_keys ?_ hunk hmiss _ (by decide) ?_ hasc
    · intro k hk'
      simp only [List.mem_singleton] at hk'
      subst hk'
      simp [hsch]
    · intro k
      simp only [List.map, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      constructor <;> intro hk' <;> rcases hk' with h' | h' | h' | h' | h' <;> subst h' <;> simp
  clear hunk hmiss hasc
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain ⟨a5, r5, rfl, h5⟩ := map_fst_cons h4
  obtain rfl : r5 = [] := List.map_eq_nil_iff.mp h5
  simp [List.lookup] at hsch
  subst hsch
  have k1 := keys_of_mem hkm (k := "entries") (v := a1) (by simp)
  have k3 := keys_of_mem hkm (k := "period") (v := a3) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g5⟩ := hmem
  obtain ⟨xs1, rfl, hel1, -⟩ := viol_arr (t := .arr [.arr] entryTy entryTy .any) rfl g1
  obtain ⟨entries, rfl, hes⟩ :=
    elems_inv_of entryTy entryLayout EntryNodeWF (fun _ _ _ hk h => entry_of hk h) _ _ 0 xs1
      (by simpa [keysAscend] using k1) hel1
  obtain ⟨fetched, rfl, hf⟩ := time_of g2
  obtain ⟨pe, ps, hpe, hps, rfl⟩ := period_of k3 g3
  obtain ⟨src, rfl, hsrc⟩ := scalar_ok (t := .scalar [.str] .label) rfl g5
  exact ⟨⟨entries, fetched, pe, ps, src⟩, ⟨hes, hf, hpe, hps, hsrc⟩, rfl⟩

/-! ## The JSON = the layout; extraction; keys; J1 validity -/

theorem snapshot_encode (s : Snapshot) : s.toJson = snapshotLayout s := by
  have : Entry.toJson = entryLayout := by
    funext e
    rfl
  simp only [Snapshot.toJson, snapshotLayout, this]

theorem snapshot_extract (s : Snapshot) : snapshotOfValue (snapshotLayout s) = s := by
  rcases s with ⟨entries, fetched, pe, ps, src⟩
  have he : (entries.map entryLayout).map entryOfValue = entries := by
    simp [List.map_map, Function.comp_def, entryOfValue, entryLayout, membersOf, member?, textOf,
      natAt]
  simp [snapshotOfValue, snapshotLayout, membersOf, member?, textOf, natAt, arrAt, he]

theorem snapshot_layout_injective {s s' : Snapshot} (h : snapshotLayout s = snapshotLayout s') :
    s = s' := by rw [← snapshot_extract s, h, snapshot_extract s']

theorem entry_keys (e : Entry) : keysAscend (entryLayout e) = true := by
  simp [entryLayout, keysAscend, keysAscendMembers]

theorem snapshot_keys (s : Snapshot) : keysAscend (snapshotLayout s) = true := by
  simp [snapshotLayout, keysAscend, keysAscendMembers,
    FvdepAudit.Index.Proof.keys_map entryLayout entry_keys]

theorem snapshot_valid_layout (s : Snapshot) (h : SnapshotNodeWF s) :
    FvdepAudit.Json.Spec.Valid (snapshotLayout s) := by
  obtain ⟨hes, hf, he, hs, hsrc⟩ := h
  have hei : ∀ e, EntryNodeWF e → FvdepAudit.Json.Spec.intsFit (entryLayout e) = true := by
    intro e h
    simp only [entryLayout, if_obj, if_mem_cons, if_mem_nil, if_int h.1, if_str, Bool.and_self]
  have hf' : s.fetched ≤ 253402300799 := hf
  have h1 : FvdepAudit.Json.Spec.intsFit (.int 1) = true := by decide
  have hpo :
    FvdepAudit.Json.Spec.intsFit (.obj [("end", .str s.periodEnd), ("start", .str s.periodStart)]) =
      true :=
    rfl
  refine ⟨?_, ?_, ?_, snapshot_keys s⟩
  · simp only [snapshotLayout, if_obj, if_arr, if_mem_cons, if_mem_nil, if_str, hpo, h1,
      ints_on entryLayout EntryNodeWF hei s.entries hes,
      if_int (show s.fetched ≤ 9007199254740991 by omega), Bool.and_self]
  · have hds : ∀ x, DateText x → x.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
      intro x hx
      obtain ⟨y, m, d, y1, y2, y3, y4, m1, m2, d1, d2, hl, -⟩ := hx
      have hlen : x.length = 10 := by
        rw [← String.length_toList, hl]
        rfl
      have := size_le_length x
      simp only [FvdepAudit.Json.Spec.maxStringBytes]
      omega
    have hse : ∀ e, EntryNodeWF e → FvdepAudit.Json.Spec.stringsFit (entryLayout e) = true := by
      intro e h
      have hp : e.pkg.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
        have := h.2.1
        simp only [FvdepAudit.Json.Spec.maxStringBytes]
        omega
      simp +decide [entryLayout, FvdepAudit.Json.Spec.stringsFit,
        FvdepAudit.Json.Spec.stringsFitMembers, hp]
    have hl := FvdepAudit.Index.Proof.strings_map entryLayout EntryNodeWF hse s.entries hes
    simp +decide [snapshotLayout, FvdepAudit.Json.Spec.stringsFit,
      FvdepAudit.Json.Spec.stringsFitMembers, hl, hds _ he, hds _ hs, text_size hsrc]
  · have hed : ∀ e, FvdepAudit.Json.Spec.depth (entryLayout e) ≤ 1 := by
      intro e
      simp [entryLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers]
    have hl := FvdepAudit.Index.Proof.depth_map entryLayout 1 hed s.entries
    simp only [snapshotLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers,
      FvdepAudit.Json.Spec.maxDepth]
    omega

/-! ## The document claims (S6) -/

theorem snapshotRel_eq (s : Snapshot) : snapshotRel s = (snapshotViolationsS s).head? := by
  rw [snapshotRel, snapshotViolations_eq]

theorem snapshot_schema_exact (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) :
    firstViolation rankingTy v = none ↔ ∃ s, SnapshotNodeWF s ∧ v = snapshotLayout s := by
  rw [first_none_iff]
  constructor
  · exact snapshot_of_ok hv.2.2.2
  · rintro ⟨s, hs, rfl⟩
    exact snapshot_layout_ok s hs

theorem snapshot_ok (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (s : Snapshot) :
    Snapshot.ofJson v = .ok s ↔ SnapshotWF s ∧ v = snapshotLayout s := by
  unfold Snapshot.ofJson
  rw [walk_eq]
  cases hvi : violations "" rankingTy [] v with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    rintro hwf rfl
    rw [snapshot_layout_ok s ((snapshotWF_iff s).mp hwf).1] at hvi
    exact absurd hvi (by simp)
  | nil =>
    obtain ⟨s0, hs0, rfl⟩ := snapshot_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, snapshot_extract, snapshotRel_eq]
    cases hr : (snapshotViolationsS s0).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf he
      obtain rfl := snapshot_layout_injective he
      rw [((snapshotWF_iff _).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : snapshotViolationsS s0 = [] := List.head?_eq_none_iff.mp hr
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨(snapshotWF_iff s0).mpr ⟨hs0, hnil⟩, rfl⟩
      · rintro ⟨-, he⟩
        exact snapshot_layout_injective he

theorem snapshot_error (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (e : DocError) :
    Snapshot.ofJson v = .error e ↔
      firstViolation rankingTy v = some e ∨
        ∃ s,
          SnapshotNodeWF s ∧
            firstViolation rankingTy v = none ∧
            v = snapshotLayout s ∧ (snapshotViolationsS s).head? = some e := by
  unfold Snapshot.ofJson firstViolation
  rw [walk_eq]
  cases hvi : violations "" rankingTy [] v with
  | cons e' es =>
    simp only [List.head?_cons, Except.error.injEq, Option.some.injEq, reduceCtorEq, false_and,
      and_false, exists_false, or_false]
  | nil =>
    obtain ⟨s0, hs0, rfl⟩ := snapshot_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, snapshot_extract, snapshotRel_eq, reduceCtorEq, false_or, true_and]
    constructor
    · intro h
      refine ⟨s0, hs0, rfl, ?_⟩
      cases hr : (snapshotViolationsS s0).head? with
      | none => simp [hr] at h
      | some e' =>
        simp only [hr, Except.error.injEq] at h
        rw [h]
    · rintro ⟨s, -, he, hrv⟩
      obtain rfl := snapshot_layout_injective he
      simp [hrv]

theorem snapshot_valid (s : Snapshot) (h : SnapshotWF s) : FvdepAudit.Json.Spec.Valid s.toJson := by
  rw [snapshot_encode]
  exact snapshot_valid_layout s ((snapshotWF_iff s).mp h).1

set_option maxRecDepth 8192 in
theorem snapshot_kinds : kindTable "" [] rankingTy = snapshotKinds := by rfl

theorem encode_snapshot_iff (s : Snapshot) (b : ByteArray) :
    encodeSnapshot s = .ok b ↔ SnapshotWF s ∧ b = snapshotBytes s := by
  unfold encodeSnapshot snapshotBytes
  rw [snapshot_encode, walk_eq, snapshotRel_eq]
  cases hw : violations "" rankingTy [] (snapshotLayout s) with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    intro hwf
    rw [snapshot_layout_ok s ((snapshotWF_iff s).mp hwf).1] at hw
    exact absurd hw (by simp)
  | nil =>
    simp only [List.head?_nil]
    cases hr : (snapshotViolationsS s).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf
      rw [((snapshotWF_iff s).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : snapshotViolationsS s = [] := List.head?_eq_none_iff.mp hr
      obtain ⟨s', hs', he⟩ := snapshot_of_ok (snapshot_keys s) hw
      obtain rfl := snapshot_layout_injective he
      have hwf : SnapshotWF s := (snapshotWF_iff s).mpr ⟨hs', hnil⟩
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨hwf, rfl⟩
      · rintro ⟨-, rfl⟩
        rfl

theorem encode_snapshot_error (s : Snapshot) (e : DocError) :
    encodeSnapshot s = .error e ↔
      firstViolation rankingTy (snapshotLayout s) = some e ∨
        firstViolation rankingTy (snapshotLayout s) = none ∧
          (snapshotViolationsS s).head? = some e := by
  unfold encodeSnapshot firstViolation
  rw [snapshot_encode, walk_eq, snapshotRel_eq]
  cases (violations "" rankingTy [] (snapshotLayout s)).head? with
  | some e' => simp
  | none => cases (snapshotViolationsS s).head? <;> simp

theorem snapshot_bytes_encode (s : Snapshot) (h : SnapshotWF s) :
    decodeSnapshot (snapshotBytes s) = .ok s := by
  have hv := snapshot_valid_layout s ((snapshotWF_iff s).mp h).1
  unfold decodeSnapshot snapshotBytes
  rw [dropFinalLF_push, FvdepAudit.Json.Proof.print_decode _ hv]
  simp only
  rw [(snapshot_ok _ hv s).mpr ⟨h, rfl⟩]

theorem snapshot_bytes_ok (b : ByteArray) (s : Snapshot) :
    decodeSnapshot b = .ok s ↔
      decode (withoutFinalLF b) = .ok (snapshotLayout s) ∧ SnapshotWF s := by
  unfold decodeSnapshot
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    have hok := snapshot_ok v (FvdepAudit.Json.Proof.decode_valid _ v hd) s
    simp only [Except.ok.injEq]
    cases ho : Snapshot.ofJson v with
    | ok s' =>
      rw [ho, Except.ok.injEq] at hok
      simp only [Except.ok.injEq, hok, and_comm]
    | error d =>
      rw [ho] at hok
      simp only [reduceCtorEq, false_iff] at hok ⊢
      exact fun ⟨h1, h2⟩ => hok ⟨h2, h1⟩

theorem snapshot_bytes_doc (b : ByteArray) (e : DocError) :
    decodeSnapshot b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation rankingTy v = some e ∨
            ∃ s,
              SnapshotNodeWF s ∧
                firstViolation rankingTy v = none ∧
                v = snapshotLayout s ∧ (snapshotViolationsS s).head? = some e) := by
  unfold decodeSnapshot
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    simp only [Except.ok.injEq, exists_eq_left']
    exact
      Iff.trans (by cases Snapshot.ofJson v <;> simp)
        (snapshot_error v (FvdepAudit.Json.Proof.decode_valid _ v hd) e)

theorem snapshot_bytes_text (b : ByteArray) (j : DecodeError) :
    decodeSnapshot b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j := by
  unfold decodeSnapshot
  rw [dropFinalLF_eq]
  cases decode (withoutFinalLF b) with
  | error j' => simp
  | ok v =>
    simp only [reduceCtorEq, iff_false]
    split <;> simp

/-- S6: a valid snapshot exactly when the observation is the canonical bytes of a well-formed
snapshot whose SHA-256 (`sha`) is its name. -/
theorem read_snapshot_valid (sha : ByteArray → String) (name : String)
    (o : FvdepCore.Project.FileObs) (s : Snapshot) :
    readSnapshot sha name o = .valid s ↔
      o = .bytes (snapshotBytes s) ∧ SnapshotWF s ∧ sha (snapshotBytes s) = name := by
  cases o with
  | absent => simp [readSnapshot]
  | nonregular k => simp only [readSnapshot, reduceCtorEq, false_and]
  | tooLarge => simp [readSnapshot]
  | fault why => simp [readSnapshot]
  | bytes b =>
    simp only [readSnapshot, FvdepCore.Project.FileObs.bytes.injEq]
    by_cases hn : sha b = name
    · simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases hd : decodeSnapshot b with
      | error e =>
        simp only [reduceCtorEq, false_iff, not_and]
        rintro rfl hwf -
        rw [snapshot_bytes_encode s hwf] at hd
        exact absurd hd (by simp)
      | ok s0 =>
        simp only
        have h0 := (snapshot_bytes_ok b s0).mp hd
        constructor
        · intro h
          split at h
          · rename_i hc
            simp only [SnapshotRead.valid.injEq] at h
            subst s0
            simp only [beq_iff_eq] at hc
            have hb : b = snapshotBytes s := by
              rw [snapshotBytes, ← snapshot_encode]
              exact (ByteArray.ext hc).symm
            exact ⟨hb, h0.2, hb ▸ hn⟩
          · simp at h
        · rintro ⟨rfl, hwf, -⟩
          rw [snapshot_bytes_encode s hwf] at hd
          simp only [Except.ok.injEq] at hd
          subst hd
          simp [snapshotBytes, snapshot_encode]
    · have hne : (sha b != name) = true := by simpa using hn
      simp only [hne, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      rintro rfl - hs
      exact hn hs

theorem read_snapshot_absent (sha : ByteArray → String) (name : String)
    (o : FvdepCore.Project.FileObs) : readSnapshot sha name o = .absent ↔ o = .absent := by
  cases o with
  | absent => simp [readSnapshot]
  | nonregular k => simp only [readSnapshot, reduceCtorEq]
  | tooLarge => simp [readSnapshot]
  | fault why => simp [readSnapshot]
  | bytes b =>
    simp only [readSnapshot, reduceCtorEq, iff_false]
    split
    · simp
    · split
      · simp
      · split <;> simp

end FvdepAudit.Grow.Ranking.Proof
