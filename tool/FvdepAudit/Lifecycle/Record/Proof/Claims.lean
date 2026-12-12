import FvdepAudit.Lifecycle.Proof.Claims
import FvdepAudit.Lifecycle.Record.Proof.Nodes

/-! The lifecycle record (contract U11 L2, L3, L7 `recordExact`): extraction inverts the layout, the
relational check = its written-apart violation list, the document + byte claims, L3's typed read.
-/

namespace FvdepAudit.Lifecycle.Record.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle
open FvdepCore.Index (IndexError dropFinalLF arrAt entryIdOf)
open FvdepAudit.Doc.Spec FvdepAudit.Doc.Proof FvdepAudit.Lifecycle.Spec
  FvdepAudit.Lifecycle.Record.Spec
open FvdepAudit.Lifecycle.Proof (notice_encode feed_encode feed_extract node_ids notice_extract
  notice_extract' relational_eq lifecycle_wf_iff node_wf_of feed_keys feed_layout_ok)
open FvdepAudit.Index.Spec (withoutFinalLF idText IdWF)
open FvdepAudit.Index.Proof (map_extract_on first_none_iff dropFinalLF_eq dropFinalLF_push
  entryIdOf_text)
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

/-! ## Encoding = the layout -/

theorem record_encode (r : Record) : r.toJson = recordLayout r := by
  have h1 : Notice.toJson = noticeLayout := funext notice_encode
  simp only [Record.toJson, recordLayout, h1, feed_encode]

theorem record_keys (r : Record) : keysAscend (recordLayout r) = true := by
  simp [recordLayout, keysAscend, keysAscendMembers, feed_keys,
    FvdepAudit.Index.Proof.keys_map noticeLayout FvdepAudit.Lifecycle.Proof.notice_keys]

/-! ## Extraction inverts the layout -/

theorem record_extract_parts (r : Record) :
    recordOfValue (recordLayout r) =
      ⟨r.commit, feedOfValue (feedLayout r.document), r.fetched,
        (r.observed.map noticeLayout).map noticeOfValue, r.source⟩ := by
  rcases r with ⟨c, d, t, obs, s⟩
  simp [recordOfValue, recordLayout, membersOf, member?, textOf, arrAt, Commit.parse_toString]

theorem record_extract (r : Record) (ho : ∀ n ∈ r.observed, IdWF n.id)
    (hd : ∀ n ∈ r.document.notices, IdWF n.id) : recordOfValue (recordLayout r) = r := by
  rw [record_extract_parts, feed_extract r.document hd,
    map_extract_on noticeLayout noticeOfValue (fun n => IdWF n.id) notice_extract r.observed ho]

theorem record_ids {r : Record} (h : RecordNodeWF r) : ∀ n ∈ r.observed, IdWF n.id := fun n hn =>
  (h.2.2.1 n hn).1

/-- Two well-formed node trees with one layout are one record. -/
theorem record_layout_injective {r r' : Record} (hr : RecordNodeWF r) (hr' : RecordNodeWF r')
    (h : recordLayout r = recordLayout r') : r = r' := by
  rw [← record_extract r (record_ids hr) (node_ids hr.1), h,
    record_extract r' (record_ids hr') (node_ids hr'.1)]

/-! ## The relational clauses -/

theorem noticeAlone_iff (n : Notice) : noticeAlone n = true ↔ NoticeAlone n := by
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;> simp [noticeAlone, NoticeAlone]

theorem text_idText (id : FvdepCore.Index.EntryId) : id.text = idText id := by cases id <;> rfl

theorem observedOk_iff (earlier : List Notice) (n : Notice) :
    (entryIdOf n.id.text == n.id && noticeAlone n && !earlier.contains n) = true ↔
      entryIdOf (idText n.id) = n.id ∧ NoticeAlone n ∧ n ∉ earlier := by
  rw [← noticeAlone_iff, ← text_idText, ← List.contains_iff_mem, ←
    beq_iff_eq (a := entryIdOf n.id.text) (b := n.id)]
  cases entryIdOf n.id.text == n.id <;> cases noticeAlone n <;> cases earlier.contains n <;> simp

theorem firstObserved_eq :
    ∀ (k : Nat) (earlier ns : List Notice),
      firstObserved k earlier ns = (observedViolations k earlier ns).head?
  | _, _, [] => rfl
  | k, earlier, n :: ns => by
    have ih := firstObserved_eq (k + 1) (earlier ++ [n]) ns
    by_cases h : entryIdOf (idText n.id) = n.id ∧ NoticeAlone n ∧ n ∉ earlier
    · have hb := (observedOk_iff earlier n).mpr h
      simp only [firstObserved, observedViolations, hb, h, not_false_eq_true, and_self, ↓reduceIte,
        List.nil_append, ih]
    · have hb : (entryIdOf n.id.text == n.id && noticeAlone n && !earlier.contains n) = false := by
        cases hh : (entryIdOf n.id.text == n.id && noticeAlone n && !earlier.contains n)
        · rfl
        · exact absurd ((observedOk_iff earlier n).mp hh) h
      simp only [firstObserved, observedViolations, hb, h, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.head?_cons, notice_encode]

theorem firstUnobserved_eq (obs : List Notice) :
    ∀ (k : Nat) (ns : List Notice), firstUnobserved obs k ns = (unobservedViolations obs k ns).head?
  | _, [] => rfl
  | k, n :: ns => by
    by_cases h : n ∈ obs
    · simp [firstUnobserved, unobservedViolations, h, firstUnobserved_eq obs (k + 1) ns]
    · simp [firstUnobserved, unobservedViolations, h, notice_encode]

theorem underDocument_def :
    underDocument = fun e : DocError => ⟨.key "document" :: e.path, e.kind, e.value⟩ := rfl

/-- The relational check = the head of its written-apart violation list. -/
theorem recordRel_eq (key : String) (r : Record) :
    recordRel key r = (recordViolations key r).head? := by
  simp only [recordRel, recordViolations, orElse_eq, head?_append', relational_eq, firstObserved_eq,
    firstUnobserved_eq, List.head?_map, underDocument_def, Option.or_assoc]
  by_cases h : r.source = key
  · simp [h]
  · simp [h]

theorem ite_nil_iff {α : Type} (P : Prop) [Decidable P] (x : α) :
    (if P then ([] : List α) else [x]) = [] ↔ P := by by_cases h : P <;> simp [h]

theorem observed_nil_iff :
    ∀ (k : Nat) (earlier ns : List Notice),
      observedViolations k earlier ns = [] ↔
        (∀ n ∈ ns, entryIdOf (idText n.id) = n.id ∧ NoticeAlone n) ∧
          ns.Nodup ∧ ∀ n ∈ ns, n ∉ earlier
  | _, _, [] => by simp [observedViolations]
  | k, earlier, n :: ns => by
    have ih := observed_nil_iff (k + 1) (earlier ++ [n]) ns
    simp only [observedViolations, List.append_eq_nil_iff, ite_nil_iff, ih, List.forall_mem_cons,
      List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hall, hnd, hlater⟩
      exact
        ⟨⟨⟨ha, hb⟩, hall⟩, ⟨fun hm => (hlater n hm).2 rfl, hnd⟩, hc, fun m hm => (hlater m hm).1⟩
    · rintro ⟨⟨⟨ha, hb⟩, hall⟩, ⟨hn, hnd⟩, hc, hlater⟩
      exact ⟨⟨ha, hb, hc⟩, hall, hnd, fun m hm => ⟨hlater m hm, fun he => hn (he ▸ hm)⟩⟩

theorem unobserved_nil_iff (obs : List Notice) :
    ∀ (k : Nat) (ns : List Notice), unobservedViolations obs k ns = [] ↔ ∀ n ∈ ns, n ∈ obs
  | _, [] => by simp [unobservedViolations]
  | k, n :: ns => by
    simp only [unobservedViolations, List.append_eq_nil_iff, ite_nil_iff,
      unobserved_nil_iff obs (k + 1) ns, List.forall_mem_cons]

theorem record_wf_iff (key : String) (r : Record) :
    RecordWF key r ↔ RecordNodeWF r ∧ recordViolations key r = [] := by
  rcases r with ⟨c, d, t, obs, s⟩
  unfold RecordWF RecordNodeWF recordViolations
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, ite_nil_iff]
  rw [observed_nil_iff, unobserved_nil_iff, lifecycle_wf_iff]
  constructor
  · rintro ⟨⟨hd, hrel⟩, ht, hobs, hnd, hcov, hs, hk⟩
    refine
      ⟨⟨hd, ht, fun n hn => (hobs n hn).1, hs⟩, ⟨⟨hrel, ?_, hnd, fun _ _ h => nomatch h⟩, hcov⟩, hk⟩
    exact fun n hn => ⟨entryIdOf_text (hobs n hn).1.1, (hobs n hn).2⟩
  · rintro ⟨⟨hd, ht, hobsn, hs⟩, ⟨⟨hrel, hobs, hnd, -⟩, hcov⟩, hk⟩
    exact ⟨⟨hd, hrel⟩, ht, fun n hn => ⟨hobsn n hn, (hobs n hn).2⟩, hnd, hcov, hs, hk⟩

theorem notice_roundtrip (n : Notice) (h : entryIdOf (idText n.id) = n.id) :
    noticeOfValue (noticeLayout n) = n := by rw [notice_extract', h]

/-- B1 under the walk + the relations: every node of `r` is well formed — the document by the
feed's argument, an observed notice by its id's class (the relations' round trip). -/
theorem record_node_of {key : String} {r : Record}
    (hw : violations "" recordTy [] (recordLayout r) = []) (hnil : recordViolations key r = []) :
    RecordNodeWF r := by
  obtain ⟨r', hr', he⟩ := record_of_ok (record_keys r) hw
  have hdoc : feedLayout r.document = feedLayout r'.document := by
    have := congrArg (fun v => member? (membersOf (some v)) "document") he
    simpa [recordLayout, membersOf, member?] using this
  have hobsL : r.observed.map noticeLayout = r'.observed.map noticeLayout := by
    have := congrArg (fun v => member? (membersOf (some v)) "observed") he
    simpa [recordLayout, membersOf, member?] using this
  have hft : r.fetched = r'.fetched := by
    have := congrArg (fun v => member? (membersOf (some v)) "fetched") he
    simpa [recordLayout, membersOf, member?] using this
  have hsrc : r.source = r'.source := by
    have := congrArg (fun v => member? (membersOf (some v)) "source") he
    simpa [recordLayout, membersOf, member?] using this
  have hv := hnil
  unfold recordViolations at hv
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at hv
  obtain ⟨⟨⟨hrel, hob⟩, -⟩, -⟩ := hv
  obtain ⟨hround, -, -⟩ := (observed_nil_iff 0 [] r.observed).mp hob
  have hw' : violations "" lifecycleTy [] (feedLayout r.document) = [] := by
    rw [hdoc]
    exact feed_layout_ok r'.document hr'.1
  have hobs : r.observed = r'.observed := by
    rw [←
      map_extract_on noticeLayout noticeOfValue (fun n => entryIdOf (idText n.id) = n.id)
        notice_roundtrip r.observed (fun n hn => (hround n hn).1),
      hobsL,
      map_extract_on noticeLayout noticeOfValue (fun n => IdWF n.id) notice_extract r'.observed
        (record_ids hr')]
  refine ⟨node_wf_of hw' hrel, ?_, ?_, ?_⟩
  · rw [hft]
    exact hr'.2.1
  · rw [hobs]
    exact hr'.2.2.1
  · rw [hsrc]
    exact hr'.2.2.2

/-! ## The document claims (L2 + L3) -/

/-- L2 `RecordSchemaExact`: on a J1-valid value the walk finds no violation exactly when the value
is the layout of a record whose every node is well formed. -/
theorem record_schema_exact (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) :
    firstViolation recordTy v = none ↔ ∃ r, RecordNodeWF r ∧ v = recordLayout r := by
  rw [first_none_iff]
  constructor
  · exact record_of_ok hv.2.2.2
  · rintro ⟨r, hr, rfl⟩
    exact record_layout_ok r hr

/-- L3: `Record.ofJson` accepts exactly the layouts of records well formed for the store,
returning that record. -/
theorem record_ok (key : String) (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (r : Record) :
    Record.ofJson key v = .ok r ↔ RecordWF key r ∧ v = recordLayout r := by
  unfold Record.ofJson
  rw [walk_eq]
  cases hvi : violations "" recordTy [] v with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    rintro hwf rfl
    rw [record_layout_ok r ((record_wf_iff key r).mp hwf).1] at hvi
    exact absurd hvi (by simp)
  | nil =>
    obtain ⟨r0, hr0, rfl⟩ := record_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, record_extract r0 (record_ids hr0) (node_ids hr0.1),
      recordRel_eq key r0]
    cases hr : (recordViolations key r0).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf he
      obtain rfl := record_layout_injective hr0 ((record_wf_iff key r).mp hwf).1 he
      rw [((record_wf_iff key r0).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : recordViolations key r0 = [] := List.head?_eq_none_iff.mp hr
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨(record_wf_iff key r0).mpr ⟨hr0, hnil⟩, rfl⟩
      · rintro ⟨hwf, he⟩
        exact record_layout_injective hr0 ((record_wf_iff key r).mp hwf).1 he

/-- L3: `Record.ofJson` refuses with the walk's first violation, else (the value then the layout
of a well-formed node tree) the first relational violation. -/
theorem record_error (key : String) (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (e : DocError) :
    Record.ofJson key v = .error e ↔
      firstViolation recordTy v = some e ∨
        ∃ r,
          RecordNodeWF r ∧
            firstViolation recordTy v = none ∧
            v = recordLayout r ∧ (recordViolations key r).head? = some e := by
  unfold Record.ofJson firstViolation
  rw [walk_eq]
  cases hvi : violations "" recordTy [] v with
  | cons e' es =>
    simp only [List.head?_cons, Except.error.injEq, Option.some.injEq, reduceCtorEq, false_and,
      and_false, exists_false, or_false]
  | nil =>
    obtain ⟨r0, hr0, rfl⟩ := record_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, record_extract r0 (record_ids hr0) (node_ids hr0.1),
      recordRel_eq key r0, reduceCtorEq, false_or, true_and]
    constructor
    · intro h
      refine ⟨r0, hr0, rfl, ?_⟩
      cases hr : (recordViolations key r0).head? with
      | none => simp [hr] at h
      | some e' =>
        simp only [hr, Except.error.injEq] at h
        rw [h]
    · rintro ⟨r, hr, he, hrv⟩
      obtain rfl := record_layout_injective hr0 hr he
      simp [hrv]

/-- L2: a well-formed record's JSON is a J1-valid value. -/
theorem record_valid (key : String) (r : Record) (h : RecordWF key r) :
    FvdepAudit.Json.Spec.Valid r.toJson := by
  rw [record_encode]
  exact record_valid_layout r ((record_wf_iff key r).mp h).1

set_option maxRecDepth 8192 in
/-- L2 `RecordKindsExact`: each field's general type in `recordTy` = L2's, written apart. -/
theorem record_kinds : kindTable "" [] recordTy = recordKinds := by rfl

/-! ## Bytes (L2 + L3 + L7 `recordExact`) -/

/-- Encoding refuses a record outside schema 1 or its own key, else gives its canonical text + LF.
-/
theorem encode_record_iff (r : Record) (b : ByteArray) :
    encodeRecord r = .ok b ↔ RecordWF r.source r ∧ b = recordBytes r := by
  unfold encodeRecord recordBytes
  rw [record_encode, walk_eq, recordRel_eq]
  cases hw : violations "" recordTy [] (recordLayout r) with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    intro hwf
    rw [record_layout_ok r ((record_wf_iff _ r).mp hwf).1] at hw
    exact absurd hw (by simp)
  | nil =>
    simp only [List.head?_nil]
    cases hr : (recordViolations r.source r).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf
      rw [((record_wf_iff _ r).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : recordViolations r.source r = [] := List.head?_eq_none_iff.mp hr
      have hwf : RecordWF r.source r := (record_wf_iff _ r).mpr ⟨record_node_of hw hnil, hnil⟩
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨hwf, rfl⟩
      · rintro ⟨-, rfl⟩
        rfl

/-- Encoding refuses with the first violation of the record's layout: the walk's, else the first
relational one under its own key. -/
theorem encode_record_error (r : Record) (e : DocError) :
    encodeRecord r = .error e ↔
      firstViolation recordTy (recordLayout r) = some e ∨
        firstViolation recordTy (recordLayout r) = none ∧
          (recordViolations r.source r).head? = some e := by
  unfold encodeRecord firstViolation
  rw [record_encode, walk_eq, recordRel_eq]
  cases (violations "" recordTy [] (recordLayout r)).head? with
  | some e' => simp
  | none => cases (recordViolations r.source r).head? <;> simp

/-- decode ∘ encode = id on records well formed for the store. -/
theorem record_bytes_encode (key : String) (r : Record) (h : RecordWF key r) :
    decodeRecord key (recordBytes r) = .ok r := by
  have hv := record_valid_layout r ((record_wf_iff key r).mp h).1
  unfold decodeRecord recordBytes
  rw [dropFinalLF_push, FvdepAudit.Json.Proof.print_decode _ hv]
  simp only
  rw [(record_ok key _ hv r).mpr ⟨h, rfl⟩]

/-- `decodeRecord` accepts exactly the bytes whose text (one final LF removed) J decodes to the
layout of a record well formed for the store, and returns that record. -/
theorem record_bytes_ok (key : String) (b : ByteArray) (r : Record) :
    decodeRecord key b = .ok r ↔
      decode (withoutFinalLF b) = .ok (recordLayout r) ∧ RecordWF key r := by
  unfold decodeRecord
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    have hok := record_ok key v (FvdepAudit.Json.Proof.decode_valid _ v hd) r
    simp only [Except.ok.injEq]
    cases ho : Record.ofJson key v with
    | ok r' =>
      rw [ho, Except.ok.injEq] at hok
      simp only [Except.ok.injEq, hok, and_comm]
    | error d =>
      rw [ho] at hok
      simp only [reduceCtorEq, false_iff] at hok ⊢
      exact fun ⟨h1, h2⟩ => hok ⟨h2, h1⟩

/-- A document refusal of `decodeRecord` = the first violation of the value J decodes from the
bytes (one final LF removed): the walk's, else the first relational one. -/
theorem record_bytes_doc (key : String) (b : ByteArray) (e : DocError) :
    decodeRecord key b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation recordTy v = some e ∨
            ∃ r,
              RecordNodeWF r ∧
                firstViolation recordTy v = none ∧
                v = recordLayout r ∧ (recordViolations key r).head? = some e) := by
  unfold decodeRecord
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    simp only [Except.ok.injEq, exists_eq_left']
    exact
      Iff.trans (by cases Record.ofJson key v <;> simp)
        (record_error key v (FvdepAudit.Json.Proof.decode_valid _ v hd) e)

/-- A text refusal of `decodeRecord` = J's refusal of the bytes (one final LF removed). -/
theorem record_bytes_text (key : String) (b : ByteArray) (j : DecodeError) :
    decodeRecord key b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j := by
  unfold decodeRecord
  rw [dropFinalLF_eq]
  cases decode (withoutFinalLF b) with
  | error j' => simp
  | ok v =>
    simp only [reduceCtorEq, iff_false]
    split <;> simp

/-! ## L3 the typed read -/

/-- L3: a valid record exactly when the observation is the canonical bytes of a record well formed
for the store. -/
theorem read_valid_iff (key : String) (o : FvdepCore.Project.FileObs) (r : Record) :
    readRecord key o = .valid r ↔ o = .bytes (recordBytes r) ∧ RecordWF key r := by
  cases o with
  | absent => simp [readRecord]
  | nonregular k => simp only [readRecord, reduceCtorEq, false_and]
  | tooLarge => simp [readRecord]
  | fault why => simp [readRecord]
  | bytes b =>
    simp only [readRecord, FvdepCore.Project.FileObs.bytes.injEq]
    cases hd : decodeRecord key b with
    | error e =>
      simp only [reduceCtorEq, false_iff, not_and]
      rintro rfl hwf
      rw [record_bytes_encode key r hwf] at hd
      exact absurd hd (by simp)
    | ok r0 =>
      simp only
      have h0 := (record_bytes_ok key b r0).mp hd
      constructor
      · intro h
        split at h
        · rename_i hc
          simp only [RecordRead.valid.injEq] at h
          subst h
          simp only [beq_iff_eq] at hc
          refine ⟨?_, h0.2⟩
          rw [recordBytes, ← record_encode]
          exact (ByteArray.ext hc).symm
        · simp at h
      · rintro ⟨rfl, hwf⟩
        rw [record_bytes_encode key r hwf] at hd
        simp only [Except.ok.injEq] at hd
        subst hd
        simp [recordBytes, record_encode]

/-- L3: never fetched (`absent`) exactly when the observation is absent (`ENOENT` alone). -/
theorem read_absent_iff (key : String) (o : FvdepCore.Project.FileObs) :
    readRecord key o = .absent ↔ o = .absent := by
  cases o with
  | absent => simp [readRecord]
  | nonregular k => simp only [readRecord, reduceCtorEq]
  | tooLarge => simp [readRecord]
  | fault why => simp [readRecord]
  | bytes b =>
    simp only [readRecord, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> simp

end FvdepAudit.Lifecycle.Record.Proof
