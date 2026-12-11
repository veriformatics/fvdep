import FvdepAudit.Index.Proof.Claims
import FvdepAudit.Index.Rules.Proof.Profiles
import FvdepAudit.Lifecycle.Proof.Nodes
import FvdepAudit.Lifecycle.Proof.Valid
import FvdepAudit.Package.Grammar.Spelling

/-! `lifecycle-v1.json` (contract U11 A1–A4 + A7): extraction inverts the layout (a notice under its
id's class), the relational check = its written-apart violation list, the document + byte claims,
A2's projection + the transport locator. -/

namespace FvdepAudit.Lifecycle.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle
open FvdepCore.Index (Status Area EntryId IndexFile IndexError statusOf areaOf versionAt moduleAt
  arrAt dropFinalLF)
open FvdepCore.Index.Registry (Entry)
open FvdepCore.Index.Statuses (EntryStatus locator)
open FvdepAudit.Doc.Spec FvdepAudit.Doc.Proof FvdepAudit.Lifecycle.Spec
open FvdepAudit.Index.Spec (statusText areaText withoutFinalLF)
open FvdepAudit.Index.Proof (statusOf_text area_extract map_extract first_none_iff dropFinalLF_eq
  dropFinalLF_push)
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

/-! ## Encoding = the layout -/

theorem notice_encode (n : Notice) : n.toJson = noticeLayout n := by
  rcases n with ⟨id, x, r, rep⟩
  cases id <;> cases rep <;> rfl

theorem op_encode (o : Op) : o.toJson = opLayout o := by
  rcases o with ⟨m, x, c⟩
  rcases c with _ | ⟨y, s, l⟩
  · rfl
  · cases s <;> cases l <;> rfl

theorem profile_encode (r : Profile) : r.toJson = profileLayout r := by
  rcases r with ⟨a, q, x⟩
  cases a <;> rfl

theorem removed_encode (r : Removed) : r.toJson = removedLayout r := by
  rcases r with ⟨id, x, c, t⟩
  cases id <;> rfl

theorem feed_encode (f : Feed) : f.toJson = feedLayout f := by
  have h1 : Notice.toJson = noticeLayout := funext notice_encode
  have h2 : Op.toJson = opLayout := funext op_encode
  have h3 : Profile.toJson = profileLayout := funext profile_encode
  have h4 : Removed.toJson = removedLayout := funext removed_encode
  simp only [Feed.toJson, feedLayout, h1, h2, h3, h4]

/-! ## Extraction inverts the layout (a notice: under its id's class) -/

theorem map_extract_on {α : Type} (lay : α → Value) (ext : Value → α) (P : α → Prop)
    (h : ∀ x, P x → ext (lay x) = x) : ∀ xs : List α, (∀ x ∈ xs, P x) → (xs.map lay).map ext = xs
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.map_cons, h x (hx x (by simp)),
      map_extract_on lay ext P h xs fun y hy => hx y (by simp [hy])]

theorem notice_extract (n : Notice) (h : IdWF n.id) : noticeOfValue (noticeLayout n) = n := by
  rcases n with ⟨id, x, r, rep⟩
  have hid : entryIdOf (idText id) = id := entryIdOf_text h
  cases rep <;>
    simp [noticeOfValue, noticeLayout, optVersionLayout, membersOf, member?, textOf, textOpt,
      versionAt, EntryVersion.parse_toString, hid]

theorem compat_extract (c : Option Compat) : compatOfValue (some (compatLayout c)) = c := by
  rcases c with _ | ⟨x, s, l⟩
  · rfl
  · cases l <;>
      simp [compatOfValue, compatLayout, locatorLayout, member?, textOf, textOpt, versionAt,
        EntryVersion.parse_toString, statusOf_text]

theorem op_extract (o : Op) : opOfValue (opLayout o) = o := by
  rcases o with ⟨m, x, c⟩
  simp [opOfValue, opLayout, membersOf, member?, textOf, moduleAt, versionAt,
    ModuleId.parse_toString, EntryVersion.parse_toString, compat_extract]

theorem profile_extract (r : Profile) : profileOfValue (profileLayout r) = r := by
  rcases r with ⟨a, q, x⟩
  simp [profileOfValue, profileLayout, membersOf, member?, textOf, versionAt,
    EntryVersion.parse_toString, area_extract]

theorem removed_extract (r : Removed) : removedOfValue (removedLayout r) = r := by
  rcases r with ⟨id, x, c, t⟩
  cases id <;>
    simp [removedOfValue, removedLayout, idText, kindText, membersOf, member?, textOf, moduleAt,
      versionAt, ModuleId.parse_toString, EntryVersion.parse_toString, Commit.parse_toString]

theorem feed_extract (f : Feed) (h : ∀ n ∈ f.notices, IdWF n.id) :
    feedOfValue (feedLayout f) = f := by
  rcases f with ⟨tc, ns, ops, ps, rs⟩
  simp [feedOfValue, feedLayout, membersOf, member?, textOf, arrAt,
    map_extract_on noticeLayout noticeOfValue (fun n => IdWF n.id) notice_extract ns h,
    map_extract opLayout opOfValue op_extract,
    map_extract profileLayout profileOfValue profile_extract,
    map_extract removedLayout removedOfValue removed_extract]

theorem node_ids {f : Feed} (h : FeedNodeWF f) : ∀ n ∈ f.notices, IdWF n.id := fun n hn =>
  (h.2.1 n hn).1

/-- Two well-formed node trees with one layout are one feed. -/
theorem layout_injective {f f' : Feed} (hf : FeedNodeWF f) (hf' : FeedNodeWF f')
    (h : feedLayout f = feedLayout f') : f = f' := by
  rw [← feed_extract f (node_ids hf), h, feed_extract f' (node_ids hf')]

/-! ## The relational clauses -/

theorem listedIn_iff (f : Feed) (id : EntryId) (v : EntryVersion) :
    listedIn f id v = true ↔ Listed f id v := by cases id <;> simp [listedIn, Listed]

theorem knownIn_iff (f : Feed) (id : EntryId) (v : EntryVersion) :
    knownIn f id v = true ↔ Known f id v := by simp [knownIn, Known, listedIn_iff]

theorem noticeOk_iff (f : Feed) (n : Notice) : noticeOk f n = true ↔ NoticeRel f n := by
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;> simp [noticeOk, NoticeRel, knownIn_iff]

theorem opOk_iff (f : Feed) (o : Op) : opOk f o = true ↔ OpRel f o := by
  rcases o with ⟨m, x, c⟩
  cases c <;> simp [opOk, OpRel, cmp_lt_iff]

theorem listedIn_false (f : Feed) (id : EntryId) (v : EntryVersion) :
    listedIn f id v = false ↔ ¬Listed f id v := by
  rw [← listedIn_iff]
  cases listedIn f id v <;> simp

theorem removedOk_iff (f : Feed) (earlier : List Removed) (r : Removed) :
    removedOk f earlier r = true ↔ RemovedRel f earlier r := by
  simp [removedOk, RemovedRel, listedIn_false, and_assoc]

theorem firstNotice_eq (f : Feed) :
    ∀ (k : Nat) (ns : List Notice), firstNotice f k ns = (noticeViolations f k ns).head?
  | _, [] => rfl
  | k, n :: ns => by
    by_cases h : NoticeRel f n
    · simp [firstNotice, noticeViolations, (noticeOk_iff f n).mpr h, h, firstNotice_eq f (k + 1) ns]
    · have h' : noticeOk f n = false := by
        cases hh : noticeOk f n
        · rfl
        · exact absurd ((noticeOk_iff f n).mp hh) h
      simp [firstNotice, noticeViolations, h', h, notice_encode]

theorem firstOp_eq (f : Feed) :
    ∀ (k : Nat) (os : List Op), firstOp f k os = (opViolations f k os).head?
  | _, [] => rfl
  | k, o :: os => by
    by_cases h : OpRel f o
    · simp [firstOp, opViolations, (opOk_iff f o).mpr h, h, firstOp_eq f (k + 1) os]
    · have h' : opOk f o = false := by
        cases hh : opOk f o
        · rfl
        · exact absurd ((opOk_iff f o).mp hh) h
      simp [firstOp, opViolations, h', h, op_encode]

theorem firstRemoved_eq (f : Feed) :
    ∀ (k : Nat) (earlier rs : List Removed),
      firstRemoved f k earlier rs = (removedViolations f k earlier rs).head?
  | _, _, [] => rfl
  | k, earlier, r :: rs => by
    by_cases h : RemovedRel f earlier r
    · simp [firstRemoved, removedViolations, (removedOk_iff f earlier r).mpr h, h,
        firstRemoved_eq f (k + 1) (earlier ++ [r]) rs]
    · have h' : removedOk f earlier r = false := by
        cases hh : removedOk f earlier r
        · rfl
        · exact absurd ((removedOk_iff f earlier r).mp hh) h
      simp [firstRemoved, removedViolations, h', h, removed_encode]

/-- The relational check = the head of its written-apart violation list. -/
theorem relational_eq (f : Feed) : relational f = (relationViolations f).head? := by
  simp only [relational, relationViolations, orElse_eq, head?_append', firstNotice_eq, firstOp_eq,
    firstRemoved_eq, Option.or_assoc]

theorem notices_nil_iff (f : Feed) :
    ∀ (k : Nat) (ns : List Notice), noticeViolations f k ns = [] ↔ ∀ n ∈ ns, NoticeRel f n
  | _, [] => by simp [noticeViolations]
  | k, n :: ns => by
    by_cases h : NoticeRel f n
    · simp [noticeViolations, h, notices_nil_iff f (k + 1) ns]
    · simp [noticeViolations, h]

theorem ops_nil_iff (f : Feed) :
    ∀ (k : Nat) (os : List Op), opViolations f k os = [] ↔ ∀ o ∈ os, OpRel f o
  | _, [] => by simp [opViolations]
  | k, o :: os => by
    by_cases h : OpRel f o
    · simp [opViolations, h, ops_nil_iff f (k + 1) os]
    · simp [opViolations, h]

theorem removed_nil_iff (f : Feed) :
    ∀ (k : Nat) (earlier rs : List Removed),
      removedViolations f k earlier rs = [] ↔
        (∀ r ∈ rs,
            ¬Listed f r.id r.version ∧ ∃ n ∈ f.notices, n.id = r.id ∧ n.version = r.version) ∧
          (rs.map fun r => (r.id, r.version)).Nodup ∧
          ∀ r ∈ rs, ¬∃ e ∈ earlier, e.id = r.id ∧ e.version = r.version
  | _, _, [] => by simp [removedViolations]
  | k, earlier, r :: rs => by
    have ih := removed_nil_iff f (k + 1) (earlier ++ [r]) rs
    by_cases h : RemovedRel f earlier r
    · simp only [removedViolations, h, ite_true, List.nil_append, ih]
      obtain ⟨hop, hearly, hnamed⟩ := h
      constructor
      · rintro ⟨hall, hnd, hlater⟩
        refine ⟨?_, ?_, ?_⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨hop, hnamed⟩
          · exact hall r' hr'
        · refine List.nodup_cons.mpr ⟨?_, hnd⟩
          intro hm
          obtain ⟨r', hr', he⟩ := List.mem_map.mp hm
          exact hlater r' hr' ⟨r, by simp, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact hearly
          · rintro ⟨e, he, h1, h2⟩
            exact hlater r' hr' ⟨e, by simp [he], h1, h2⟩
      · rintro ⟨hall, hnd, hlater⟩
        refine ⟨fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'), (List.nodup_cons.mp hnd).2, ?_⟩
        intro r' hr'
        rintro ⟨e, he, h1, h2⟩
        rcases List.mem_append.mp he with he | he
        · exact hlater r' (List.mem_cons_of_mem _ hr') ⟨e, he, h1, h2⟩
        · simp only [List.mem_singleton] at he
          subst he
          exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨r', hr', by simp [h1, h2]⟩)
    · simp only [removedViolations, h, ite_false]
      simp only [List.cons_append, reduceCtorEq, false_iff]
      rintro ⟨hall, hnd, hlater⟩
      apply h
      refine ⟨(hall r (by simp)).1, hlater r (by simp), (hall r (by simp)).2⟩

theorem relations_nil_iff (f : Feed) :
    relationViolations f = [] ↔
      (∀ n ∈ f.notices, NoticeRel f n) ∧
        (∀ o ∈ f.operations, OpRel f o) ∧
        (f.removed.map fun r => (r.id, r.version)).Nodup ∧
        ∀ r ∈ f.removed,
          ¬Listed f r.id r.version ∧ ∃ n ∈ f.notices, n.id = r.id ∧ n.version = r.version := by
  simp only [relationViolations, List.append_eq_nil_iff, notices_nil_iff, ops_nil_iff,
    removed_nil_iff]
  constructor
  · rintro ⟨⟨hn, ho⟩, hall, hnd, -⟩
    exact ⟨hn, ho, hnd, hall⟩
  · rintro ⟨hn, ho, hnd, hall⟩
    exact ⟨⟨hn, ho⟩, hall, hnd, by simp⟩

/-! ## The document claims -/

/-- A1 `LifecycleSchemaExact`: on a J1-valid value the walk finds no violation exactly when the
value is the layout of a feed whose every node is well formed. -/
theorem lifecycle_schema_exact (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) :
    firstViolation lifecycleTy v = none ↔ ∃ f, FeedNodeWF f ∧ v = feedLayout f := by
  rw [first_none_iff]
  constructor
  · exact feed_of_ok hv.2.2.2
  · rintro ⟨f, hf, rfl⟩
    exact feed_layout_ok f hf

theorem lifecycle_wf_iff (f : Feed) : LifecycleWF f ↔ FeedNodeWF f ∧ relationViolations f = [] := by
  rw [relations_nil_iff]
  rfl

/-- A4: `Feed.ofJson` accepts exactly the layouts of well-formed feeds, returning that feed. -/
theorem lifecycle_ok (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (f : Feed) :
    Feed.ofJson v = .ok f ↔ LifecycleWF f ∧ v = feedLayout f := by
  unfold Feed.ofJson
  rw [walk_eq]
  cases hvi : violations "" lifecycleTy [] v with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    rintro hwf rfl
    rw [feed_layout_ok f hwf.1] at hvi
    exact absurd hvi (by simp)
  | nil =>
    obtain ⟨f0, hf0, rfl⟩ := feed_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, feed_extract f0 (node_ids hf0), relational_eq f0]
    cases hr : (relationViolations f0).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf he
      obtain rfl := layout_injective hf0 hwf.1 he
      rw [((lifecycle_wf_iff f0).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : relationViolations f0 = [] := List.head?_eq_none_iff.mp hr
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨(lifecycle_wf_iff f0).mpr ⟨hf0, hnil⟩, rfl⟩
      · rintro ⟨hwf, he⟩
        exact layout_injective hf0 hwf.1 he

/-- A4: `Feed.ofJson` refuses with the walk's first violation, else (the value then the layout of
a well-formed node tree) the first relational violation. -/
theorem lifecycle_error (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (e : DocError) :
    Feed.ofJson v = .error e ↔
      firstViolation lifecycleTy v = some e ∨
        ∃ f,
          FeedNodeWF f ∧
            firstViolation lifecycleTy v = none ∧
            v = feedLayout f ∧ (relationViolations f).head? = some e := by
  unfold Feed.ofJson firstViolation
  rw [walk_eq]
  cases hvi : violations "" lifecycleTy [] v with
  | cons e' es =>
    simp only [List.head?_cons, Except.error.injEq, Option.some.injEq, reduceCtorEq, false_and,
      and_false, exists_false, or_false]
  | nil =>
    obtain ⟨f0, hf0, rfl⟩ := feed_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, feed_extract f0 (node_ids hf0), relational_eq f0, reduceCtorEq,
      false_or, true_and]
    constructor
    · intro h
      refine ⟨f0, hf0, rfl, ?_⟩
      cases hr : (relationViolations f0).head? with
      | none => simp [hr] at h
      | some e' =>
        simp only [hr, Except.error.injEq] at h
        rw [h]
    · rintro ⟨f, hf, he, hr⟩
      obtain rfl := layout_injective hf0 hf he
      simp [hr]

/-- Unconditional extraction: a notice's id read back by its grammar (`entryIdOf`), every other
part exactly. -/
theorem notice_extract' (n : Notice) :
    noticeOfValue (noticeLayout n) = { n with id := entryIdOf (idText n.id) } := by
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;>
    simp [noticeOfValue, noticeLayout, optVersionLayout, membersOf, member?, textOf, textOpt,
      versionAt, EntryVersion.parse_toString]

theorem idText_entryIdOf (s : String) : idText (entryIdOf s) = s := by
  unfold entryIdOf
  cases h : ModuleId.parse s with
  | none => rfl
  | some m => exact ModuleId.toString_parse h

theorem idText_fits {id : EntryId} (h : IdWF id) : SpellingFits (idText id) := by
  cases id with
  | operation m => exact h
  | profile q => exact Nat.le_trans h.1 (by decide)

theorem feed_extract_parts (f : Feed) :
    feedOfValue (feedLayout f) =
      ⟨f.toolchain, (f.notices.map noticeLayout).map noticeOfValue, f.operations, f.profiles,
        f.removed⟩ := by
  rcases f with ⟨tc, ns, ops, ps, rs⟩
  simp [feedOfValue, feedLayout, membersOf, member?, textOf, arrAt,
    map_extract opLayout opOfValue op_extract,
    map_extract profileLayout profileOfValue profile_extract,
    map_extract removedLayout removedOfValue removed_extract]

/-- B1 under the walk + the relations: every node of `f` is well formed — a notice's profile id is
listed or removed as a profile, whose grammar the walk checked; an operation id's spelling fits the
document bound as the walk's text does. -/
theorem node_wf_of {f : Feed} (hw : violations "" lifecycleTy [] (feedLayout f) = [])
    (hr : relationViolations f = []) : FeedNodeWF f := by
  obtain ⟨f', hf', he⟩ := feed_of_ok (feed_keys f) hw
  obtain ⟨ht, hns, hops, hasc, hps, hpasc, hrs⟩ := hf'
  have hx := congrArg feedOfValue he
  rw [feed_extract_parts, feed_extract_parts] at hx
  simp only [Feed.mk.injEq] at hx
  obtain ⟨htc, hnot, hops', hps', hrs'⟩ := hx
  obtain ⟨hnrel, -, -, -⟩ := (relations_nil_iff f).mp hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htc]
    exact ht
  · intro n hn
    have hmem :
      noticeOfValue (noticeLayout n) ∈ (f'.notices.map noticeLayout).map noticeOfValue := by
      rw [← hnot]
      exact List.mem_map_of_mem (List.mem_map_of_mem hn)
    obtain ⟨v', hv', hv'e⟩ := List.mem_map.mp hmem
    obtain ⟨n', hn', rfl⟩ := List.mem_map.mp hv'
    rw [notice_extract', notice_extract'] at hv'e
    obtain ⟨hid', hver', hreason', hrep'⟩ := hns n' hn'
    have hrel := hnrel n hn
    rcases n with ⟨id, x, r, rep⟩
    rcases n' with ⟨id', x', r', rep'⟩
    simp only [Notice.mk.injEq] at hv'e
    obtain ⟨hide, rfl, rfl, rfl⟩ := hv'e
    refine ⟨?_, hver', hreason', hrep'⟩
    cases id with
    | operation m =>
      have h1 := congrArg idText hide
      rw [idText_entryIdOf, idText_entryIdOf] at h1
      have h2 := idText_fits hid'
      rw [h1] at h2
      exact h2
    | profile q =>
      obtain ⟨hk, -⟩ := hrel
      rcases hk with ⟨pr, hpr, hpid, -⟩ | ⟨rr, hrr, hrid, -⟩
      · rw [hps'] at hpr
        show FvdepAudit.Package.Grammar.Spec.PackageIdText q
        rw [← hpid]
        exact (hps pr hpr).1
      · rw [hrs'] at hrr
        have h3 := (hrs rr hrr).1
        rw [hrid] at h3
        exact h3
  · rw [hops']
    exact hops
  · rw [hops']
    exact hasc
  · rw [hps']
    exact hps
  · rw [hps']
    exact hpasc
  · rw [hrs']
    exact hrs

/-- A1 `LifecycleWellFormed` as a check. -/
theorem lifecycle_check (f : Feed) : f.wellFormed = true ↔ LifecycleWF f := by
  unfold Feed.wellFormed
  rw [feed_encode, walk_eq, lifecycle_wf_iff]
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.head?_eq_none_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [relational_eq] at h2
    have hrel := List.head?_eq_none_iff.mp h2
    exact ⟨node_wf_of h1 hrel, hrel⟩
  · rintro ⟨hn, hrel⟩
    refine ⟨feed_layout_ok f hn, ?_⟩
    rw [relational_eq f, hrel]
    rfl

/-- A1 `LifecycleValid`: a well-formed feed's JSON is a J1-valid value. -/
theorem lifecycle_valid (f : Feed) (h : LifecycleWF f) : FvdepAudit.Json.Spec.Valid f.toJson := by
  rw [feed_encode]
  exact feed_valid_layout f h.1

set_option maxRecDepth 8192 in
/-- A7 `LifecycleKindsExact`: each field's general type in `lifecycleTy` = A1's, written apart. -/
theorem lifecycle_kinds : kindTable "" [] lifecycleTy = lifecycleKinds := by rfl

/-! ## Bytes (A1 + A4 + A7 `lifecycleBytes`) -/

/-- Encoding refuses a feed outside schema 1, else gives its canonical text + LF. -/
theorem encode_lifecycle_iff (f : Feed) (b : ByteArray) :
    encodeLifecycle f = .ok b ↔ LifecycleWF f ∧ b = (print (feedLayout f)).push 0x0A := by
  have hc := lifecycle_check f
  unfold Feed.wellFormed at hc
  unfold encodeLifecycle
  cases hw : walk "" lifecycleTy [] f.toJson with
  | some
    e =>
    simp only [hw, Option.isNone_some, Bool.false_and, Bool.false_eq_true, false_iff] at hc
    simp [hc]
  | none =>
    cases hr : relational f with
    | some
      e =>
      simp only [hw, hr, Option.isNone_none, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
        false_iff] at hc
      simp [hc]
    | none =>
      simp only [hw, hr, Option.isNone_none, Bool.and_self, true_iff] at hc
      simp [hc, feed_encode, eq_comm]

/-- Encoding refuses with the first violation of the feed's layout: the walk's, else the first
relational one. -/
theorem encode_lifecycle_error (f : Feed) (e : DocError) :
    encodeLifecycle f = .error e ↔
      firstViolation lifecycleTy (feedLayout f) = some e ∨
        firstViolation lifecycleTy (feedLayout f) = none ∧
          (relationViolations f).head? = some e := by
  unfold encodeLifecycle firstViolation
  rw [feed_encode, walk_eq, relational_eq]
  cases (violations "" lifecycleTy [] (feedLayout f)).head? with
  | some e' => simp
  | none => cases (relationViolations f).head? <;> simp

/-- decode ∘ encode = id on well-formed feeds. -/
theorem lifecycle_bytes_encode (f : Feed) (h : LifecycleWF f) :
    decodeLifecycle ((print (feedLayout f)).push 0x0A) = .ok f := by
  unfold decodeLifecycle
  rw [dropFinalLF_push, FvdepAudit.Json.Proof.print_decode _ (feed_valid_layout f h.1)]
  simp only
  rw [(lifecycle_ok _ (feed_valid_layout f h.1) f).mpr ⟨h, rfl⟩]

/-- `decodeLifecycle` accepts exactly the bytes whose text (one final LF removed) J decodes to the
layout of a well-formed feed, and returns that feed. -/
theorem lifecycle_bytes_ok (b : ByteArray) (f : Feed) :
    decodeLifecycle b = .ok f ↔ decode (withoutFinalLF b) = .ok (feedLayout f) ∧ LifecycleWF f := by
  unfold decodeLifecycle
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    have hok := lifecycle_ok v (FvdepAudit.Json.Proof.decode_valid _ v hd) f
    simp only [Except.ok.injEq]
    cases ho : Feed.ofJson v with
    | ok f' =>
      rw [ho, Except.ok.injEq] at hok
      simp only [Except.ok.injEq, hok, and_comm]
    | error d =>
      rw [ho] at hok
      simp only [reduceCtorEq, false_iff] at hok ⊢
      exact fun ⟨h1, h2⟩ => hok ⟨h2, h1⟩

/-- A document refusal of `decodeLifecycle` = the first violation of the value J decodes from the
bytes (one final LF removed): the walk's, else the first relational one. -/
theorem lifecycle_bytes_doc (b : ByteArray) (e : DocError) :
    decodeLifecycle b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation lifecycleTy v = some e ∨
            ∃ f,
              FeedNodeWF f ∧
                firstViolation lifecycleTy v = none ∧
                v = feedLayout f ∧ (relationViolations f).head? = some e) := by
  unfold decodeLifecycle
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    simp only [Except.ok.injEq, exists_eq_left']
    exact
      Iff.trans (by cases Feed.ofJson v <;> simp)
        (lifecycle_error v (FvdepAudit.Json.Proof.decode_valid _ v hd) e)

/-- A text refusal of `decodeLifecycle` = J's refusal of the bytes (one final LF removed). -/
theorem lifecycle_bytes_text (b : ByteArray) (j : DecodeError) :
    decodeLifecycle b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j := by
  unfold decodeLifecycle
  rw [dropFinalLF_eq]
  cases decode (withoutFinalLF b) with
  | error j' => simp
  | ok v =>
    simp only [reduceCtorEq, iff_false]
    split <;> simp

/-! ## A2: the projection + the locator -/

theorem map_eq_iff {α β : Type} (g : α → β) :
    ∀ (xs : List α) (ys : List β),
      xs.map g = ys ↔ ys.length = xs.length ∧ ∀ x ∈ ys.zip xs, x.1 = g x.2
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    rw [List.map_cons, List.cons.injEq, map_eq_iff g xs ys]
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1.symm, h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨h1.symm, h2, h3⟩

/-- A2 `LifecycleExact`: `lifecycleOf` = the projection written apart. -/
theorem lifecycle_exact (i : IndexFile) (loc : ModuleId → EntryVersion → Option String) (f : Feed) :
    lifecycleOf i loc = f ↔ LifecycleS i loc f := by
  rcases f with ⟨tc, ns, ops, ps, rs⟩
  unfold lifecycleOf LifecycleS
  simp only [Feed.mk.injEq, map_eq_iff]
  constructor
  · rintro ⟨h1, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩, ⟨h5a, h5b⟩⟩
    exact ⟨h1.symm, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b⟩
  · rintro ⟨h1, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b⟩
    exact ⟨h1.symm, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩, ⟨h5a, h5b⟩⟩

/-- A2 `lifecycleLocator`: the locator = the first status row of (m, v): C5's counted compat
theorem there, when plain, spelled by its string components joined by `.`. -/
theorem locator_iff (rs : List (Entry × EntryStatus)) (m : ModuleId) (v : EntryVersion)
    (s : String) : locator rs m v = some s ↔ LocatorS rs m v s := by
  unfold locator LocatorS
  constructor
  · intro h
    obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp, pre, post, hrs, hpre⟩ := List.find?_eq_some_iff_append.mp hx
    obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.mp hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    cases hpl : FvdepCore.Package.Grammar.isPlainName t with
    | false => simp [hpl] at hs
    | true =>
      simp only [hpl, ↓reduceIte, Option.some.injEq] at hs
      have hplain := (FvdepAudit.Index.Rules.Proof.isPlainName_iff t).mp hpl
      obtain ⟨cs, hcs, -⟩ := id hplain
      have hcs' : FvdepAudit.Package.Grammar.Spec.compsS t = some cs := by
        rw [← FvdepAudit.Package.Grammar.Spelling.strComps_eq]
        exact hcs
      refine ⟨pre, x, post, hrs, ?_, hp.1, hp.2, t, cs, ht, hplain, hcs', ?_⟩
      · intro y hy hyb
        have hn := hpre y hy
        simp [hyb.1, hyb.2] at hn
      · rw [← hs, FvdepAudit.Package.Grammar.Spelling.nameText_plain t cs hcs']
  · rintro ⟨pre, x, post, rfl, hpre, hid, hver, t, cs, ht, hpl, hcs, rfl⟩
    have hfind :
      (pre ++ x :: post).find? (fun y => y.1.id == toString m && y.1.version == toString v) =
        some x := by
      refine List.find?_eq_some_iff_append.mpr ⟨by simp [hid, hver], pre, post, rfl, ?_⟩
      intro y hy
      have hn := hpre y hy
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      by_cases h1 : y.1.id = toString m
      · exact Or.inr fun h2 => hn ⟨h1, h2⟩
      · exact Or.inl h1
    rw [hfind]
    simp only [Option.bind_some, ht, (FvdepAudit.Index.Rules.Proof.isPlainName_iff t).mpr hpl,
      ↓reduceIte]
    rw [FvdepAudit.Package.Grammar.Spelling.nameText_plain t cs hcs]

end FvdepAudit.Lifecycle.Proof
