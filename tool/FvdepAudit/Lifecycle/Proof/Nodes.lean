import FvdepAudit.Index.Proof.Nodes
import FvdepAudit.Lifecycle.Spec

/-! The feed's nodes against their schema data (contract U11 A1, B1): each layout of a well-formed
node has no violation, and a value with none is such a layout; a profile id never parses as an
operation id (the B1 classes are disjoint). -/

namespace FvdepAudit.Lifecycle.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle
open FvdepCore.Index (Status Area EntryId labelTy)
open FvdepAudit.Doc.Spec FvdepAudit.Doc.Proof FvdepAudit.Lifecycle.Spec
open FvdepAudit.Index.Spec (statusText areaText)
open FvdepAudit.Index.Proof (keys_of_mem module_ok version_ok label_ok elems_ok_of elems_inv_of
  status_mem)
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

/-! ## B1: the two id classes are disjoint -/

theorem sym_char_ne_colon : ∀ s : Sym, s.char ≠ ':' := by decide

theorem seg_colon_free (g : Seg) : ':' ∉ g.chars := by
  intro hm
  simp only [Seg.chars, List.mem_cons, List.mem_map] at hm
  rcases hm with h | ⟨s, _, h⟩
  · exact sym_char_ne_colon _ h.symm
  · exact sym_char_ne_colon s h

theorem module_colon_free (m : ModuleId) : ':' ∉ m.chars := by
  intro hm
  unfold ModuleId.chars at hm
  rcases List.mem_append.mp hm with h | h
  · exact seg_colon_free _ h
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h (by decide)
    · refine join_free '_' ':' (by decide) _ ?_ h
      intro p hp
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
      exact seg_colon_free g

/-- B1: a profile id (U10 P2: it holds `:`) never parses as an operation id. -/
theorem parse_package_none {p : String} (h : FvdepAudit.Package.Grammar.Spec.PackageIdText p) :
    ModuleId.parse p = none := by
  cases hm : ModuleId.parse p with
  | none => rfl
  | some m =>
    exfalso
    obtain ⟨-, e, eco, scope, pkg, ver, var, hs, -⟩ := h
    have hmem : ':' ∈ p.toList := by
      rw [hs]
      simp
    rw [← ModuleId.toString_parse hm] at hmem
    change ':' ∈ (String.ofList m.chars).toList at hmem
    rw [String.toList_ofList] at hmem
    exact module_colon_free m hmem

/-- B1: the extraction reads a well-formed id back. -/
theorem entryIdOf_text {id : EntryId} (h : IdWF id) : entryIdOf (idText id) = id := by
  cases id with
  | operation m => simp [entryIdOf, idText, ModuleId.parse_toString]
  | profile q => simp [entryIdOf, idText, parse_package_none h]

/-! ## Ids, notices -/

theorem entryId_ok {tag : String} {p : List PathSeg} {id : EntryId} (h : IdWF id) :
    violations tag (.scalar [.str] .entryId) p (.str (idText id)) = [] := by
  have hr : ruleHolds .entryId (.str (idText id)) := by
    cases id with
    | operation m => exact ⟨toString m, rfl, .inl ⟨m, rfl, h⟩⟩
    | profile q => exact ⟨q, rfl, .inr h⟩
  simp [violations, resolveSpec, leafSpec, kindOf, hr]

theorem entryId_of_ok {tag : String} {p : List PathSeg} {v : Value}
    (h : violations tag (.scalar [.str] .entryId) p v = []) :
    ∃ id, IdWF id ∧ v = .str (idText id) := by
  have hr := scalar_ok (t := .scalar [.str] .entryId) rfl h
  simp only [ruleHolds, EntryIdText] at hr
  obtain ⟨s, rfl, hs⟩ := hr
  rcases hs with ⟨m, rfl, hm⟩ | hq
  · exact ⟨.operation m, hm, rfl⟩
  · exact ⟨.profile s, hq, rfl⟩

theorem notice_layout_ok {tag : String} {p : List PathSeg} (n : Notice) (h : NoticeNodeWF n) :
    violations tag noticeTy p (noticeLayout n) = [] := by
  rcases n with ⟨id, x, r, rep⟩
  obtain ⟨hid, hx, hr, hrep⟩ := h
  have e2 : violations tag (.scalar [.str] .reason) (p ++ [.key "reason"]) (.str r) = [] := by
    simp [violations, resolveSpec, leafSpec, kindOf, ruleHolds, hr]
  have e3 :
    violations tag (.scalar [.null, .str] .versionOrNull) (p ++ [.key "replacement"])
        (optVersionLayout rep) =
      [] := by
    cases rep with
    | none => simp [violations, resolveSpec, leafSpec, kindOf, ruleHolds, optVersionLayout]
    | some
      y =>
      have hy : ruleHolds .versionOrNull (.str (toString y)) := .inr ⟨y, rfl, hrep y rfl⟩
      simp [violations, resolveSpec, leafSpec, kindOf, optVersionLayout, hy]
  have hmv :
    memberViolations tag
        [("id", .scalar [.str] .entryId), ("reason", .scalar [.str] .reason),
          ("replacement", .scalar [.null, .str] .versionOrNull),
          ("version", .scalar [.str] .version)]
        p
        [("id", .str (idText id)), ("reason", .str r), ("replacement", optVersionLayout rep),
          ("version", .str (toString x))] =
      [] := by
    simp [memberViolations, List.lookup, entryId_ok hid, e2, e3, version_ok hx]
  simp [violations, noticeTy, resolveSpec, noticeLayout, discSpec, unknownSpec, missingSpec, hmv]

theorem notice_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag noticeTy p v = []) : ∃ n, NoticeNodeWF n ∧ v = noticeLayout n := by
  obtain ⟨ms, rfl, hkeys, hmem, -⟩ := obj_plain hk (by decide) h
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain rfl : r4 = [] := List.map_eq_nil_iff.mp h4
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4⟩ := hmem
  obtain ⟨id, hid, rfl⟩ := entryId_of_ok g1
  have c2 := scalar_ok (t := .scalar [.str] .reason) rfl g2
  simp only [ruleHolds] at c2
  obtain ⟨r, rfl, hr⟩ := c2
  have c3 := scalar_ok (t := .scalar [.null, .str] .versionOrNull) rfl g3
  simp only [ruleHolds] at c3
  have c4 := scalar_ok (t := .scalar [.str] .version) rfl g4
  simp only [ruleHolds] at c4
  obtain ⟨x, rfl, hx⟩ := c4
  rcases c3 with rfl | ⟨y, rfl, hy⟩
  · exact ⟨⟨id, x, r, none⟩, ⟨hid, hx, hr, by simp⟩, rfl⟩
  · exact ⟨⟨id, x, r, some y⟩, ⟨hid, hx, hr, by simpa using hy⟩, rfl⟩

/-! ## Operations (one compat leaf) -/

theorem compat_layout_ok {tag : String} {p : List PathSeg} (c : Option Compat)
    (h : ∀ x, c = some x → CompatWF x) :
    violations tag (.scalar [.null, .obj] .feedCompat) p (compatLayout c) = [] := by
  cases c with
  | none => simp [violations, resolveSpec, compatLayout, leafSpec, kindOf, ruleHolds]
  | some x =>
    obtain ⟨hv, hl⟩ := h x rfl
    have hr :
      ruleHolds .feedCompat
        (.obj
          [("status", .str (statusText x.status)), ("theorem", locatorLayout x.locator),
            ("version", .str (toString x.version))]) := by
      refine
        .inr ⟨statusText x.status, locatorLayout x.locator, x.version, rfl, status_mem _, ?_, hv⟩
      cases hloc : x.locator with
      | none => exact .inl rfl
      | some s => exact .inr ⟨s, rfl, hl s hloc⟩
    simp [violations, resolveSpec, compatLayout, leafSpec, kindOf, hr]

theorem compat_of_ok {tag : String} {p : List PathSeg} {v : Value}
    (h : violations tag (.scalar [.null, .obj] .feedCompat) p v = []) :
    ∃ c, (∀ x, c = some x → CompatWF x) ∧ v = compatLayout c := by
  have hr := scalar_ok (t := .scalar [.null, .obj] .feedCompat) rfl h
  rcases hr with rfl | ⟨st, t, x, rfl, hst, ht, hv⟩
  · exact ⟨none, by simp, rfl⟩
  · have hs : ∃ s : Status, statusText s = st := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst
      rcases hst with rfl | rfl | rfl
      · exact ⟨.«open», rfl⟩
      · exact ⟨.proven, rfl⟩
      · exact ⟨.trusts, rfl⟩
    obtain ⟨s, rfl⟩ := hs
    rcases ht with rfl | ⟨q, rfl, hq⟩
    · exact ⟨some ⟨x, s, none⟩, by simpa [CompatWF] using hv, rfl⟩
    · exact ⟨some ⟨x, s, some q⟩, by simpa [CompatWF, hq] using hv, rfl⟩

theorem op_layout_ok {tag : String} {p : List PathSeg} (o : Op) (h : OpWF o) :
    violations tag opTy p (opLayout o) = [] := by
  rcases o with ⟨m, x, c⟩
  obtain ⟨hm, hx, hc⟩ := h
  have e1 := compat_layout_ok (tag := tag) (p := p ++ [.key "compat"]) c hc
  have hmv :
    memberViolations tag
        [("compat", .scalar [.null, .obj] .feedCompat), ("id", .scalar [.str] .moduleId),
          ("version", .scalar [.str] .version)]
        p [("compat", compatLayout c), ("id", .str (toString m)), ("version", .str (toString x))] =
      [] := by
    simp [memberViolations, List.lookup, e1, module_ok hm, version_ok hx]
  simp [violations, opTy, resolveSpec, opLayout, discSpec, unknownSpec, missingSpec, hmv]

theorem op_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag opTy p v = []) : ∃ o, OpWF o ∧ v = opLayout o := by
  obtain ⟨ms, rfl, hkeys, hmem, -⟩ := obj_plain hk (by decide) h
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain rfl : r3 = [] := List.map_eq_nil_iff.mp h3
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3⟩ := hmem
  obtain ⟨c, hc, rfl⟩ := compat_of_ok g1
  have c2 := scalar_ok (t := .scalar [.str] .moduleId) rfl g2
  simp only [ruleHolds] at c2
  obtain ⟨m, rfl, hm⟩ := c2
  have c3 := scalar_ok (t := .scalar [.str] .version) rfl g3
  simp only [ruleHolds] at c3
  obtain ⟨x, rfl, hx⟩ := c3
  exact ⟨⟨m, x, c⟩, ⟨hm, hx, hc⟩, rfl⟩

/-! ## Profile rows -/

theorem area_mem (a : Area) : areaText a ∈ ["preview", "published"] := by cases a <;> decide

theorem profile_layout_ok {tag : String} {p : List PathSeg} (r : Profile) (h : ProfileWF r) :
    violations tag profileTy p (profileLayout r) = [] := by
  rcases r with ⟨a, q, x⟩
  obtain ⟨hq, hx⟩ := h
  have e1 :
    violations tag (.scalar [.str] (.oneOf ["preview", "published"])) (p ++ [.key "area"])
        (.str (areaText a)) =
      [] := by
    have hr : ruleHolds (.oneOf ["preview", "published"]) (.str (areaText a)) :=
      ⟨areaText a, rfl, area_mem a⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have e2 : violations tag (.scalar [.str] .packageId) (p ++ [.key "id"]) (.str q) = [] := by
    have hr : ruleHolds .packageId (.str q) := ⟨q, rfl, hq⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have hmv :
    memberViolations tag
        [("area", .scalar [.str] (.oneOf ["preview", "published"])),
          ("id", .scalar [.str] .packageId), ("version", .scalar [.str] .version)]
        p [("area", .str (areaText a)), ("id", .str q), ("version", .str (toString x))] =
      [] := by
    simp [memberViolations, List.lookup, e1, e2, version_ok hx]
  simp [violations, profileTy, resolveSpec, profileLayout, discSpec, unknownSpec, missingSpec, hmv]

theorem profile_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag profileTy p v = []) : ∃ r, ProfileWF r ∧ v = profileLayout r := by
  obtain ⟨ms, rfl, hkeys, hmem, -⟩ := obj_plain hk (by decide) h
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain rfl : r3 = [] := List.map_eq_nil_iff.mp h3
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3⟩ := hmem
  have c1 := scalar_ok (t := .scalar [.str] (.oneOf ["preview", "published"])) rfl g1
  simp only [ruleHolds] at c1
  obtain ⟨s, rfl, hs⟩ := c1
  have ha : ∃ a : Area, areaText a = s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨.preview, rfl⟩
    · exact ⟨.published, rfl⟩
  obtain ⟨a, rfl⟩ := ha
  have c2 := scalar_ok (t := .scalar [.str] .packageId) rfl g2
  simp only [ruleHolds] at c2
  obtain ⟨q, rfl, hq⟩ := c2
  have c3 := scalar_ok (t := .scalar [.str] .version) rfl g3
  simp only [ruleHolds] at c3
  obtain ⟨x, rfl, hx⟩ := c3
  exact ⟨⟨a, q, x⟩, ⟨hq, hx⟩, rfl⟩

/-! ## Removed records (B1: `kind` discriminates the id's grammar) -/

theorem kind_mem (id : EntryId) : kindText id ∈ ["operation", "profile"] := by
  cases id
  · show "operation" ∈ ["operation", "profile"]
    decide
  · show "profile" ∈ ["operation", "profile"]
    decide

theorem removed_layout_ok {tag : String} {p : List PathSeg} (r : Removed) (h : RemovedNodeWF r) :
    violations tag removedTy p (removedLayout r) = [] := by
  rcases r with ⟨id, x, c, t⟩
  obtain ⟨hid, hx, ht⟩ := h
  have e1 :
    violations (kindText id)
        (.byTag [("operation", .scalar [.str] .moduleId), ("profile", .scalar [.str] .packageId)])
        (p ++ [.key "id"]) (.str (idText id)) =
      [] := by
    cases id with
    | operation m =>
      have hr : ruleHolds .moduleId (.str (toString m)) := ⟨m, rfl, hid⟩
      simp [violations, resolveSpec, List.lookup, leafSpec, kindOf, kindText, idText, hr]
    | profile q =>
      have hr : ruleHolds .packageId (.str q) := ⟨q, rfl, hid⟩
      simp [violations, resolveSpec, List.lookup, leafSpec, kindOf, kindText, idText, hr]
  have e2 :
    violations (kindText id) (.scalar [.str] .commit) (p ++ [.key "last_commit"])
        (.str (toString c)) =
      [] := by
    have hc : ruleHolds .commit (.str (toString c)) := ⟨c, rfl⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hc]
  have hmv :
    memberViolations (kindText id)
        [("id",
            .byTag
              [("operation", .scalar [.str] .moduleId), ("profile", .scalar [.str] .packageId)]),
          ("last_commit", .scalar [.str] .commit), ("toolchain", labelTy),
          ("version", .scalar [.str] .version)]
        p
        [("id", .str (idText id)), ("kind", .str (kindText id)), ("last_commit", .str (toString c)),
          ("toolchain", .str t), ("version", .str (toString x))] =
      [] := by
    simp [memberViolations, List.lookup, e1, e2, label_ok ht, version_ok hx]
  simp [violations, removedTy, resolveSpec, removedLayout, discSpec, List.lookup, kind_mem id,
    unknownSpec, missingSpec, hmv]

theorem removed_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag removedTy p v = []) : ∃ r, RemovedNodeWF r ∧ v = removedLayout r := by
  obtain ⟨ms, rfl, st, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := removedTy) rfl h
  obtain ⟨hst, hstm, rfl⟩ := disc_ok_str hd
  obtain ⟨hasc, -⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["id", "kind", "last_commit", "toolchain", "version"] := by
    refine obj_keys ?_ hunk hmiss _ (by decide) ?_ hasc
    · intro k hk'
      simp only [List.mem_singleton] at hk'
      subst hk'
      simp [hst]
    · intro k
      simp only [List.map, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      constructor <;> intro hk' <;> rcases hk' with h' | h' | h' | h' | h' <;> subst h' <;> simp
  clear hunk hmiss hd hasc
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain ⟨a5, r5, rfl, h5⟩ := map_fst_cons h4
  obtain rfl : r5 = [] := List.map_eq_nil_iff.mp h5
  simp [List.lookup] at hst
  subst hst
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g3, g4, g5⟩ := hmem
  have c3 := scalar_ok (t := .scalar [.str] .commit) rfl g3
  simp only [ruleHolds] at c3
  obtain ⟨c, rfl⟩ := c3
  have c4 := scalar_ok (t := labelTy) rfl g4
  simp only [ruleHolds] at c4
  obtain ⟨t, rfl, ht⟩ := c4
  have c5 := scalar_ok (t := .scalar [.str] .version) rfl g5
  simp only [ruleHolds] at c5
  obtain ⟨x, rfl, hx⟩ := c5
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hstm
  rcases hstm with rfl | rfl
  · have c1 :=
      scalar_ok (tag := "operation") (t :=
        .byTag [("operation", .scalar [.str] .moduleId), ("profile", .scalar [.str] .packageId)])
        rfl g1
    simp only [ruleHolds] at c1
    obtain ⟨m, rfl, hm⟩ := c1
    exact ⟨⟨.operation m, x, c, t⟩, ⟨hm, hx, ht⟩, rfl⟩
  · have c1 :=
      scalar_ok (tag := "profile") (t :=
        .byTag [("operation", .scalar [.str] .moduleId), ("profile", .scalar [.str] .packageId)])
        rfl g1
    simp only [ruleHolds] at c1
    obtain ⟨q, rfl, hq⟩ := c1
    exact ⟨⟨.profile q, x, c, t⟩, ⟨hq, hx, ht⟩, rfl⟩

/-! ## Arrays + the root -/

theorem keys_op (a b : Op) :
    keysSpec (opLayout a) (opLayout b) =
      some (toString a.id, toString a.version, toString b.id, toString b.version) := by
  simp [keysSpec, strAtSpec, atPath, opLayout, List.lookup]

theorem ops_misorders_iff (p : List PathSeg) :
    ∀ (i : Nat) (ops : List Op), misordersSpec p i (ops.map opLayout) = [] ↔ OpsAscend ops
  | _, [] => by simp [misordersSpec, OpsAscend]
  | _, [_] => by simp [misordersSpec, OpsAscend]
  | i, a :: b :: rest => by
    have ih := ops_misorders_iff p (i + 1) (b :: rest)
    simp only [List.map_cons] at ih
    by_cases h :
      IdVersionBefore (toString a.id) (toString a.version) (toString b.id) (toString b.version)
    · simp [misordersSpec, keys_op, OpsAscend, h, ih]
    · simp [misordersSpec, keys_op, OpsAscend, h]

theorem keys_profile (a b : Profile) :
    keysSpec (profileLayout a) (profileLayout b) =
      some (a.id, toString a.version, b.id, toString b.version) := by
  simp [keysSpec, strAtSpec, atPath, profileLayout, List.lookup]

theorem profiles_misorders_iff (p : List PathSeg) :
    ∀ (i : Nat) (rs : List Profile),
      misordersSpec p i (rs.map profileLayout) = [] ↔ ProfilesAscend rs
  | _, [] => by simp [misordersSpec, ProfilesAscend]
  | _, [_] => by simp [misordersSpec, ProfilesAscend]
  | i, a :: b :: rest => by
    have ih := profiles_misorders_iff p (i + 1) (b :: rest)
    simp only [List.map_cons] at ih
    by_cases h : IdVersionBefore a.id (toString a.version) b.id (toString b.version)
    · simp [misordersSpec, keys_profile, ProfilesAscend, h, ih]
    · simp [misordersSpec, keys_profile, ProfilesAscend, h]

/-- `LifecycleSchemaExact`'s layout half: a well-formed node tree has no violation. -/
theorem feed_layout_ok (f : Feed) (h : FeedNodeWF f) :
    violations "" lifecycleTy [] (feedLayout f) = [] := by
  rcases f with ⟨tc, ns, ops, ps, rs⟩
  obtain ⟨ht, hns, hops, hasc, hps, hpasc, hrs⟩ := h
  have e1 :
    violations "" (.arr [.arr] noticeTy noticeTy .any) [.key "notices"]
        (.arr (ns.map noticeLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of noticeTy noticeLayout NoticeNodeWF (fun _ _ n hn => notice_layout_ok n hn) "" _ 0
          ns hns]
  have e2 :
    violations "" (.arr [.arr] opTy opTy .idVersion) [.key "operations"] (.arr (ops.map opLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec, (ops_misorders_iff _ 1 ops).mpr hasc,
      elems_ok_of opTy opLayout OpWF (fun _ _ o ho => op_layout_ok o ho) "" _ 0 ops hops]
  have e3 :
    violations "" (.arr [.arr] profileTy profileTy .idVersion) [.key "profiles"]
        (.arr (ps.map profileLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec, (profiles_misorders_iff _ 1 ps).mpr hpasc,
      elems_ok_of profileTy profileLayout ProfileWF (fun _ _ r hr => profile_layout_ok r hr) "" _ 0
          ps hps]
  have e4 :
    violations "" (.arr [.arr] removedTy removedTy .any) [.key "removed"]
        (.arr (rs.map removedLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of removedTy removedLayout RemovedNodeWF (fun _ _ r hr => removed_layout_ok r hr) ""
          _ 0 rs hrs]
  have hmv :
    memberViolations ""
        [("notices", .arr [.arr] noticeTy noticeTy .any),
          ("operations", .arr [.arr] opTy opTy .idVersion),
          ("profiles", .arr [.arr] profileTy profileTy .idVersion),
          ("removed", .arr [.arr] removedTy removedTy .any), ("toolchain", labelTy)]
        []
        [("notices", .arr (ns.map noticeLayout)), ("operations", .arr (ops.map opLayout)),
          ("profiles", .arr (ps.map profileLayout)), ("removed", .arr (rs.map removedLayout)),
          ("schema", .int 1), ("toolchain", .str tc)] =
      [] := by
    simp [memberViolations, List.lookup, e1, e2, e3, e4, label_ok ht]
  simp only [violations, lifecycleTy, resolveSpec, feedLayout, discSpec, List.lookup]
  simp [kindOf, unknownSpec, missingSpec, hmv]

/-- `LifecycleSchemaExact`'s hard half: a value with no violation is a well-formed node tree's
layout. -/
theorem feed_of_ok {v : Value} (hk : keysAscend v = true)
    (h : violations "" lifecycleTy [] v = []) : ∃ f, FeedNodeWF f ∧ v = feedLayout f := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := lifecycleTy) rfl h
  obtain ⟨hsch, rfl, rfl⟩ := disc_ok_int hd
  obtain ⟨hasc, hkm⟩ := keysAscend_obj hk
  have hkeys :
    ms.map (·.1) = ["notices", "operations", "profiles", "removed", "schema", "toolchain"] := by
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
  have k1 := keys_of_mem hkm (k := "notices") (v := a1) (by simp)
  have k2 := keys_of_mem hkm (k := "operations") (v := a2) (by simp)
  have k3 := keys_of_mem hkm (k := "profiles") (v := a3) (by simp)
  have k4 := keys_of_mem hkm (k := "removed") (v := a4) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4, g6⟩ := hmem
  obtain ⟨xs1, rfl, hel1, -⟩ := viol_arr (t := .arr [.arr] noticeTy noticeTy .any) rfl g1
  obtain ⟨ns, rfl, hns⟩ :=
    elems_inv_of noticeTy noticeLayout NoticeNodeWF (fun _ _ v hk h => notice_of_ok hk h) _ _ 0 xs1
      (by simpa [keysAscend] using k1) hel1
  obtain ⟨xs2, rfl, hel2, hord2⟩ := viol_arr (t := .arr [.arr] opTy opTy .idVersion) rfl g2
  obtain ⟨ops, rfl, hops⟩ :=
    elems_inv_of opTy opLayout OpWF (fun _ _ v hk h => op_of_ok hk h) _ _ 0 xs2
      (by simpa [keysAscend] using k2) hel2
  have hasc := (ops_misorders_iff _ 1 ops).mp (by simpa [orderSpec] using hord2)
  obtain ⟨xs3, rfl, hel3, hord3⟩ :=
    viol_arr (t := .arr [.arr] profileTy profileTy .idVersion) rfl g3
  obtain ⟨ps, rfl, hps⟩ :=
    elems_inv_of profileTy profileLayout ProfileWF (fun _ _ v hk h => profile_of_ok hk h) _ _ 0 xs3
      (by simpa [keysAscend] using k3) hel3
  have hpasc := (profiles_misorders_iff _ 1 ps).mp (by simpa [orderSpec] using hord3)
  obtain ⟨xs4, rfl, hel4, -⟩ := viol_arr (t := .arr [.arr] removedTy removedTy .any) rfl g4
  obtain ⟨rs, rfl, hrs⟩ :=
    elems_inv_of removedTy removedLayout RemovedNodeWF (fun _ _ v hk h => removed_of_ok hk h) _ _ 0
      xs4 (by simpa [keysAscend] using k4) hel4
  have c6 := scalar_ok (t := labelTy) rfl g6
  simp only [ruleHolds] at c6
  obtain ⟨tc, rfl, ht⟩ := c6
  exact ⟨⟨tc, ns, ops, ps, rs⟩, ⟨ht, hns, hops, hasc, hps, hpasc, hrs⟩, rfl⟩

end FvdepAudit.Lifecycle.Proof
