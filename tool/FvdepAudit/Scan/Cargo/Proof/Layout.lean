import FvdepAudit.Package.Grammar.Proof
import FvdepAudit.Scan.Cargo.Spec
import FvdepAudit.Scan.Layout.Proof

/-! F3's layout (C1, C2, C3, C7, L1): the shipped checks + records (`FvdepCore.Scan.Cargo`) decide
`FvdepAudit.Scan.Cargo.Spec`'s forms. -/

namespace FvdepAudit.Scan.Cargo.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Cargo
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Cargo.Spec
open FvdepCore.Scan.Toml (Value)

/-! ## Texts -/

theorem prefix_iff (p s : String) : p.toList.isPrefixOf s.toList = true ↔ ∃ u, s = p ++ u := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨String.ofList t, String.toList_inj.mp (by simp [String.toList_append, ht])⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.toList, by simp [String.toList_append]⟩

theorem registry_iff (s : String) :
    ("registry+".toList.isPrefixOf s.toList || "sparse+".toList.isPrefixOf s.toList) = true ↔
      RegistryS s := by
  simp only [Bool.or_eq_true, prefix_iff, RegistryS]
  constructor
  · rintro (⟨u, h⟩ | ⟨u, h⟩)
    · exact ⟨u, Or.inl h⟩
    · exact ⟨u, Or.inr h⟩
  · rintro ⟨u, h | h⟩
    · exact Or.inl ⟨u, h⟩
    · exact Or.inr ⟨u, h⟩

theorem git_iff (s : String) :
    ("git+".toList.isPrefixOf s.toList && s.toList.contains '#') = true ↔ GitS s := by
  simp only [Bool.and_eq_true, prefix_iff, List.contains_iff_mem, GitS]
  constructor
  · rintro ⟨⟨w, rfl⟩, hm⟩
    have hw : '#' ∈ w.toList := by
      simp only [String.toList_append, List.mem_append] at hm
      rcases hm with hm | hm
      · simp at hm
      · exact hm
    obtain ⟨a, b, hab⟩ := List.append_of_mem hw
    refine ⟨String.ofList a, String.ofList b, ?_⟩
    apply String.toList_inj.mp
    simp [String.toList_append, hab]
  · rintro ⟨u, c, rfl⟩
    exact ⟨⟨u ++ "#" ++ c, by simp [String.append_assoc]⟩, by simp [String.toList_append]⟩

theorem not_registry_git {s : String} (h : RegistryS s) : ¬GitS s := by
  obtain ⟨u, hu⟩ := h
  rintro ⟨g, c, rfl⟩
  rcases hu with hu | hu
  · have := congrArg (fun t : String => t.toList.take 1) hu
    simp [String.toList_append] at this
  · have := congrArg (fun t : String => t.toList.take 1) hu
    simp [String.toList_append] at this

theorem registry_false {s : String} (hr : ¬RegistryS s) :
    ("registry+".toList.isPrefixOf s.toList || "sparse+".toList.isPrefixOf s.toList) = false := by
  cases h : ("registry+".toList.isPrefixOf s.toList || "sparse+".toList.isPrefixOf s.toList)
  · rfl
  · exact absurd ((registry_iff s).mp h) hr

theorem git_false {s : String} (hg : ¬GitS s) :
    ("git+".toList.isPrefixOf s.toList && s.toList.contains '#') = false := by
  cases h : ("git+".toList.isPrefixOf s.toList && s.toList.contains '#')
  · rfl
  · exact absurd ((git_iff s).mp h) hg

theorem srcClass_registry {s : String} (hr : RegistryS s) : srcClass s = some .registry := by
  unfold srcClass
  rw [(registry_iff s).mpr hr]
  rfl

theorem srcClass_git {s : String} (hr : ¬RegistryS s) (hg : GitS s) : srcClass s = some .git := by
  unfold srcClass
  rw [registry_false hr, (git_iff s).mpr hg]
  rfl

theorem srcClass_none {s : String} (hr : ¬RegistryS s) (hg : ¬GitS s) : srcClass s = none := by
  unfold srcClass
  rw [registry_false hr, git_false hg]
  rfl

theorem srcClass_isSome (s : String) : (srcClass s).isSome = true ↔ SourceS s := by
  by_cases hr : RegistryS s
  · simp [srcClass_registry hr, SourceS, hr]
  · by_cases hg : GitS s
    · simp [srcClass_git hr hg, SourceS, hg]
    · simp [srcClass_none hr hg, SourceS, hr, hg]

theorem clsOf_some {s : String} (h : SourceS s) : clsOf (some s) = classS s := by
  by_cases hr : RegistryS s
  · simp [clsOf, srcClass_registry hr, classS, hr]
  · simp [clsOf, srcClass_git hr (h.resolve_left hr), classS, hr]

theorem classS_ne {s : String} : classS s ≠ .localTree := by
  unfold classS
  split <;> simp

theorem hex64_iff (s : String) : hex64 s = true ↔ Hex64S s := by
  simp [hex64, Hex64S, List.all_eq_true, FvdepAudit.Package.Grammar.Proof.hexChar_iff]

/-! ## Members + records -/

theorem versionChk_ok (v : Value) : versionChk v = .ok () ↔ ∃ s, v = .str s ∧ s ≠ "" := by
  cases v with
  | str s =>
    simp only [versionChk, str, bind, Except.bind, Value.str.injEq, exists_eq_left']
    by_cases h : s = ""
    · subst h
      simp
    · have : s.isEmpty = false := by simpa [String.isEmpty_iff] using h
      simp [this, h]
  | _ => simp [versionChk, str, bind, Except.bind]

theorem sourceChk_ok (v : Value) : sourceChk v = .ok () ↔ ∃ s, v = .str s ∧ SourceS s := by
  cases v with
  | str s =>
    simp only [sourceChk, str, bind, Except.bind, Value.str.injEq, exists_eq_left']
    rw [← srcClass_isSome]
    cases (srcClass s).isSome <;> simp
  | _ => simp [sourceChk, str, bind, Except.bind]

theorem checksumChk_ok (v : Value) : checksumChk v = .ok () ↔ ∃ s, v = .str s ∧ Hex64S s := by
  cases v with
  | str s =>
    simp only [checksumChk, str, bind, Except.bind, Value.str.injEq, exists_eq_left']
    rw [← hex64_iff]
    cases hex64 s <;> simp
  | _ => simp [checksumChk, str, bind, Except.bind]

theorem pkg_corr : Corr pkgRules pkgRulesS :=
  ⟨⟨rfl, unit_str, rfl, versionChk_ok, rfl, sourceChk_ok, rfl, checksumChk_ok, rfl, strsChk_ok,
      trivial⟩,
    rfl⟩

theorem pkg_ok (v : Value) (p : Pkg) : pkg v = .ok p ↔ PkgS v p := by
  constructor
  · intro h
    cases v with
    | tbl kvs =>
      simp only [pkg, tbl, bind, Except.bind] at h
      cases hp : pass pkgRules kvs with
      | error e =>
        rw [hp] at h; cases h
      | ok u =>
        rw [hp] at h
        have hps :=
          (pass_iff pkg_corr kvs).mp
            (by
              cases u; exact hp)
        cases hn : need kvs "name" with
        | error e =>
          rw [hn] at h; cases h
        | ok u1 =>
          rw [hn] at h
          cases hv : need kvs "version" with
          | error e =>
            rw [hv] at h; cases h
          | ok u2 =>
            rw [hv] at h
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            have hn' :=
              (need_ok kvs "name").mp
                (by
                  cases u1; exact hn)
            have hv' :=
              (need_ok kvs "version").mp
                (by
                  cases u2; exact hv)
            obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp hn'
            obtain ⟨wv, hwv⟩ := Option.isSome_iff_exists.mp hv'
            obtain ⟨sn, rfl⟩ : IsStr wn := pass_lookup hps rfl hwn
            obtain ⟨sv, rfl, -⟩ : ∃ s, wv = .str s ∧ s ≠ "" := pass_lookup hps rfl hwv
            refine ⟨kvs, rfl, hps, ?_, ?_, ?_, ?_, ?_⟩
            · simp [StrAt, getStr, hwn]
            · simp [StrAt, getStr, hwv]
            · cases hs : kvs.lookup "source" with
              | none => simp [OptStrAt, getStr?, hs]
              | some
                w =>
                obtain ⟨s, rfl, -⟩ : ∃ s, w = .str s ∧ SourceS s := pass_lookup hps rfl hs
                simp [OptStrAt, getStr?, hs]
            · cases hs : kvs.lookup "checksum" with
              | none => simp [OptStrAt, getStr?, hs]
              | some
                w =>
                obtain ⟨s, rfl, -⟩ : ∃ s, w = .str s ∧ Hex64S s := pass_lookup hps rfl hs
                simp [OptStrAt, getStr?, hs]
            · cases hs : kvs.lookup "dependencies" with
              | none => exact Or.inl ⟨hs, by simp [getArr, hs, strs]⟩
              | some w =>
                obtain ⟨xs, rfl, hxs⟩ : IsStrs w := pass_lookup hps rfl hs
                refine Or.inr ?_
                simp only [getArr, hs]
                rw [← strs_arr hxs]
    | _ => simp [pkg, tbl, bind, Except.bind] at h
  · rintro ⟨kvs, rfl, hps, hn, hv, hs, hc, hd⟩
    have hp := (pass_iff pkg_corr kvs).mpr hps
    have hn' : need kvs "name" = .ok () :=
      (need_ok kvs "name").mpr
        (by
          simp [StrAt] at hn; simp [hn])
    have hv' : need kvs "version" = .ok () :=
      (need_ok kvs "version").mpr
        (by
          simp [StrAt] at hv; simp [hv])
    simp only [pkg, tbl, bind, Except.bind, hp, hn', hv', pure, Except.pure, Except.ok.injEq]
    rw [getStr_eq hn, getStr_eq hv, getStr?_eq hs, getStr?_eq hc, getArr_strs hd]

theorem mapError_ok {α : Type} (g : String → String) (r : Except String α) (a : α) :
    r.mapError g = .ok a ↔ r = .ok a := by cases r <;> simp [Except.mapError]

theorem records_ok (pre : String) (v : Option Value) (ps : List Pkg) :
    records pre v = .ok ps ↔ RecordsS v ps := by
  match v with
  | some (.arr xs) =>
    simp only [records, RecordsS]
    rw [mapError_ok, mapAt_ok]
    exact and_congr_right fun _ => forall₂_congr fun q _ => pkg_ok q.1 q.2
  | some (.str _) => simp [records, RecordsS, eq_comm]
  | some (.int _) => simp [records, RecordsS, eq_comm]
  | some (.bool _) => simp [records, RecordsS, eq_comm]
  | some (.tbl _) => simp [records, RecordsS, eq_comm]
  | none => simp [records, RecordsS, eq_comm]

theorem unused_ok (kvs : List (String × Value)) (us : List Pkg) :
    unused kvs = .ok us ↔ UnusedS kvs us := by
  unfold unused UnusedS
  cases kvs.lookup "patch" with
  | none => simp [eq_comm]
  | some v =>
    cases v with
    | tbl p => exact records_ok _ _ _
    | _ => simp [eq_comm]

theorem patchChk_ok (v : Value) :
    patchChk v = .ok () ↔ ∃ kvs, v = .tbl kvs ∧ PassS ⟨[("unused", IsArr)], []⟩ kvs := by
  have hc : Corr ⟨[("unused", fun w => unit (arr w))], []⟩ ⟨[("unused", IsArr)], []⟩ :=
    ⟨⟨rfl, unit_arr, trivial⟩, rfl⟩
  cases v with
  | tbl kvs =>
    simp only [patchChk, tbl, bind, Except.bind, Value.tbl.injEq, exists_eq_left']
    exact pass_iff hc kvs
  | _ => simp [patchChk, tbl, bind, Except.bind]

theorem metaChk_ok (v : Value) :
    metaChk v = .ok () ↔ ∃ kvs, v = .tbl kvs ∧ ∀ kv ∈ kvs, IsStr kv.2 := by
  cases v with
  | tbl kvs =>
    simp only [metaChk, tbl, bind, Except.bind, Value.tbl.injEq, exists_eq_left']
    rw [allOk_iff]
    exact forall₂_congr fun kv _ => by rw [under_ok, unit_str]
  | _ => simp [metaChk, tbl, bind, Except.bind]

theorem top_corr : Corr topRules topRulesS :=
  ⟨⟨rfl, fun _ => by simp, rfl, unit_arr, rfl, patchChk_ok, rfl, metaChk_ok, trivial⟩, rfl⟩

theorem version_ok (kvs : List (String × Value)) : version kvs = .ok () ↔ VersionS kvs := by
  unfold version VersionS
  cases kvs.lookup "version" with
  | none => simp
  | some v =>
    cases v with
    | int n =>
      by_cases h3 : n = 3
      · subst h3
        simp [isVersion]
      · by_cases h4 : n = 4
        · subst h4
          simp [isVersion]
        · simp [isVersion, h3, h4]
    | _ => simp [isVersion]

end FvdepAudit.Scan.Cargo.Proof
