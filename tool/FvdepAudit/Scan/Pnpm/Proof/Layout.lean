import FvdepAudit.Scan.Pnpm.Proof.Groups

/-! F1's layout (N1–N5): each shipped member check decides its spec form (`Corr` + `pass_iff`), a
document's version + members (`layout_iff`), each section's records = the spec's (`docS_iff`). -/

namespace FvdepAudit.Scan.Pnpm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Pnpm
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Pnpm.Spec
open FvdepCore.Scan.Yaml (Node)

/-! ## Results -/

theorem ok_bind {α β : Type} (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl

theorem bindU_ok {β : Type} (a : Except String Unit) (f : Unit → Except String β) (r : β) :
    (a >>= f) = .ok r ↔ a = .ok () ∧ f () = .ok r := by
  rcases a with e | ⟨⟩ <;> simp [bind, Except.bind]

theorem hasS_iff (ms : List (String × Node)) (k : String) :
    HasS ms k ↔ (ms.lookup k).isSome = true := by rw [HasS, Option.isSome_iff_exists]

/-! ## Member checks (N3–N5) -/

theorem spec_corr :
    Corr (⟨[("specifier", ystrChk), ("version", ystrChk)], []⟩ : Rules Node)
      ⟨[("specifier", IsStrS), ("version", IsStrS)], []⟩ :=
  ⟨⟨rfl, ystrChk_ok, rfl, ystrChk_ok, trivial⟩, rfl⟩

theorem specChk_ok (v : Node) : specChk v = .ok () ↔ SpecV v := by
  cases v with
  | map ms =>
    simp only [specChk, ymap, ok_bind, bindU_ok, pass_iff spec_corr, need_ok, SpecV, Node.map.injEq,
      exists_eq_left', hasS_iff]
  | _ => simp [specChk, ymap, bind, Except.bind, SpecV]

theorem depsChk_ok (v : Node) : depsChk v = .ok () ↔ DepsV v := by
  cases v with
  | map ms =>
    simp only [depsChk, ymap, ok_bind, allOk_iff, under_ok, specChk_ok, DepsV, Node.map.injEq,
      exists_eq_left']
  | _ => simp [depsChk, ymap, bind, Except.bind, DepsV]

theorem importer_corr (boot : Bool) : Corr (importerRules boot) (importerRulesS boot) := by
  cases boot
  · exact ⟨⟨rfl, depsChk_ok, rfl, depsChk_ok, rfl, depsChk_ok, trivial⟩, rfl⟩
  · exact ⟨⟨rfl, depsChk_ok, rfl, depsChk_ok, trivial⟩, rfl⟩

theorem ofList_eq_iff (c : List Char) (s : String) : String.ofList c = s ↔ c = s.toList := by
  rw [← String.toList_inj, String.toList_ofList]

theorem comp_ok (c : List Char) :
    (!(String.ofList c).isEmpty && String.ofList c != ".") = true ↔ c ≠ [] ∧ c ≠ ['.'] := by
  have e1 : (String.ofList c).isEmpty = true ↔ c = [] := by
    rw [String.isEmpty_iff, ofList_eq_iff]
    rfl
  have e2 : String.ofList c = "." ↔ c = ['.'] := by
    rw [ofList_eq_iff]
    rfl
  cases h1 : (String.ofList c).isEmpty with
  | true =>
    have := e1.mp h1
    simp [this]
  | false =>
    have hc : c ≠ [] := fun h => by
      rw [e1.mpr h] at h1
      cases h1
    simp only [Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, e2]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩

theorem idOk_iff (id : String) : idOk id = true ↔ IdOkS id := by
  unfold idOk IdOkS comps
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, comp_ok]

theorem importerChk_ok (boot : Bool) (id : String) (v : Node) :
    importerChk boot id v = .ok () ↔
      IdOkS id ∧ ∃ im, v = .map im ∧ PassS (importerRulesS boot) im := by
  cases v with
  | map ms =>
    simp only [importerChk, bindU_ok, check_ok, idOk_iff, ymap, ok_bind,
      pass_iff (importer_corr boot), Node.map.injEq, exists_eq_left']
  | _ =>
    constructor
    · intro h
      simp only [importerChk, bindU_ok, ymap] at h
      simp [bind, Except.bind] at h
    · rintro ⟨-, im, him, -⟩
      cases him

theorem importersChk_ok (boot : Bool) (v : Node) :
    importersChk boot v = .ok () ↔ ImportersV boot v := by
  cases v with
  | map
    ms =>
    simp only [importersChk, ymap, ok_bind, bindU_ok, check_ok, allOk_iff, under_ok, importerChk_ok,
      ImportersV, Node.map.injEq, exists_eq_left']
    cases boot <;> simp
  | _ => simp [importersChk, ymap, bind, Except.bind, ImportersV]

theorem dir_corr : Corr dirRules dirRulesS :=
  ⟨⟨rfl, fun _ => by simp, rfl, ystrChk_ok, trivial⟩, rfl⟩

theorem git_corr : Corr gitRules gitRulesS :=
  ⟨⟨rfl, fun _ => by simp, rfl, ystrChk_ok, rfl, ystrChk_ok, rfl, ystrChk_ok, trivial⟩, rfl⟩

theorem var_corr : Corr varRules varRulesS :=
  ⟨⟨rfl, fun _ => by simp, rfl, fun _ => by simp, trivial⟩, rfl⟩

theorem tar_corr : Corr tarRules tarRulesS :=
  ⟨⟨rfl, sriChk_ok, rfl, ystrChk_ok, rfl, yboolChk_ok, rfl, ystrChk_ok, rfl, yintChk_ok, trivial⟩,
    rfl⟩

theorem namedRegistry_false {v : String} (h : (classOf v).isSome = true) :
    namedRegistry v = false := by
  cases hn : namedRegistry v with
  | false => rfl
  | true =>
    rw [namedRegistry_classOf hn] at h
    cases h

theorem classOf_some (v : String) : (classOf v).isSome = true ↔ ∃ c, ClassOfS v c := by
  rw [Option.isSome_iff_exists]
  simp only [classOf_iff]

theorem resChk_ok (v : String) (r : Node) : resChk v r = .ok () ↔ ResV v r := by
  cases r with
  | map ms =>
    simp only [resChk, ymap, ok_bind, ResV, Node.map.injEq, exists_eq_left']
    cases ht : ms.lookup "type" with
    | none =>
      simp only [bindU_ok, check_ok, pass_iff tar_corr, Bool.or_eq_true, ← hasS_iff, classOf_some,
        reduceCtorEq, false_and, exists_false, false_or, true_and]
      constructor
      · rintro ⟨-, hp, hi, hc⟩
        exact ⟨hp, hi, hc⟩
      · rintro ⟨hp, hi, hc⟩
        refine ⟨?_, hp, hi, hc⟩
        rw [namedRegistry_false ((classOf_some v).mpr hc)]
        rfl
    | some t =>
      rw [bind_ok]
      simp only [under_ok, ystr_ok, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
        or_false]
      cases hs : strOf t with
      | none =>
        have hn : ∀ s, ¬StrS t s := fun s h => by
          rw [(strOf_iff t s).mpr h] at hs
          cases hs
        simp [hn]
      | some
        x =>
        have hx : ∀ s, StrS t s ↔ s = x := fun s => by
          rw [← strOf_iff, hs, Option.some.injEq, eq_comm]
        simp only [hx, exists_eq_left]
        by_cases h1 : x = "directory"
        · subst h1
          simp [bindU_ok, pass_iff dir_corr, need_ok, hasS_iff]
        · by_cases h2 : x = "git"
          · subst h2
            simp [bindU_ok, pass_iff git_corr, need_ok, hasS_iff]
          · by_cases h3 : x = "variations"
            · subst h3
              simp [bindU_ok, pass_iff var_corr, need_ok, hasS_iff]
            · have n1 : "directory" ≠ x := Ne.symm h1
              have n2 : "git" ≠ x := Ne.symm h2
              have n3 : "variations" ≠ x := Ne.symm h3
              simp [h1, h2, h3, n1, n2, n3]
  | _ => simp [resChk, ymap, bind, Except.bind, ResV]

theorem nameChk_ok (name : String) (v : Node) : nameChk name v = .ok () ↔ NameV name v := by
  unfold nameChk NameV
  rw [bind_ok]
  simp only [ystr_ok, check_ok, beq_iff_eq, exists_eq_right]

theorem pkg_corr (name v : String) : Corr (pkgRules name v) (pkgRulesS name v) :=
  ⟨⟨rfl, resChk_ok v, rfl, versionChk_ok, rfl, nameChk_ok name, trivial⟩, rfl⟩

theorem pkgChk_ok (key : String) (v : Node) : pkgChk key v = .ok () ↔ PkgV key v := by
  unfold pkgChk PkgV
  cases hk : splitKey key with
  | none =>
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_exists, not_and]
    intro name ver _ h
    rw [(splitKey_iff key name ver).mpr h] at hk
    cases hk
  | some p =>
    obtain ⟨name, ver⟩ := p
    have hkey : ∀ n w, PkgKeyS key n w → n = name ∧ w = ver := fun n w h => by
      rw [← splitKey_iff, hk, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    have hk' : PkgKeyS key name ver := (splitKey_iff key name ver).mp hk
    cases v with
    | map
      ms =>
      have hv :
        (if semver ver = true then (Except.ok () : Except String Unit) else need ms "version") =
            .ok () ↔
          SemverS ver ∨ HasS ms "version" := by
        cases hs : semver ver with
        | true => simp [(semver_iff ver).mp hs]
        | false =>
          have : ¬SemverS ver := fun h => by
            rw [(semver_iff ver).mpr h] at hs
            cases hs
          simp [this, need_ok, hasS_iff]
      simp only [ok_bind, ymap, bindU_ok, pass_iff (pkg_corr name ver), need_ok, ← hasS_iff, hv]
      constructor
      · rintro ⟨hp, hr, hs⟩
        exact ⟨name, ver, ms, hk', rfl, hp, hr, hs⟩
      · rintro ⟨n, w, ms', hk'', hm, hp, hr, hs⟩
        obtain ⟨rfl, rfl⟩ := hkey n w hk''
        cases hm
        exact ⟨hp, hr, hs⟩
    | _ =>
      simp only [ok_bind, ymap]
      simp [bind, Except.bind]

theorem refsChk_ok (v : Node) : refsChk v = .ok () ↔ RefsV v := by
  cases v with
  | map ms =>
    simp only [refsChk, ymap, ok_bind, allOk_iff, under_ok, ystrChk_ok, RefsV, Node.map.injEq,
      exists_eq_left']
  | _ => simp [refsChk, ymap, bind, Except.bind, RefsV]

theorem snap_corr : Corr snapRules snapRulesS := ⟨⟨rfl, refsChk_ok, rfl, refsChk_ok, trivial⟩, rfl⟩

theorem snapChk_ok (v : Node) : snapChk v = .ok () ↔ ∃ ms, v = .map ms ∧ PassS snapRulesS ms := by
  cases v with
  | map ms =>
    simp only [snapChk, ymap, ok_bind, pass_iff snap_corr, Node.map.injEq, exists_eq_left']
  | _ => simp [snapChk, ymap, bind, Except.bind]

theorem settingsChk_ok (v : Node) : settingsChk v = .ok () ↔ SettingsV v := by
  cases v with
  | map ms =>
    simp only [settingsChk, ymap, ok_bind, SettingsV, Node.map.injEq, exists_eq_left']
    cases h : ms.lookup "integrityTarget" with
    | none => simp
    | some w => simp [under_ok, ystrChk_ok]
  | _ => simp [settingsChk, ymap, bind, Except.bind, SettingsV]

theorem entriesChk_ok (f : String → Node → Except String Unit) (P : String → Node → Prop)
    (hf : ∀ k v, f k v = .ok () ↔ P k v) (v : Node) : entriesChk f v = .ok () ↔ SectV P v := by
  cases v with
  | map ms =>
    simp only [entriesChk, ymap, ok_bind, allOk_iff, under_ok, hf, SectV, Node.map.injEq,
      exists_eq_left']
  | _ => simp [entriesChk, ymap, bind, Except.bind, SectV]

theorem top_corr (boot : Bool) : Corr (topRules boot) (topRulesS boot) :=
  ⟨⟨rfl, fun _ => by simp, rfl, importersChk_ok boot, rfl, entriesChk_ok pkgChk PkgV pkgChk_ok, rfl,
      entriesChk_ok (fun _ => snapChk) _ (fun _ v => snapChk_ok v), rfl, settingsChk_ok, trivial⟩,
    rfl⟩

theorem version_ok (ms : List (String × Node)) :
    version ms = .ok () ↔ ∃ w, ms.lookup "lockfileVersion" = some w ∧ StrS w "9.0" := by
  unfold version
  cases h : ms.lookup "lockfileVersion" with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, exists_eq_left', ← strOf_iff]
    by_cases hs : strOf w = some "9.0"
    · simp [hs]
    · simp [hs]

/-- N1 + N2: a document's version, members + the boot document's `importers`. -/
theorem layout_iff (boot : Bool) (ms : List (String × Node)) :
    (version ms = .ok () ∧ pass (topRules boot) ms = .ok () ∧ bootChk boot ms = .ok ()) ↔
      (∃ w, ms.lookup "lockfileVersion" = some w ∧ StrS w "9.0") ∧
        PassS (topRulesS boot) ms ∧ (boot = true → HasS ms "importers") := by
  rw [version_ok, pass_iff (top_corr boot)]
  unfold bootChk
  cases boot <;> simp [need_ok, hasS_iff]

/-! ## Records (N3–N5) -/

theorem entriesS_get {ms : List (String × Node)} {k : String}
    (h : ∀ w, ms.lookup k = some w → ∃ es, w = .map es) : EntriesS ms k (getMap ms k) := by
  unfold EntriesS getMap
  cases hl : ms.lookup k with
  | none => simp
  | some w =>
    obtain ⟨es, rfl⟩ := h w hl
    simp

theorem entriesS_eq {ms : List (String × Node)} {k : String} {es : List (String × Node)}
    (h : EntriesS ms k es) : es = getMap ms k := by
  rcases h with ⟨hl, rfl⟩ | hl <;> simp [getMap, hl]

theorem zipRel_iff {α β : Type} (P : α → β → Prop) (f : α → β) :
    ∀ (es : List α),
      (∀ a ∈ es, ∀ b, P a b ↔ b = f a) →
        ∀ (ds : List β), (es.length = ds.length ∧ ∀ q ∈ es.zip ds, P q.1 q.2) ↔ ds = es.map f
  | [], _, [] => by simp
  | [], _, _ :: _ => by simp
  | _ :: _, _, [] => by simp
  | a :: es, h, b :: ds => by
    have ih := zipRel_iff P f es (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) ds
    have ha := h a List.mem_cons_self b
    constructor
    · rintro ⟨hl, hq⟩
      have hb : P a b := hq (a, b) (by simp)
      have hrest : es.length = ds.length ∧ ∀ q ∈ es.zip ds, P q.1 q.2 :=
        ⟨by simpa using hl, fun q hqm => hq q (by simp [hqm])⟩
      rw [List.map_cons, ha.mp hb, ih.mp hrest]
    · intro he
      rw [List.map_cons, List.cons.injEq] at he
      obtain ⟨hb, hd⟩ := he
      obtain ⟨hl, hq⟩ := ih.mpr hd
      refine ⟨by simp [hl], fun q hqm => ?_⟩
      rw [List.zip_cons_cons, List.mem_cons] at hqm
      rcases hqm with rfl | hqm
      · exact ha.mpr hb
      · exact hq q hqm

theorem recs_iff {R : Type} (S : String × Node → R → Prop) (f : String × Node → R)
    (ms : List (String × Node)) (k : String) (hw : ∀ w, ms.lookup k = some w → ∃ es, w = .map es)
    (hS : ∀ kv ∈ getMap ms k, ∀ r, S kv r ↔ r = f kv) (rs : List R) :
    RecsS S ms k rs ↔ rs = (getMap ms k).map f := by
  unfold RecsS
  constructor
  · rintro ⟨es, he, h⟩
    rw [entriesS_eq he] at h
    exact (zipRel_iff S f _ hS rs).mp h
  · intro h
    exact ⟨_, entriesS_get hw, (zipRel_iff S f _ hS rs).mpr h⟩

theorem groupRefs_iff (R : String → List (String × Node) → List (String × String × String) → Prop)
    (f : String → List (String × Node) → List (String × String × String))
    (ms : List (String × Node)) :
    ∀ (gs : List String),
      (∀ g ∈ gs,
          (∀ w, ms.lookup g = some w → ∃ es, w = .map es) ∧
            ∀ ds, R g (getMap ms g) ds ↔ ds = f g (getMap ms g)) →
        ∀ ds, GroupRefsS R ms gs ds ↔ ds = gs.flatMap fun g => f g (getMap ms g)
  | [], _, ds => by simp [GroupRefsS]
  | g :: gs, h, ds => by
    have ih := groupRefs_iff R f ms gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hw, hR⟩ := h g List.mem_cons_self
    simp only [GroupRefsS, List.flatMap_cons]
    constructor
    · rintro ⟨es, d1, d2, he, h1, h2, rfl⟩
      rw [entriesS_eq he] at h1
      rw [(hR d1).mp h1, (ih d2).mp h2]
    · rintro rfl
      exact
        ⟨getMap ms g, f g (getMap ms g), _, entriesS_get hw, (hR _).mpr rfl, (ih _).mpr rfl, rfl⟩

theorem strAt_eq {ms : List (String × Node)} {k s : String} {w : Node} (hl : ms.lookup k = some w)
    (hs : StrS w s) : strAt ms k = some s := by simp [strAt, hl, (strOf_iff w s).mpr hs]

theorem isStr_get {v : Node} (h : IsStrS v) : StrS v ((strOf v).getD "") := by
  obtain ⟨s, hs⟩ := h
  rw [(strOf_iff v s).mpr hs]
  exact hs

theorem impRefs_iff (g : String) (es : List (String × Node)) (hs : ∀ kv ∈ es, SpecV kv.2)
    (ds : List (String × String × String)) :
    ImpRefsS g es ds ↔
      ds = es.map fun d => (g, d.1, (strAt (entriesOf d.2) "version").getD "") := by
  unfold ImpRefsS
  refine
    zipRel_iff
      (fun a b =>
        b.1 = g ∧ b.2.1 = a.1 ∧ ∃ sm w, a.2 = .map sm ∧ sm.lookup "version" = some w ∧ StrS w b.2.2)
      (fun d => (g, d.1, (strAt (entriesOf d.2) "version").getD "")) es (fun d hd x => ?_) ds
  obtain ⟨sm, hsm, hp, -, ⟨w, hw⟩⟩ := hs d hd
  have hv : IsStrS w := pass_lookup hp (by rfl) hw
  obtain ⟨s, hws⟩ := hv
  have he : strAt (entriesOf d.2) "version" = some s := by
    rw [hsm]
    exact strAt_eq hw hws
  rw [he, Option.getD_some]
  constructor
  · rintro ⟨h1, h2, sm', w', h3, h4, h5⟩
    rw [hsm, Node.map.injEq] at h3
    subst h3
    rw [hw, Option.some.injEq] at h4
    subst h4
    obtain ⟨x1, x2, x3⟩ := x
    simp only at h1 h2 h5
    rw [h1, h2, strS_det h5 hws]
  · rintro rfl
    exact ⟨rfl, rfl, sm, w, hsm, hw, hws⟩

theorem snapRefs_iff (g : String) (es : List (String × Node)) (hs : ∀ kv ∈ es, IsStrS kv.2)
    (ds : List (String × String × String)) :
    SnapRefsS g es ds ↔ ds = es.map fun d => (g, d.1, (strOf d.2).getD "") := by
  unfold SnapRefsS
  refine
    zipRel_iff (fun a b => b.1 = g ∧ b.2.1 = a.1 ∧ StrS a.2 b.2.2)
      (fun d => (g, d.1, (strOf d.2).getD "")) es (fun d hd x => ?_) ds
  have h0 := isStr_get (hs d hd)
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x1, x2, x3⟩ := x
    simp only at h1 h2 h3
    rw [h1, h2, strS_det h3 h0]
  · rintro rfl
    exact ⟨rfl, rfl, h0⟩

theorem groupsOf_eq (boot : Bool) : groupsOf boot = groupsS boot := rfl

theorem lookup_map_const {β : Type} (b : β) :
    ∀ (gs : List String) (g : String), g ∈ gs → (gs.map fun g => (g, b)).lookup g = some b
  | [], _, h => absurd h List.not_mem_nil
  | a :: gs, g, h => by
    by_cases hg : g = a
    · subst hg
      simp
    · have hb : (g == a) = false := by simpa using hg
      rw [List.map_cons, List.lookup_cons, hb]
      exact lookup_map_const b gs g (by simpa [hg] using h)

theorem impS_iff (boot : Bool) (kv : String × Node)
    (h : ∃ im, kv.2 = .map im ∧ PassS (importerRulesS boot) im) (im : Imp) :
    ImpS boot kv im ↔ im = impOf boot kv := by
  obtain ⟨ms, hm, hp⟩ := h
  have hg :
    ∀ g ∈ groupsS boot,
      (∀ w, ms.lookup g = some w → ∃ es, w = .map es) ∧
        ∀ ds,
          ImpRefsS g (getMap ms g) ds ↔
            ds =
              (getMap ms g).map fun d => (g, d.1, (strAt (entriesOf d.2) "version").getD "") := by
    intro g hg
    have hr : (importerRulesS boot).read.lookup g = some DepsV := lookup_map_const DepsV _ g hg
    refine ⟨fun w hw => ?_, fun ds => impRefs_iff g _ (fun d hd => ?_) ds⟩
    · obtain ⟨es, he, -⟩ := pass_lookup hp hr hw
      exact ⟨es, he⟩
    · cases hl : ms.lookup g with
      | none => simp [getMap, hl] at hd
      | some w =>
        obtain ⟨es, he, hs⟩ := pass_lookup hp hr hl
        subst he
        simp only [getMap, hl] at hd
        exact hs d hd
  unfold ImpS
  rw [hm]
  simp only [Node.map.injEq, exists_eq_left', groupRefs_iff ImpRefsS _ ms (groupsS boot) hg]
  cases im
  simp [impOf, hm, entriesOf, groupsOf_eq]

theorem snapS_iff (kv : String × Node) (h : ∃ ms, kv.2 = .map ms ∧ PassS snapRulesS ms) (s : Snap) :
    SnapS kv s ↔ s = snapOf kv := by
  obtain ⟨ms, hm, hp⟩ := h
  have hg :
    ∀ g ∈ ["dependencies", "optionalDependencies"],
      (∀ w, ms.lookup g = some w → ∃ es, w = .map es) ∧
        ∀ ds,
          SnapRefsS g (getMap ms g) ds ↔
            ds = (getMap ms g).map fun d => (g, d.1, (strOf d.2).getD "") := by
    intro g hg
    have hr : snapRulesS.read.lookup g = some RefsV := lookup_map_const RefsV _ g hg
    refine ⟨fun w hw => ?_, fun ds => snapRefs_iff g _ (fun d hd => ?_) ds⟩
    · obtain ⟨es, he, -⟩ := pass_lookup hp hr hw
      exact ⟨es, he⟩
    · cases hl : ms.lookup g with
      | none => simp [getMap, hl] at hd
      | some w =>
        obtain ⟨es, he, hs⟩ := pass_lookup hp hr hl
        subst he
        simp only [getMap, hl] at hd
        exact hs d hd
  unfold SnapS
  rw [hm]
  simp only [Node.map.injEq, exists_eq_left', groupRefs_iff SnapRefsS _ ms _ hg]
  cases s
  simp [snapOf, hm, entriesOf]

theorem flag_iff (ms : List (String × Node)) (k : String) :
    flag ms k = true ↔ ms.lookup k = some (.scalar .plain "true") := by
  unfold flag
  split <;> simp_all

theorem revised_iff (rs : List (String × Node)) :
    revised rs = true ↔ ∃ t, rs.lookup "revision" = some (.scalar .plain t) ∧ ¬t = "0" := by
  unfold revised
  split <;> simp_all

theorem resClass_iff (v : String) (rs : List (String × Node)) (h : ResV v (.map rs)) (c : Class) :
    ResClassS v rs c ↔ c = resClass v rs := by
  obtain ⟨ms, hm, h⟩ := h
  rw [Node.map.injEq] at hm
  subst hm
  unfold ResClassS resClass
  rcases h with ⟨⟨t, ht, hs⟩, -⟩ | ⟨⟨t, ht, hs⟩, -⟩ | ⟨⟨t, ht, hs⟩, -⟩ | ⟨ht, -, -, c0, hc0⟩
  · have n1 : ¬StrS t "git" := fun h' => by
      have := strS_det hs h'
      simp at this
    have n2 : ¬StrS t "variations" := fun h' => by
      have := strS_det hs h'
      simp at this
    simp [ht, hs, n1, n2, strAt_eq ht hs]
  · have n1 : ¬StrS t "directory" := fun h' => by
      have := strS_det hs h'
      simp at this
    have n2 : ¬StrS t "variations" := fun h' => by
      have := strS_det hs h'
      simp at this
    simp [ht, hs, n1, n2, strAt_eq ht hs]
  · have n1 : ¬StrS t "directory" := fun h' => by
      have := strS_det hs h'
      simp at this
    have n2 : ¬StrS t "git" := fun h' => by
      have := strS_det hs h'
      simp at this
    simp [ht, hs, n1, n2, strAt_eq ht hs]
  · have hcl : classOf v = some c0 := (classOf_iff v c0).mpr hc0
    have e0 : ∀ c', ClassOfS v c' ↔ c' = c0 := fun c' => by
      rw [← classOf_iff, hcl, Option.some.injEq, eq_comm]
    have hst : strAt rs "type" = none := by simp [strAt, ht]
    simp only [hst, ht, e0, hcl, Option.getD_some, ne_eq, ← flag_iff, ← revised_iff]
    cases revised rs <;> cases flag rs "gitHosted" <;> simp

theorem res_integrity {v : String} {rs : List (String × Node)} (h : ResV v (.map rs)) :
    ∀ w, rs.lookup "integrity" = some w → SriV w := by
  intro w hw
  obtain ⟨ms, hm, h⟩ := h
  rw [Node.map.injEq] at hm
  subst hm
  rcases h with ⟨-, hp, -⟩ | ⟨-, hp, -⟩ | ⟨-, hp, -⟩ | ⟨-, hp, -⟩
  · have h1 : "integrity" ∈ ([] : List String) := hp _ (mem_of_lookup hw)
    cases h1
  · have h1 : "integrity" ∈ ([] : List String) := hp _ (mem_of_lookup hw)
    cases h1
  · have h1 : "integrity" ∈ ([] : List String) := hp _ (mem_of_lookup hw)
    cases h1
  · exact pass_lookup hp rfl hw

theorem pkgS_iff (kv : String × Node) (h : PkgV kv.1 kv.2) (p : Pkg) :
    PkgS kv p ↔ p = pkgOf kv := by
  obtain ⟨name, ver, ms, hk, hm, hp, ⟨r, hr⟩, hv⟩ := h
  have hres : ResV ver r := pass_lookup hp rfl hr
  obtain ⟨rs, hrs, -⟩ := id hres
  subst hrs
  have hsk : splitKey kv.1 = some (name, ver) := (splitKey_iff _ _ _).mpr hk
  have hkey : ∀ n w, PkgKeyS kv.1 n w ↔ n = name ∧ w = ver := fun n w => by
    rw [← splitKey_iff, hsk, Option.some.injEq, Prod.mk.injEq, eq_comm (a := name),
      eq_comm (a := ver)]
  have hvers :
    ∀ x,
      (SemverS ver ∧ x = ver ∨ ¬SemverS ver ∧ ∃ w, ms.lookup "version" = some w ∧ StrS w x) ↔
        x = if semver ver then ver else (strAt ms "version").getD "" := by
    intro x
    cases hs : semver ver with
    | true =>
      have := (semver_iff ver).mp hs
      simp [this]
    | false =>
      have hns : ¬SemverS ver := fun h' => by
        rw [(semver_iff ver).mpr h'] at hs
        cases hs
      obtain ⟨w, hw⟩ := hv.resolve_left hns
      obtain ⟨s, hws, -⟩ : VersionV w := pass_lookup hp rfl hw
      rw [strAt_eq hw hws]
      simp only [hns, false_and, not_false_eq_true, true_and, false_or, hw, Option.some.injEq,
        exists_eq_left', Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      exact ⟨fun h' => strS_det h' hws, fun h' => h' ▸ hws⟩
  have htoks :
    ∀ ts,
      (rs.lookup "integrity" = none ∧ ts = [] ∨
          ∃ w s, rs.lookup "integrity" = some w ∧ StrS w s ∧ FvdepAudit.Scan.Model.Spec.SriS s ts) ↔
        ts = ((strAt rs "integrity").bind Sri.parse).getD [] := by
    intro ts
    cases hi : rs.lookup "integrity" with
    | none => simp [strAt, hi]
    | some w =>
      obtain ⟨s, outs, hws, hso⟩ := res_integrity hres w hi
      have hpo := (FvdepAudit.Scan.Model.Proof.parse_iff s outs).mpr hso
      rw [strAt_eq hi hws, Option.bind_some, hpo, Option.getD_some]
      constructor
      · rintro (⟨h0, -⟩ | ⟨w', s', hw', hs', hso'⟩)
        · cases h0
        · rw [Option.some.injEq] at hw'
          subst hw'
          rw [strS_det hs' hws] at hso'
          have := (FvdepAudit.Scan.Model.Proof.parse_iff s ts).mpr hso'
          rw [hpo] at this
          exact (Option.some.inj this).symm
      · rintro rfl
        exact Or.inr ⟨w, s, rfl, hws, hso⟩
  have hpk :
    pkgOf kv =
      ⟨kv.1, name, if semver ver then ver else (strAt ms "version").getD "", resClass ver rs,
        ((strAt rs "integrity").bind Sri.parse).getD []⟩ := by
    simp [pkgOf, hsk, hm, entriesOf, getMap, hr]
  unfold PkgS
  rw [hpk]
  constructor
  · rintro ⟨ver', ms', rs', h1, h2, h3, h4, h5, h6, h7⟩
    rw [hm, Node.map.injEq] at h3
    subst h3
    rw [hr, Option.some.injEq, Node.map.injEq] at h4
    subst h4
    obtain ⟨h2a, h2b⟩ := (hkey _ _).mp h2
    rw [h2b] at h5 h6
    have e5 := (hvers _).mp h5
    have e6 := (resClass_iff ver rs hres _).mp h6
    have e7 := (htoks _).mp h7
    cases p
    simp only at h1 h2a e5 e6 e7
    simp only [Pkg.mk.injEq]
    exact ⟨h1, h2a, e5, e6, e7⟩
  · rintro rfl
    exact
      ⟨ver, ms, rs, rfl, (hkey _ _).mpr ⟨rfl, rfl⟩, hm, hr, (hvers _).mpr rfl,
        (resClass_iff ver rs hres _).mpr rfl, (htoks _).mpr rfl⟩

theorem comparable_iff {ms : List (String × Node)}
    (h : ∀ w, ms.lookup "settings" = some w → SettingsV w) :
    (strAt (getMap ms "settings") "integrityTarget").isNone = true ↔
      ∀ es, ms.lookup "settings" = some (.map es) → es.lookup "integrityTarget" = none := by
  cases hl : ms.lookup "settings" with
  | none => simp [getMap, hl, strAt]
  | some w =>
    obtain ⟨es, rfl, hs⟩ := h w hl
    simp only [getMap, hl, Option.some.injEq, Node.map.injEq, forall_eq']
    cases hi : es.lookup "integrityTarget" with
    | none => simp [strAt, hi]
    | some t =>
      obtain ⟨s, hts⟩ := hs t hi
      rw [strAt_eq hi hts]
      simp

theorem top_imps {boot : Bool} {ms : List (String × Node)} (h : PassS (topRulesS boot) ms) :
    (∀ w, ms.lookup "importers" = some w → ∃ es, w = .map es) ∧
      ∀ kv ∈ getMap ms "importers", ∃ im, kv.2 = .map im ∧ PassS (importerRulesS boot) im := by
  constructor
  · intro w hw
    obtain ⟨es, he, -⟩ : ImportersV boot w := pass_lookup h rfl hw
    exact ⟨es, he⟩
  · intro kv hkv
    cases hl : ms.lookup "importers" with
    | none => simp [getMap, hl] at hkv
    | some w =>
      obtain ⟨es, rfl, -, hall⟩ : ImportersV boot w := pass_lookup h rfl hl
      simp only [getMap, hl] at hkv
      exact (hall kv hkv).2

theorem top_pkgs {boot : Bool} {ms : List (String × Node)} (h : PassS (topRulesS boot) ms) :
    (∀ w, ms.lookup "packages" = some w → ∃ es, w = .map es) ∧
      ∀ kv ∈ getMap ms "packages", PkgV kv.1 kv.2 := by
  constructor
  · intro w hw
    obtain ⟨es, he, -⟩ : SectV PkgV w := pass_lookup h rfl hw
    exact ⟨es, he⟩
  · intro kv hkv
    cases hl : ms.lookup "packages" with
    | none => simp [getMap, hl] at hkv
    | some w =>
      obtain ⟨es, rfl, hall⟩ : SectV PkgV w := pass_lookup h rfl hl
      simp only [getMap, hl] at hkv
      exact hall kv hkv

theorem top_snaps {boot : Bool} {ms : List (String × Node)} (h : PassS (topRulesS boot) ms) :
    (∀ w, ms.lookup "snapshots" = some w → ∃ es, w = .map es) ∧
      ∀ kv ∈ getMap ms "snapshots", ∃ sm, kv.2 = .map sm ∧ PassS snapRulesS sm := by
  constructor
  · intro w hw
    obtain ⟨es, he, -⟩ : SectV (fun _ v => ∃ ms, v = .map ms ∧ PassS snapRulesS ms) w :=
      pass_lookup h rfl hw
    exact ⟨es, he⟩
  · intro kv hkv
    cases hl : ms.lookup "snapshots" with
    | none => simp [getMap, hl] at hkv
    | some
      w =>
      obtain ⟨es, rfl, hall⟩ : SectV (fun _ v => ∃ ms, v = .map ms ∧ PassS snapRulesS ms) w :=
        pass_lookup h rfl hl
      simp only [getMap, hl] at hkv
      exact hall kv hkv

theorem top_settings {boot : Bool} {ms : List (String × Node)} (h : PassS (topRulesS boot) ms) :
    ∀ w, ms.lookup "settings" = some w → SettingsV w := fun _ hw => pass_lookup h rfl hw

/-- A document's records as the reader computes them. -/
def docR (boot : Bool) (ms : List (String × Node)) : DocR :=
  ⟨(getMap ms "importers").map (impOf boot), (getMap ms "packages").map pkgOf,
    (getMap ms "snapshots").map snapOf, (strAt (getMap ms "settings") "integrityTarget").isNone⟩

/-- N1–N5: a document's spec records = the reader's, under its layout. -/
theorem docS_iff (boot : Bool) (ms : List (String × Node)) (d : DocR) :
    DocS boot ms d ↔
      ((∃ w, ms.lookup "lockfileVersion" = some w ∧ StrS w "9.0") ∧
          PassS (topRulesS boot) ms ∧ (boot = true → HasS ms "importers")) ∧
        d = docR boot ms := by
  unfold DocS
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨hiw, hie⟩ := top_imps h2
    obtain ⟨hpw, hpe⟩ := top_pkgs h2
    obtain ⟨hsw, hse⟩ := top_snaps h2
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    have e4 :=
      (recs_iff (ImpS boot) (impOf boot) ms "importers" hiw
            (fun kv hkv im => impS_iff boot kv (hie kv hkv) im) _).mp
        h4
    have e5 :=
      (recs_iff PkgS pkgOf ms "packages" hpw (fun kv hkv p => pkgS_iff kv (hpe kv hkv) p) _).mp h5
    have e6 :=
      (recs_iff SnapS snapOf ms "snapshots" hsw (fun kv hkv s => snapS_iff kv (hse kv hkv) s) _).mp
        h6
    have e7 : d.comparable = (strAt (getMap ms "settings") "integrityTarget").isNone := by
      rw [Bool.eq_iff_iff, h7, comparable_iff (top_settings h2)]
    cases d
    simp only at e4 e5 e6 e7
    simp only [docR, DocR.mk.injEq]
    exact ⟨e4, e5, e6, e7⟩
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨hiw, hie⟩ := top_imps h2
    obtain ⟨hpw, hpe⟩ := top_pkgs h2
    obtain ⟨hsw, hse⟩ := top_snaps h2
    exact
      ⟨h1, h2, h3,
        (recs_iff (ImpS boot) (impOf boot) ms "importers" hiw
              (fun kv hkv im => impS_iff boot kv (hie kv hkv) im) _).mpr
          rfl,
        (recs_iff PkgS pkgOf ms "packages" hpw (fun kv hkv p => pkgS_iff kv (hpe kv hkv) p) _).mpr
          rfl,
        (recs_iff SnapS snapOf ms "snapshots" hsw (fun kv hkv s => snapS_iff kv (hse kv hkv) s)
              _).mpr
          rfl,
        comparable_iff (top_settings h2)⟩
