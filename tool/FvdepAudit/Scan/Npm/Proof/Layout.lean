import FvdepAudit.Scan.Layout.Proof
import FvdepAudit.Scan.Model.Proof.Sri
import FvdepAudit.Scan.Npm.Proof.Key

/-! F2's layout (P1, P3, P4): the shipped member checks decide the spec's forms, an entry's record =
`EntryS`'s, the top-level read + each entry = `LayoutS`'s parts. -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Npm
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Npm.Spec
open FvdepCore.Json (Value)

/-! ## Member checks (P3) -/

theorem versionChk_ok (v : Value) : versionChk v = .ok () ↔ VersionV v := by
  cases v with
  | str s =>
    by_cases hs : s = ""
    · subst hs
      simp [versionChk, jstr, bind, Except.bind, VersionV]
    · have he : s.isEmpty = false := by simpa using hs
      simp [versionChk, jstr, bind, Except.bind, VersionV, he, hs]
  | _ => simp [versionChk, jstr, bind, Except.bind, VersionV]

theorem sriChk_str (s : String) :
    sriChk (.str s) = .ok () ↔ ∃ outs, FvdepAudit.Scan.Model.Spec.SriS s outs := by
  cases hp : Sri.parse s with
  | none =>
    simp only [sriChk, jstr, bind, Except.bind, hp, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq, false_iff, not_exists]
    intro outs h
    rw [(FvdepAudit.Scan.Model.Proof.parse_iff s outs).mpr h] at hp
    cases hp
  | some
    outs =>
    simp only [sriChk, jstr, bind, Except.bind, hp, Option.isSome_some, ↓reduceIte, true_iff]
    exact ⟨outs, (FvdepAudit.Scan.Model.Proof.parse_iff s outs).mp hp⟩

theorem sriChk_ok (v : Value) : sriChk v = .ok () ↔ SriV v := by
  cases v with
  | str s =>
    rw [sriChk_str]
    simp [SriV]
  | _ => simp [sriChk, jstr, bind, Except.bind, SriV]

theorem mapChk_ok (v : Value) : mapChk v = .ok () ↔ MapV v := by
  cases v with
  | obj
    ms =>
    simp only [mapChk, jobj, bind, Except.bind, allOk_iff, under_ok, MapV, Value.obj.injEq,
      exists_eq_left']
    constructor
    · intro h kv hkv
      have h1 := h kv hkv
      cases hn : nameOk kv.1
      · simp [hn] at h1
      · simp only [hn, ↓reduceIte, jstrChk_ok] at h1
        exact ⟨(nameOk_iff _).mp hn, h1⟩
    · intro h kv hkv
      obtain ⟨hn, hs⟩ := h kv hkv
      simp only [(nameOk_iff _).mpr hn, ↓reduceIte, jstrChk_ok]
      exact hs
  | _ => simp [mapChk, jobj, bind, Except.bind, MapV]

theorem meta_corr :
    Corr (⟨[("optional", jboolChk)], []⟩ : Rules Value) ⟨[("optional", IsJBool)], []⟩ :=
  ⟨⟨rfl, jboolChk_ok, trivial⟩, rfl⟩

theorem metaChk_ok (v : Value) : metaChk v = .ok () ↔ MetaV v := by
  cases v with
  | obj
    ms =>
    simp only [metaChk, jobj, bind, Except.bind, allOk_iff, under_ok, MetaV, Value.obj.injEq,
      exists_eq_left']
    apply forall_congr'
    intro kv
    apply imp_congr_right
    intro _
    cases kv.2 with
    | obj o => simp only [pass_iff meta_corr, Value.obj.injEq, exists_eq_left']
    | _ => simp
  | _ => simp [metaChk, jobj, bind, Except.bind, MetaV]

theorem entry_corr : Corr entryRules entryRulesS :=
  ⟨⟨rfl, versionChk_ok, rfl, jstrChk_ok, rfl, sriChk_ok, rfl, jboolChk_ok, rfl, jstrChk_ok, rfl,
      mapChk_ok, rfl, mapChk_ok, rfl, mapChk_ok, rfl, metaChk_ok, rfl, mapChk_ok, rfl, jboolChk_ok,
      rfl, jboolChk_ok, rfl, jboolChk_ok, rfl, jboolChk_ok, rfl, jboolChk_ok, rfl, jboolChk_ok,
      trivial⟩,
    rfl⟩

theorem top_corr (v3 : Bool) : Corr (topRules v3) (topRulesS v3) :=
  ⟨⟨rfl, fun _ => by simp, rfl, fun v => by simp [unit_ok, jobj_ok], trivial⟩, rfl⟩

/-! ## Member reads -/

theorem jgetBool_true (ms : List (String × Value)) (k : String) :
    jgetBool ms k = true ↔ ms.lookup k = some (.bool true) := by
  unfold jgetBool
  split <;> simp_all

theorem jgetStr?_some (ms : List (String × Value)) (k s : String) :
    jgetStr? ms k = some s ↔ ms.lookup k = some (.str s) := by
  unfold jgetStr?
  split <;> simp_all

theorem optS_get {ms : List (String × Value)} {k : String}
    (h : ∀ w, ms.lookup k = some w → ∃ s, w = .str s) : OptS ms k (jgetStr? ms k) := by
  cases hl : ms.lookup k with
  | none => simp [OptS, jgetStr?, hl]
  | some w =>
    obtain ⟨s, rfl⟩ := h w hl
    simp [OptS, jgetStr?, hl]

theorem optS_eq {ms : List (String × Value)} {k : String} {o : Option String} (h : OptS ms k o) :
    jgetStr? ms k = o := by
  cases o with
  | none =>
    simp only [OptS] at h
    simp [jgetStr?, h]
  | some s =>
    simp only [OptS] at h
    simp [jgetStr?, h]

theorem specs_map (ds : List (String × String)) :
    (ds.map fun d => (d.1, Value.str d.2)).map
        (fun kv =>
          (kv.1,
            match kv.2 with
            | .str s => s
            | _ => "")) =
      ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [ih]

theorem map_specs (xs : List (String × Value)) (h : ∀ kv ∈ xs, IsJStr kv.2) :
    (xs.map fun kv =>
            (kv.1,
              match kv.2 with
              | .str s => s
              | _ => "")).map
        (fun d => (d.1, Value.str d.2)) =
      xs := by
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    obtain ⟨s, hs⟩ := h kv (by simp)
    have := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, hs, this]
    rcases kv with ⟨a, b⟩
    simp only at hs
    simp [hs]

theorem specsS_get {ms : List (String × Value)} {k : String}
    (h : ∀ w, ms.lookup k = some w → MapV w) : SpecsS ms k (specs ms k) := by
  cases hl : ms.lookup k with
  | none =>
    left
    simp [specs, jgetObj, hl]
  | some w =>
    right
    obtain ⟨xs, rfl, hx⟩ := h w hl
    simp only [specs, jgetObj, hl, Option.some.injEq, Value.obj.injEq]
    exact (map_specs xs fun kv hkv => (hx kv hkv).2).symm

theorem specsS_eq {ms : List (String × Value)} {k : String} {ds : List (String × String)}
    (h : SpecsS ms k ds) : specs ms k = ds := by
  rcases h with ⟨hl, rfl⟩ | hl
  · simp [specs, jgetObj, hl]
  · simp only [specs, jgetObj, hl]
    exact specs_map ds

theorem pkgS_get {ms : List (String × Value)} (d : String)
    (h : ∀ w, ms.lookup "name" = some w → ∃ s, w = .str s) :
    PkgS ms d ((jgetStr? ms "name").getD d) := by
  cases hl : ms.lookup "name" with
  | none =>
    right
    simp [jgetStr?, hl]
  | some w =>
    left
    obtain ⟨s, rfl⟩ := h w hl
    exact ⟨s, hl, by simp [jgetStr?, hl]⟩

theorem pkgS_eq {ms : List (String × Value)} {d p : String} (h : PkgS ms d p) :
    (jgetStr? ms "name").getD d = p := by
  rcases h with ⟨s, hl, rfl⟩ | ⟨hl, rfl⟩
  · simp [jgetStr?, hl]
  · simp [jgetStr?, hl]

/-! ## Classes (P4) -/

theorem pre_iff (p s : String) : pre p s = true ↔ PrefixS p s := by
  unfold pre PrefixS
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨String.ofList u, ?_⟩
    rw [← String.toList_inj, String.toList_append, String.toList_ofList, hu]
  · rintro ⟨u, rfl⟩
    exact ⟨u.toList, by rw [String.toList_append]⟩

theorem head_of_prefix {p r : String} (h : PrefixS p r) (hp : p.toList ≠ []) :
    r.toList.head? = p.toList.head? := by
  obtain ⟨u, rfl⟩ := h
  rw [String.toList_append]
  cases hq : p.toList with
  | nil => exact absurd hq hp
  | cons c cs => simp

theorem pre_false {p q r : String} (hq : PrefixS q r) (hp : p.toList ≠ []) (hq' : q.toList ≠ [])
    (hne : p.toList.head? ≠ q.toList.head?) : pre p r = false := by
  cases h : pre p r with
  | false => rfl
  | true =>
    have h1 := head_of_prefix ((pre_iff p r).mp h) hp
    rw [head_of_prefix hq hq'] at h1
    exact absurd h1.symm hne

theorem classOf_iff (r : Option String) (c : Class) : classOf false r = some c ↔ ResolvedS r c := by
  cases r with
  | none =>
    simp only [classOf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    constructor
    · rintro rfl
      exact .absent
    · intro h
      cases h
      rfl
  | some r =>
    simp only [classOf, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      cases hreg : pre "https://registry.npmjs.org/" r
      · cases hh : (pre "http://" r || pre "https://" r)
        · cases hf : pre "file:" r
          · cases hg : (pre "git+" r || pre "git:" r || pre "github:" r)
            · simp [hreg, hh, hf, hg] at h
            · simp only [hreg, hh, hf, hg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.or_eq_true, pre_iff] at hg
              exact .git (or_assoc.mp hg)
          · simp only [hreg, hh, hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact .file ((pre_iff _ _).mp hf)
        · simp only [hreg, hh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.or_eq_true, pre_iff] at hh
          refine .url ?_ hh
          intro hr
          rw [(pre_iff _ _).mpr hr] at hreg
          cases hreg
      · simp only [hreg, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact .registry ((pre_iff _ _).mp hreg)
    · intro h
      cases h with
      | registry hr => simp [(pre_iff _ _).mpr hr]
      | url hn
        hh =>
        have hreg : pre "https://registry.npmjs.org/" r = false := by
          cases h' : pre "https://registry.npmjs.org/" r
          · rfl
          · exact absurd ((pre_iff _ _).mp h') hn
        have hh' : (pre "http://" r || pre "https://" r) = true := by
          simp only [Bool.or_eq_true, pre_iff]
          exact hh
        simp [hreg, hh']
      | file
        hf =>
        have h1 : pre "https://registry.npmjs.org/" r = false :=
          pre_false hf (by simp) (by simp) (by simp)
        have h2 : pre "http://" r = false := pre_false hf (by simp) (by simp) (by simp)
        have h3 : pre "https://" r = false := pre_false hf (by simp) (by simp) (by simp)
        simp [h1, h2, h3, (pre_iff _ _).mpr hf]
      | git
        hg =>
        have hq : ∃ q, PrefixS q r ∧ q.toList ≠ [] ∧ q.toList.head? = some 'g' := by
          rcases hg with hg | hg | hg
          · exact ⟨_, hg, by simp, by simp⟩
          · exact ⟨_, hg, by simp, by simp⟩
          · exact ⟨_, hg, by simp, by simp⟩
        obtain ⟨q, hq, hq1, hq2⟩ := hq
        have h1 : pre "https://registry.npmjs.org/" r = false :=
          pre_false hq (by simp) hq1 (by simp [hq2])
        have h2 : pre "http://" r = false := pre_false hq (by simp) hq1 (by simp [hq2])
        have h3 : pre "https://" r = false := pre_false hq (by simp) hq1 (by simp [hq2])
        have h4 : pre "file:" r = false := pre_false hq (by simp) hq1 (by simp [hq2])
        have h5 : (pre "git+" r || pre "git:" r || pre "github:" r) = true := by
          simp only [Bool.or_eq_true, pre_iff]
          exact or_assoc.mpr hg
        simp [h1, h2, h3, h4, h5]

/-! ## Kinds + entries (P2–P4) -/

theorem lookup_isSome {V : Type} (kvs : List (String × V)) (t : String) :
    (∃ w, kvs.lookup t = some w) ↔ t ∈ kvs.map (·.1) := by
  induction kvs with
  | nil => simp
  | cons kv kvs ih =>
    rw [List.lookup_cons]
    by_cases h : t = kv.1
    · subst h
      simp
    · have : (t == kv.1) = false := by simpa using h
      simp only [this, ih, List.map_cons, List.mem_cons, h, false_or]

theorem kindsOf_absent (t : String) :
    ∀ (pk : List (String × Value)) (m : Std.HashMap String Kind),
      t ∉ pk.map (·.1) → (pk.foldl kindStep m)[t]? = m[t]?
  | [], m, _ => rfl
  | kv :: pk, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, kindsOf_absent t pk _ h.2, kindStep]
    cases kind kv.1 with
    | none => rfl
    | some k =>
      simp only [Std.HashMap.getElem?_insert]
      have : (kv.1 == t) = false := by simpa using Ne.symm h.1
      simp [this]

theorem kindsOf_none (t : String) (ht : kind t = none) :
    ∀ (pk : List (String × Value)) (m : Std.HashMap String Kind), (pk.foldl kindStep m)[t]? = m[t]?
  | [], m => rfl
  | kv :: pk, m => by
    rw [List.foldl_cons, kindsOf_none t ht pk, kindStep]
    cases hk : kind kv.1 with
    | none => rfl
    | some k =>
      simp only [Std.HashMap.getElem?_insert]
      have : (kv.1 == t) = false := by
        cases h : kv.1 == t
        · rfl
        · have e : kv.1 = t := by simpa using h
          rw [e, ht] at hk
          cases hk
      simp [this]

theorem kindsOf_present (t : String) (k : Kind) (ht : kind t = some k) :
    ∀ (pk : List (String × Value)) (m : Std.HashMap String Kind),
      t ∈ pk.map (·.1) → (pk.foldl kindStep m)[t]? = some k
  | [], _, h => by simp at h
  | kv :: pk, m, h => by
    rw [List.foldl_cons]
    by_cases hp : t ∈ pk.map (·.1)
    · exact kindsOf_present t k ht pk _ hp
    · have e : kv.1 = t := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact h.symm
        · exact absurd h hp
      rw [kindsOf_absent t pk _ hp, kindStep, e, ht]
      simp

theorem kindsOf_get (pk : List (String × Value)) (t : String) (k : Kind) :
    (kindsOf pk)[t]? = some k ↔ (∃ w, pk.lookup t = some w) ∧ kind t = some k := by
  rw [lookup_isSome, kindsOf]
  constructor
  · intro h
    by_cases hm : t ∈ pk.map (·.1)
    · cases ht : kind t with
      | none =>
        rw [kindsOf_none t ht] at h
        simp at h
      | some k' =>
        rw [kindsOf_present t k' ht pk _ hm] at h
        exact ⟨hm, h⟩
    · rw [kindsOf_absent t pk _ hm] at h
      simp at h
  · rintro ⟨hm, ht⟩
    exact kindsOf_present t k ht pk _ hm

theorem rule_some {k : String} {P : Value → Prop} (hr : entryRulesS.read.lookup k = some P)
    {ms : List (String × Value)} (hp : PassS entryRulesS ms) {w : Value}
    (hw : ms.lookup k = some w) : P w := pass_lookup hp hr hw

theorem str_rule {ms : List (String × Value)} (hp : PassS entryRulesS ms) (k : String)
    (hk : k = "version" ∨ k = "resolved" ∨ k = "integrity" ∨ k = "name") :
    ∀ w, ms.lookup k = some w → ∃ s, w = .str s := by
  intro w hw
  rcases hk with rfl | rfl | rfl | rfl
  · obtain ⟨s, rfl, -⟩ := rule_some (P := VersionV) rfl hp hw
    exact ⟨s, rfl⟩
  · exact rule_some (P := IsJStr) rfl hp hw
  · obtain ⟨s, -, rfl, -⟩ := rule_some (P := SriV) rfl hp hw
    exact ⟨s, rfl⟩
  · exact rule_some (P := IsJStr) rfl hp hw

theorem map_rule {ms : List (String × Value)} (hp : PassS entryRulesS ms) (k : String)
    (hk :
      k = "dependencies" ∨
        k = "optionalDependencies" ∨ k = "peerDependencies" ∨ k = "devDependencies") :
    ∀ w, ms.lookup k = some w → MapV w := by
  intro w hw
  rcases hk with rfl | rfl | rfl | rfl
  · exact rule_some (P := MapV) rfl hp hw
  · exact rule_some (P := MapV) rfl hp hw
  · exact rule_some (P := MapV) rfl hp hw
  · exact rule_some (P := MapV) rfl hp hw

theorem classOf_bundle (r : Option String) : classOf true r = some .bundled := by cases r <;> rfl

theorem jgetBool_false {ms : List (String × Value)} {k : String}
    (h : ms.lookup k ≠ some (.bool true)) : jgetBool ms k = false := by
  cases hb : jgetBool ms k with
  | false => rfl
  | true => exact absurd ((jgetBool_true ms k).mp hb) h

theorem entry_ok (pk : List (String × Value)) (key : String) (v : Value) (e : Entry) :
    entry (kindsOf pk) key v = .ok e ↔ EntryS pk key v e := by
  constructor
  · intro h
    simp only [entry, bind, Except.bind] at h
    cases hk : kind key with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      cases v with
      | obj ms =>
        simp only [jobj] at h
        cases hp : pass entryRules ms with
        | error _ => simp [hp] at h
        | ok u =>
          simp only [hp] at h
          have hpass : PassS entryRulesS ms :=
            (pass_iff entry_corr ms).mp
              (by
                cases u; exact hp)
          have hver := optS_get (str_rule hpass "version" (by simp))
          have hint := optS_get (str_rule hpass "integrity" (by simp))
          have hres := optS_get (str_rule hpass "resolved" (by simp))
          have hname := str_rule hpass "name" (by simp)
          have hdeps := specsS_get (map_rule hpass "dependencies" (by simp))
          have hopt := specsS_get (map_rule hpass "optionalDependencies" (by simp))
          have hpeer := specsS_get (map_rule hpass "peerDependencies" (by simp))
          have hdev := specsS_get (map_rule hpass "devDependencies" (by simp))
          have hks := (kind_iff key k).mp hk
          cases k with
          | root =>
            simp only [Except.ok.injEq] at h
            subst h
            exact
              ⟨ms, rfl, hks, rfl, hpass, hver, hint, hdeps, hopt, hpeer, hdev, rfl, rfl,
                pkgS_get key hname⟩
          | localLoc =>
            simp only [Except.ok.injEq] at h
            subst h
            exact
              ⟨ms, rfl, hks, rfl, hpass, hver, hint, hdeps, hopt, hpeer, hdev, rfl, rfl,
                pkgS_get key hname⟩
          | install names =>
            simp only at h
            cases hl : jgetBool ms "link" with
            | true =>
              simp only [hl, ↓reduceIte] at h
              cases hr : jgetStr? ms "resolved" with
              | none => simp [hr] at h
              | some t =>
                simp only [hr] at h
                cases hkt : ((kindsOf pk)[t]? == some .localLoc) with
                | false => simp [hkt] at h
                | true =>
                  simp only [hkt, ↓reduceIte, Except.ok.injEq] at h
                  subst h
                  have ht := (kindsOf_get pk t .localLoc).mp (by simpa using hkt)
                  refine ⟨ms, rfl, hks, rfl, hpass, hver, hint, hdeps, hopt, hpeer, hdev, ?_⟩
                  exact
                    Or.inl
                      ⟨(jgetBool_true ms "link").mp hl, t, (jgetStr?_some ms "resolved" t).mp hr,
                        ht.1, (kind_iff _ _).mp ht.2, rfl, rfl, pkgS_get key hname⟩
            | false =>
              simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
              cases hn : need ms "version" with
              | error _ => simp [hn] at h
              | ok u' =>
                simp only [hn] at h
                cases hc : classOf (jgetBool ms "inBundle") (jgetStr? ms "resolved") with
                | none => simp [hc] at h
                | some c =>
                  simp only [hc, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  refine ⟨ms, rfl, hks, rfl, hpass, hver, hint, hdeps, hopt, hpeer, hdev, ?_⟩
                  refine Or.inr ⟨fun hb => ?_, ?_, rfl, ?_, pkgS_get _ hname⟩
                  · rw [(jgetBool_true ms "link").mpr hb] at hl
                    cases hl
                  · exact
                      Option.isSome_iff_exists.mp
                        ((need_ok ms "version").mp
                          (by
                            cases u'; exact hn))
                  · cases hb : jgetBool ms "inBundle" with
                    | true =>
                      rw [hb, classOf_bundle, Option.some.injEq] at hc
                      subst hc
                      exact Or.inl ⟨(jgetBool_true ms "inBundle").mp hb, rfl⟩
                    | false =>
                      rw [hb] at hc
                      refine Or.inr ⟨fun hb' => ?_, _, hres, (classOf_iff _ _).mp hc⟩
                      rw [(jgetBool_true ms "inBundle").mpr hb'] at hb
                      cases hb
      | _ => simp [jobj] at h
  · rintro ⟨ms, hkey, hkind, rfl, hpass, hver, hint, hdeps, hopt, hpeer, hdev, hcase⟩
    have hp : pass entryRules ms = .ok () := (pass_iff entry_corr ms).mpr hpass
    rcases e with ⟨key', kind', link', pkg', ver', cls', integ', deps', opt', peer', dev'⟩
    simp only at hkey hkind hver hint hdeps hopt hpeer hdev hcase
    subst hkey
    have hk := (kind_iff _ _).mpr hkind
    simp only [entry, bind, Except.bind, hk, jobj, hp, optS_eq hver, optS_eq hint, specsS_eq hdeps,
      specsS_eq hopt, specsS_eq hpeer, specsS_eq hdev]
    cases kind' with
    | root =>
      obtain ⟨rfl, rfl, hpkg⟩ := hcase
      simp [pkgS_eq hpkg]
    | localLoc =>
      obtain ⟨rfl, rfl, hpkg⟩ := hcase
      simp [pkgS_eq hpkg]
    | install
      names =>
      rcases hcase with ⟨hl, t, hr, ⟨w, hw⟩, hloc, rfl, rfl, hpkg⟩ | ⟨hl, ⟨w, hw⟩, rfl, hcls, hpkg⟩
      · have hl' : jgetBool ms "link" = true := (jgetBool_true ms "link").mpr hl
        have hr' : jgetStr? ms "resolved" = some t := (jgetStr?_some ms "resolved" t).mpr hr
        have hkt : (kindsOf pk)[t]? = some .localLoc :=
          (kindsOf_get pk t _).mpr ⟨⟨w, hw⟩, (kind_iff _ _).mpr hloc⟩
        simp [hl', hr', hkt, pkgS_eq hpkg]
      · have hl' : jgetBool ms "link" = false := jgetBool_false hl
        have hn : need ms "version" = .ok () := (need_ok ms "version").mpr (by simp [hw])
        rcases hcls with ⟨hb, rfl⟩ | ⟨hb, r, hr, hres⟩
        · have hb' : jgetBool ms "inBundle" = true := (jgetBool_true ms "inBundle").mpr hb
          simpa [hl', hn, hb', classOf_bundle, pure, Except.pure] using pkgS_eq hpkg
        · have hb' : jgetBool ms "inBundle" = false := jgetBool_false hb
          have hc : classOf false (jgetStr? ms "resolved") = some cls' := by
            rw [optS_eq hr]
            exact (classOf_iff r cls').mpr hres
          simpa [hl', hn, hb', hc, pure, Except.pure] using pkgS_eq hpkg

theorem entries_ok (pk : List (String × Value)) (g : String × Value → String → String)
    (es : List Entry) :
    mapAll (fun kv => (entry (kindsOf pk) kv.1 kv.2).mapError (g kv)) pk = .ok es ↔
      pk.length = es.length ∧ ∀ q ∈ pk.zip es, EntryS pk q.1.1 q.1.2 q.2 := by
  rw [mapAll_ok]
  simp only [mapError_ok, entry_ok]

/-! ## The top level (P1) -/

theorem version_ok (ms : List (String × Value)) (v3 : Bool) :
    version ms = .ok v3 ↔ VersionS ms v3 := by
  unfold version VersionS
  split
  · rename_i h
    rw [h]
    cases v3 <;> simp
  · rename_i h
    rw [h]
    cases v3 <;> simp
  · simp_all
  · rename_i h
    rw [h]
    simp

theorem top_ok (v : Value) (pk : List (String × Value)) :
    top v = .ok pk ↔
      ∃ (ms : List (String × Value)) (v3 : Bool),
        v = .obj ms ∧
          VersionS ms v3 ∧ PassS (topRulesS v3) ms ∧ ms.lookup "packages" = some (.obj pk) := by
  constructor
  · intro h
    simp only [top, bind, Except.bind] at h
    cases v with
    | obj ms =>
      simp only [jobj, Except.mapError] at h
      cases hv : version ms with
      | error _ => simp [hv] at h
      | ok v3 =>
        simp only [hv] at h
        cases hp : pass (topRules v3) ms with
        | error _ => simp [hp] at h
        | ok u =>
          simp only [hp] at h
          cases hn : need ms "packages" with
          | error _ => simp [hn] at h
          | ok u' =>
            simp only [hn, pure, Except.pure, Except.ok.injEq] at h
            have hpass :=
              (pass_iff (top_corr v3) ms).mp
                (by
                  cases u; exact hp)
            obtain ⟨w, hw⟩ :=
              Option.isSome_iff_exists.mp
                ((need_ok ms "packages").mp
                  (by
                    cases u'; exact hn))
            obtain ⟨pk', rfl⟩ : ∃ pk', w = .obj pk' := pass_lookup hpass rfl hw
            refine ⟨ms, v3, rfl, (version_ok ms v3).mp hv, hpass, ?_⟩
            rw [hw, ← h]
            simp [jgetObj, hw]
    | _ => simp [jobj, Except.mapError] at h
  · rintro ⟨ms, v3, rfl, hv, hp, hk⟩
    have hv' := (version_ok ms v3).mpr hv
    have hp' := (pass_iff (top_corr v3) ms).mpr hp
    have hn : need ms "packages" = .ok () := (need_ok ms "packages").mpr (by simp [hk])
    simp [top, bind, Except.bind, jobj, Except.mapError, hv', hp', hn, jgetObj, hk, pure,
      Except.pure]

end FvdepAudit.Scan.Npm.Proof
