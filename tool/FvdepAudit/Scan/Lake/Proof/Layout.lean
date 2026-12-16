import FvdepAudit.Package.Grammar.Proof
import FvdepAudit.Scan.Lake.Proof.Name
import FvdepAudit.Scan.Layout.Proof

/-! F5's layout (V1, V2) + graph rules (B3, V3): the shipped checks + records
(`FvdepCore.Scan.Lake`) decide `FvdepAudit.Scan.Lake.Spec`'s forms. -/

namespace FvdepAudit.Scan.Lake.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Lake
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Lake.Spec
open FvdepCore.Json (Value)

/-! ## Members -/

theorem nameChk_ok (v : Value) : nameChk v = .ok () ↔ IsName v := by
  cases v with
  | str s =>
    constructor
    · intro h
      simp only [nameChk, jstr, bind, Except.bind] at h
      cases hn : name s with
      | none => simp [hn] at h
      | some xs => exact ⟨s, xs, rfl, (name_iff s xs).mp hn⟩
    · rintro ⟨s', xs, he, hxs⟩
      have e := Value.str.inj he
      subst e
      simp [nameChk, jstr, bind, Except.bind, (name_iff s xs).mpr hxs]
  | _ => simp [nameChk, jstr, bind, Except.bind, IsName]

theorem isRev_iff (s : String) : isRev s = true ↔ RevS s := by
  simp [isRev, RevS, List.all_eq_true, FvdepAudit.Package.Grammar.Proof.hexChar_iff]

theorem revChk_ok (v : Value) : revChk v = .ok () ↔ ∃ s, v = .str s ∧ RevS s := by
  cases v with
  | str s =>
    simp only [revChk, jstr, bind, Except.bind, Value.str.injEq, exists_eq_left']
    rw [← isRev_iff]
    cases isRev s <;> simp
  | _ => simp [revChk, jstr, bind, Except.bind]

theorem git_corr : Corr gitRules gitRulesS :=
  ⟨⟨rfl, fun _ => by simp, rfl, jstrChk_ok, rfl, revChk_ok, rfl, nameChk_ok, rfl, jboolChk_ok, rfl,
      jstrOrNull_ok, rfl, jstrOrNull_ok, rfl, jstrOrNull_ok, rfl, jstrChk_ok, rfl, jstrChk_ok,
      trivial⟩,
    rfl⟩

theorem path_corr (v13 : Bool) : Corr (pathRules v13) (pathRulesS v13) := by
  refine
    ⟨corrRead_append
        ⟨rfl, fun _ => by simp, rfl, jstrChk_ok, rfl, nameChk_ok, rfl, jboolChk_ok, rfl, jstrChk_ok,
          rfl, jstrChk_ok, rfl, jstrOrNull_ok, trivial⟩
        ?_,
      rfl⟩
  cases v13
  · exact trivial
  · exact ⟨rfl, jboolChk_ok, trivial⟩

theorem top_corr (fixed : Bool) : Corr (topRules fixed) (topRulesS fixed) := by
  refine
    ⟨corrRead_append
        ⟨rfl, fun _ => by simp, rfl, unit_jarr, rfl, nameChk_ok, rfl, jstrChk_ok, rfl,
          jstrOrNull_ok, trivial⟩
        ?_,
      rfl⟩
  cases fixed
  · exact trivial
  · exact ⟨rfl, jboolChk_ok, trivial⟩

/-! ## Entries (V2) -/

theorem isGit_git {ms : List (String × Value)} (h : ms.lookup "type" = some (.str "git")) :
    isGit ms = .ok true := by simp [isGit, h]

theorem isGit_path {ms : List (String × Value)} (h : ms.lookup "type" = some (.str "path")) :
    isGit ms = .ok false := by
  have h1 : ("path" == "git") = false := by decide
  simp [isGit, h, h1]

theorem isGit_sound {ms : List (String × Value)} {g : Bool} (h : isGit ms = .ok g) :
    g = true ∧ ms.lookup "type" = some (.str "git") ∨
      g = false ∧ ms.lookup "type" = some (.str "path") := by
  unfold isGit at h
  split at h
  next t ht =>
    by_cases h1 : (t == "git") = true
    · simp only [h1, ↓reduceIte, Except.ok.injEq] at h
      have : t = "git" := by simpa using h1
      exact Or.inl ⟨h.symm, by rw [ht, this]⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (t == "path") = true
      · simp only [h2, ↓reduceIte, Except.ok.injEq] at h
        have : t = "path" := by simpa using h2
        exact Or.inr ⟨h.symm, by rw [ht, this]⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  next => simp at h
  next => simp at h

theorem name_get {ms : List (String × Value)} {s : String} {xs : List String}
    (hn : ms.lookup "name" = some (.str s)) (hxs : NameS s xs) :
    (name (jgetStr ms "name")).getD [] = xs := by
  rw [jgetStr_eq hn, (name_iff s xs).mpr hxs]
  rfl

theorem gitEntry_ok (ms : List (String × Value)) (e : Entry) :
    gitEntry ms = .ok e ↔
      PassS gitRulesS ms ∧
        (∃ u, ms.lookup "url" = some u) ∧
        (∃ r, ms.lookup "rev" = some (.str r) ∧ e.rev = some r) ∧
        (∃ s, ms.lookup "name" = some (.str s) ∧ NameS s e.name) ∧
        ms.lookup "inherited" = some (.bool e.inherited) := by
  simp only [gitEntry, bind_ok, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨u1, hp, u2, hu, u3, hr, u4, hn, u5, hi, rfl⟩
    cases u1
    cases u2
    cases u3
    cases u4
    cases u5
    have hps := (pass_iff git_corr ms).mp hp
    obtain ⟨wu, hwu⟩ := Option.isSome_iff_exists.mp ((need_ok ms "url").mp hu)
    obtain ⟨wr, hwr⟩ := Option.isSome_iff_exists.mp ((need_ok ms "rev").mp hr)
    obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp ((need_ok ms "name").mp hn)
    obtain ⟨wi, hwi⟩ := Option.isSome_iff_exists.mp ((need_ok ms "inherited").mp hi)
    obtain ⟨r, rfl, -⟩ : ∃ s, wr = .str s ∧ RevS s := pass_lookup hps rfl hwr
    obtain ⟨s, xs, rfl, hxs⟩ : IsName wn := pass_lookup hps rfl hwn
    obtain ⟨b, rfl⟩ : IsJBool wi := pass_lookup hps rfl hwi
    refine
      ⟨hps, ⟨wu, hwu⟩, ⟨r, hwr, by rw [jgetStr_eq hwr]⟩, ⟨s, hwn, ?_⟩, by rw [jgetBool_eq hwi, hwi]⟩
    rw [name_get hwn hxs]
    exact hxs
  · rintro ⟨hps, ⟨wu, hwu⟩, ⟨r, hwr, hre⟩, ⟨s, hwn, hxs⟩, hwi⟩
    refine
      ⟨(), (pass_iff git_corr ms).mpr hps, (), (need_ok ms "url").mpr (by simp [hwu]), (),
        (need_ok ms "rev").mpr (by simp [hwr]), (), (need_ok ms "name").mpr (by simp [hwn]), (),
        (need_ok ms "inherited").mpr (by simp [hwi]), ?_⟩
    rcases e with ⟨n, rv, inh⟩
    simp only at hre hxs hwi
    rw [name_get hwn hxs, jgetStr_eq hwr, jgetBool_eq hwi, hre]

theorem pathEntry_ok (v13 : Bool) (ms : List (String × Value)) (e : Entry) :
    pathEntry v13 ms = .ok e ↔
      PassS (pathRulesS v13) ms ∧
        (∃ d, ms.lookup "dir" = some d) ∧
        e.rev = none ∧
        (∃ s, ms.lookup "name" = some (.str s) ∧ NameS s e.name) ∧
        ms.lookup "inherited" = some (.bool e.inherited) := by
  simp only [pathEntry, bind_ok, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨u1, hp, u2, hd, u3, hn, u4, hi, rfl⟩
    cases u1
    cases u2
    cases u3
    cases u4
    have hps := (pass_iff (path_corr v13) ms).mp hp
    obtain ⟨wd, hwd⟩ := Option.isSome_iff_exists.mp ((need_ok ms "dir").mp hd)
    obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp ((need_ok ms "name").mp hn)
    obtain ⟨wi, hwi⟩ := Option.isSome_iff_exists.mp ((need_ok ms "inherited").mp hi)
    obtain ⟨s, xs, rfl, hxs⟩ : IsName wn := pass_lookup hps rfl hwn
    obtain ⟨b, rfl⟩ : IsJBool wi := pass_lookup hps rfl hwi
    refine ⟨hps, ⟨wd, hwd⟩, rfl, ⟨s, hwn, ?_⟩, by rw [jgetBool_eq hwi, hwi]⟩
    rw [name_get hwn hxs]
    exact hxs
  · rintro ⟨hps, ⟨wd, hwd⟩, hre, ⟨s, hwn, hxs⟩, hwi⟩
    refine
      ⟨(), (pass_iff (path_corr v13) ms).mpr hps, (), (need_ok ms "dir").mpr (by simp [hwd]), (),
        (need_ok ms "name").mpr (by simp [hwn]), (), (need_ok ms "inherited").mpr (by simp [hwi]),
        ?_⟩
    rcases e with ⟨n, rv, inh⟩
    simp only at hre hxs hwi
    rw [name_get hwn hxs, jgetBool_eq hwi, hre]

theorem entry_ok (v13 : Bool) (v : Value) (e : Entry) : entry v13 v = .ok e ↔ EntryS v13 v e := by
  constructor
  · intro h
    simp only [entry, bind_ok] at h
    obtain ⟨ms, hms, g, hg, hb⟩ := h
    rw [jobj_ok] at hms
    subst hms
    refine ⟨ms, rfl, ?_⟩
    rcases isGit_sound hg with ⟨rfl, hty⟩ | ⟨rfl, hty⟩
    · simp only [↓reduceIte] at hb
      obtain ⟨hps, hu, hr, hn, hi⟩ := (gitEntry_ok ms e).mp hb
      exact ⟨hn, hi, Or.inl ⟨hty, hps, hu, hr⟩⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨hps, hd, hre, hn, hi⟩ := (pathEntry_ok v13 ms e).mp hb
      exact ⟨hn, hi, Or.inr ⟨hty, hps, hd, hre⟩⟩
  · rintro ⟨ms, rfl, hn, hi, ⟨hty, hps, hu, hr⟩ | ⟨hty, hps, hd, hre⟩⟩
    · simp only [entry, jobj, bind, Except.bind, isGit_git hty, ↓reduceIte]
      exact (gitEntry_ok ms e).mpr ⟨hps, hu, hr, hn, hi⟩
    · simp only [entry, jobj, bind, Except.bind, isGit_path hty, Bool.false_eq_true, ↓reduceIte]
      exact (pathEntry_ok v13 ms e).mpr ⟨hps, hd, hre, hn, hi⟩

/-! ## V1 -/

theorem version_ok (ms : List (String × Value)) (ver : String) :
    version ms = .ok ver ↔ ms.lookup "version" = some (.str ver) ∧ ver ∈ versionsS := by
  unfold version
  cases ms.lookup "version" with
  | none => simp
  | some x =>
    cases x with
    | str s =>
      simp only [Option.some.injEq, Value.str.injEq]
      by_cases hc : versions.contains s = true
      · simp only [hc, ↓reduceIte, Except.ok.injEq]
        have hm : s ∈ versionsS := List.contains_iff_mem.mp hc
        constructor
        · rintro rfl
          exact ⟨rfl, hm⟩
        · rintro ⟨rfl, -⟩
          rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        rintro rfl hm
        exact hc (List.contains_iff_mem.mpr hm)
    | _ => simp

theorem bne_decide (a b : String) : (a != b) = decide (a ≠ b) := by by_cases h : a = b <;> simp [h]

theorem beq_decide (a b : String) : (a == b) = decide (a = b) := by by_cases h : a = b <;> simp [h]

/-! ## Graph (B3, V3) -/

theorem repeated_ok :
    ∀ (seen : Std.HashSet (List String)) (i : Nat) (es : List Entry),
      repeated seen i es = .ok () ↔ (es.map (·.name)).Nodup ∧ ∀ e ∈ es, seen.contains e.name = false
  | _, _, [] => by simp [repeated]
  | seen, i, e :: es => by
    have ih := repeated_ok (seen.insert e.name) (i + 1) es
    unfold repeated
    by_cases hc : seen.contains e.name = true
    · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ hall
      have := hall e List.mem_cons_self
      rw [hc] at this
      cases this
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and,
        List.forall_mem_cons, Std.HashSet.contains_insert, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      constructor
      · rintro ⟨hnd, hall⟩
        exact ⟨⟨fun q hq he => (hall q hq).1 he.symm, hnd⟩, hc, fun q hq => (hall q hq).2⟩
      · rintro ⟨⟨hnot, hnd⟩, -, hall⟩
        exact ⟨hnd, fun q hq => ⟨fun he => hnot q hq he.symm, hall q hq⟩⟩

/-! ## The manifest -/

theorem manifest_ok (v : Value) (es : List Entry) :
    manifest v = .ok es ↔ LayoutS v es ∧ GraphS es := by
  have hcap : maxIds = 2 ^ 18 := rfl
  constructor
  · intro h
    simp only [manifest, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain
      ⟨ms, hms, ver, hver, u1, hp, u2, hn1, u3, hn2, u4, hn3, es', hes, u5, hc, u6, hrep, rfl⟩ := h
    cases u1
    cases u2
    cases u3
    cases u4
    cases u6
    rw [mapError_ok, jobj_ok] at hms
    subst hms
    obtain ⟨hv, hmem⟩ := (version_ok ms ver).mp hver
    have hps := (pass_iff (top_corr _) ms).mp hp
    rw [bne_decide] at hps
    obtain ⟨wp, hwp⟩ := Option.isSome_iff_exists.mp ((need_ok ms "packages").mp hn1)
    obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp ((need_ok ms "name").mp hn2)
    obtain ⟨wd, hwd⟩ := Option.isSome_iff_exists.mp ((need_ok ms "lakeDir").mp hn3)
    obtain ⟨xs, rfl⟩ : IsJArr wp := pass_lookup hps rfl hwp
    rw [mapError_ok, jgetArr_eq hwp, mapAt_ok] at hes
    obtain ⟨hl, hall⟩ := hes
    have hlen : es'.length ≤ 2 ^ 18 := by
      rw [← hcap]
      exact of_decide_eq_true ((check_ok _ _ _).mp hc)
    refine
      ⟨⟨ms, ver, xs, rfl, hv, hmem, hps, ⟨wn, hwn⟩, ⟨wd, hwd⟩, hwp, hl, fun q hq => ?_⟩, hlen,
        ((repeated_ok {} 0 es').mp hrep).1⟩
    have := (entry_ok _ q.1 q.2).mp (hall q hq)
    rwa [beq_decide] at this
  · rintro ⟨⟨ms, ver, xs, rfl, hv, hmem, hps, ⟨wn, hwn⟩, ⟨wd, hwd⟩, hwp, hl, hq⟩, hlen, hnd⟩
    have hp : pass (topRules (ver != "1.1.0")) ms = .ok () := by
      rw [bne_decide]
      exact (pass_iff (top_corr _) ms).mpr hps
    have hes : mapAt (entry (ver == "1.3.0")) 0 xs = .ok es := by
      rw [mapAt_ok]
      refine ⟨hl, fun q hq' => (entry_ok _ q.1 q.2).mpr ?_⟩
      rw [beq_decide]
      exact hq q hq'
    have hgt :
      check (decide (es.length ≤ maxIds)) ("more than " ++ toString maxIds ++ " identities") =
        .ok () :=
      (check_ok _ _ ()).mpr (decide_eq_true (by omega))
    have hrep : repeated {} 0 es = .ok () := (repeated_ok {} 0 es).mpr ⟨hnd, fun _ _ => by simp⟩
    simp only [manifest, jobj, Except.mapError, bind, Except.bind,
      (version_ok ms ver).mpr ⟨hv, hmem⟩, hp, (need_ok ms "packages").mpr (by simp [hwp]),
      (need_ok ms "name").mpr (by simp [hwn]), (need_ok ms "lakeDir").mpr (by simp [hwd]),
      jgetArr_eq hwp, hes, hgt, hrep, pure, Except.pure]

end FvdepAudit.Scan.Lake.Proof
