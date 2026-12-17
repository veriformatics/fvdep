import FvdepAudit.Json.Proof.Decode
import FvdepAudit.Scan.Npm.Proof.Bridge
import FvdepAudit.Scan.Npm.Proof.Occ

/-! `npmExact`: F2's reader accepts exactly the bytes `NpmS` relates (J's value, P1–P4's layout,
B3 + P5's graph rules) + returns exactly the spec's occurrences (L3–L7 + L6). J's decoded value has
unique keys in every object (`keysAscend`): the premise the link + index maps + L6's merge read. -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Npm
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Npm.Spec
open FvdepCore.Json (Value)

/-! ## Unique keys (J) -/

theorem members_asc :
    ∀ ms : List (String × Value),
      FvdepAudit.Json.Spec.keysAscendMembers ms = true →
        ∀ kv ∈ ms, FvdepAudit.Json.Spec.keysAscend kv.2 = true
  | [], _ => by simp
  | (k, v) :: ms, h => by
    simp only [FvdepAudit.Json.Spec.keysAscendMembers, Bool.and_eq_true] at h
    intro kv hkv
    rw [List.mem_cons] at hkv
    rcases hkv with rfl | hkv
    · exact h.1
    · exact members_asc ms h.2 kv hkv

theorem asc_obj {ms : List (String × Value)}
    (h : FvdepAudit.Json.Spec.keysAscend (.obj ms) = true) :
    (ms.map (·.1)).Nodup ∧ ∀ kv ∈ ms, FvdepAudit.Json.Spec.keysAscend kv.2 = true := by
  simp only [FvdepAudit.Json.Spec.keysAscend, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.imp fun hl he => ?_, members_asc ms h.2⟩
  subst he
  exact String.lt_irrefl _ hl

/-! ## The layout's facts -/

theorem laid_mem {pk : List (String × Value)} {es : List Entry} (h : Laid pk es) {e : Entry}
    (he : e ∈ es) : ∃ kv ∈ pk, EntryS pk kv.1 kv.2 e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < pk.length := h.1 ▸ hi
  exact ⟨pk[i], List.getElem_mem hi', h.2 _ (zip_mem h.1 hi')⟩

theorem resolvedS_ne {r : Option String} {c : Class} (h : ResolvedS r c) : c ≠ .localTree := by
  cases h <;> simp

theorem laid_cls {pk : List (String × Value)} {es : List Entry} (h : Laid pk es) : ClsOk es := by
  intro e he hl
  obtain ⟨kv, -, ms, -, -, -, -, -, -, -, -, -, -, hcase⟩ := laid_mem h he
  unfold IsRootS
  revert hcase
  cases e.kind with
  | root =>
    rintro ⟨-, hc, -⟩
    simp [hc]
  | localLoc =>
    rintro ⟨-, hc, -⟩
    simp [hc]
  | install names =>
    rintro (⟨-, t, -, -, -, hlk, -⟩ | ⟨-, -, -, hcls, -⟩)
    · rw [hl] at hlk
      cases hlk
    · have hcls' : e.cls ≠ .localTree := by
        rcases hcls with ⟨-, hc⟩ | ⟨-, r, -, hr⟩
        · rw [hc]
          simp
        · exact resolvedS_ne hr
      constructor
      · intro h'
        exact absurd h' hcls'
      · intro h'
        exact absurd rfl (h' names)

theorem laid_sri {pk : List (String × Value)} {es : List Entry} (h : Laid pk es) : SriOk es := by
  intro e he s hs
  obtain ⟨kv, -, ms, -, -, -, hpass, -, hint, -⟩ := laid_mem h he
  rw [hs] at hint
  simp only [OptS] at hint
  obtain ⟨s', outs, e', ho⟩ := rule_some (P := SriV) rfl hpass hint
  cases e'
  exact ⟨outs, ho⟩

theorem specs_nodup {ms : List (String × Value)} {k : String} {ds : List (String × String)}
    (h : SpecsS ms k ds) (hx : ∀ xs, ms.lookup k = some (.obj xs) → (xs.map (·.1)).Nodup) :
    (ds.map (·.1)).Nodup := by
  rcases h with ⟨-, rfl⟩ | hl
  · simp
  · have := hx _ hl
    rw [List.map_map] at this
    exact this

theorem laid_maps {pk : List (String × Value)} {es : List Entry} (h : Laid pk es)
    (hmaps :
      ∀ kv ∈ pk,
        ∀ ems, kv.2 = .obj ems → ∀ k xs, ems.lookup k = some (.obj xs) → (xs.map (·.1)).Nodup) :
    MapsNodup es := by
  intro e he
  obtain ⟨kv, hkv, ms, -, -, hv, -, -, -, hdeps, -, -, hdev, -⟩ := laid_mem h he
  exact
    ⟨specs_nodup hdeps (hmaps kv hkv ms hv "dependencies"),
      specs_nodup hdev (hmaps kv hkv ms hv "devDependencies")⟩

/-! ## The lock -/

theorem edgeCount_eq (es : List Entry) : edgeCount es = EdgesS es := rfl

theorem lock_ok (pk : List (String × Value)) (hpk : (pk.map (·.1)).Nodup)
    (hmaps :
      ∀ kv ∈ pk,
        ∀ ems, kv.2 = .obj ems → ∀ k xs, ems.lookup k = some (.obj xs) → (xs.map (·.1)).Nodup)
    (occs : List Occurrence) :
    lock pk = .ok occs ↔
      (∃ w, pk.lookup "" = some w) ∧ ∃ es, Laid pk es ∧ GraphS es ∧ occs = OccsS es := by
  constructor
  · intro h
    simp only [lock, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i u hroot
      split at h
      · cases h
      · rename_i es hes
        have hl : Laid pk es := (entries_ok pk _ es).mp hes
        rw [edgesAll_eq hl] at h
        split at h
        · cases h
        · rename_i u1 hid
          split at h
          · cases h
          · rename_i u2 hed
            split at h
            · cases h
            · rename_i rs hrs
              simp only [pure, Except.pure, Except.ok.injEq] at h
              have hkeys : (es.map (·.key)).Nodup := by
                rw [laid_keys hl]
                exact hpk
              have hm := laid_maps hl hmaps
              obtain ⟨hlen, hq⟩ := (mapAll_ok _ es rs).mp hrs
              have hb := lockOf_built hl hkeys hm rs hlen hq
              have hU := unres_go hl es rs hlen hm hq
              refine
                ⟨Option.isSome_iff_exists.mp ((check_ok _ _ u).mp hroot), es, hl,
                  ⟨?_, ?_, fun e he =>
                    (edge_exist hl hkeys e (hm e he).1 (hm e he).2).mp
                      ((mapAll_exists _ es).mp ⟨rs, hrs⟩ e he)⟩,
                  ?_⟩
              · have := of_decide_eq_true ((check_ok _ _ u1).mp hid)
                rw [hl.1] at this
                simpa [maxIds] using this
              · have := of_decide_eq_true ((check_ok _ _ u2).mp hed)
                rw [edgeCount_eq] at this
                simpa [maxEdges] using this
              · rw [← h]
                exact occs_eq hb (laid_cls hl) (laid_sri hl) _ hU
  · rintro ⟨hroot, es, hl, ⟨h1, h2, h3⟩, rfl⟩
    have hkeys : (es.map (·.key)).Nodup := by
      rw [laid_keys hl]
      exact hpk
    have hm := laid_maps hl hmaps
    obtain ⟨rs, hrs⟩ :=
      (mapAll_exists _ es).mpr fun e he =>
        (edge_exist hl hkeys e (hm e he).1 (hm e he).2).mpr (h3 e he)
    obtain ⟨hlen, hq⟩ := (mapAll_ok _ es rs).mp hrs
    have hb := lockOf_built hl hkeys hm rs hlen hq
    have hU := unres_go hl es rs hlen hm hq
    have hes := (entries_ok pk (fun kv s => ("/packages/" ++ kv.1) ++ s) es).mpr hl
    have hr : ∀ msg, check (pk.lookup "").isSome msg = .ok () := fun _ =>
      (check_ok _ _ _).mpr (Option.isSome_iff_exists.mpr hroot)
    have hi : ∀ msg, check (decide (pk.length ≤ maxIds)) msg = .ok () := fun _ =>
      (check_ok _ _ _).mpr
        (decide_eq_true
          (by
            rw [hl.1]
            simpa [maxIds] using h1))
    have he : ∀ msg, check (decide (edgeCount es ≤ maxEdges)) msg = .ok () := fun _ =>
      (check_ok _ _ _).mpr
        (decide_eq_true
          (by
            rw [edgeCount_eq]
            simpa [maxEdges] using h2))
    have hrs' : edgesAll es = .ok rs := by
      rw [edgesAll_eq hl]; exact hrs
    simp only [lock, bind, Except.bind, hr, hes, hi, he, hrs', pure, Except.pure, Except.ok.injEq]
    exact occs_eq hb (laid_cls hl) (laid_sri hl) _ hU

theorem occsS_nil : OccsS [] = [] := by simp [OccsS, idsS]

theorem graphS_nil : GraphS [] := ⟨by simp, by simp [EdgesS], by simp⟩

theorem manifest_ok (v : Value) (hv : FvdepAudit.Json.Spec.keysAscend v = true)
    (occs : List Occurrence) : manifest v = .ok occs ↔ LockS v occs := by
  unfold LockS LayoutS
  constructor
  · intro h
    simp only [manifest, bind, Except.bind] at h
    cases ht : top v with
    | error _ => simp [ht] at h
    | ok pk =>
      simp only [ht] at h
      obtain ⟨ms, v3, rfl, hver, hpass, hpk⟩ := (top_ok _ pk).mp ht
      cases he : pk.isEmpty with
      | true =>
        have e0 : pk = [] := List.isEmpty_iff.mp he
        subst e0
        simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact
          ⟨[], ⟨ms, [], v3, rfl, hver, hpass, hpk, Or.inl rfl, rfl, by simp⟩, graphS_nil,
            occsS_nil.symm⟩
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hms, hall⟩ := asc_obj hv
        have hpkv := hall _ (mem_of_lookup hpk)
        obtain ⟨hpkn, hpka⟩ := asc_obj hpkv
        have hmaps :
          ∀ kv ∈ pk,
            ∀ ems,
              kv.2 = .obj ems → ∀ k xs, ems.lookup k = some (.obj xs) → (xs.map (·.1)).Nodup := by
          intro kv hkv ems hems k xs hk
          have h1 := hpka kv hkv
          rw [hems] at h1
          exact (asc_obj ((asc_obj h1).2 _ (mem_of_lookup hk))).1
        obtain ⟨hroot, es, hl, hg, rfl⟩ := (lock_ok pk hpkn hmaps occs).mp h
        exact ⟨es, ⟨ms, pk, v3, rfl, hver, hpass, hpk, Or.inr hroot, hl.1, hl.2⟩, hg, rfl⟩
  · rintro ⟨es, ⟨ms, pk, v3, rfl, hver, hpass, hpk, hroot, hlen, hent⟩, hg, rfl⟩
    have ht := (top_ok _ pk).mpr ⟨ms, v3, rfl, hver, hpass, hpk⟩
    rcases hroot with rfl | hroot
    · have e0 : es = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst e0
      simp [manifest, bind, Except.bind, ht, pure, Except.pure, occsS_nil]
    · have hne : pk.isEmpty = false := by
        obtain ⟨w, hw⟩ := hroot
        cases pk with
        | nil => simp at hw
        | cons _ _ => rfl
      obtain ⟨hms, hall⟩ := asc_obj hv
      have hpkv := hall _ (mem_of_lookup hpk)
      obtain ⟨hpkn, hpka⟩ := asc_obj hpkv
      have hmaps :
        ∀ kv ∈ pk,
          ∀ ems,
            kv.2 = .obj ems → ∀ k xs, ems.lookup k = some (.obj xs) → (xs.map (·.1)).Nodup := by
        intro kv hkv ems hems k xs hk
        have h1 := hpka kv hkv
        rw [hems] at h1
        exact (asc_obj ((asc_obj h1).2 _ (mem_of_lookup hk))).1
      have hlk := (lock_ok pk hpkn hmaps (OccsS es)).mpr ⟨hroot, es, ⟨hlen, hent⟩, hg, rfl⟩
      simp only [manifest, bind, Except.bind, ht, hne, Bool.false_eq_true, ↓reduceIte, hlk]

/-- U12 F2 (`npmExact`): `Npm.read` returns occurrences exactly when `NpmS` relates the bytes
to them. -/
theorem npmExact (b : ByteArray) (occs : List Occurrence) :
    FvdepCore.Scan.Npm.read b = .ok occs ↔ NpmS b occs := by
  unfold FvdepCore.Scan.Npm.read NpmS
  cases hd : FvdepCore.Json.decode b with
  | error e =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro v hv
    have := (FvdepAudit.Json.Proof.decode_exact b (.ok v)).mpr hv
    rw [hd] at this
    cases this
  | ok v =>
    simp only
    have hv := (FvdepAudit.Json.Proof.decode_valid b v hd).2.2.2
    constructor
    · intro hm
      exact ⟨v, (FvdepAudit.Json.Proof.decode_exact b (.ok v)).mp hd, (manifest_ok v hv occs).mp hm⟩
    · rintro ⟨v', hv', hl⟩
      have h' := (FvdepAudit.Json.Proof.decode_exact b (.ok v')).mpr hv'
      rw [hd] at h'
      have e := Except.ok.inj h'
      subst e
      exact (manifest_ok v hv occs).mpr hl

end FvdepAudit.Scan.Npm.Proof
