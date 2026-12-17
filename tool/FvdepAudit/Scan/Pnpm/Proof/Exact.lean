import FvdepAudit.Scan.Pnpm.Proof.Occ
import FvdepAudit.Scan.Yaml.Proof.Doc

/-! `pnpmExact`: F1's reader accepts exactly the bytes `PnpmS` relates (Y's documents, N1–N5's
layout, N5–N6's graph rules, B3 over both documents) + returns exactly the spec's occurrences
(L3–L7). Y's documents hold each key once in every mapping (`KeysOK`): the premise the key → index
maps + the importer trie read. -/

namespace FvdepAudit.Scan.Pnpm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Pnpm FvdepAudit.Scan.Pnpm.Spec
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof
open FvdepCore.Scan.Yaml (Node)

/-! ## Unique keys (Y4) -/

theorem keysOK_members :
    ∀ ms : List (String × Node),
      FvdepAudit.Scan.Yaml.Spec.KeysOKMembers ms → ∀ kv ∈ ms, FvdepAudit.Scan.Yaml.Spec.KeysOK kv.2
  | [], _ => by simp
  | (k, v) :: ms, h => by
    simp only [FvdepAudit.Scan.Yaml.Spec.KeysOKMembers] at h
    intro kv hkv
    rw [List.mem_cons] at hkv
    rcases hkv with rfl | hkv
    · exact h.1
    · exact keysOK_members ms h.2 kv hkv

theorem section_nodup {ms : List (String × Node)} (h : FvdepAudit.Scan.Yaml.Spec.KeysOK (.map ms))
    (k : String) : ((getMap ms k).map (·.1)).Nodup := by
  simp only [FvdepAudit.Scan.Yaml.Spec.KeysOK] at h
  unfold getMap
  split
  · rename_i kvs hl
    have hv := keysOK_members ms h.2 _ (mem_of_lookup hl)
    simp only [FvdepAudit.Scan.Yaml.Spec.KeysOK] at hv
    exact hv.1
  · exact List.nodup_nil

theorem docR_nodup {boot : Bool} {ms : List (String × Node)}
    (h : FvdepAudit.Scan.Yaml.Spec.KeysOK (.map ms)) :
    ((docR boot ms).pkgs.map (·.key)).Nodup ∧
      ((docR boot ms).snaps.map (·.key)).Nodup ∧ ((docR boot ms).imps.map (·.id)).Nodup := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (docR boot ms).pkgs.map (·.key) = (getMap ms "packages").map (·.1) := by
      simp only [docR, List.map_map]
      rfl
    rw [e]
    exact section_nodup h _
  · have e : (docR boot ms).snaps.map (·.key) = (getMap ms "snapshots").map (·.1) := by
      simp only [docR, List.map_map]
      rfl
    rw [e]
    exact section_nodup h _
  · have e : (docR boot ms).imps.map (·.id) = (getMap ms "importers").map (·.1) := by
      simp only [docR, List.map_map]
      rfl
    rw [e]
    exact section_nodup h _

theorem maxIds_eq : maxIds = 2 ^ 18 := rfl

theorem snappedChk_ok (ps : List Pkg) (bs : List (Nat × Bool)) :
    snappedChk ps bs = .ok () ↔ unsnapped ps bs = none := by
  unfold snappedChk
  split <;> simp_all

theorem maxEdges_eq : maxEdges = 2 ^ 20 := rfl

/-! ## One document -/

/-- N1–N6 + B3: a document the reader accepts = its spec records, graph rules + counts, its lock
graph's occurrences = `OccsS`. -/
theorem docOf_sound (boot : Bool) (n0 e0 : Nat) (ms : List (String × Node))
    (hk : FvdepAudit.Scan.Yaml.Spec.KeysOK (.map ms)) (n e : Nat) (g : Lock)
    (h : docOf boot n0 e0 ms = .ok (n, e, g)) :
    ∃ d,
      DocS boot ms d ∧
        GraphS d ∧
        n = n0 + d.snaps.length ∧
        n ≤ 2 ^ 18 ∧ e = e0 + RefsS d ∧ e ≤ 2 ^ 20 ∧ g.occurrences = OccsS d := by
  obtain ⟨hpn, hsn, hin⟩ := docR_nodup (boot := boot) hk
  simp only [docOf, bindU_ok] at h
  obtain ⟨hv, hp, hboot, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨bs, hbs, h⟩ := h
  simp only [bindU_ok] at h
  obtain ⟨hun, hc1, hc2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨sts, hsts, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨its, hits, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hlay := (layout_iff boot ms).mp ⟨hv, hp, hboot⟩
  have hd : DocS boot ms (docR boot ms) := (docS_iff boot ms _).mpr ⟨hlay, rfl⟩
  have hun' : unsnapped (docR boot ms).pkgs bs = none := (snappedChk_ok _ _).mp hun
  refine ⟨docR boot ms, hd, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, rfl, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, gs, hp', hg⟩ := (bases_exist _ hpn _).mp ⟨bs, hbs⟩ s hs
    exact ⟨p, gs, hp', hg⟩
  · exact (snapped_iff _ hpn _ bs hbs).mp hun'
  · intro s hs x hx
    obtain ⟨ts, hts⟩ := (mapAll_exists _ _).mp ⟨sts, hsts⟩ s hs
    exact (resolves_iff _ hsn x).mpr ((targets_exist _ _ _ _ s.deps).mp ⟨ts, hts⟩ x hx)
  · intro im him x hx
    obtain ⟨ts, hts⟩ := (mapAll_exists _ _).mp ⟨its, hits⟩ im him
    unfold impTargets at hts
    exact (resolves_iff _ hsn x).mpr ((targets_exist _ _ _ _ im.deps).mp ⟨ts, hts⟩ x hx)
  · simpa [check_ok, maxIds_eq] using hc1
  · simpa [check_ok, maxEdges_eq, RefsS, refCount, docR] using hc2
  · exact occs_eq (lockOf_built _ hpn hsn hin bs its sts hbs hsts hits) hpn

/-- N1–N6 + B3: a document of the spec's records, graph rules + counts = one the reader accepts, its
lock graph's occurrences = `OccsS`. -/
theorem docOf_complete (boot : Bool) (n0 e0 : Nat) (ms : List (String × Node))
    (hk : FvdepAudit.Scan.Yaml.Spec.KeysOK (.map ms)) (d : DocR) (hd : DocS boot ms d)
    (hg : GraphS d) (hn : n0 + d.snaps.length ≤ 2 ^ 18) (he : e0 + RefsS d ≤ 2 ^ 20) :
    ∃ g,
      docOf boot n0 e0 ms = .ok (n0 + d.snaps.length, e0 + RefsS d, g) ∧
        g.occurrences = OccsS d := by
  obtain ⟨hlay, rfl⟩ := (docS_iff boot ms d).mp hd
  obtain ⟨hpn, hsn, hin⟩ := docR_nodup (boot := boot) hk
  obtain ⟨hv, hp, hboot⟩ := (layout_iff boot ms).mpr hlay
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
  obtain ⟨bs, hbs⟩ :=
    (bases_exist _ hpn _).mpr fun s hs => by
      obtain ⟨p, gs, hb⟩ := hg1 s hs
      exact ⟨p, gs, hb.1, hb.2⟩
  have hun : unsnapped (docR boot ms).pkgs bs = none := (snapped_iff _ hpn _ bs hbs).mpr hg2
  obtain ⟨sts, hsts⟩ :=
    (mapAll_exists _ _).mpr fun s hs =>
      (targets_exist _ _ _ _ s.deps).mpr fun x hx => (resolves_iff _ hsn x).mp (hg3 s hs x hx)
  obtain ⟨its, hits⟩ :=
    (mapAll_exists
          (impTargets (indexOf ((docR boot ms).snaps.map (·.key))) (docR boot ms).imps.length
            (trieOf (docR boot ms).imps).1 (trieOf (docR boot ms).imps).2)
          _).mpr
      fun im him => by
      unfold impTargets
      exact
        (targets_exist _ _ _ _ im.deps).mpr fun x hx => (resolves_iff _ hsn x).mp (hg4 im him x hx)
  refine
    ⟨lockOf (docR boot ms).comparable (docR boot ms).imps (docR boot ms).pkgs.toArray bs its sts,
      ?_, occs_eq (lockOf_built _ hpn hsn hin bs its sts hbs hsts hits) hpn⟩
  simp only [docOf, bindU_ok]
  refine ⟨hv, hp, hboot, ?_⟩
  rw [bind_ok]
  refine ⟨bs, hbs, ?_⟩
  simp only [bindU_ok]
  refine ⟨(snappedChk_ok _ _).mpr hun, (check_ok _ _ _).mpr ?_, (check_ok _ _ _).mpr ?_, ?_⟩
  · simpa [maxIds_eq, docR] using hn
  · simpa [maxEdges_eq, RefsS, refCount, docR] using he
  rw [bind_ok]
  refine ⟨sts, hsts, ?_⟩
  rw [bind_ok]
  exact ⟨its, hits, rfl⟩

/-- U12 F1 (`pnpmExact`): `Pnpm.read` returns occurrences exactly when `PnpmS` relates the bytes
to them. -/
theorem pnpmExact (b : ByteArray) (occs : List Occurrence) :
    FvdepCore.Scan.Pnpm.read b = .ok occs ↔ PnpmS b occs := by
  unfold FvdepCore.Scan.Pnpm.read PnpmS
  cases hy : FvdepCore.Scan.Yaml.read b with
  | error r =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro docs hd
    have := (FvdepAudit.Scan.Yaml.Proof.yamlExact b docs).mpr hd
    rw [hy] at this
    cases this
  | ok docs =>
    have hdoc := (FvdepAudit.Scan.Yaml.Proof.yamlExact b docs).mp hy
    have hkeys : ∀ d ∈ docs, FvdepAudit.Scan.Yaml.Spec.KeysOK (.map d) := by
      obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hdoc
      exact fun d hd => (h d hd).2
    have hR :
      (∃ docs', FvdepAudit.Scan.Yaml.Spec.Doc b docs' ∧ StreamS docs' occs) ↔
        StreamS docs occs := by
      constructor
      · rintro ⟨docs', hd', hs⟩
        have := (FvdepAudit.Scan.Yaml.Proof.yamlExact b docs').mpr hd'
        rw [hy] at this
        rw [← Except.ok.inj this] at hs
        exact hs
      · intro hs
        exact ⟨docs, hdoc, hs⟩
    rw [hR]
    match docs, hkeys with
    | [], _ => simp [StreamS]
    | [d], hkeys =>
      have hk := hkeys d List.mem_cons_self
      simp only
      constructor
      · intro h
        rw [bind_ok] at h
        obtain ⟨⟨n, e, g⟩, hdo, h⟩ := h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨dd, hD, hG, rfl, hn, rfl, he, hocc⟩ := docOf_sound false 0 0 d hk n e g hdo
        exact Or.inl ⟨d, dd, rfl, hD, hG, by simpa using hn, by simpa using he, hocc⟩
      · rintro (⟨ms, dd, hdocs, hD, hG, hn, he, rfl⟩ | ⟨bms, ms, b', dd, hdocs, -⟩)
        · simp only [List.cons.injEq, and_true] at hdocs
          subst hdocs
          obtain ⟨g, hdo, hgo⟩ :=
            docOf_complete false 0 0 d hk dd hD hG (by simpa using hn) (by simpa using he)
          rw [hdo, ok_bind]
          simp only [pure, Except.pure, hgo]
        · simp at hdocs
    | [bd, d], hkeys =>
      have hkb := hkeys bd List.mem_cons_self
      have hkd := hkeys d (by simp)
      simp only
      constructor
      · intro h
        rw [bind_ok] at h
        obtain ⟨⟨n, e, gb⟩, hbd, h⟩ := h
        rw [mapError_ok] at hbd
        obtain ⟨b', hDb, hGb, rfl, -, rfl, -, -⟩ := docOf_sound true 0 0 bd hkb n e gb hbd
        simp only at h
        rw [bind_ok] at h
        obtain ⟨⟨n', e', g⟩, hdd, h⟩ := h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨dd, hDd, hGd, rfl, hn, rfl, he, hocc⟩ := docOf_sound false _ _ d hkd n' e' g hdd
        exact
          Or.inr
            ⟨bd, d, b', dd, rfl, hDb, hGb, hDd, hGd, by simpa using hn, by simpa using he, hocc⟩
      · rintro (⟨ms, dd, hdocs, -⟩ | ⟨bms, ms, b', dd, hdocs, hDb, hGb, hDd, hGd, hn, he, rfl⟩)
        · simp at hdocs
        · simp only [List.cons.injEq, and_true] at hdocs
          obtain ⟨rfl, rfl⟩ := hdocs
          obtain ⟨gb, hdb, -⟩ :=
            docOf_complete true 0 0 bd hkb b' hDb hGb
              (by
                rw [Nat.zero_add]
                exact Nat.le_trans (Nat.le_add_right _ _) hn)
              (by
                rw [Nat.zero_add]
                exact Nat.le_trans (Nat.le_add_right _ _) he)
          obtain ⟨g, hdd, hgo⟩ :=
            docOf_complete false (0 + b'.snaps.length) (0 + RefsS b') d hkd dd hDd hGd
              (by
                rw [Nat.zero_add]
                exact hn)
              (by
                rw [Nat.zero_add]
                exact he)
          rw [hdb]
          simp only [Except.mapError, ok_bind]
          rw [hdd, ok_bind]
          simp only [pure, Except.pure, hgo]
    | _ :: _ :: _ :: _, _ => simp [StreamS]

end FvdepAudit.Scan.Pnpm.Proof
