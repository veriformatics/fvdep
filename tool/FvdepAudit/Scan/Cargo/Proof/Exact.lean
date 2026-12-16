import FvdepAudit.Scan.Cargo.Proof.Graph
import FvdepAudit.Scan.Toml.Proof.Doc

/-! `cargoExact`: F3's reader accepts exactly the bytes `CargoS` relates (M's tree, C1–C7's layout,
B3 + C4 + C5's graph rules) + returns exactly the spec's occurrences (L3–L5 + L7 over C6's
roots). -/

namespace FvdepAudit.Scan.Cargo.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Cargo
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Cargo.Spec
open FvdepCore.Scan.Toml (Value)

theorem bind_ok {ε α β : Type} (a : Except ε α) (f : α → Except ε β) (r : β) :
    (a >>= f) = .ok r ↔ ∃ x, a = .ok x ∧ f x = .ok r := by cases a <;> simp [bind, Except.bind]

theorem records_valid {v : Option Value} {ps : List Pkg} (h : RecordsS v ps) : ValidSrc ps := by
  intro i p s hp hs
  match v, h with
  | some (.arr xs), ⟨hl,
      hq⟩ =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    have hi' : i < xs.length := hl ▸ hi
    obtain ⟨kvs, -, hps, -, -, hsrc, -, -⟩ := hq _ (zip_mem hl hi')
    simp only [hs, OptStrAt] at hsrc
    obtain ⟨s', hs', hv⟩ : ∃ s', Value.str s = .str s' ∧ SourceS s' := pass_lookup hps rfl hsrc
    simp only [Value.str.injEq] at hs'
    exact hs' ▸ hv
  | some (.str _), h =>
    simp [RecordsS] at h; subst h; simp at hp
  | some (.int _), h =>
    simp [RecordsS] at h; subst h; simp at hp
  | some (.bool _), h =>
    simp [RecordsS] at h; subst h; simp at hp
  | some (.tbl _), h =>
    simp [RecordsS] at h; subst h; simp at hp
  | none, h =>
    simp [RecordsS] at h; subst h; simp at hp

theorem ofTree_ok (t : Value) (occs : List Occurrence) : ofTree t = .ok occs ↔ LockS t occs := by
  constructor
  · intro h
    simp only [ofTree, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨kvs, ht, u0, hv, u1, hpa, ps, hr, us, hu, g, hg, rfl⟩ := h
    rw [mapError_ok, tbl_ok] at ht
    subst ht
    have hrs := (records_ok _ _ ps).mp hr
    obtain ⟨hgs, hb⟩ := graph_ok hg
    refine
      ⟨kvs, ps, us, rfl,
        ⟨(version_ok kvs).mp
            (by
              cases u0; exact hv),
          (pass_iff top_corr kvs).mp
            (by
              cases u1; exact hpa),
          hrs, (unused_ok kvs us).mp hu⟩,
        hgs, ?_⟩
    exact occurrences_eq hb (records_valid hrs)
  · rintro ⟨kvs, ps, us, rfl, ⟨hv, hpa, hr, hu⟩, hgs, rfl⟩
    obtain ⟨g, hg⟩ := graph_some hgs
    have hb := (graph_ok hg).2
    simp only [ofTree, tbl, bind, Except.bind, Except.mapError, (version_ok kvs).mpr hv,
      (pass_iff top_corr kvs).mpr hpa, (records_ok _ _ ps).mpr hr, (unused_ok kvs us).mpr hu, hg,
      pure, Except.pure, Except.ok.injEq]
    exact occurrences_eq hb (records_valid hr)

/-- U12 F3 (`cargoExact`): `Cargo.read` returns occurrences exactly when `CargoS` relates the
bytes to them. -/
theorem cargoExact (b : ByteArray) (occs : List Occurrence) :
    FvdepCore.Scan.Cargo.read b = .ok occs ↔ CargoS b occs := by
  unfold FvdepCore.Scan.Cargo.read CargoS
  cases ht : Toml.read b with
  | error r =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro t hd
    have := (FvdepAudit.Scan.Toml.Proof.tomlExact b t).mpr hd
    rw [ht] at this
    cases this
  | ok t =>
    simp only
    rw [ofTree_ok]
    constructor
    · intro h
      exact ⟨t, (FvdepAudit.Scan.Toml.Proof.tomlExact b t).mp ht, h⟩
    · rintro ⟨t', hd, h⟩
      have := (FvdepAudit.Scan.Toml.Proof.tomlExact b t').mpr hd
      rw [ht] at this
      cases this
      exact h

end FvdepAudit.Scan.Cargo.Proof
