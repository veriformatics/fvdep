import FvdepAudit.Scan.Toml.Proof.Doc
import FvdepAudit.Scan.Uv.Proof.Walk

/-! `uvExact`: F4's reader accepts exactly the bytes `UvS` relates (M's tree, U1–U5's layout, B3 +
U5 + U6's graph rules, U7's walk states) + returns exactly the spec's occurrences (L5, L7, U8). -/

namespace FvdepAudit.Scan.Uv.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Uv
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Uv.Spec
open FvdepCore.Scan.Toml (Value)

theorem ofTree_ok (t : Value) (occs : List Occurrence) : ofTree t = .ok occs ↔ LockS t occs := by
  constructor
  · intro h
    simp only [ofTree, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain
      ⟨kvs, ht, u0, hv, u1, hpa, u2, hne, man, hm, ps, hr, u3, hreg, rs, hrs, u4, hpr, u5, hst,
        rfl⟩ :=
      h
    rw [mapError_ok, tbl_ok] at ht
    subst ht
    have hw := walk_exact ((resolveAll_ok ps rs).mp hrs)
    obtain ⟨hl, hk, he⟩ :=
      (register_ok ps).mp
        (by
          cases u3; exact hreg)
    refine
      ⟨kvs, man, ps, rfl,
        ⟨(version_ok kvs).mp
            (by
              cases u0; exact hv),
          (pass_iff top_corr kvs).mp
            (by
              cases u1; exact hpa),
          (need_ok kvs _).mp
            (by
              cases u2; exact hne),
          (manifest_ok _ man).mp hm, (records_ok _ ps).mp hr⟩,
        ⟨hl, hk, he, resolveAll_targets hrs,
          (project_ok ps man).mp
            (by
              cases u4; exact hpr),
          hw.1.mp (of_decide_eq_true ((check_ok _ _ _).mp hst))⟩,
        hw.2⟩
  · rintro ⟨kvs, man, ps, rfl, ⟨hv, hpa, hne, hm, hr⟩, ⟨hl, hk, he, htg, hpr, hss⟩, rfl⟩
    obtain ⟨rs, hrs⟩ := resolveAll_some ps htg
    have hw := walk_exact ((resolveAll_ok ps rs).mp hrs)
    have hc : stateCount (expanded ps rs) ≤ maxStates := hw.1.mpr hss
    simp only [ofTree, tbl, bind, Except.bind, Except.mapError, (version_ok kvs).mpr hv,
      (pass_iff top_corr kvs).mpr hpa, (need_ok kvs _).mpr hne, (manifest_ok _ man).mpr hm,
      (records_ok _ ps).mpr hr, (register_ok ps).mpr ⟨hl, hk, he⟩, hrs, (project_ok ps man).mpr hpr,
      (check_ok _ ("more than " ++ toString maxStates ++ " walk states") ()).mpr
          (decide_eq_true hc),
      pure, Except.pure, Except.ok.injEq]
    exact hw.2

/-- U12 F4 (`uvExact`): `Uv.read` returns occurrences exactly when `UvS` relates the bytes to
them. -/
theorem uvExact (b : ByteArray) (occs : List Occurrence) :
    FvdepCore.Scan.Uv.read b = .ok occs ↔ UvS b occs := by
  unfold FvdepCore.Scan.Uv.read UvS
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

end FvdepAudit.Scan.Uv.Proof
