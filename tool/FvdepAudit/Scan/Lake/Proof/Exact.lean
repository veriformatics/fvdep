import FvdepAudit.Json.Proof.Decode
import FvdepAudit.Scan.Lake.Proof.Layout

/-! `lakeExact` + `lakeScopeExact`: F5's reader accepts exactly the bytes `LakeS` relates (J's
value, V1–V2's layout, B3 + V3's rules) + returns exactly the spec's occurrences (V4: each git
entry's, direct iff its `inherited` is false). -/

namespace FvdepAudit.Scan.Lake.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Lake
open FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Lake.Spec

theorem occurrence_eq (e : Entry) : occurrence e = occS e := by
  rcases e with ⟨n, _ | r, _ | _⟩ <;> rfl

theorem occurrences_eq (es : List Entry) : occurrences es = OccsS es := by
  unfold occurrences OccsS
  rw [show occurrence = occS from funext occurrence_eq]

/-- U12 F5 (`lakeExact`): `Lake.read` returns occurrences exactly when `LakeS` relates the bytes
to them. -/
theorem lakeExact (b : ByteArray) (occs : List Occurrence) :
    FvdepCore.Scan.Lake.read b = .ok occs ↔ LakeS b occs := by
  unfold FvdepCore.Scan.Lake.read LakeS
  cases hd : FvdepCore.Json.decode b with
  | error e =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro v hv
    have := (FvdepAudit.Json.Proof.decode_exact b (.ok v)).mpr hv
    rw [hd] at this
    cases this
  | ok v =>
    simp only
    rw [map_ok]
    constructor
    · rintro ⟨es, hm, rfl⟩
      obtain ⟨hl, hg⟩ := (manifest_ok v es).mp hm
      exact ⟨v, (FvdepAudit.Json.Proof.decode_exact b (.ok v)).mp hd, es, hl, hg, occurrences_eq es⟩
    · rintro ⟨v', hv', es, hl, hg, rfl⟩
      have h' := (FvdepAudit.Json.Proof.decode_exact b (.ok v')).mpr hv'
      rw [hd] at h'
      have e := Except.ok.inj h'
      subst e
      exact ⟨es, (manifest_ok v es).mpr ⟨hl, hg⟩, occurrences_eq es⟩

/-- U12 F5 (`lakeScopeExact`): an occurrence of the entries = a git entry's, direct exactly when
its `inherited` is false (no reach relation). -/
theorem lakeScopeExact (es : List Entry) (o : Occurrence) :
    o ∈ FvdepCore.Scan.Lake.occurrences es ↔ ScopeS es o := by
  unfold FvdepCore.Scan.Lake.occurrences ScopeS
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, ho⟩
    rcases e with ⟨n, _ | r, inh⟩
    · simp [occurrence] at ho
    · simp only [occurrence, Option.map_some, Option.some.injEq] at ho
      refine ⟨_, he, r, !inh, rfl, ho.symm, ?_⟩
      cases inh <;> simp
  · rintro ⟨e, he, r, d, hr, rfl, hd⟩
    refine ⟨e, he, ?_⟩
    have hb : (!e.inherited) = d := by cases d <;> cases hi : e.inherited <;> simp_all
    simp only [occurrence, hr, Option.map_some, hb]
    rfl

end FvdepAudit.Scan.Lake.Proof
