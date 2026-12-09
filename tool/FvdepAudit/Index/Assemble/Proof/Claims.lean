import FvdepAudit.Index.Assemble.Proof.Basic

/-! `assemble` against the layout written apart (`AssembleSpec`): after `validate` accepted the
lists, it returns exactly the index value (schema 2: operations + profile rows) + warnings the spec
describes; it refuses exactly when no such statuses exist (C-rules-b `StatusExact`, U10 I2's
`profileStatuses_exact`). Header = the ledger statement. -/

namespace FvdepAudit.Index.Assemble.Proof

open Lean FvdepCore.Json FvdepCore.Ids FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepCore.Index.Assemble
open FvdepAudit.Doc.Spec FvdepAudit.Index.Spec FvdepAudit.Index.Rules.Spec
open FvdepAudit.Index.Statuses.Spec FvdepAudit.Index.Assemble.Spec
open FvdepAudit.Index.Statuses.Proof FvdepAudit.Index.Rules.Proof

theorem notice_eq : NoticeV = noticeValue := by
  funext n
  obtain ⟨_, _, _, r⟩ := n
  cases r <;> rfl

theorem removed_eq : RemovedV = removedValue := by
  funext r
  obtain ⟨_, _, k, _, _, _⟩ := r
  cases k <;> rfl

/-- C6's order on the sorted statuses of a validated registry. -/
theorem sortOps_before {F : Facts} {ax : List (Name × List Name)} {l : Lists}
    {rs : List (Entry × EntryStatus)} (hv : RegistryValid F l) (hs : StatusesSpec F ax l rs) :
    (sortOps rs).Pairwise fun a b => IdVersionBefore a.1.id a.1.version b.1.id b.1.version := by
  have hmem : ∀ a ∈ sortOps rs, EntryVersion.parse a.1.version ≠ none := fun a ha =>
    version_canonical hv (statuses_member hs ((sortOps_perm rs).mem_iff.mp ha)).1
  have hnodup : ((sortOps rs).map fun a => (a.1.id, a.1.version)).Nodup := by
    rw [((sortOps_perm rs).map _).nodup_iff]
    have e :
      (rs.map fun a => (a.1.id, a.1.version)) = l.entries.map fun e => (e.id, e.version) := by
      rw [← statuses_fst hs, List.map_map]
      rfl
    rw [e]
    exact entries_distinct hv
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnodup
  exact
    ((sortOps_keyed rs).and hnodup).imp_of_mem fun ha hb h =>
      before_of_keyLe (hmem _ ha) (hmem _ hb) h.2 h.1

/-- U4 C4 + C6 + C9 + C8 `AssembleExact`: after `validate` accepted the lists, `assemble` returns
exactly the index value + warnings written apart (`AssembleSpec`). -/
theorem assemble_exact (F : Facts) (ax : List (Name × List Name)) (l : Lists) (raw : String)
    (h : ByteArray → String) (hv : validate F l = none) (v : Value) (ws : List Warning) :
    assemble F ax l raw h = .ok (v, ws) ↔ AssembleSpec F ax l raw h v ws := by
  have hr := (validate_accepts F l).mp hv
  have hops :
    ∀ rs,
      StatusesSpec F ax l rs →
        ∀ x ∈ sortOps rs,
          ∀ o ∈ x.2.obligations.map (·.1), ∃ name, o = .str (specModule x.1) name := by
    intro rs hs x hx o ho
    obtain ⟨hx₁, hx₂⟩ := statuses_member hs ((sortOps_perm rs).mem_iff.mp hx)
    rw [entrySpec_names hx₂] at ho
    exact obligation_shape hr hx₁ o ho
  have hrows :
    ∀ qs,
      ProfileStatusesSpec F ax l qs →
        ∀ x ∈ sortProfiles qs,
          x.2.2.ops.length = x.1.operations.length ∧
            ∀ p ∈ x.1.operations.zip x.2.2.ops, p.2.length = p.1.deviations.length + 1 :=
    fun qs hq x hx =>
    profileSpec_shape (profileStatuses_member hq ((sortProfiles_perm qs).mem_iff.mp hx)).2
  constructor
  · intro hA
    unfold assemble at hA
    cases hs : statuses F ax l with
    | error f => simp [hs] at hA
    | ok rs =>
      cases hq : profileStatuses F ax l with
      | error f => simp [hs, hq] at hA
      | ok qs =>
        simp only [hs, hq, Except.ok.injEq, Prod.mk.injEq] at hA
        obtain ⟨rfl, rfl⟩ := hA
        have hspec := (statuses_exact F ax l hv rs).mp hs
        have hqspec := (profileStatuses_exact F ax l qs).mp hq
        refine
          ⟨rs, sortOps rs, (sortOps rs).map (operationValue h F), qs, sortProfiles qs,
            (sortProfiles qs).map (profileValue h F), trimText raw, hspec, sortOps_perm rs,
            sortOps_before hr hspec, by simp, fun p hp => ?_, hqspec, sortProfiles_perm qs,
            sortProfiles_before hr hqspec, by simp, fun p hp => ?_, trimText_trimmed raw, ?_, rfl⟩
        · obtain ⟨hp₁, hp₂⟩ := zip_map_self (operationValue h F) (sortOps rs) p hp
          exact (operationV_iff h F p.1 (hops rs hspec p.1 hp₁) p.2).mpr hp₂
        · obtain ⟨hp₁, hp₂⟩ := zip_map_self (profileValue h F) (sortProfiles qs) p hp
          obtain ⟨hl₁, hl₂⟩ := hrows qs hqspec p.1 hp₁
          exact (profileV_iff h F p.1 hl₁ hl₂ p.2).mpr hp₂
        · rw [notice_eq, removed_eq]
          rfl
  · rintro
      ⟨rs, ps, ops, qs, ss, rows, tc, hspec, hperm, hpair, hlen, hall, hqspec, hqperm, hqpair,
          hqlen, hqall, htrim, rfl, rfl⟩
    have hs := (statuses_exact F ax l hv rs).mpr hspec
    have hq := (profileStatuses_exact F ax l qs).mpr hqspec
    have hps : ps = sortOps rs :=
      List.Perm.eq_of_pairwise (le := fun a b =>
        IdVersionBefore a.1.id a.1.version b.1.id b.1.version)
        (fun _ _ _ _ h₁ h₂ => absurd h₂ (before_asymm h₁)) hpair (sortOps_before hr hspec)
        (hperm.trans (sortOps_perm rs).symm)
    subst hps
    have hss : ss = sortProfiles qs :=
      List.Perm.eq_of_pairwise (le := fun a b =>
        IdVersionBefore a.1.id a.1.version b.1.id b.1.version)
        (fun _ _ _ _ h₁ h₂ => absurd h₂ (before_asymm h₁)) hqpair (sortProfiles_before hr hqspec)
        (hqperm.trans (sortProfiles_perm qs).symm)
    subst hss
    have hops' : ops = (sortOps rs).map (operationValue h F) := by
      apply List.ext_getElem (by simp [hlen])
      intro n h₁ h₂
      have hm : ((sortOps rs)[n]'(by omega), ops[n]) ∈ (sortOps rs).zip ops := by
        rw [List.mem_iff_getElem]
        exact
          ⟨n, by
            simp; omega, by simp⟩
      have := (operationV_iff h F _ (hops rs hspec _ (List.getElem_mem _)) _).mp (hall _ hm)
      simpa using this
    subst hops'
    have hrows' : rows = (sortProfiles qs).map (profileValue h F) := by
      apply List.ext_getElem (by simp [hqlen])
      intro n h₁ h₂
      have hm : ((sortProfiles qs)[n]'(by omega), rows[n]) ∈ (sortProfiles qs).zip rows := by
        rw [List.mem_iff_getElem]
        exact
          ⟨n, by
            simp; omega, by simp⟩
      have hmem : (sortProfiles qs)[n]'(by omega) ∈ sortProfiles qs := List.getElem_mem _
      obtain ⟨hl₁, hl₂⟩ := hrows qs hqspec _ hmem
      have := (profileV_iff h F _ hl₁ hl₂ _).mp (hqall _ hm)
      simpa using this
    subst hrows'
    have htc := trimmed_eq htrim
    subst htc
    unfold assemble
    rw [hs, hq, notice_eq, removed_eq]
    rfl

end FvdepAudit.Index.Assemble.Proof
