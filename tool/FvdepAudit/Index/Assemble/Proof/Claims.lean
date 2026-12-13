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

/-! ## U11 close: the assembled value's objects hold their keys in ascending order -/

open FvdepAudit.Json.Spec (keysAscend keysAscendList keysAscendMembers)

theorem keysList_all : ∀ xs : List Value, (∀ x ∈ xs, keysAscend x = true) → keysAscendList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [keysAscendList, Bool.and_eq_true]
    exact ⟨h x (List.mem_cons_self ..), keysList_all xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem keysList_map {α : Type} (f : α → Value) :
    ∀ xs : List α, keysAscendList (xs.map f) = xs.all fun x => keysAscend (f x)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, keysAscendList, List.all_cons, keysList_map f xs]

theorem zip_snd_mem {α β : Type} :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length → ∀ y ∈ ys, ∃ x, (x, y) ∈ xs.zip ys
  | _, [], _, _, hy => by simp at hy
  | [], _ :: _, hl, _, _ => by simp at hl
  | x :: xs, _ :: ys, hl, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self ..⟩
    · obtain ⟨a, ha⟩ := zip_snd_mem xs ys (by simpa using hl) y hy
      exact ⟨a, List.mem_cons_of_mem _ ha⟩

theorem namesV_keys (xs : List String) : keysAscend (NamesV xs) = true := by
  simp [NamesV, keysAscend, keysList_map]

theorem obligationV_keys {S : Name} {x : Name × FvdepCore.Index.Status × List String} {v : Value}
    (h : ObligationV S x v) : keysAscend v = true := by
  obtain ⟨name, -, rfl⟩ := h
  simp [keysAscend, keysAscendMembers, namesV_keys]

theorem compatV_keys (c : Option (String × FvdepCore.Index.Status × List String)) :
    keysAscend (CompatV c) = true := by
  cases c <;> simp [CompatV, keysAscend, keysAscendMembers, namesV_keys]

theorem operationV_keys {h : ByteArray → String} {F : Facts} {x : Entry × EntryStatus} {v : Value}
    (hv : OperationV h F x v) : keysAscend v = true := by
  obtain ⟨obs, hl, hobs, rfl⟩ := hv
  have ho : keysAscendList obs = true :=
    keysList_all obs fun o ho => by
      obtain ⟨p, hp⟩ := zip_snd_mem _ obs hl o ho
      exact obligationV_keys (hobs (p, o) hp)
  simp [keysAscend, keysAscendMembers, compatV_keys, ho]

theorem noticeV_keys (n : FvdepCore.Index.Registry.Notice) : keysAscend (NoticeV n) = true := by
  obtain ⟨_, _, _, r⟩ := n
  cases r <;> simp [NoticeV, keysAscend, keysAscendMembers]

theorem removedV_keys (r : FvdepCore.Index.Registry.Removed) : keysAscend (RemovedV r) = true := by
  obtain ⟨_, _, k, _, _, _⟩ := r
  cases k <;> simp [RemovedV, keysAscend, keysAscendMembers]

theorem claimV_keys (x : Name × FvdepCore.Index.Status × List String) :
    keysAscend (ClaimV x) = true := by simp [ClaimV, keysAscend, keysAscendMembers, namesV_keys]

theorem opV_keys {o : ProfileOp} {cs : List (Name × FvdepCore.Index.Status × List String)}
    {v : Value} (h : OpV o cs v) : keysAscend v = true := by
  obtain ⟨x, ws, -, -, rfl⟩ := h
  simp [keysAscend, keysAscendMembers, keysList_map, claimV_keys]

theorem profileRowV_keys {h : ByteArray → String} {F : Facts}
    {x : ProfileEntry × Bool × ProfileStatus} {v : Value} (hv : ProfileRowV h F x v) :
    keysAscend v = true := by
  obtain ⟨ops, hl1, hl, hops, rfl⟩ := hv
  have ho : keysAscendList ops = true :=
    keysList_all ops fun o ho => by
      obtain ⟨p, hp⟩ := zip_snd_mem (x.1.operations.zip x.2.2.ops) ops (by simp [hl1, hl]) o ho
      exact opV_keys (hops (p, o) hp)
  simp [keysAscend, keysAscendMembers, namesV_keys, ho]

/-- Every value `AssembleSpec` describes holds its object keys in ascending order: each object the
spec writes lists its keys ascending, and its arrays hold such objects. -/
theorem assembleSpec_keys {F : Facts} {ax : List (Name × List Name)} {l : Lists} {raw : String}
    {h : ByteArray → String} {v : Value} {ws : List Warning} (hs : AssembleSpec F ax l raw h v ws) :
    keysAscend v = true := by
  obtain ⟨_, ps, ops, _, ss, rows, _, -, -, -, hlo, hops, -, -, -, hlr, hrows, -, rfl, -⟩ := hs
  have h1 : keysAscendList ops = true :=
    keysList_all ops fun o ho => by
      obtain ⟨p, hp⟩ := zip_snd_mem ps ops hlo o ho
      exact operationV_keys (hops (p, o) hp)
  have h2 : keysAscendList rows = true :=
    keysList_all rows fun r hr => by
      obtain ⟨p, hp⟩ := zip_snd_mem ss rows hlr r hr
      exact profileRowV_keys (hrows (p, r) hp)
  simp [keysAscend, keysAscendMembers, keysList_map, noticeV_keys, removedV_keys, h1, h2]

/-- U11 close `AssembleKeysAscend`: after `validate` accepted the lists, the value `assemble`
returns holds every object's keys in ascending order (J1's member order: the premise of the index
decode claims, on the value `fvdep index` decodes). -/
theorem assemble_keys (F : Facts) (ax : List (Name × List Name)) (l : Lists) (raw : String)
    (h : ByteArray → String) (hv : validate F l = none) (v : Value) (ws : List Warning) :
    assemble F ax l raw h = .ok (v, ws) → FvdepAudit.Json.Spec.keysAscend v = true := fun hA =>
  assembleSpec_keys ((assemble_exact F ax l raw h hv v ws).mp hA)

end FvdepAudit.Index.Assemble.Proof
