import FvdepAudit.Lifecycle.Transport.Proof
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Outdated.Proof.Row
import FvdepAudit.Workflow.Upgrade.Spec

/-! U1's target, M′, S1's original-pin notices + T9's `proof_for` against their specs written apart
(contract `docs/contracts/U11-updates.md` U1, S1, T9). -/

namespace FvdepAudit.Workflow.Upgrade.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Status
open FvdepCore.Lifecycle (Feed Record)
open FvdepAudit.Workflow.Upgrade.Spec
open FvdepAudit.Workflow.Check.Spec (snapshotS)

theorem feedLists_iff (f : Feed) (m : ModuleId) (w : EntryVersion) :
    FvdepCore.Workflow.Upgrade.feedLists f m w = true ↔ FeedListsS f m w := by
  simp [FvdepCore.Workflow.Upgrade.feedLists, FeedListsS]

/-- U1's target over the refresh's record. -/
theorem target_exact (m : ModuleId) (i : FvdepCore.Index.IndexFile) (to : Option EntryVersion)
    (r : Record) : TargetS m i to r (FvdepCore.Workflow.Upgrade.targetOf m i to r) := by
  unfold FvdepCore.Workflow.Upgrade.targetOf
  cases to with
  | some w =>
    simp only
    by_cases hl : FeedListsS r.document m w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((feedLists_iff _ _ _).mpr hl))]
      exact ⟨rfl, hl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (feedLists_iff _ _ _).mp hl))]
      exact ⟨hl, rfl⟩
  | none =>
    simp only
    rw [FvdepAudit.Workflow.Check.Proof.snapshotOf_eq]
    have hL := FvdepAudit.Workflow.Outdated.Proof.latest_spec r.document (snapshotS (some r) i) m
    cases hh :
      FvdepCore.Workflow.Outdated.highest
        (FvdepCore.Workflow.Outdated.candidates r.document (snapshotS (some r) i) m) with
    | some w =>
      rw [hh] at hL
      exact hL
    | none =>
      rw [hh] at hL
      exact ⟨hL, rfl⟩

/-- U1's targets: one per requested entry, in order; the first refusal. -/
theorem targets_exact (i : FvdepCore.Index.IndexFile) (to : Option EntryVersion) (r : Record) :
    ∀ es : List FvdepCore.Manifest.Entry,
      TargetsS es i to r (FvdepCore.Workflow.Upgrade.targetsOf es i to r)
  | [] => ⟨rfl, fun _ ht => nomatch ht⟩
  | e :: es => by
    have he := target_exact e.decl.module i to r
    have ih := targets_exact i to r es
    unfold FvdepCore.Workflow.Upgrade.targetsOf at ih ⊢
    rw [List.mapM_cons]
    cases ht : FvdepCore.Workflow.Upgrade.targetOf e.decl.module i to r with
    | error st =>
      rw [ht] at he
      exact ⟨[], e, es, rfl, fun _ hx => (nomatch hx), he⟩
    | ok w =>
      rw [ht] at he
      cases hs :
        es.mapM fun e => (FvdepCore.Workflow.Upgrade.targetOf e.decl.module i to r).map (e, ·) with
      | error st =>
        rw [hs] at ih
        obtain ⟨pre, x, post, rfl, hp, hx⟩ := ih
        refine ⟨e :: pre, x, post, rfl, fun y hy => ?_, hx⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨w, he⟩
        · exact hp y hy
      | ok ts =>
        rw [hs] at ih
        obtain ⟨h1, h2⟩ := ih
        refine ⟨congrArg (List.cons e) h1, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact he
        · exact h2 t ht

/-- U1's M′. -/
theorem upgraded_exact (mf : FvdepCore.Manifest.ManifestFile)
    (ms : List FvdepCore.Workflow.Upgrade.Move) (pin : Commit) :
    UpgradedS mf ms pin (FvdepCore.Workflow.Upgrade.upgraded mf ms pin) := by
  refine ⟨rfl, rfl, by simp [FvdepCore.Workflow.Upgrade.upgraded], fun k e e' he he' => ?_⟩
  simp only [FvdepCore.Workflow.Upgrade.upgraded, List.getElem?_map, he, Option.map_some,
    Option.some.injEq] at he'
  subst he'
  unfold EntryUpS
  cases hf : ms.find? fun x => x.module == e.decl.module with
  | none =>
    refine .inr ⟨fun x hx => ?_, rfl⟩
    have := List.find?_eq_none.mp hf x hx
    simpa using this
  | some x =>
    obtain ⟨hx, pre, post, hms, hpre⟩ := List.find?_eq_some_iff_append.mp hf
    refine
      .inl
        ⟨pre, x, post, hms, fun y hy => ?_, by simpa using hx, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩
    have := hpre y hy
    simpa using this

theorem usable_iff (f : Feed) (m : ModuleId) (w : EntryVersion) :
    FvdepCore.Workflow.Upgrade.usable f m w = true ↔ UsableS f m w := by
  unfold FvdepCore.Workflow.Upgrade.usable UsableS
  constructor
  · intro h
    cases ho : f.operations.find? (fun o => o.id == m && o.version == w) with
    | none => simp [ho] at h
    | some o =>
      cases hc : o.compat with
      | none => simp [ho, hc] at h
      | some c =>
        simp only [ho, hc, Option.bind_some, Bool.and_eq_true] at h
        obtain ⟨hs, hl⟩ := h
        obtain ⟨h1, pre, post, h2, h3⟩ := List.find?_eq_some_iff_append.mp ho
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hl
        refine
          ⟨pre, o, post, h2, fun y hy =>
            (FvdepAudit.Lifecycle.Transport.Proof.row_ne y m w).mp (h3 y hy), h1.1, h1.2, c, t, hc,
            ?_, ht⟩
        cases hst : c.status <;> simp_all
  · rintro ⟨pre, o, post, h2, h3, hm, hw, c, t, hoc, hst, hl⟩
    have ho : (f.operations.find? fun o => o.id == m && o.version == w) = some o := by
      rw [List.find?_eq_some_iff_append]
      exact
        ⟨by simp [hm, hw], pre, post, h2, fun y hy =>
          (FvdepAudit.Lifecycle.Transport.Proof.row_ne y m w).mpr (h3 y hy)⟩
    simp [ho, hoc, hst, hl]

/-- T9's `proof_for`. -/
theorem choice_exact (f : Feed) (e : FvdepCore.Manifest.Entry) (w : EntryVersion) :
    ChoiceS f e w (FvdepCore.Workflow.Upgrade.transportChoice f e w) := by
  unfold FvdepCore.Workflow.Upgrade.transportChoice ChoiceS CarriesS
  simp only
  by_cases hk : e.decl.kind = .proof
  case
    neg =>
    have hc : (e.decl.kind != .proof || e.proofFor.getD e.decl.version == w) = true := by simp [hk]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact .inr ⟨fun h => hk h.1, rfl⟩
  by_cases hu : originS e = w
  · have hc : (e.decl.kind != .proof || e.proofFor.getD e.decl.version == w) = true := by
      simp only [originS] at hu
      simp [hu]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact .inr ⟨fun h => h.2.1 hu, rfl⟩
  have hc : (e.decl.kind != .proof || e.proofFor.getD e.decl.version == w) = false := by
    simp only [originS] at hu
    simp [hk, hu]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hc]))]
  rw [FvdepAudit.Lifecycle.Transport.Proof.nodes_eq]
  cases hp :
    FvdepCore.Lifecycle.transportPath (FvdepAudit.Lifecycle.Transport.Spec.nodesS f e.decl.module)
      (e.proofFor.getD e.decl.version) w with
  | none =>
    refine .inr ⟨fun ⟨_, _, ss, hps, _⟩ => ?_, rfl⟩
    have := (FvdepAudit.Lifecycle.Transport.Proof.path_exact _ _ _ _).mpr hps
    simp only [originS] at this
    rw [hp] at this
    cases this
  | some ss =>
    have hps := (FvdepAudit.Lifecycle.Transport.Proof.path_exact _ _ _ _).mp hp
    simp only
    by_cases ha : ∀ s ∈ ss, UsableS f e.decl.module s.version
    · have hall :
        (ss.all fun s => FvdepCore.Workflow.Upgrade.usable f e.decl.module s.version) = true :=
        List.all_eq_true.mpr fun s hs => (usable_iff _ _ _).mpr (ha s hs)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      exact .inl ⟨⟨hk, hu, ss, hps, ha⟩, rfl⟩
    · have hall :
        (ss.all fun s => FvdepCore.Workflow.Upgrade.usable f e.decl.module s.version) = false := by
        cases hb : ss.all fun s => FvdepCore.Workflow.Upgrade.usable f e.decl.module s.version
        · rfl
        · exact absurd (fun s hs => (usable_iff _ _ _).mp (List.all_eq_true.mp hb s hs)) ha
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hall]))]
      refine .inr ⟨fun ⟨_, _, ss', hps', ha'⟩ => ha ?_, rfl⟩
      have h1 := (FvdepAudit.Lifecycle.Transport.Proof.path_exact _ _ _ _).mpr hps'
      simp only [originS] at h1
      rw [hp] at h1
      cases h1
      exact ha'

/-- T9 per target: one move each, in order. -/
theorem moves_exact (f : Option Feed) (ts : Targets) :
    MovesS f ts (FvdepCore.Workflow.Upgrade.movesOf f ts) := by
  refine ⟨by simp [FvdepCore.Workflow.Upgrade.movesOf], fun k t x ht hx => ?_⟩
  simp only [FvdepCore.Workflow.Upgrade.movesOf, List.getElem?_map, ht, Option.map_some,
    Option.some.injEq] at hx
  subst hx
  refine ⟨rfl, rfl, ?_⟩
  cases f with
  | none => rfl
  | some f => exact choice_exact f t.1 t.2

/-- U11 T9 `transportChoiceExact`. -/
theorem transport_choice :
    (∀ (f : Feed) (e : FvdepCore.Manifest.Entry) (w : EntryVersion),
        ChoiceS f e w (FvdepCore.Workflow.Upgrade.transportChoice f e w)) ∧
      ∀ (f : Option Feed) (ts : Targets), MovesS f ts (FvdepCore.Workflow.Upgrade.movesOf f ts) :=
  ⟨choice_exact, moves_exact⟩

/-- U11 U1 + S1 `upgradeTarget`: the targets, M′ + S1's original-pin notices = their specs written
apart. -/
theorem upgrade_target :
    (∀ (es : List FvdepCore.Manifest.Entry) (i : FvdepCore.Index.IndexFile)
        (to : Option EntryVersion) (r : Record),
        TargetsS es i to r (FvdepCore.Workflow.Upgrade.targetsOf es i to r)) ∧
      (∀ (mf : FvdepCore.Manifest.ManifestFile) (ms : List FvdepCore.Workflow.Upgrade.Move)
        (pin : Commit), UpgradedS mf ms pin (FvdepCore.Workflow.Upgrade.upgraded mf ms pin)) ∧
      ∀ i : FvdepCore.Index.IndexFile, FvdepCore.Workflow.Upgrade.pinNotices i = pinNoticesS i :=
  ⟨fun es i to r => targets_exact i to r es, upgraded_exact, fun _ => rfl⟩

/-- U1 + U4 (U11 close) `upgradeTextsExact`: the target's + the last lines' texts written apart. -/
theorem upgrade_texts :
    (∀ (m : ModuleId) (w : EntryVersion) (c : Commit),
        FvdepCore.Workflow.Upgrade.unlistedText m w c =
          toString m ++ "@" ++ toString w ++ " is no operation of library commit " ++ toString c) ∧
      (∀ (m : ModuleId) (c : Commit),
        FvdepCore.Workflow.Upgrade.noneText m c =
          toString m ++ " has no unretracted version at library commit " ++ toString c) ∧
      (∀ (c : Commit),
        FvdepCore.Workflow.Upgrade.disagreeText c =
          "library commit " ++ toString c ++ "'s lifecycle-v1.json disagrees with its index.json") ∧
      ∀ (ts : Targets) (moved : Option (Commit × Commit)),
        FvdepCore.Workflow.Upgrade.doneLines ts moved = ts.map (doneLineS moved) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun ts moved => ?_⟩
  unfold FvdepCore.Workflow.Upgrade.doneLines
  refine List.map_congr_left fun t _ => ?_
  unfold doneLineS pinMoveS
  rcases moved with _ | ⟨a, z⟩ <;> rfl

end FvdepAudit.Workflow.Upgrade.Proof
