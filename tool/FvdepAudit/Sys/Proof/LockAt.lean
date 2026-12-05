import FvdepAudit.Sys.Proof.Lock
import FvdepAudit.Sys.Proof.Sound

/-! U9 O2: `LockAtExact` — every scripted run of `withLockAt` follows `LockAt` (the lock protocol
on any lock file), which fixes the result from the calls; `RemoveExact` — every scripted run of
`remove` follows `Remove` (the unlink, ENOENT = nothing, then the directory sync). -/

namespace FvdepAudit.Sys.Proof

open FvdepIO.Sys FvdepIO.Sys.Model FvdepIO.Sys.Policy
open FvdepAudit.Sys.Spec

theorem lockAt_sound {α : Type} (path : Path) (act : ScriptIO α) (script : Script) :
    LockAt path.toString act script (scriptLockAt path act script).events
      (scriptLockAt path act script).result := by
  have hs := retry_sound (.openLock path) retryBudget script
  have hn := retry_consumed (.openLock path) retryBudget script
  simp only [scriptLockAt, withLockAt, run_bind]
  generalize (retry scripted (.openLock path) retryBudget).run script = opened at *
  cases h : opened.result with
  | error cause =>
    simp only [run_pure, List.append_nil]
    exact LockAt.openFailed rfl (by simpa [h, retryBudget] using hs)
  | ok fd =>
    simp only [run_bind]
    have hs' := retry_sound (.lock fd) retryBudget fun i => script (i + opened.consumed)
    have hn' := retry_consumed (.lock fd) retryBudget fun i => script (i + opened.consumed)
    generalize (retry scripted (.lock fd) retryBudget).run (fun i => script (i + opened.consumed)) =
      locked at *
    cases hl : locked.result with
    | error cause =>
      simp only [run_bind, run_call, run_pure, List.append_nil]
      rw [lock_refusal_eq]
      simpa only [List.append_assoc, List.singleton_append] using
        LockAt.refused (act := act) (script := script) rfl (by simpa [h, retryBudget] using hs)
          (by simpa [hl, retryBudget] using hs')
    | ok n =>
      simp only [run_bind, run_call, run_pure, List.append_nil]
      have hshift :
        (fun i => script (i + locked.consumed + opened.consumed)) = fun i =>
          script (i + (opened.events.length + locked.events.length)) := by
        funext i
        rw [hn, hn']
        congr 1
        omega
      rw [hshift]
      simpa only [List.append_assoc, List.singleton_append] using
        LockAt.ran (act := act) (script := script) rfl (by simpa [h, retryBudget] using hs)
          (by simpa [hl, retryBudget] using hs')

theorem lockAt_unique_eq {α : Type} {text : String} {act : ScriptIO α} {script : Script} {e₁ r₁}
    (h₁ : LockAt text act script e₁ r₁) {e₂ r₂} (h₂ : LockAt text act script e₂ r₂)
    (same : e₁ = e₂) : r₁ = r₂ := by
  cases h₁ with
  | openFailed named attempt =>
    cases h₂ with
    | openFailed named₂ attempt₂ =>
      cases path_eq (named.trans named₂.symm)
      cases (retry_prefix_unique attempt attempt₂ [] [] (by simpa using same)).2.1
      rfl
    | refused named₂ attempt₂ =>
      cases path_eq (named.trans named₂.symm)
      simp only [List.append_assoc] at same
      cases (retry_prefix_unique attempt attempt₂ [] _ (by simpa using same)).2.1
    | ran named₂ attempt₂ =>
      cases path_eq (named.trans named₂.symm)
      simp only [List.append_assoc] at same
      cases (retry_prefix_unique attempt attempt₂ [] _ (by simpa using same)).2.1
  | refused named attempt lockAttempt =>
    simp only [List.append_assoc] at same
    cases h₂ with
    | openFailed named₂ attempt₂ =>
      cases path_eq (named.trans named₂.symm)
      cases (retry_prefix_unique attempt attempt₂ _ [] (by simpa using same)).2.1
    | refused named₂ attempt₂
      lockAttempt₂ =>
      cases path_eq (named.trans named₂.symm)
      simp only [List.append_assoc] at same
      obtain ⟨_, hr, ht⟩ := retry_prefix_unique attempt attempt₂ _ _ same
      cases hr
      obtain ⟨_, hl, hc⟩ := retry_prefix_unique lockAttempt lockAttempt₂ _ _ ht
      cases hl
      cases hc
      rfl
    | ran named₂ attempt₂ lockAttempt₂ =>
      cases path_eq (named.trans named₂.symm)
      simp only [List.append_assoc] at same
      obtain ⟨_, hr, ht⟩ := retry_prefix_unique attempt attempt₂ _ _ same
      cases hr
      cases (retry_prefix_unique lockAttempt lockAttempt₂ _ _ ht).2.1
  | ran named attempt lockAttempt =>
    simp only [List.append_assoc] at same
    cases h₂ with
    | openFailed named₂ attempt₂ =>
      cases path_eq (named.trans named₂.symm)
      cases (retry_prefix_unique attempt attempt₂ _ [] (by simpa using same)).2.1
    | refused named₂ attempt₂
      lockAttempt₂ =>
      cases path_eq (named.trans named₂.symm)
      simp only [List.append_assoc] at same
      obtain ⟨_, hr, ht⟩ := retry_prefix_unique attempt attempt₂ _ _ same
      cases hr
      cases (retry_prefix_unique lockAttempt lockAttempt₂ _ _ ht).2.1
    | ran named₂ attempt₂ lockAttempt₂ =>
      cases path_eq (named.trans named₂.symm)
      simp only [List.append_assoc] at same
      obtain ⟨ho, hr, ht⟩ := retry_prefix_unique attempt attempt₂ _ _ same
      cases hr
      obtain ⟨hl, _, _⟩ := retry_prefix_unique lockAttempt lockAttempt₂ _ _ ht
      subst ho
      subst hl
      rfl

/-- U9 O2 `LockAtExact`. -/
theorem lockAt_exact_script {α : Type} (path : Path) (act : ScriptIO α) (script : Script)
    (r : Except SysError α) :
    ((withLockAt scripted path act).run script).result = r ↔
      LockAt path.toString act script ((withLockAt scripted path act).run script).events r := by
  constructor
  · intro h
    rw [← h]
    exact lockAt_sound path act script
  · exact (lockAt_unique_eq (lockAt_sound path act script) · rfl)

theorem remove_sound (dir : Path) (name : Name) (script : Script) :
    Remove dir name (scriptRemove dir name script).events
      (scriptRemove dir name script).result := by
  have hs := retry_sound (.unlink (dir.at name)) retryBudget script
  simp only [scriptRemove, Policy.remove, run_bind]
  generalize (retry scripted (.unlink (dir.at name)) retryBudget).run script = unlinked at *
  cases h : unlinked.result with
  | error cause =>
    by_cases he : cause = .errno enoent
    · subst he
      simp only [ite_true, run_pure, List.append_nil]
      exact Remove.absent (by simpa [h, retryBudget, enoent] using hs)
    · simp only [he, ite_false, run_pure, List.append_nil]
      simpa [Policy.error, FvdepAudit.Sys.Spec.error] using
        Remove.failed (by simpa [h, retryBudget] using hs) (by simpa [enoent] using he)
  | ok n =>
    simp only [run_bind]
    have hd := directory_sound dir fun i => script (i + unlinked.consumed)
    simp only [scriptDirectory, asExecution] at hd
    generalize (directory scripted dir).run (fun i => script (i + unlinked.consumed)) = synced at *
    have hr := Remove.removed (name := name) (by simpa [h, retryBudget] using hs) hd
    cases hres : synced.result with
    | error e =>
      rw [hres] at hr
      simpa only [run_pure, List.append_nil, removedResult] using hr
    | ok k =>
      rw [hres] at hr
      simpa only [run_pure, List.append_nil, removedResult] using hr

theorem remove_unique_eq {dir : Path} {name : Name} {e₁ r₁} (h₁ : Remove dir name e₁ r₁) {e₂ r₂}
    (h₂ : Remove dir name e₂ r₂) (same : e₁ = e₂) : r₁ = r₂ := by
  cases h₁ with
  | absent attempt =>
    cases h₂ with
    | absent => rfl
    | failed attempt₂
      present =>
      cases (retry_prefix_unique attempt attempt₂ [] [] (by simpa using same)).2.1
      exact absurd rfl present
    | removed attempt₂ =>
      cases (retry_prefix_unique attempt attempt₂ [] _ (by simpa using same)).2.1
  | failed attempt present =>
    cases h₂ with
    | absent
      attempt₂ =>
      cases (retry_prefix_unique attempt attempt₂ [] [] (by simpa using same)).2.1
      exact absurd rfl present
    | failed
      attempt₂ =>
      cases (retry_prefix_unique attempt attempt₂ [] [] (by simpa using same)).2.1
      rfl
    | removed attempt₂ =>
      cases (retry_prefix_unique attempt attempt₂ [] _ (by simpa using same)).2.1
  | removed attempt sync =>
    cases h₂ with
    | absent attempt₂ => cases (retry_prefix_unique attempt attempt₂ _ [] (by simpa using same)).2.1
    | failed attempt₂ => cases (retry_prefix_unique attempt attempt₂ _ [] (by simpa using same)).2.1
    | removed attempt₂
      sync₂ =>
      obtain ⟨_, hr, ht⟩ := retry_prefix_unique attempt attempt₂ _ _ same
      cases hr
      rw [directory_unique_eq sync sync₂ ht]

/-- U9 O2 (1) `RemoveExact`. -/
theorem remove_exact_script (dir : Path) (name : Name) (script : Script)
    (r : Except SysError Bool) :
    ((Policy.remove scripted dir name).run script).result = r ↔
      Remove dir name ((Policy.remove scripted dir name).run script).events r := by
  constructor
  · intro h
    rw [← h]
    exact remove_sound dir name script
  · exact (remove_unique_eq (remove_sound dir name script) · rfl)

end FvdepAudit.Sys.Proof
