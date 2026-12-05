import FvdepAudit.Workflow.BuildLib.Spec
import FvdepCore.Cli

/-! U9 B1: `build-lib`'s grammar = `BuildLibLine` written apart (`cliBuildLibArgs`). -/

namespace FvdepAudit.Workflow.BuildLib.Proof

open FvdepCore FvdepAudit.Workflow.BuildLib.Spec

theorem buildLibOut_eq (s d : String) (a : FvdepCore.Workflow.BuildLib.Args) :
    Cli.buildLibOut s d = some a ↔
      a.project = none ∧
        d ≠ "" ∧ d.startsWith "-" = false ∧ Ids.ModuleId.parse s = some a.id ∧ a.out = some d := by
  obtain ⟨id, out, project⟩ := a
  unfold Cli.buildLibOut
  by_cases hd : d = ""
  · subst hd
    simp
  · cases hs : d.startsWith "-" with
    | true => simp
    | false =>
      have he : d.isEmpty = false := by simpa [String.isEmpty_iff] using hd
      cases hp : Ids.ModuleId.parse s with
      | none => simp [he]
      | some
        m =>
        simp only [he, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.map_some,
          Option.some.injEq, FvdepCore.Workflow.BuildLib.Args.mk.injEq, ne_eq, hd,
          not_false_eq_true, true_and]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩

theorem buildLib_args_eq (args : List String) (a : FvdepCore.Workflow.BuildLib.Args) :
    Cli.buildLibArgs args = some a ↔ BuildLibLine args a := by
  unfold BuildLibLine
  constructor
  · intro h
    unfold Cli.buildLibArgs at h
    split at h
    · rename_i s
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      exact ⟨rfl, .inl ⟨s, rfl, hm, rfl⟩⟩
    · rename_i s d
      obtain ⟨hpj, hd, hs, hp, ho⟩ := (buildLibOut_eq s d a).mp h
      exact ⟨hpj, .inr ⟨s, d, .inl rfl, hd, hs, hp, ho⟩⟩
    · rename_i d s _
      obtain ⟨hpj, hd, hs, hp, ho⟩ := (buildLibOut_eq s d a).mp h
      exact ⟨hpj, .inr ⟨s, d, .inr rfl, hd, hs, hp, ho⟩⟩
    · cases h
  · rintro ⟨hpj, ⟨s, rfl, hp, ho⟩ | ⟨s, d, hargs, hd, hs, hp, ho⟩⟩
    · obtain ⟨id, out, project⟩ := a
      simp only at hpj hp ho
      subst hpj ho
      simp [Cli.buildLibArgs, hp]
    · have hb := (buildLibOut_eq s d a).mpr ⟨hpj, hd, hs, hp, ho⟩
      rcases hargs with rfl | rfl
      · simp [Cli.buildLibArgs, hb]
      · by_cases hx : d = "--out"
        · subst hx
          simp at hs
        · rw [Cli.buildLibArgs.eq_def]
          split <;> simp_all

end FvdepAudit.Workflow.BuildLib.Proof
