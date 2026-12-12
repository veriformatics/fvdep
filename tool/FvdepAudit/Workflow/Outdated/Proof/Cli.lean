import FvdepAudit.Workflow.Outdated.Spec
import FvdepCore.Cli

/-! O1's command line (contract `docs/contracts/U11-updates.md` O1 + U8 A3): `Cli.outdatedArgs` =
the grammar written apart (`OutdatedLine`, `OutdatedTokens`). -/

namespace FvdepAudit.Workflow.Outdated.Proof

open FvdepCore FvdepAudit.Workflow.Outdated.Spec

/-- Every derivation is the parser's answer. -/
theorem outdatedToks_sound {a b : FvdepCore.Workflow.Outdated.Args} {rest : List String}
    (h : OutdatedTokens a rest b) : Cli.outdatedToks rest a = some b := by
  induction h with
  | done => simp [Cli.outdatedToks]
  | json a b rest hf _ ih => simp [Cli.outdatedToks, hf, ih]
  | project a b d rest hn _ ih => simp [Cli.outdatedToks, hn, ih]

/-- Every parser answer has its derivation. -/
theorem outdatedToks_complete :
    ∀ (rest : List String) (a b : FvdepCore.Workflow.Outdated.Args),
      Cli.outdatedToks rest a = some b → OutdatedTokens a rest b
  | [], a, b, h => by
    simp only [Cli.outdatedToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, a, b, h => by
    by_cases hj : s = "--json"
    · subst hj
      cases hjs : a.json
      · simp only [Cli.outdatedToks, hjs, Bool.false_eq_true, ↓reduceIte] at h
        exact .json a b rest hjs (outdatedToks_complete rest _ b h)
      · simp [Cli.outdatedToks, hjs] at h
    · by_cases hp : s = "--project"
      · subst hp
        match hr : rest, h with
        | [], h => simp [Cli.outdatedToks] at h
        | d :: rest', h =>
          cases hps : a.project with
          | none =>
            simp only [Cli.outdatedToks, hps, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at h
            exact .project a b d rest' hps (outdatedToks_complete rest' _ b h)
          | some _ => simp [Cli.outdatedToks, hps] at h
      · exfalso
        rw [Cli.outdatedToks.eq_def] at h
        split at h <;> simp_all
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem outdatedToks_iff (rest : List String) (a b : FvdepCore.Workflow.Outdated.Args) :
    Cli.outdatedToks rest a = some b ↔ OutdatedTokens a rest b :=
  ⟨outdatedToks_complete rest a b, outdatedToks_sound⟩

/-- U11 O1 + U8 A3: `outdatedArgs` = the grammar written apart. -/
theorem outdated_args_eq (args : List String) (a : FvdepCore.Workflow.Outdated.Args) :
    Cli.outdatedArgs args = some a ↔ OutdatedLine args a := by
  unfold OutdatedLine
  constructor
  · intro h
    unfold Cli.outdatedArgs at h
    split at h
    · rename_i rest
      exact .inl ⟨rest, rfl, (outdatedToks_iff rest {} a).mp h⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hr⟩ := h
      cases hps : b.project with
      | none =>
        simp only [hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        exact .inr ⟨d, rest, b, rfl, (outdatedToks_iff rest {} b).mp hb, hps, hr.symm⟩
      | some _ => simp [hps] at hr
    · cases h
  · rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, b, rfl, ht, hn, rfl⟩)
    · simp [Cli.outdatedArgs, outdatedToks_sound ht]
    · simp [Cli.outdatedArgs, outdatedToks_sound ht, hn]

end FvdepAudit.Workflow.Outdated.Proof
