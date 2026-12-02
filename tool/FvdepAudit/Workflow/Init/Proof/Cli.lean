import FvdepAudit.Workflow.Init.Spec
import FvdepCore.Cli

/-! I1's command line (contract `docs/contracts/U8-workflow.md` I1 + A3): `Cli.initArgs` = the
grammar written apart (`InitLine`, `InitTokens`). -/

namespace FvdepAudit.Workflow.Init.Proof

open FvdepCore FvdepAudit.Workflow.Init.Spec

/-- Every derivation is the parser's answer. -/
theorem initToks_sound {a b : FvdepCore.Workflow.Init.Args} {rest : List String}
    (h : InitTokens a rest b) : Cli.initToks rest a = some b := by
  induction h with
  | done => simp [Cli.initToks]
  | development a b rest hf _ ih => simp [Cli.initToks, hf, ih]
  | project a b d rest hn _ ih => simp [Cli.initToks, hn, ih]

/-- Every parser answer has its derivation. -/
theorem initToks_complete :
    ∀ (rest : List String) (a b : FvdepCore.Workflow.Init.Args),
      Cli.initToks rest a = some b → InitTokens a rest b
  | [], a, b, h => by
    simp only [Cli.initToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, a, b, h => by
    by_cases hj : s = "--development"
    · subst hj
      cases hjs : a.development
      · simp only [Cli.initToks, hjs, Bool.false_eq_true, ↓reduceIte] at h
        exact .development a b rest hjs (initToks_complete rest _ b h)
      · simp [Cli.initToks, hjs] at h
    · by_cases hp : s = "--project"
      · subst hp
        match hr : rest, h with
        | [], h => simp [Cli.initToks] at h
        | d :: rest', h =>
          cases hps : a.project with
          | none =>
            simp only [Cli.initToks, hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            exact .project a b d rest' hps (initToks_complete rest' _ b h)
          | some _ => simp [Cli.initToks, hps] at h
      · exfalso
        rw [Cli.initToks.eq_def] at h
        split at h <;> simp_all
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem initToks_iff (rest : List String) (a b : FvdepCore.Workflow.Init.Args) :
    Cli.initToks rest a = some b ↔ InitTokens a rest b :=
  ⟨initToks_complete rest a b, initToks_sound⟩

/-- I1 + A3: `initArgs` = the grammar written apart. -/
theorem init_args_eq (args : List String) (a : FvdepCore.Workflow.Init.Args) :
    Cli.initArgs args = some a ↔ InitLine args a := by
  unfold InitLine
  constructor
  · intro h
    unfold Cli.initArgs at h
    split at h
    · rename_i rest
      exact .inl ⟨rest, rfl, (initToks_iff rest {} a).mp h⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hr⟩ := h
      cases hps : b.project with
      | none =>
        simp only [hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        exact .inr ⟨d, rest, b, rfl, (initToks_iff rest {} b).mp hb, hps, hr.symm⟩
      | some _ => simp [hps] at hr
    · cases h
  · rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, b, rfl, ht, hn, rfl⟩)
    · simp [Cli.initArgs, initToks_sound ht]
    · simp [Cli.initArgs, initToks_sound ht, hn]

end FvdepAudit.Workflow.Init.Proof
