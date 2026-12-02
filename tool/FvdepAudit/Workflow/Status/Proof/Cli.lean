import FvdepAudit.Workflow.Status.Spec
import FvdepCore.Cli

/-! S1's command line (contract `docs/contracts/U8-workflow.md` S1 + A3): `Cli.statusArgs` = the
grammar written apart (`StatusLine`, `StatusTokens`). -/

namespace FvdepAudit.Workflow.Status.Proof

open FvdepCore FvdepAudit.Workflow.Status.Spec

/-- Every derivation is the parser's answer. -/
theorem statusToks_sound {a b : FvdepCore.Workflow.Status.Args} {rest : List String}
    (h : StatusTokens a rest b) : Cli.statusToks rest a = some b := by
  induction h with
  | done => simp [Cli.statusToks]
  | json a b rest hf _ ih => simp [Cli.statusToks, hf, ih]
  | project a b d rest hn _ ih => simp [Cli.statusToks, hn, ih]

/-- Every parser answer has its derivation. -/
theorem statusToks_complete :
    ∀ (rest : List String) (a b : FvdepCore.Workflow.Status.Args),
      Cli.statusToks rest a = some b → StatusTokens a rest b
  | [], a, b, h => by
    simp only [Cli.statusToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, a, b, h => by
    by_cases hj : s = "--json"
    · subst hj
      cases hjs : a.json
      · simp only [Cli.statusToks, hjs, Bool.false_eq_true, ↓reduceIte] at h
        exact .json a b rest hjs (statusToks_complete rest _ b h)
      · simp [Cli.statusToks, hjs] at h
    · by_cases hp : s = "--project"
      · subst hp
        match hr : rest, h with
        | [], h => simp [Cli.statusToks] at h
        | d :: rest', h =>
          cases hps : a.project with
          | none =>
            simp only [Cli.statusToks, hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            exact .project a b d rest' hps (statusToks_complete rest' _ b h)
          | some _ => simp [Cli.statusToks, hps] at h
      · exfalso
        rw [Cli.statusToks.eq_def] at h
        split at h <;> simp_all
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem statusToks_iff (rest : List String) (a b : FvdepCore.Workflow.Status.Args) :
    Cli.statusToks rest a = some b ↔ StatusTokens a rest b :=
  ⟨statusToks_complete rest a b, statusToks_sound⟩

/-- S1 + A3: `statusArgs` = the grammar written apart. -/
theorem status_args_eq (args : List String) (a : FvdepCore.Workflow.Status.Args) :
    Cli.statusArgs args = some a ↔ StatusLine args a := by
  unfold StatusLine
  constructor
  · intro h
    unfold Cli.statusArgs at h
    split at h
    · rename_i rest
      exact .inl ⟨rest, rfl, (statusToks_iff rest {} a).mp h⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hr⟩ := h
      cases hps : b.project with
      | none =>
        simp only [hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        exact .inr ⟨d, rest, b, rfl, (statusToks_iff rest {} b).mp hb, hps, hr.symm⟩
      | some _ => simp [hps] at hr
    · cases h
  · rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, b, rfl, ht, hn, rfl⟩)
    · simp [Cli.statusArgs, statusToks_sound ht]
    · simp [Cli.statusArgs, statusToks_sound ht, hn]

end FvdepAudit.Workflow.Status.Proof
