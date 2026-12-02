import FvdepAudit.Workflow.Report.Spec
import FvdepCore.Cli

/-! R2's command line (contract `docs/contracts/U8-workflow.md` R2 + A3): `Cli.listArgs` = the
grammar written apart (`ListLine`, `ListTokens`). -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepAudit.Workflow.Report.Spec
open FvdepCore.Workflow.Report (ListArgs)

/-- Every derivation is the parser's answer. -/
theorem listToks_sound {a b : ListArgs} {rest : List String} (h : ListTokens a rest b) :
    Cli.listToks rest a = some b := by
  induction h with
  | done => simp [Cli.listToks]
  | previews a b rest hf _ ih => simp [Cli.listToks, hf, ih]
  | json a b rest hf _ ih => simp [Cli.listToks, hf, ih]
  | project a b d rest hn _ ih => simp [Cli.listToks, hn, ih]

/-- Every parser answer has its derivation. -/
theorem listToks_complete :
    ∀ (rest : List String) (a b : ListArgs), Cli.listToks rest a = some b → ListTokens a rest b
  | [], a, b, h => by
    simp only [Cli.listToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, a, b, h => by
    by_cases hv : s = "--previews"
    · subst hv
      cases hvs : a.previews
      · simp only [Cli.listToks, hvs, Bool.false_eq_true, ↓reduceIte] at h
        exact .previews a b rest hvs (listToks_complete rest _ b h)
      · simp [Cli.listToks, hvs] at h
    · by_cases hj : s = "--json"
      · subst hj
        cases hjs : a.json
        · simp only [Cli.listToks, hjs, Bool.false_eq_true, ↓reduceIte] at h
          exact .json a b rest hjs (listToks_complete rest _ b h)
        · simp [Cli.listToks, hjs] at h
      · by_cases hp : s = "--project"
        · subst hp
          match hr : rest, h with
          | [], h => simp [Cli.listToks] at h
          | d :: rest', h =>
            cases hps : a.project with
            | none =>
              simp only [Cli.listToks, hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
              exact .project a b d rest' hps (listToks_complete rest' _ b h)
            | some _ => simp [Cli.listToks, hps] at h
        · exfalso
          rw [Cli.listToks.eq_def] at h
          split at h <;> simp_all
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem listToks_iff (rest : List String) (a b : ListArgs) :
    Cli.listToks rest a = some b ↔ ListTokens a rest b :=
  ⟨listToks_complete rest a b, listToks_sound⟩

/-- R2 + A3: `listArgs` = the grammar written apart. -/
theorem list_args_eq (args : List String) (a : ListArgs) :
    Cli.listArgs args = some a ↔ ListLine args a := by
  unfold ListLine
  constructor
  · intro h
    unfold Cli.listArgs at h
    split at h
    · rename_i rest
      exact .inl ⟨rest, rfl, (listToks_iff rest {} a).mp h⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hr⟩ := h
      cases hps : b.project with
      | none =>
        simp only [hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        exact .inr ⟨d, rest, b, rfl, (listToks_iff rest {} b).mp hb, hps, hr.symm⟩
      | some _ => simp [hps] at hr
    · cases h
  · rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, b, rfl, ht, hn, rfl⟩)
    · simp [Cli.listArgs, listToks_sound ht]
    · simp [Cli.listArgs, listToks_sound ht, hn]

end FvdepAudit.Workflow.Report.Proof
