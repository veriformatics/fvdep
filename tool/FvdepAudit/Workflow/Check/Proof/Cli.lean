import FvdepAudit.Workflow.Check.Spec
import FvdepCore.Cli

/-! C1's command line (contract `docs/contracts/U8-workflow.md` C1 + A3): `Cli.checkArgs` = the
grammar written apart (`CheckLine`, `TokensFrom`). -/

namespace FvdepAudit.Workflow.Check.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec

/-- An id token's step: neither option, the parser reads it as an id. -/
theorem checkToks_id (s : String) (rest : List String) (a : Args) (hj : s ≠ "--json")
    (hp : s ≠ "--project") :
    Cli.checkToks (s :: rest) a =
      (ModuleId.parse s).bind fun m => Cli.checkToks rest { a with ids := a.ids ++ [m] } := by
  rw [Cli.checkToks.eq_def]
  split <;> simp_all

/-- Every derivation is the parser's answer. -/
theorem checkToks_sound {a b : Args} {rest : List String} (h : TokensFrom a rest b) :
    Cli.checkToks rest a = some b := by
  induction h with
  | done => simp [Cli.checkToks]
  | json a b rest hf _ ih => simp [Cli.checkToks, hf, ih]
  | project a b d rest hn _ ih => simp [Cli.checkToks, hn, ih]
  | id a b s m rest hj hp hm _ ih => simp [checkToks_id s rest a hj hp, hm, ih]

/-- Every parser answer has its derivation. -/
theorem checkToks_complete :
    ∀ (rest : List String) (a b : Args), Cli.checkToks rest a = some b → TokensFrom a rest b
  | [], a, b, h => by
    simp only [Cli.checkToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, a, b, h => by
    by_cases hj : s = "--json"
    · subst hj
      cases hjs : a.json
      · simp only [Cli.checkToks, hjs, Bool.false_eq_true, ↓reduceIte] at h
        exact .json a b rest hjs (checkToks_complete rest _ b h)
      · simp [Cli.checkToks, hjs] at h
    · by_cases hp : s = "--project"
      · subst hp
        match hr : rest, h with
        | [], h => simp [Cli.checkToks] at h
        | d :: rest', h =>
          cases hps : a.project with
          | none =>
            simp only [Cli.checkToks, hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            exact .project a b d rest' hps (checkToks_complete rest' _ b h)
          | some _ => simp [Cli.checkToks, hps] at h
      · rw [checkToks_id s rest a hj hp, Option.bind_eq_some_iff] at h
        obtain ⟨m, hm, hr⟩ := h
        exact .id a b s m rest hj hp hm (checkToks_complete rest _ b hr)
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem checkToks_iff (rest : List String) (a b : Args) :
    Cli.checkToks rest a = some b ↔ TokensFrom a rest b :=
  ⟨checkToks_complete rest a b, checkToks_sound⟩

/-- C1 + A3: `checkArgs` = the grammar written apart. -/
theorem check_args_eq (args : List String) (a : Args) :
    Cli.checkArgs args = some a ↔ CheckLine args a := by
  unfold CheckLine
  constructor
  · intro h
    unfold Cli.checkArgs at h
    split at h
    · rename_i rest
      exact .inl ⟨rest, rfl, (checkToks_iff rest {} a).mp h⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hr⟩ := h
      cases hps : b.project with
      | none =>
        simp only [hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        exact .inr ⟨d, rest, b, rfl, (checkToks_iff rest {} b).mp hb, hps, hr.symm⟩
      | some _ => simp [hps] at hr
    · cases h
  · rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, b, rfl, ht, hn, rfl⟩)
    · simp [Cli.checkArgs, checkToks_sound ht]
    · simp [Cli.checkArgs, checkToks_sound ht, hn]

end FvdepAudit.Workflow.Check.Proof
