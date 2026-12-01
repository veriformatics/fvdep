import FvdepAudit.Workflow.Lock.Spec
import FvdepCore.Cli

/-! K1's command line (contract `docs/contracts/U8-workflow.md` K1 + A3): `Cli.lockArgs` = the
grammar written apart (`LockLine`, `LockTokens`). -/

namespace FvdepAudit.Workflow.Lock.Proof

open FvdepCore FvdepAudit.Workflow.Lock.Spec

/-- Every derivation is the parser's answer. -/
theorem lockToks_sound {a b : FvdepCore.Workflow.Lock.Args} {rest : List String}
    (h : LockTokens a rest b) : Cli.lockToks rest a = some b := by
  induction h with
  | done => simp [Cli.lockToks]
  | json a b rest hf _ ih => simp [Cli.lockToks, hf, ih]
  | project a b d rest hn _ ih => simp [Cli.lockToks, hn, ih]

/-- Every parser answer has its derivation. -/
theorem lockToks_complete :
    ∀ (rest : List String) (a b : FvdepCore.Workflow.Lock.Args),
      Cli.lockToks rest a = some b → LockTokens a rest b
  | [], a, b, h => by
    simp only [Cli.lockToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, a, b, h => by
    by_cases hj : s = "--json"
    · subst hj
      cases hjs : a.json
      · simp only [Cli.lockToks, hjs, Bool.false_eq_true, ↓reduceIte] at h
        exact .json a b rest hjs (lockToks_complete rest _ b h)
      · simp [Cli.lockToks, hjs] at h
    · by_cases hp : s = "--project"
      · subst hp
        match hr : rest, h with
        | [], h => simp [Cli.lockToks] at h
        | d :: rest', h =>
          cases hps : a.project with
          | none =>
            simp only [Cli.lockToks, hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            exact .project a b d rest' hps (lockToks_complete rest' _ b h)
          | some _ => simp [Cli.lockToks, hps] at h
      · exfalso
        rw [Cli.lockToks.eq_def] at h
        split at h <;> simp_all
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem lockToks_iff (rest : List String) (a b : FvdepCore.Workflow.Lock.Args) :
    Cli.lockToks rest a = some b ↔ LockTokens a rest b :=
  ⟨lockToks_complete rest a b, lockToks_sound⟩

/-- K1 + A3: `lockArgs` = the grammar written apart. -/
theorem lock_args_eq (args : List String) (a : FvdepCore.Workflow.Lock.Args) :
    Cli.lockArgs args = some a ↔ LockLine args a := by
  unfold LockLine
  constructor
  · intro h
    unfold Cli.lockArgs at h
    split at h
    · rename_i rest
      exact .inl ⟨rest, rfl, (lockToks_iff rest {} a).mp h⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hr⟩ := h
      cases hps : b.project with
      | none =>
        simp only [hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        exact .inr ⟨d, rest, b, rfl, (lockToks_iff rest {} b).mp hb, hps, hr.symm⟩
      | some _ => simp [hps] at hr
    · cases h
  · rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, b, rfl, ht, hn, rfl⟩)
    · simp [Cli.lockArgs, lockToks_sound ht]
    · simp [Cli.lockArgs, lockToks_sound ht, hn]

end FvdepAudit.Workflow.Lock.Proof
