import FvdepAudit.Workflow.Upgrade.Spec
import FvdepCore.Cli

/-! U1's command line (contract `docs/contracts/U11-updates.md` U1 + P1 + U8 A3):
`Cli.upgradeArgs` = the grammar written apart (`UpgradeLine`, `UpgradeTokens`). -/

namespace FvdepAudit.Workflow.Upgrade.Proof

open FvdepCore FvdepCore.Ids FvdepAudit.Workflow.Upgrade.Spec

/-- The parser on a token naming no option = the operand arm. -/
theorem upgradeToks_other (s : String) (rest : List String) (st : Toks) (hj : s ≠ "--json")
    (ht : s ≠ "--to") (hp : s ≠ "--project") :
    Cli.upgradeToks (s :: rest) st =
      if st.1.isSome then none
      else
        (ModuleId.parse s).bind fun x =>
          Cli.upgradeToks rest (some x, st.2.1, st.2.2.1, st.2.2.2) := by
  obtain ⟨m, t, j, p⟩ := st
  rw [Cli.upgradeToks.eq_def]
  split <;> simp_all

/-- Every derivation is the parser's answer. -/
theorem upgradeToks_sound {a b : Toks} {rest : List String} (h : UpgradeTokens a rest b) :
    Cli.upgradeToks rest a = some b := by
  induction h with
  | done => simp [Cli.upgradeToks]
  | json m t p b rest _ ih => simp [Cli.upgradeToks, ih]
  | toVer m j p b v w rest hw _ ih => simp [Cli.upgradeToks, hw, ih]
  | project m t j b d rest _ ih => simp [Cli.upgradeToks, ih]
  | operand t j p b s x rest h1 h2 h3 hx _
    ih =>
    rw [upgradeToks_other s rest _ h1 h2 h3]
    simp [hx, ih]

/-- Every parser answer has its derivation. -/
theorem upgradeToks_complete :
    ∀ (rest : List String) (a b : Toks), Cli.upgradeToks rest a = some b → UpgradeTokens a rest b
  | [], a, b, h => by
    simp only [Cli.upgradeToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, (m, t, j, p), b, h => by
    by_cases hj : s = "--json"
    · subst hj
      cases j
      · simp only [Cli.upgradeToks, Bool.false_eq_true, ↓reduceIte] at h
        exact .json m t p b rest (upgradeToks_complete rest _ b h)
      · simp [Cli.upgradeToks] at h
    by_cases ht : s = "--to"
    · subst ht
      match hr : rest, h with
      | [], h => simp [Cli.upgradeToks] at h
      | v :: rest', h =>
        cases t with
        | none =>
          simp only [Cli.upgradeToks, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            Option.bind_eq_some_iff] at h
          obtain ⟨w, hw, h⟩ := h
          exact .toVer m j p b v w rest' hw (upgradeToks_complete rest' _ b h)
        | some _ => simp [Cli.upgradeToks] at h
    by_cases hp : s = "--project"
    · subst hp
      match hr : rest, h with
      | [], h => simp [Cli.upgradeToks] at h
      | d :: rest', h =>
        cases p with
        | none =>
          simp only [Cli.upgradeToks, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
          exact .project m t j b d rest' (upgradeToks_complete rest' _ b h)
        | some _ => simp [Cli.upgradeToks] at h
    rw [upgradeToks_other s rest _ hj ht hp] at h
    cases m with
    | some _ => simp at h
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      exact .operand t j p b s x rest hj ht hp hx (upgradeToks_complete rest _ b h)
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem upgradeToks_iff (rest : List String) (a b : Toks) :
    Cli.upgradeToks rest a = some b ↔ UpgradeTokens a rest b :=
  ⟨upgradeToks_complete rest a b, upgradeToks_sound⟩

/-- U11 U1 + P1 + U8 A3: `upgradeArgs` = the grammar written apart. -/
theorem upgrade_args_eq (args : List String) (a : FvdepCore.Workflow.Upgrade.Args) :
    Cli.upgradeArgs args = some a ↔ UpgradeLine args a := by
  unfold UpgradeLine
  constructor
  · intro h
    unfold Cli.upgradeArgs at h
    split at h
    · rename_i rest
      cases hm : Cli.upgradeToks rest (none, none, false, none) with
      | none => simp [hm] at h
      | some s =>
        obtain ⟨m, t, j, p⟩ := s
        cases m with
        | none => simp [hm] at h
        | some m =>
          simp only [hm, Option.some.injEq] at h
          subst h
          exact .inl ⟨rest, rfl, (upgradeToks_iff rest _ _).mp hm⟩
    · rename_i d rest
      cases hm : Cli.upgradeToks rest (none, none, false, none) with
      | none => simp [hm] at h
      | some s =>
        obtain ⟨m, t, j, p⟩ := s
        cases m with
        | none => simp [hm] at h
        | some m =>
          cases p with
          | some _ => simp [hm] at h
          | none =>
            simp only [hm, Option.some.injEq] at h
            subst h
            exact .inr ⟨d, rest, rfl, (upgradeToks_iff rest _ _).mp hm, rfl⟩
    · cases h
  · obtain ⟨id, to, json, project⟩ := a
    rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, rfl, ht, hd⟩)
    · simp [Cli.upgradeArgs, upgradeToks_sound ht]
    · simp only at hd ht
      subst hd
      simp [Cli.upgradeArgs, upgradeToks_sound ht]

end FvdepAudit.Workflow.Upgrade.Proof
