import FvdepAudit.Doc.Answer.Proof
import FvdepAudit.Workflow.Report.Spec

/-! R2's command line (contract `docs/contracts/U8-workflow.md` R2 + A3): `Cli.listArgs` = the
grammar written apart (`ListLine`, `ListTokens`). -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepAudit.Workflow.Report.Spec
open FvdepCore.Workflow.Report (ListArgs)
open FvdepAudit.Doc.Answer.Proof (takeJson_sound takeJson_taken)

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

/-! ### `show`'s grammar -/

theorem tt_target {x : String} (rest : List String) (p : Option String)
    (hx : x.startsWith "--" = false) :
    Cli.targetToks (x :: rest) none p = Cli.targetToks rest (some x) p := by
  have hne : x ≠ "--project" := by
    rintro rfl
    simp at hx
  rw [Cli.targetToks.eq_def]
  split <;> simp_all

theorem tt_project (t : Option String) (d : String) (rest : List String) :
    Cli.targetToks ("--project" :: d :: rest) t none = Cli.targetToks rest t (some d) := by
  simp [Cli.targetToks]

/-- Every derivation is the parser's answer. -/
theorem targetToks_sound {t p : Option String} {rest : List String} {r : String × Option String}
    (h : TargetTokens t p rest r) : Cli.targetToks rest t p = some r := by
  induction h with
  | done => simp [Cli.targetToks]
  | target p x rest r hx _ ih => rw [tt_target rest p hx, ih]
  | project t d rest r _ ih => rw [tt_project, ih]

/-- Every parser answer has its derivation. -/
theorem targetToks_complete :
    ∀ (rest : List String) (t p : Option String) (r : String × Option String),
      Cli.targetToks rest t p = some r → TargetTokens t p rest r
  | [], none, _, _, h => by simp [Cli.targetToks] at h
  | [], some t, p, r, h => by
    simp only [Cli.targetToks, Option.some.injEq] at h
    subst h
    exact .done t p
  | x :: rest, t, p, r, h => by
    by_cases hpj : x = "--project" ∧ rest ≠ [] ∧ p = none
    · obtain ⟨rfl, hr, rfl⟩ := hpj
      match hm : rest, hr, h with
      | d :: rest', _, h =>
        rw [tt_project] at h
        exact .project t d rest' r (targetToks_complete rest' t (some d) r h)
    · cases t with
      | none =>
        by_cases hs : x.startsWith "--" = true
        · exfalso
          rw [Cli.targetToks.eq_def] at h
          split at h <;> simp_all
        · have hf : x.startsWith "--" = false := by simpa using hs
          rw [tt_target rest p hf] at h
          exact .target p x rest r hf (targetToks_complete rest (some x) p r h)
      | some _ =>
        exfalso
        rw [Cli.targetToks.eq_def] at h
        split at h <;> simp_all
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem targetToks_iff (rest : List String) (t p : Option String) (r : String × Option String) :
    Cli.targetToks rest t p = some r ↔ TargetTokens t p rest r :=
  ⟨targetToks_complete rest t p r, targetToks_sound⟩

/-- R3 + A3: `showArgs` = the grammar written apart. -/
theorem show_args_eq (args : List String) (a : FvdepCore.Workflow.Report.TargetArgs) :
    Cli.showArgs args = some a ↔ ShowLine args a := by
  unfold ShowLine
  constructor
  · intro h
    unfold Cli.showArgs at h
    split at h
    · rename_i rest
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact
        .inl
          ⟨rest, (Cli.takeJson rest).2, rfl, takeJson_taken rest,
            (targetToks_iff _ none none x).mp hx⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, hr⟩ := h
      obtain ⟨t, q⟩ := x
      cases q with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact
          .inr
            ⟨d, rest, (Cli.takeJson rest).2, rfl, takeJson_taken rest,
              (targetToks_iff _ none none (t, none)).mp hx, rfl⟩
      | some _ => simp at hr
    · cases h
  · obtain ⟨t, p, j⟩ := a
    rintro (⟨ts, rest, rfl, hj, ht⟩ | ⟨d, ts, rest, rfl, hj, ht, rfl⟩)
    · simp [Cli.showArgs, takeJson_sound hj, targetToks_sound ht]
    · simp [Cli.showArgs, takeJson_sound hj, targetToks_sound ht]

theorem brief_args_eq (args : List String) (a : FvdepCore.Workflow.Report.TargetArgs) :
    Cli.briefArgs args = some a ↔ BriefLine args a := by
  unfold BriefLine
  constructor
  · intro h
    unfold Cli.briefArgs at h
    split at h
    · rename_i rest
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨rfl, .inl ⟨rest, rfl, (targetToks_iff rest none none x).mp hx⟩⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, hr⟩ := h
      obtain ⟨t, q⟩ := x
      cases q with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact ⟨rfl, .inr ⟨d, rest, rfl, (targetToks_iff rest none none (t, none)).mp hx, rfl⟩⟩
      | some _ => simp at hr
    · cases h
  · obtain ⟨t, p, j⟩ := a
    rintro ⟨rfl, ⟨rest, rfl, ht⟩ | ⟨d, rest, rfl, ht, rfl⟩⟩
    · simp [Cli.briefArgs, targetToks_sound ht]
    · simp [Cli.briefArgs, targetToks_sound ht]

/-! ### `diff`'s grammar -/

/-- U11 D1: `diffArgs` = the grammar written apart. -/
theorem diff_args_eq (args : List String) (a : FvdepCore.Workflow.Report.DiffArgs) :
    Cli.diffArgs args = some a ↔ DiffLine args a := by
  unfold DiffLine
  constructor
  · intro h
    unfold Cli.diffArgs at h
    split at h
    · rename_i x y z
      split at h
      · cases h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · obtain ⟨x, y, z⟩ := a
    rintro ⟨rfl, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp [Cli.diffArgs, h1, h2, h3]

end FvdepAudit.Workflow.Report.Proof
