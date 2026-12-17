import FvdepAudit.Workflow.Scan.Spec
import FvdepCore.Cli

/-! A1's command line (contract `docs/contracts/U12-scan.md` A1 + U8 A3): `Cli.scanArgs` = the
grammar written apart (`ScanLine`, `ScanTokens`). -/

namespace FvdepAudit.Workflow.Scan.Proof

open FvdepCore FvdepAudit.Workflow.Scan.Spec
open FvdepCore.Workflow.Scan (Args)

theorem st_dir {s : String} (rest : List String) (a : Args) (hs : s.startsWith "-" = false) :
    Cli.scanToks (s :: rest) a =
      if a.dir.isSome then none else Cli.scanToks rest { a with dir := some s } := by
  have h1 : s ≠ "--json" := by
    rintro rfl
    simp at hs
  have h2 : s ≠ "--project" := by
    rintro rfl
    simp at hs
  rw [Cli.scanToks.eq_def]
  split <;> simp_all

/-- Every derivation is the parser's answer. -/
theorem scanToks_sound {a b : Args} {rest : List String} (h : ScanTokens a rest b) :
    Cli.scanToks rest a = some b := by
  induction h with
  | done => simp [Cli.scanToks]
  | json a b rest hf _ ih => simp [Cli.scanToks, hf, ih]
  | project a b d rest hn _ ih => simp [Cli.scanToks, hn, ih]
  | dir a b s rest hd hs _ ih =>
    rw [st_dir rest a hs]; simp [hd, ih]

/-- Every parser answer has its derivation. -/
theorem scanToks_complete :
    ∀ (rest : List String) (a b : Args), Cli.scanToks rest a = some b → ScanTokens a rest b
  | [], a, b, h => by
    simp only [Cli.scanToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, a, b, h => by
    by_cases hj : s = "--json"
    · subst hj
      cases hjs : a.json
      · simp only [Cli.scanToks, hjs, Bool.false_eq_true, ↓reduceIte] at h
        exact .json a b rest hjs (scanToks_complete rest _ b h)
      · simp [Cli.scanToks, hjs] at h
    · by_cases hp : s = "--project"
      · subst hp
        match hr : rest, h with
        | [], h => simp [Cli.scanToks] at h
        | d :: rest', h =>
          cases hps : a.project with
          | none =>
            simp only [Cli.scanToks, hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            exact .project a b d rest' hps (scanToks_complete rest' _ b h)
          | some _ => simp [Cli.scanToks, hps] at h
      · by_cases hs : s.startsWith "-" = true
        · exfalso
          rw [Cli.scanToks.eq_def] at h
          split at h <;> simp_all
        · have hf : s.startsWith "-" = false := by simpa using hs
          rw [st_dir rest a hf] at h
          cases hd : a.dir with
          | none =>
            simp only [hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            exact .dir a b s rest hd hf (scanToks_complete rest _ b h)
          | some _ => simp [hd] at h
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem scanToks_iff (rest : List String) (a b : Args) :
    Cli.scanToks rest a = some b ↔ ScanTokens a rest b :=
  ⟨scanToks_complete rest a b, scanToks_sound⟩

/-- A1 + U8 A3: `scanArgs` = the grammar written apart. -/
theorem scan_args_eq (args : List String) (a : Args) :
    Cli.scanArgs args = some a ↔ ScanLine args a := by
  unfold ScanLine
  constructor
  · intro h
    unfold Cli.scanArgs at h
    split at h
    · rename_i rest
      exact .inl ⟨rest, rfl, (scanToks_iff rest {} a).mp h⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hr⟩ := h
      cases hps : b.project with
      | none =>
        simp only [hps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        exact .inr ⟨d, rest, b, rfl, (scanToks_iff rest {} b).mp hb, hps, hr.symm⟩
      | some _ => simp [hps] at hr
    · cases h
  · rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, b, rfl, ht, hn, rfl⟩)
    · simp [Cli.scanArgs, scanToks_sound ht]
    · simp [Cli.scanArgs, scanToks_sound ht, hn]

end FvdepAudit.Workflow.Scan.Proof
