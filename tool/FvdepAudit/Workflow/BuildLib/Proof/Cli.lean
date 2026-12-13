import FvdepAudit.Workflow.BuildLib.Spec
import FvdepCore.Cli

/-! U9 B1 + U11 P1 + U8 A3: `build-lib`'s grammar = `BuildLibLine` written apart
(`cliBuildLibArgs`, `BuildLibTokens`). -/

namespace FvdepAudit.Workflow.BuildLib.Proof

open FvdepCore FvdepCore.Ids FvdepAudit.Workflow.BuildLib.Spec

/-- The parser on a token naming no option = the operand arm. -/
theorem buildLibToks_other (s : String) (rest : List String) (st : LibToks) (ho : s ≠ "--out")
    (hp : s ≠ "--project") :
    Cli.buildLibToks (s :: rest) st =
      if st.1.isSome then none
      else (ModuleId.parse s).bind fun x => Cli.buildLibToks rest (some x, st.2.1, st.2.2) := by
  obtain ⟨m, o, p⟩ := st
  rw [Cli.buildLibToks.eq_def]
  split <;> simp_all

/-- Every derivation is the parser's answer. -/
theorem buildLibToks_sound {a b : LibToks} {rest : List String} (h : BuildLibTokens a rest b) :
    Cli.buildLibToks rest a = some b := by
  induction h with
  | done => simp [Cli.buildLibToks]
  | out m p b d rest hd hs _
    ih =>
    have he : d.isEmpty = false := by simpa [String.isEmpty_iff] using hd
    simp [Cli.buildLibToks, he, hs, ih]
  | project m o b d rest _ ih => simp [Cli.buildLibToks, ih]
  | operand o p b s x rest h1 h2 hx _
    ih =>
    rw [buildLibToks_other s rest _ h1 h2]
    simp [hx, ih]

/-- Every parser answer has its derivation. -/
theorem buildLibToks_complete :
    ∀ (rest : List String) (a b : LibToks),
      Cli.buildLibToks rest a = some b → BuildLibTokens a rest b
  | [], a, b, h => by
    simp only [Cli.buildLibToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, (m, o, p), b, h => by
    by_cases ho : s = "--out"
    · subst ho
      match hr : rest, h with
      | [], h => simp [Cli.buildLibToks] at h
      | d :: rest', h =>
        cases o with
        | none =>
          by_cases hd : d = ""
          · subst hd
            simp [Cli.buildLibToks] at h
          · cases hs : d.startsWith "-" with
            | true => simp [Cli.buildLibToks, hs] at h
            | false =>
              have he : d.isEmpty = false := by simpa [String.isEmpty_iff] using hd
              simp only [Cli.buildLibToks, Option.isSome_none, he, hs, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte] at h
              exact .out m p b d rest' hd hs (buildLibToks_complete rest' _ b h)
        | some _ => simp [Cli.buildLibToks] at h
    by_cases hp : s = "--project"
    · subst hp
      match hr : rest, h with
      | [], h => simp [Cli.buildLibToks] at h
      | d :: rest', h =>
        cases p with
        | none =>
          simp only [Cli.buildLibToks, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
          exact .project m o b d rest' (buildLibToks_complete rest' _ b h)
        | some _ => simp [Cli.buildLibToks] at h
    rw [buildLibToks_other s rest _ ho hp] at h
    cases m with
    | some _ => simp at h
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      exact .operand o p b s x rest ho hp hx (buildLibToks_complete rest _ b h)
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem buildLibToks_iff (rest : List String) (a b : LibToks) :
    Cli.buildLibToks rest a = some b ↔ BuildLibTokens a rest b :=
  ⟨buildLibToks_complete rest a b, buildLibToks_sound⟩

/-- U9 B1 + U11 P1 + U8 A3: `buildLibArgs` = the grammar written apart. -/
theorem buildLib_args_eq (args : List String) (a : FvdepCore.Workflow.BuildLib.Args) :
    Cli.buildLibArgs args = some a ↔ BuildLibLine args a := by
  unfold BuildLibLine
  constructor
  · intro h
    unfold Cli.buildLibArgs at h
    split at h
    · rename_i rest
      cases hm : Cli.buildLibToks rest (none, none, none) with
      | none => simp [hm] at h
      | some s =>
        obtain ⟨m, o, p⟩ := s
        cases m with
        | none => simp [hm] at h
        | some m =>
          simp only [hm, Option.some.injEq] at h
          subst h
          exact .inl ⟨rest, rfl, (buildLibToks_iff rest _ _).mp hm⟩
    · rename_i d rest
      cases hm : Cli.buildLibToks rest (none, none, none) with
      | none => simp [hm] at h
      | some s =>
        obtain ⟨m, o, p⟩ := s
        cases m with
        | none => simp [hm] at h
        | some m =>
          cases p with
          | some _ => simp [hm] at h
          | none =>
            simp only [hm, Option.some.injEq] at h
            subst h
            exact .inr ⟨d, rest, rfl, (buildLibToks_iff rest _ _).mp hm, rfl⟩
    · cases h
  · obtain ⟨id, out, project⟩ := a
    rintro (⟨rest, rfl, ht⟩ | ⟨d, rest, rfl, ht, hd⟩)
    · simp [Cli.buildLibArgs, buildLibToks_sound ht]
    · simp only at hd ht
      subst hd
      simp [Cli.buildLibArgs, buildLibToks_sound ht]

end FvdepAudit.Workflow.BuildLib.Proof
