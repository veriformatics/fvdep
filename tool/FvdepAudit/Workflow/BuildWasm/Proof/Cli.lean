import FvdepAudit.Wasm.Proof
import FvdepAudit.Workflow.BuildWasm.Spec
import FvdepCore.Cli

/-! U21 B1: `build-wasm`'s grammar = `BuildWasmLine` written apart (`cliBuildWasmArgs`,
`BuildWasmTokens`). -/

namespace FvdepAudit.Workflow.BuildWasm.Proof

open FvdepCore FvdepCore.Ids FvdepAudit.Workflow.BuildWasm.Spec

/-- The parser on a token naming no option = the id arm. -/
theorem buildWasmToks_other (s : String) (rest : List String) (st : WasmToks) (hn : s ≠ "--name")
    (ho : s ≠ "--out") (hp : s ≠ "--project") :
    Cli.buildWasmToks (s :: rest) st =
      (ModuleId.parse s).bind fun m =>
        if st.1.contains m then none
        else Cli.buildWasmToks rest (st.1 ++ [m], st.2.1, st.2.2.1, st.2.2.2) := by
  obtain ⟨ids, n, o, p⟩ := st
  rw [Cli.buildWasmToks.eq_def]
  split <;> simp_all

/-- Every derivation is the parser's answer. -/
theorem buildWasmToks_sound {a b : WasmToks} {rest : List String} (h : BuildWasmTokens a rest b) :
    Cli.buildWasmToks rest a = some b := by
  induction h with
  | done => simp [Cli.buildWasmToks]
  | name ids o p b n rest _ ih => simp [Cli.buildWasmToks, ih]
  | out ids n p b d rest hd hs _
    ih =>
    have he : d.isEmpty = false := by simpa [String.isEmpty_iff] using hd
    simp [Cli.buildWasmToks, he, hs, ih]
  | project ids n o b d rest _ ih => simp [Cli.buildWasmToks, ih]
  | id ids n o p b s m rest h1 h2 h3 hx hm _
    ih =>
    rw [buildWasmToks_other s rest _ h1 h2 h3]
    simp [hx, hm, ih]

/-- Every parser answer has its derivation. -/
theorem buildWasmToks_complete :
    ∀ (rest : List String) (a b : WasmToks),
      Cli.buildWasmToks rest a = some b → BuildWasmTokens a rest b
  | [], a, b, h => by
    simp only [Cli.buildWasmToks, Option.some.injEq] at h
    subst h
    exact .done a
  | s :: rest, (ids, n, o, p), b, h => by
    by_cases hn : s = "--name"
    · subst hn
      match hr : rest, h with
      | [], h => simp [Cli.buildWasmToks] at h
      | x :: rest', h =>
        cases n with
        | none =>
          simp only [Cli.buildWasmToks, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
          exact .name ids o p b x rest' (buildWasmToks_complete rest' _ b h)
        | some _ => simp [Cli.buildWasmToks] at h
    by_cases ho : s = "--out"
    · subst ho
      match hr : rest, h with
      | [], h => simp [Cli.buildWasmToks] at h
      | d :: rest', h =>
        cases o with
        | none =>
          by_cases hd : d = ""
          · subst hd
            simp [Cli.buildWasmToks] at h
          · cases hs : d.startsWith "-" with
            | true => simp [Cli.buildWasmToks, hs] at h
            | false =>
              have he : d.isEmpty = false := by simpa [String.isEmpty_iff] using hd
              simp only [Cli.buildWasmToks, Option.isSome_none, he, hs, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte] at h
              exact .out ids n p b d rest' hd hs (buildWasmToks_complete rest' _ b h)
        | some _ => simp [Cli.buildWasmToks] at h
    by_cases hp : s = "--project"
    · subst hp
      match hr : rest, h with
      | [], h => simp [Cli.buildWasmToks] at h
      | d :: rest', h =>
        cases p with
        | none =>
          simp only [Cli.buildWasmToks, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
          exact .project ids n o b d rest' (buildWasmToks_complete rest' _ b h)
        | some _ => simp [Cli.buildWasmToks] at h
    rw [buildWasmToks_other s rest _ hn ho hp, Option.bind_eq_some_iff] at h
    obtain ⟨m, hx, h⟩ := h
    split at h
    · cases h
    · rename_i hm
      exact
        .id ids n o p b s m rest hn ho hp hx (by simpa using hm) (buildWasmToks_complete rest _ b h)
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem buildWasmToks_iff (rest : List String) (a b : WasmToks) :
    Cli.buildWasmToks rest a = some b ↔ BuildWasmTokens a rest b :=
  ⟨buildWasmToks_complete rest a b, buildWasmToks_sound⟩

theorem named_iff (n : Option String) (ids : List ModuleId) (o p : Option String)
    (a : FvdepCore.Workflow.BuildWasm.Args) :
    Cli.buildWasmNamed n ids o p = some a ↔
      a.ids ≠ [] ∧
        FvdepAudit.Wasm.Spec.BuildNameS n a.ids a.name ∧
        a.ids = ids ∧ a.out = o ∧ a.project = p := by
  obtain ⟨aids, aname, aout, aproject⟩ := a
  unfold Cli.buildWasmNamed
  cases ids with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨h1, -, h2, -⟩
    exact h1 h2
  | cons m
    ms =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
      FvdepCore.Workflow.BuildWasm.Args.mk.injEq]
    constructor
    · rintro ⟨x, hx, rfl, rfl, rfl, rfl⟩
      exact ⟨by simp, (FvdepAudit.Wasm.Proof.buildName_exact _ _ _).mp hx, rfl, rfl, rfl⟩
    · rintro ⟨-, h, rfl, rfl, rfl⟩
      exact ⟨aname, (FvdepAudit.Wasm.Proof.buildName_exact _ _ _).mpr h, rfl, rfl, rfl, rfl⟩

/-- U21 B1: `buildWasmArgs` = the grammar written apart. -/
theorem buildWasm_args_eq (args : List String) (a : FvdepCore.Workflow.BuildWasm.Args) :
    Cli.buildWasmArgs args = some a ↔ BuildWasmLine args a := by
  unfold BuildWasmLine
  constructor
  · intro h
    unfold Cli.buildWasmArgs at h
    split at h
    · rename_i rest
      cases hm : Cli.buildWasmToks rest ([], none, none, none) with
      | none => simp [hm] at h
      | some s =>
        obtain ⟨ids, n, o, p⟩ := s
        simp only [hm] at h
        obtain ⟨h1, h2, rfl, rfl, rfl⟩ := (named_iff n ids o p a).mp h
        exact ⟨h1, n, h2, .inl ⟨rest, rfl, (buildWasmToks_iff rest _ _).mp hm⟩⟩
    · rename_i d rest
      cases hm : Cli.buildWasmToks rest ([], none, none, none) with
      | none => simp [hm] at h
      | some s =>
        obtain ⟨ids, n, o, p⟩ := s
        cases p with
        | some _ => simp [hm] at h
        | none =>
          simp only [hm] at h
          obtain ⟨h1, h2, rfl, rfl, h3⟩ := (named_iff n ids o (some d) a).mp h
          exact ⟨h1, n, h2, .inr ⟨d, rest, rfl, (buildWasmToks_iff rest _ _).mp hm, h3⟩⟩
    · cases h
  · rintro ⟨h1, n, h2, ⟨rest, rfl, ht⟩ | ⟨d, rest, rfl, ht, hd⟩⟩
    · simp only [Cli.buildWasmArgs, buildWasmToks_sound ht]
      exact (named_iff _ _ _ _ a).mpr ⟨h1, h2, rfl, rfl, rfl⟩
    · simp only [Cli.buildWasmArgs, buildWasmToks_sound ht]
      exact (named_iff _ _ _ _ a).mpr ⟨h1, h2, rfl, rfl, hd⟩

end FvdepAudit.Workflow.BuildWasm.Proof
