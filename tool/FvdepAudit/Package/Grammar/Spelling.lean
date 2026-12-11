import FvdepAudit.Oracle.Command.Spec

/-! The printed spellings of a plain library name pinned to `compsS` (written apart): I3's
`nameText` + the steps' `dotted` = the components joined by `.`, C4's `modulePath` = joined by
`/` + `.lean`, R3's proof registry name = the module's components with the first replaced by
`FvdepProofs` (`FvdepProofs.Preview` for a preview), then `proofs` (U10 close: reviewer-42 R8 + R9
+ R10, reviewer-44 R6 + R9). -/

namespace FvdepAudit.Package.Grammar.Spelling

open FvdepAudit.Package.Grammar.Spec

theorem strComps_eq : ∀ n, FvdepCore.Package.Grammar.strComps n = compsS n
  | .anonymous => rfl
  | .str p s => by simp [FvdepCore.Package.Grammar.strComps, compsS, strComps_eq p]
  | .num _ _ => rfl

theorem parts_eq :
    ∀ (n : Lean.Name) (cs : List String), compsS n = some cs → FvdepCore.Oracle.Driver.parts n = cs
  | .anonymous, cs, h => by
    simp only [compsS, Option.some.injEq] at h
    subst h
    rfl
  | .str p s, cs, h => by
    unfold compsS at h
    cases hp : compsS p with
    | none =>
      rw [hp] at h
      cases h
    | some a =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp [FvdepCore.Oracle.Driver.parts, parts_eq p a hp]
  | .num _ _, cs, h => by simp [compsS] at h

theorem pathParts_eq :
    ∀ (n : Lean.Name) (cs : List String),
      compsS n = some cs → FvdepCore.Index.Rules.pathParts n = cs
  | .anonymous, cs, h => by
    simp only [compsS, Option.some.injEq] at h
    subst h
    rfl
  | .str p s, cs, h => by
    unfold compsS at h
    cases hp : compsS p with
    | none =>
      rw [hp] at h
      cases h
    | some a =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp [FvdepCore.Index.Rules.pathParts, pathParts_eq p a hp]
  | .num _ _, cs, h => by simp [compsS] at h

/-- I3: a plain name's printed text = its components joined by `.`. -/
theorem nameText_plain (n : Lean.Name) (cs : List String) (h : compsS n = some cs) :
    FvdepCore.Package.Grammar.nameText n = ".".intercalate cs := by
  simp [FvdepCore.Package.Grammar.nameText, strComps_eq, h]

/-- The steps' spelling of a name (C4's + C5's module + root parameters) = its components joined by
`.`: the shipped `dotted` (the workflow relations, `ProfileCheckRun` included, read it directly) +
`OracleRun`'s copy (`FvdepAudit.Oracle.Command.Spec.dotted`). -/
theorem dotted_plain (n : Lean.Name) (cs : List String) (h : compsS n = some cs) :
    FvdepCore.Oracle.Command.dotted n = ".".intercalate cs ∧
      FvdepAudit.Oracle.Command.Spec.dotted n = ".".intercalate cs := by
  simp [FvdepCore.Oracle.Command.dotted, FvdepAudit.Oracle.Command.Spec.dotted, parts_eq n cs h]

/-- C4: a plain module's file path = its components joined by `/` + `.lean`. -/
theorem modulePath_plain (m : Lean.Name) (cs : List String) (h : compsS m = some cs) :
    FvdepCore.Index.Rules.modulePath m = "/".intercalate cs ++ ".lean" := by
  simp [FvdepCore.Index.Rules.modulePath, pathParts_eq m cs h]

theorem str_comps_ne_nil {p : Lean.Name} {s : String} {ps : List String}
    (h : compsS (.str p s) = some ps) : ps ≠ [] := by
  unfold compsS at h
  cases hp : compsS p with
  | none =>
    rw [hp] at h
    cases h
  | some a =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp

theorem reroot_comps :
    ∀ (M : Lean.Name) (r : String) (cs : List String),
      compsS M = some (r :: cs) →
        compsS (FvdepCore.Index.Statuses.reroot M) = some ("FvdepProofs" :: cs)
  | .anonymous, _, _, h => by simp [compsS] at h
  | .num _ _, _, _, h => by simp [compsS] at h
  | .str .anonymous s, r, cs, h => by
    simp only [compsS, Option.map_some, List.nil_append, Option.some.injEq, List.cons.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [FvdepCore.Index.Statuses.reroot, compsS]
  | .str (.num _ _) _, _, _, h => by simp [compsS] at h
  | .str (.str p' s') s, r, cs, h => by
    have hq : compsS (.str (.str p' s') s) = (compsS (.str p' s')).map (· ++ [s]) := rfl
    rw [hq] at h
    cases hc : compsS (.str p' s') with
    | none =>
      rw [hc] at h
      cases h
    | some ps =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      cases ps with
      | nil => exact absurd rfl (str_comps_ne_nil hc)
      | cons a ps' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := reroot_comps (.str p' s') a ps' hc
        show compsS (.str (FvdepCore.Index.Statuses.reroot (.str p' s')) s) = _
        rw [show
            compsS (.str (FvdepCore.Index.Statuses.reroot (.str p' s')) s) =
              (compsS (FvdepCore.Index.Statuses.reroot (.str p' s'))).map (· ++ [s])
            from rfl,
          ih]
        simp

theorem previewRoot_comps :
    ∀ (M : Lean.Name) (r : String) (cs : List String),
      compsS M = some (r :: cs) →
        compsS (FvdepCore.Index.Statuses.previewRoot M) = some ("FvdepProofs" :: "Preview" :: cs)
  | .anonymous, _, _, h => by simp [compsS] at h
  | .num _ _, _, _, h => by simp [compsS] at h
  | .str .anonymous s, r, cs, h => by
    simp only [compsS, Option.map_some, List.nil_append, Option.some.injEq, List.cons.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [FvdepCore.Index.Statuses.previewRoot, compsS]
  | .str (.num _ _) _, _, _, h => by simp [compsS] at h
  | .str (.str p' s') s, r, cs, h => by
    have hq : compsS (.str (.str p' s') s) = (compsS (.str p' s')).map (· ++ [s]) := rfl
    rw [hq] at h
    cases hc : compsS (.str p' s') with
    | none =>
      rw [hc] at h
      cases h
    | some ps =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      cases ps with
      | nil => exact absurd rfl (str_comps_ne_nil hc)
      | cons a ps' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := previewRoot_comps (.str p' s') a ps' hc
        show compsS (.str (FvdepCore.Index.Statuses.previewRoot (.str p' s')) s) = _
        rw [show
            compsS (.str (FvdepCore.Index.Statuses.previewRoot (.str p' s')) s) =
              (compsS (FvdepCore.Index.Statuses.previewRoot (.str p' s'))).map (· ++ [s])
            from rfl,
          ih]
        simp

/-- R3: a profile entry's proof registry name = its module's components, the first replaced by
`FvdepProofs` (a preview: `FvdepProofs`, `Preview`), then `proofs`. -/
theorem profileProofsName_comps (pre : Bool) (M : Lean.Name) (r : String) (cs : List String)
    (h : compsS M = some (r :: cs)) :
    compsS (FvdepCore.Index.Statuses.profileProofsName pre M) =
      some ((if pre then ["FvdepProofs", "Preview"] else ["FvdepProofs"]) ++ cs ++ ["proofs"]) := by
  cases pre with
  | false =>
    simp only [FvdepCore.Index.Statuses.profileProofsName, Bool.false_eq_true, ↓reduceIte,
      FvdepCore.Index.Statuses.proofsName]
    rw [show
        compsS (.str (FvdepCore.Index.Statuses.reroot M) "proofs") =
          (compsS (FvdepCore.Index.Statuses.reroot M)).map (· ++ ["proofs"])
        from rfl,
      reroot_comps M r cs h]
    simp
  | true =>
    simp only [FvdepCore.Index.Statuses.profileProofsName, ↓reduceIte]
    rw [show
        compsS (.str (FvdepCore.Index.Statuses.previewRoot M) "proofs") =
          (compsS (FvdepCore.Index.Statuses.previewRoot M)).map (· ++ ["proofs"])
        from rfl,
      previewRoot_comps M r cs h]
    simp

end FvdepAudit.Package.Grammar.Spelling
