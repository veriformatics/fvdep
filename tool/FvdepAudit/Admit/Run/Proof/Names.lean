import FvdepAudit.Manifest.Proof.Rules
import FvdepAudit.Package.Grammar.Proof
import FvdepCore.Admit.Discover

/-! Proof: B4 + B6 (3)'s name grammar (reviewer-27 A8) written apart — a plain name = string
components, outermost first, each T3's `Component`, ≤ 1,024 bytes printed with `.` between them
(`plainName_iff`): `firstBadNameExact` shares `isPlainName` (U10 P6's) with the code, this bridge
pins it. -/

namespace FvdepAudit.Admit.Run.Proof

open Lean FvdepCore.Admit FvdepAudit.Manifest.Spec

/-- A name from its string components, innermost first (`revNames ["c", "b", "a"]` = `a.b.c`). -/
def revNames : List String → Name
  | [] => .anonymous
  | c :: cs => .str (revNames cs) c

/-- P4 + T3: a plain name — string components (innermost first: `rcs`), at least one, each T3's
`Component`, printed outermost first with `.` between them in ≤ 1,024 UTF-8 bytes. -/
def PlainS (n : Name) : Prop :=
  ∃ rcs : List String,
    rcs ≠ [] ∧
      revNames rcs = n ∧
      (∀ c ∈ rcs, Component c.toList) ∧ (".".intercalate rcs.reverse).utf8ByteSize ≤ 1024

theorem revNames_ne_anonymous {rcs : List String} (h : rcs ≠ []) : revNames rcs ≠ .anonymous := by
  cases rcs with
  | nil => exact absurd rfl h
  | cons c cs => simp [revNames]

theorem strComps_revNames (rcs : List String) :
    FvdepCore.Package.Grammar.strComps (revNames rcs) = some rcs.reverse := by
  induction rcs with
  | nil => rfl
  | cons c cs ih => simp [revNames, FvdepCore.Package.Grammar.strComps, ih]

theorem revNames_of_strComps :
    ∀ (n : Name) (cs : List String),
      FvdepCore.Package.Grammar.strComps n = some cs → revNames cs.reverse = n
  | .anonymous, cs, h => by
    simp only [FvdepCore.Package.Grammar.strComps, Option.some.injEq] at h
    subst h
    rfl
  | .str p s, cs, h => by
    simp only [FvdepCore.Package.Grammar.strComps] at h
    cases hp : FvdepCore.Package.Grammar.strComps p with
    | none => simp [hp] at h
    | some ps =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      subst h
      simp [revNames, revNames_of_strComps p ps hp]
  | .num p k, cs, h => by simp [FvdepCore.Package.Grammar.strComps] at h

theorem parts_revNames (rcs : List String) :
    FvdepCore.Oracle.Driver.parts (revNames rcs) = rcs.reverse := by
  induction rcs with
  | nil => rfl
  | cons c cs ih => simp [revNames, FvdepCore.Oracle.Driver.parts, ih]

/-- B4 + B6 (3) `plainNameExact` (reviewer-27 A8; U10-D: the grammar `firstBadName` reads =
U10 P6's `isPlainName`): `isPlainName` = P4/T3's plain-name grammar written apart (`PlainS`). -/
theorem plainName_iff (n : Name) : FvdepCore.Package.Grammar.isPlainName n = true ↔ PlainS n := by
  unfold FvdepCore.Package.Grammar.isPlainName PlainS
  constructor
  · intro h
    cases hs : FvdepCore.Package.Grammar.strComps n with
    | none => simp [hs] at h
    | some
      cs =>
      simp only [hs, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hne, hc⟩, hb⟩ := h
      refine ⟨cs.reverse, by simpa using hne, revNames_of_strComps n cs hs, ?_, by simpa using hb⟩
      intro c hc'
      have hm := hc c (List.mem_reverse.mp hc')
      rw [FvdepAudit.Package.Grammar.Proof.isComp_eq] at hm
      exact (FvdepAudit.Manifest.Proof.isComponent_iff _).mp hm
  · rintro ⟨rcs, hne, rfl, hc, hb⟩
    rw [strComps_revNames]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨by simpa using hne, fun c hc' => ?_⟩, hb⟩
    rw [FvdepAudit.Package.Grammar.Proof.isComp_eq]
    exact (FvdepAudit.Manifest.Proof.isComponent_iff _).mpr (hc c (List.mem_reverse.mp hc'))

end FvdepAudit.Admit.Run.Proof
