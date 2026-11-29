import FvdepAudit.Manifest.Proof.Rules
import FvdepCore.Admit.Discover

/-! Proof: B4 + B6 (3)'s name grammar (reviewer-27 A8) written apart — a plain name = string
components, outermost first, each T3's `Component`, ≤ 1,024 bytes printed with `.` between them
(`plainName_iff`): `firstBadNameExact` shares `plainName` with the code, this bridge pins it. -/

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

theorem plain_iff (n : Name) :
    plain n = true ↔ ∃ rcs, rcs ≠ [] ∧ revNames rcs = n ∧ ∀ c ∈ rcs, Component c.toList := by
  induction n with
  | anonymous =>
    simp only [plain, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro rcs hne heq
    exact absurd heq (revNames_ne_anonymous hne)
  | num p k _ =>
    simp only [plain, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro rcs _ heq
    cases rcs with
    | nil => cases heq
    | cons c cs => cases heq
  | str p s ih =>
    constructor
    · intro h
      cases p with
      | anonymous =>
        simp only [plain] at h
        exact ⟨[s], by simp, rfl, by simpa using (FvdepAudit.Manifest.Proof.isComponent_iff _).mp h⟩
      | str q u =>
        simp only [plain, Bool.and_eq_true] at h
        obtain ⟨rcs, hne, heq, hc⟩ := ih.mp h.1
        refine ⟨s :: rcs, by simp, by simp [revNames, heq], ?_⟩
        intro c hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact (FvdepAudit.Manifest.Proof.isComponent_iff _).mp h.2
        · exact hc c hc'
      | num q k =>
        simp only [plain, Bool.and_eq_true] at h
        obtain ⟨rcs, _, heq, _⟩ := ih.mp h.1
        cases rcs with
        | nil => cases heq
        | cons c cs => cases heq
    · rintro ⟨rcs, hne, heq, hc⟩
      cases rcs with
      | nil => exact absurd rfl hne
      | cons c cs =>
        simp only [revNames, Name.str.injEq] at heq
        obtain ⟨hp, rfl⟩ := heq
        have hcomp : FvdepCore.Manifest.isComponent c.toList = true :=
          (FvdepAudit.Manifest.Proof.isComponent_iff _).mpr (hc c (by simp))
        cases cs with
        | nil =>
          simp only [revNames] at hp
          subst hp
          simpa [plain] using hcomp
        | cons d
          ds =>
          have hpl : plain p = true :=
            ih.mpr ⟨d :: ds, by simp, hp, fun x hx => hc x (by simp [hx])⟩
          cases p with
          | anonymous => exact absurd hp (revNames_ne_anonymous (by simp))
          | str q u => simp [plain, hpl, hcomp]
          | num q k => simp [plain] at hpl

theorem parts_revNames (rcs : List String) :
    FvdepCore.Oracle.Driver.parts (revNames rcs) = rcs.reverse := by
  induction rcs with
  | nil => rfl
  | cons c cs ih => simp [revNames, FvdepCore.Oracle.Driver.parts, ih]

/-- B4 + B6 (3) `plainNameExact` (reviewer-27 A8): `plainName` = P4/T3's plain-name grammar written
apart (`PlainS`). -/
theorem plainName_iff (n : Name) : plainName n = true ↔ PlainS n := by
  unfold plainName PlainS
  simp only [Bool.and_eq_true, decide_eq_true_eq, plain_iff]
  constructor
  · rintro ⟨⟨rcs, hne, rfl, hc⟩, hb⟩
    refine ⟨rcs, hne, rfl, hc, ?_⟩
    simpa [dotted, parts_revNames] using hb
  · rintro ⟨rcs, hne, rfl, hc, hb⟩
    exact ⟨⟨rcs, hne, rfl, hc⟩, by simpa [dotted, parts_revNames] using hb⟩

end FvdepAudit.Admit.Run.Proof
