import FvdepAudit.Doc.Proof.Clip
import FvdepAudit.Line.Spec
import FvdepCore.Profile.Check

/-! `FvdepAudit.Line.Spec`'s claims: `escapeControls` = the line rule, `cutDetail` = the cut. -/

namespace FvdepAudit.Line.Proof

open FvdepCore.Doc FvdepAudit.Line.Spec

theorem control_iff {c : Char} :
    isControl c = true ↔ c.toNat ≤ 0x1F ∨ 0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F := by
  simp only [isControl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem digit : ∀ k, k < 16 → digits[k]? = some (hexUpper k) := by decide

/-- Interface §1's line rule, whole. -/
theorem escape_exact (s : String) : escapeControls s = escape s := by
  unfold escapeControls escape
  refine congrArg (fun f => String.ofList (s.toList.flatMap f)) (funext fun c => ?_)
  by_cases ht : c = '\t'
  · subst ht
    decide
  by_cases hn : c = '\n'
  · subst hn
    decide
  by_cases hr : c = '\r'
  · subst hr
    decide
  split
  · exact absurd (Char.toNat_inj.mp ‹c.toNat = 9›) ht
  · exact absurd (Char.toNat_inj.mp ‹c.toNat = 10›) hn
  · exact absurd (Char.toNat_inj.mp ‹c.toNat = 13›) hr
  · split
    · have hc := control_iff.mp ‹isControl c = true›
      have hhi : c.toNat / 16 < 16 := by omega
      have hlo : c.toNat % 16 < 16 := by omega
      simp only [spelled, ht, hn, hr, hc, ↓reduceIte, digit _ hhi, digit _ hlo, Option.toList_some,
        List.cons_append, List.nil_append]
    · have hc := mt control_iff.mpr ‹¬isControl c = true›
      simp only [spelled, ht, hn, hr, hc, ↓reduceIte]

theorem take_eq :
    ∀ (n : Nat) (cs : List Char),
      FvdepCore.Profile.takeBytes n cs = FvdepAudit.Doc.Spec.longestPrefix n cs
  | n, [] => by simp [FvdepCore.Profile.takeBytes, FvdepAudit.Doc.Proof.longestPrefix_nil]
  | n, c :: cs => by
    rw [FvdepAudit.Doc.Proof.longestPrefix_cons]
    by_cases hc : c.utf8Size ≤ n
    · simp [FvdepCore.Profile.takeBytes, hc, take_eq (n - c.utf8Size) cs]
    · simp [FvdepCore.Profile.takeBytes, hc]

/-- U6 T + U7 J4: a recorded cause's cut. -/
theorem cut_exact (s : String) : FvdepCore.Profile.cutDetail s = cut s := by
  have h : FvdepCore.Profile.detailMax = 1024 := rfl
  simp only [FvdepCore.Profile.cutDetail, cut, h, take_eq]

end FvdepAudit.Line.Proof
