import FvdepAudit.Admit.Run.Proof.Entries

/-! `fvdep admit`'s run claims: an interrupted run = a prefix of a complete one (U2 X5); B8's
rendering = its statement written apart (`Rendered`). -/

namespace FvdepAudit.Admit.Run.Proof

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepAudit.Admit.Run.Spec

/-- U2 X5 for `fvdep admit`: an interrupted run performed a prefix of a complete run written
apart. -/
theorem admit_prefix (h : ByteArray → String) (lim : Plan.Limits) (p : FvdepCore.Judge.VProfile)
    (dir : String) (rev : Option String) (evs : Evs)
    (hr : Plan.Runs (Plan.plan h lim p dir rev) evs none) :
    ∃ rest code, AdmitRun h lim p dir rev (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (admit_exact h lim p dir rev _ code).mp hc⟩

theorem outLines_eq : outLines = linesS := by
  funext o
  cases o with
  | admitted s => rfl
  | refused s r ds => rfl
  | infra s c ds =>
    simp only [outLines, linesS, infraLine_eq]
    rfl
  | preview s n us => cases us <;> rfl
  | previewEmpty s => rfl

theorem infraOf_find (rs : List (Admit.Outcome × List String)) :
    (infraLineOf rs).toList =
      match rs.find? fun r => r.1.isInfra with
      | some (.infra s c _, _) => [infraMsg c.code (s ++ ": " ++ c.detail)]
      | _ => [] := by
  unfold infraLineOf
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨o, ws⟩ := r
    cases o with
    | admitted s => simpa [Outcome.isAdmitted, Outcome.isInfra] using ih
    | refused s m ds => simpa [Outcome.isInfra] using ih
    | preview s n us => simpa [Outcome.isInfra] using ih
    | previewEmpty s => simpa [Outcome.isInfra] using ih
    | infra s c
      ds =>
      simp only [List.findSome?_cons, List.find?_cons, Outcome.isInfra, Option.toList_some,
        infraLine_eq]
      rfl

theorem infra_isSome (rs : List (Admit.Outcome × List String)) :
    (infraLineOf rs).isSome = rs.any fun r => r.1.isInfra := by
  unfold infraLineOf
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨o, ws⟩ := r
    cases o with
    | admitted s => simpa [Outcome.isInfra] using ih
    | refused s m ds => simpa [Outcome.isInfra] using ih
    | preview s n us => simpa [Outcome.isInfra] using ih
    | previewEmpty s => simpa [Outcome.isInfra] using ih
    | infra s c ds => simp [Outcome.isInfra]

/-- B8 `admitResults`: the results' rendering = B8 written apart — stdout = each outcome's lines in
order, stderr = the warnings + the scope line + the first infrastructure outcome's line, exit
2 > 1 > 0. -/
theorem admit_results (digest pid : String) (rs : List (Admit.Outcome × List String)) :
    Rendered digest pid rs (render digest pid rs) := by
  unfold Rendered
  rw [← isInfra_eq, ← isRefused_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [render, outLines_eq]
  · simp only [render]
    rw [infraOf_find]
    rfl
  · simp only [render]
    rw [infra_isSome]
