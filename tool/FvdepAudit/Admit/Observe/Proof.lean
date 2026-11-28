import FvdepCore.Admit.Observe

/-! Proofs: U7 Part B B4a's intake — exactly the canonical answers to this very request. -/

namespace FvdepAudit.Admit.Observe.Proof

open FvdepCore.Admit

/-- U7 B4a `observeIntake`. -/
theorem observe_intake (q : Questions) (d : String) (b : ByteArray) (a : Answers) :
    observeRead q d b = .ok a ↔
      readAnswers b = some a ∧
        a.request = d ∧
        a.names.length = q.names.length ∧
        a.abi.length = q.abi.length ∧
        a.compat.length = q.compat.length ∧
        a.certificate.length = q.certificate.length ∧ a.records.length = q.records.length := by
  unfold observeRead
  cases hr : readAnswers b with
  | none => simp
  | some a' =>
    simp only [Option.some.injEq]
    constructor
    · intro h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · simp only [Except.ok.injEq] at h
                  subst h
                  simp_all
    · rintro ⟨rfl, h1, h2, h3, h4, h5, h6⟩
      simp [h1, h2, h3, h4, h5, h6]

end FvdepAudit.Admit.Observe.Proof
