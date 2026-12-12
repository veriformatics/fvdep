import FvdepAudit.Library.Spec

/-! U11 F1's feed entry (contract `docs/contracts/U11-updates.md` F1): `feedEntry` accepts exactly
the one regular blob record at `lifecycle-v1.json` within the cap (`FeedBlob`, written apart); its
refusal texts = tested presentation (tester-14's `fetch.blob-*`). -/

namespace FvdepAudit.Library.Proof

open FvdepCore.Library FvdepAudit.Library.Spec

theorem feedEntry_exact (commit : String) (cap : Nat) (es : List TreeEntry) (b : Blob) :
    feedEntry commit cap es = .ok b ↔ FeedBlob cap es b := by
  constructor
  · intro h
    match es, h with
    | [], h => simp [feedEntry] at h
    | _ :: _ :: _, h => simp [feedEntry] at h
    | [e], h =>
      simp only [feedEntry] at h
      split at h
      · cases h
      · rename_i hp
        split at h
        · rename_i hf
          split at h
          · rename_i n hs
            split at h
            · rename_i hc
              cases h
              have hp' : e.path = "lifecycle-v1.json" := by simpa using hp
              simp only [isFile, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, modeFile,
                modeExec] at hf
              exact ⟨e, rfl, hp', hf.1, hf.2, hs, hc, rfl, rfl⟩
            · cases h
          · cases h
        · cases h
  · rcases b with ⟨bp, bo, bs⟩
    rintro ⟨e, rfl, hp, hk, hm, hs, hc, hbp, hbo⟩
    change bp = e.path at hbp
    change bo = e.oid at hbo
    change e.size = some bs at hs
    change bs ≤ cap at hc
    subst hbp hbo
    have hf : isFile e = true := by
      rcases hm with hm | hm <;> simp [isFile, hk, hm, modeFile, modeExec]
    simp [feedEntry, hp, hf, hs, hc]

end FvdepAudit.Library.Proof
