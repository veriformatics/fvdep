import FvdepAudit.Doc.Answer.Proof
import FvdepCore.Trust

/-! `fvdep trust --json` (contract `docs/contracts/U7-judge.md` Part B T, interface §6): the
verification profile's persisted form (U7 V2: its bytes = tested data) + the residues with their
reasons, as one envelope; no library snapshot read. -/

namespace FvdepAudit.Trust.Json

open FvdepCore FvdepAudit.Doc.Answer.Spec

/-- Interface §6's `trust` result written apart. -/
def resultS (p : Judge.VProfile) : List (String × FvdepCore.Json.Value) :=
  [("profile", p.toJson),
    ("residues",
      .arr (FvdepCore.Trust.residues.map fun r => .obj [("id", .str r.1), ("reason", .str r.2)]))]

/-- The layout check's fallback written apart. -/
def emptyS : List (String × FvdepCore.Json.Value) := [("profile", .null), ("residues", .arr [])]

theorem empty_fits : FvdepCore.Doc.fits 31 (.obj emptyS) = true := by decide

/-- J2 under `trust`: the printed envelope is well-formed always + = its layout whenever that layout
is, else fvdep's `internal` fault. -/
theorem trust_results (p : Judge.VProfile) :
    SealedS emptyS (answerS .trust .ok none (resultS p)) (FvdepCore.Trust.envelope p) :=
  FvdepAudit.Doc.Answer.Proof.sealed_exact _ empty_fits _

/-- A completed run of `fvdep trust --json` = the envelope's one write + its exit. -/
theorem trust_exact (p : Judge.VProfile) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Trust.jsonPlan p) evs (some code) ↔
      Document [] (FvdepCore.Trust.envelope p) evs code :=
  FvdepAudit.Doc.Answer.Proof.runs_document _ _ evs code

/-- `fvdep trust --json`'s plan = the shared envelope write of its document. -/
theorem trust_document (p : Judge.VProfile) :
    FvdepCore.Trust.jsonPlan p =
      FvdepCore.Doc.Answer.document [] (FvdepCore.Trust.envelope p) := rfl

end FvdepAudit.Trust.Json
