import FvdepAudit.Grow.Finish.Proof.Bridge
import FvdepAudit.Grow.Judging.Spec

/-! `fvdep-grow admit`'s pieces against the spec (contract `docs/contracts/U13-growth.md` A5, R1,
R2, C2, G2, G3): the readings of R0, the ancestry, the delta + a clone's run (`tipOf` = `tipS`,
`descends` = `descendsS`, `deltaOf` = `deltaS`, `gitDone` = `doneS`), the class's stop, end + refs
(`stopOf`, `closingOf`, `refsOf`), C2's exit (`exitAs` = `exitAsS`), the commit's decision
(`decide` = `decideS`). -/

namespace FvdepAudit.Grow.Judging.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Ids (Commit)
open FvdepCore.Grow.Classify (Class)
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Judging.Spec FvdepAudit.Grow.Move.Spec
  FvdepAudit.Grow.Drop.Spec

/-- G1: the shipped options = `preS`. -/
theorem args_eq (root : String) (sub : List String) : Base.args root sub = preS root ++ sub := rfl

/-- R0's reading = `tipS`. -/
theorem tipOf_eq (root : String) (n : Nat) (o : Grow.GitObs) :
    Judging.tipOf root n o = tipS root n o := by
  unfold Judging.tipOf tipS Base.mainSeen
  rcases Base.ended o with why | ⟨k, out, err⟩
  · rfl
  · rcases k with _ | _ | k
    · cases h1 : Base.commitLine out with
      | none => simp [h1]
      | some c => cases hp : Commit.parse c <;> simp [h1, hp]
    · by_cases h : (out.isEmpty && err.isEmpty) = true
      · simp [h]
      · simp [h]
    · rfl

/-- A5's ancestry reading = `descendsS`. -/
theorem descends_eq (root : String) (n : Nat) (base tip : String) (o : Grow.GitObs) :
    Judging.descends root n base tip o = descendsS root n base tip o := rfl

/-- G3's delta reading = `deltaS`. -/
theorem deltaOf_eq (root : String) (o : Grow.GitObs) : Judging.deltaOf root o = deltaS root o := rfl

/-- G2: a clone's or a checkout's reading = `doneS`. -/
theorem gitDone_eq (o : Grow.GitObs) : Judging.gitDone o = doneS o := rfl

theorem stopOf_eq (c : Class) : Judging.stopOf c = stopOfS c := by cases c <;> rfl

theorem closingOf_eq (tip : Commit) (r : Rec) (c : Class) :
    Judging.closingOf tip r c = closingOfS tip r c := by cases c <;> rfl

theorem refsOf_eq (n : Nat) (tip : Commit) (c : Class) :
    Judging.refsOf n tip c = refsOfS n tip c := by cases c <;> rfl

theorem exitOf_eq (c : Class) : Judging.exitOf c = exitOfS c := by cases c <;> rfl

/-- C2: the shipped exit mapping = `exitAsS`. -/
theorem exitAs_eq (c : Class) (o : Outcome) : Judging.exitAs c o = exitAsS c o := by
  unfold Judging.exitAs exitAsS
  rw [exitOf_eq]
  by_cases h : o.err = []
  · simp [h]
  · simp [h, List.isEmpty_iff]

/-- A5's commit decision = `decideS`. -/
theorem decide_eq (cfg : Config) (n : Nat) (tip : Commit) (c : Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs) (st : State)
    (now : Nat) :
    Judging.decide cfg n tip c out record rh items d st now =
      decideS cfg n tip c out record rh items d st now := by
  simp only [Judging.decide, decideS, stopOf_eq, closingOf_eq, refsOf_eq,
    FvdepAudit.Grow.Drop.Proof.fresh_eq, FvdepAudit.Grow.Drop.Proof.recs_eq,
    FvdepAudit.Grow.Move.Proof.step_eq, FvdepAudit.Grow.Download.Proof.removals_eq,
    FvdepAudit.Grow.Drop.Proof.copies_eq, Judging.recordRel, recordS, Drop.reserved]
  cases fence false st.attempts n now with
  | error s => rfl
  | ok a =>
    dsimp only
    cases stopOfS c with
    | some p =>
      obtain ⟨k, t⟩ := p
      dsimp only
      cases stepS cfg st now (.stop n k t tip) with
      | error e => cases e <;> rfl
      | ok next => rfl
    | none =>
      dsimp only
      cases closingOfS tip ⟨record.size, "admission.txt", rh⟩ c with
      | none => rfl
      | some cl =>
        dsimp only
        cases freshS a.files items with
        | error l => rfl
        | ok new =>
          dsimp only
          cases stepS cfg st now (.close n cl (recsS new)) with
          | error e => cases e <;> rfl
          | ok next =>
            dsimp only
            cases next.attempts.find? (·.n == n) <;> rfl

end FvdepAudit.Grow.Judging.Proof
