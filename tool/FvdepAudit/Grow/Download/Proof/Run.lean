import FvdepAudit.Grow.Download.Proof.Bridge
import FvdepAudit.Grow.Overview.Proof
import FvdepAudit.Grow.Start.Proof.Run

/-! `fvdep-grow input <n> <url>` against its relations (contract `docs/contracts/U13-growth.md` A2,
A4, A7, B6, F1–F3, I4, I7, S1, S4, S5): a completed run = `InputRun`, an interrupted run a prefix
of one. -/

namespace FvdepAudit.Grow.Download.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Download.Spec FvdepAudit.Grow.Run.Proof
  FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Overview.Spec
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends)
open FvdepAudit.Grow.Next.Proof (runs_out plain_iff)

/-- A7 past the request = `FetchedS`. -/
theorem runs_fetched (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (url : String) (d : Dirs) (dir : String) (r : Except String ByteArray) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (Download.fetched sha root cfg n url d dir r) evs (some res) ↔
      FetchedS sha root cfg n url d dir r evs res := by
  unfold Download.fetched FetchedS
  refine FvdepAudit.Grow.Start.Proof.runs_unstageThen dir _ evs res _ fun rest => ?_
  cases r with
  | error c => exact runs_out _ rest res
  | ok
    b =>
    have hd : Download.decide cfg n url b (sha b) d = decideS cfg n url b (sha b) d :=
      funext fun st => funext fun now => decide_eq cfg n url b (sha b) d st now
    show
      Plan.Runs
          (commitOn root ⟨some cfg.minFree, true⟩ (fun _ => true)
            (.pure (refusal [internalText "the state's read"]))
            (Download.decide cfg n url b (sha b) d))
          rest (some res) ↔
        _
    rw [hd,
      runs_commitOn root _ (fun _ => true) _ _ rest res
        (fun rest2 => rest2 = [] ∧ res = refusal [internalText "the state's read"]) fun rest2 =>
        runs_out _ rest2 res]

/-- A7 past the staging's answer = `StagingS`. -/
theorem runs_stagedIn (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (url : String) (d : Dirs) (x : Except String String) (evs : Evs) (res : Outcome) :
    Plan.Runs (Download.stagedIn sha root cfg n url d x) evs (some res) ↔
      StagingS sha root cfg n url d x evs res := by
  cases x with
  | error why => exact runs_out _ evs res
  | ok u =>
    by_cases hp : Rank.plainName u = true
    · have hP : PlainS u := (plain_iff u).mp hp
      simp only [Download.stagedIn, hp, ↓reduceIte, StagingS]
      rw [Plan.runs_bind_some]
      constructor
      · rintro ⟨evsR, rest, r, rfl, hR, hF⟩
        exact
          Or.inr
            ⟨hP, evsR, rest, r, rfl, hR, (runs_fetched sha root cfg n url d _ r rest res).mp hF⟩
      · rintro (⟨hnp, _, _⟩ | ⟨_, evsR, rest, r, rfl, hR, hF⟩)
        · exact absurd hP hnp
        · exact ⟨evsR, rest, r, rfl, hR, (runs_fetched sha root cfg n url d _ r rest res).mpr hF⟩
    · have hP : ¬PlainS u := fun h => hp ((plain_iff u).mpr h)
      have hf' : Rank.plainName u = false := by simpa using hp
      simp only [Download.stagedIn, hf', Bool.false_eq_true, ↓reduceIte, StagingS]
      rw [runs_out]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact Or.inl ⟨hP, rfl, rfl⟩
      · rintro (⟨_, h1, h2⟩ | ⟨h, _⟩)
        · exact ⟨h1, h2⟩
        · exact absurd h hP

/-- A7 past the preflight = `AdmittedS`: the listings, F1's floor, the staging, `StagingS`. -/
theorem runs_admitted (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (url : String) (evs : Evs) (res : Outcome) :
    Plan.Runs (Download.admitted sha root cfg n url) evs (some res) ↔
      AdmittedS sha root cfg n url evs res := by
  unfold Download.admitted AdmittedS
  refine
    FvdepAudit.Grow.Overview.Proof.runs_dirsOf root n _ evs res
      (fun d rest =>
        FloorRun root cfg.minFree rest (fun x rest2 => rest2 = [] ∧ res = x) fun rest2 =>
          Asked (.stage root) Grow.Response.staged rest2 fun s rest3 =>
            StagingS sha root cfg n url d s rest3 res)
      fun d rest => ?_
  refine
    runs_floorThen root cfg.minFree .pure _ rest res (fun x rest2 => rest2 = [] ∧ res = x) _
      (fun o rest2 => runs_out o rest2 res) fun rest2 => ?_
  exact
    runs_ask _ Grow.Response.staged? Grow.Response.staged (fit_stage _) (fun _ => rfl) _ _ rest2 res
      _ fun s rest3 => runs_stagedIn sha root cfg n url d s rest3 res

/-- A7's preflight = `FromS`. -/
theorem runs_fromState (sha : ByteArray → String) (root : String) (n : Nat) (url : String)
    (st : State) (evs : Evs) (res : Outcome) :
    Plan.Runs (Download.fromState sha root n url st) evs (some res) ↔
      FromS sha root n url st evs res := by
  unfold Download.fromState FromS
  refine runs_withConfig root _ _ evs res _ _ (fun o rest => runs_out o rest res) fun cfg rest => ?_
  refine
    runs_ask _ Grow.Response.now? Grow.Response.now fit_now (fun _ => rfl) _ _ rest res _
      fun now rest2 => ?_
  cases clockStop st now with
  | some m => exact runs_out _ rest2 res
  | none =>
    dsimp only
    rw [exists_admits]
    cases Download.admits st n now with
    | error l =>
      dsimp only [Except.map]
      exact runs_out _ rest2 res
    | ok a =>
      dsimp only [Except.map]
      exact runs_admitted sha root cfg n url rest2 res

/-- A7 over the root = `RunS`. -/
theorem runs_run (sha : ByteArray → String) (root : String) (n : Nat) (url : String) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (Download.run sha root n url) evs (some res) ↔ RunS sha root n url evs res := by
  unfold Download.run RunS
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  dsimp only
  cases readState o with
  | damaged why => exact runs_out _ rest res
  | absent => exact runs_fromState sha root n url State.empty rest res
  | valid st => exact runs_fromState sha root n url st rest res

/-- A7 (`inputOrder`): a completed run of `input <n> <url>` = `InputRun`. -/
theorem input_exact (sha : ByteArray → String) (n : Nat) (url : String) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (Download.plan sha n url) evs (some code) ↔ InputRun sha n url evs code := by
  unfold Download.plan InputRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted true evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ =>
              and_congr (runs_run sha root n url evs₃ o) (runs_emit o evs₄ code)
  | absent _ => exact runs_emit _ evs₂ code
  | stop o => exact runs_emit o evs₂ code

/-- A7 (`inputPrefix`): an interrupted run of `input <n> <url>` = a prefix of a completed one. -/
theorem input_prefix (sha : ByteArray → String) (n : Nat) (url : String) (evs : Evs)
    (h : Plan.Runs (Download.plan sha n url) evs none) :
    ∃ rest code, InputRun sha n url (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := runs_extends h
  exact ⟨rest, code, (input_exact sha n url _ code).mp hc⟩

end FvdepAudit.Grow.Download.Proof
