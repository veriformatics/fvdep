import FvdepAudit.Index.Command.Proof.Basic
import FvdepAudit.Workflow.Check.Proof.Pure

/-! The preflight's runs = `PreflightRun` (C2 through the rows): one lemma per stage, bottom-up;
each workflow effect's answer of its own kind (`Workflow.Fits`), each pure decision rewritten to its
statement (`Proof.Pure`). -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec
open FvdepCore.Project (Choice FileObs selectProject)
open FvdepCore.Oracle (Cause Snap)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## One workflow effect -/

theorem fits_workflow (e : Workflow.Eff) (resp : FvdepCore.Response) :
    FvdepCore.Fits (.workflow e) resp ↔ ∃ r, resp = .workflow r ∧ Workflow.Fits e r := by
  cases resp <;> simp [FvdepCore.Fits]

theorem runs_ask {α β : Type} (e : Workflow.Eff) (proj : Workflow.Response → Option β)
    (inj : β → Workflow.Response) (hfit : ∀ r, Workflow.Fits e r ↔ ∃ x, r = inj x)
    (hproj : ∀ x, proj (inj x) = some x) (other : Plan α) (k : β → Plan α) (evs : Evs) (v : α)
    (P : β → Evs → Prop) (hk : ∀ x rest, Plan.Runs (k x) rest (some v) ↔ P x rest) :
    Plan.Runs (ask e proj other k) evs (some v) ↔ Asked e inj evs P := by
  unfold ask Asked
  rw [runs_fit (C := fun x => .workflow (inj x))]
  · simp only [hproj, hk]
  · intro resp
    rw [fits_workflow]
    constructor
    · rintro ⟨r, rfl, hr⟩
      obtain ⟨x, rfl⟩ := (hfit r).mp hr
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨inj x, rfl, (hfit _).mpr ⟨x, rfl⟩⟩

/-! Each kind's answers. -/

theorem fit_dest (d : String) (r : Workflow.Response) :
    Workflow.Fits (.dest d) r ↔ ∃ x, r = .dest x := by cases r <;> simp [Workflow.Fits]

theorem fit_capture (d : String) (ms : List String) (r : Workflow.Response) :
    Workflow.Fits (.capture d ms) r ↔ ∃ x, r = .capture x := by cases r <;> simp [Workflow.Fits]

theorem fit_tools (p : Bool) (r : Workflow.Response) :
    Workflow.Fits (.tools p) r ↔ ∃ x, r = .tools x := by cases r <;> simp [Workflow.Fits]

theorem fit_rows (t : String) (r : Workflow.Response) :
    Workflow.Fits (.rows t) r ↔ ∃ x, r = .rows x := by cases r <;> simp [Workflow.Fits]

theorem fit_closure (i : Nat) (t : String) (rs : List String) (r : Workflow.Response) :
    Workflow.Fits (.closure i t rs) r ↔ ∃ x, r = .closure x := by cases r <;> simp [Workflow.Fits]

theorem fit_view (i : Nat) (t : String) (rs : List String) (r : Workflow.Response) :
    Workflow.Fits (.view i t rs) r ↔ ∃ x, r = .view x := by cases r <;> simp [Workflow.Fits]

theorem fit_leanexport (i : Nat) (v : String) (im rs : List String) (r : Workflow.Response) :
    Workflow.Fits (.leanexport i v im rs) r ↔ ∃ x, r = .leanexport x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_barrier (i : Nat) (rb : ByteArray) (fs : List (String × ByteArray))
    (r : Workflow.Response) : Workflow.Fits (.barrier i rb fs) r ↔ ∃ x, r = .barrier x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_phases (i : Nat) (q : PhaseReq) (r : Workflow.Response) :
    Workflow.Fits (.phases i q) r ↔ ∃ x, r = .phases x := by cases r <;> simp [Workflow.Fits]

theorem fit_kernels (i : Nat) (e2 : ByteArray) (d : String) (r : Workflow.Response) :
    Workflow.Fits (.kernels i e2 d) r ↔ ∃ x, r = .kernels x := by cases r <;> simp [Workflow.Fits]

theorem fit_clock (r : Workflow.Response) : Workflow.Fits .clock r ↔ ∃ x, r = .clock x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_store (r : Workflow.Response) : Workflow.Fits .store r ↔ ∃ x, r = .store x := by
  cases r <;> simp [Workflow.Fits]

theorem fits_file (d n : String) (c : Nat) (resp : FvdepCore.Response) :
    FvdepCore.Fits (.file d n c) resp ↔ ∃ r, resp = .file r := by
  cases resp <;> simp [FvdepCore.Fits]

theorem fits_project (x : Option String) (resp : FvdepCore.Response) :
    FvdepCore.Fits (.project x) resp ↔ ∃ r, resp = .project r := by
  cases resp <;> simp [FvdepCore.Fits]

theorem fits_parse (t : String) (resp : FvdepCore.Response) :
    FvdepCore.Fits (.parse t) resp ↔ ∃ r, resp = .parse r := by cases resp <;> simp [FvdepCore.Fits]

theorem fits_snapshot (p : Option String) (l : FvdepCore.Library.Limits)
    (resp : FvdepCore.Response) :
    FvdepCore.Fits (.snapshot p l) resp ↔ ∃ r, resp = .snapshot r := by
  cases resp <;> simp [FvdepCore.Fits]

theorem runs_pstop (s : Stop) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (pstop s) evs (some r) ↔ Ends evs r (.error s) := by
  unfold pstop Ends
  rw [Plan.runs_pure_iff]
  simp

theorem runs_ok (c : Ctx) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (.pure (.ok c) : P) evs (some r) ↔ Ends evs r (.ok c) := by
  unfold Ends
  rw [Plan.runs_pure_iff]
  simp

/-! ## The stages, bottom-up -/

theorem runs_onTools (c : Ctx) (t : Except Cause String) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (onTools c t) evs (some r) ↔
      match t with
      | .error k => Ends evs r (.error (infraS (publicS k.code) k.detail))
      | .ok fp =>
        Asked (.rows c.snap.tree) Workflow.Response.rows evs fun rw rest3 =>
          match rw with
          | .error why => Ends rest3 r (.error (infraS .io why))
          | .ok rows =>
            Ends rest3 r
              (.ok
                { c with
                  fp
                  rows }) := by
  cases t with
  | error k => simp only [onTools, runs_pstop, infra_eq, publicOf_eq]
  | ok fp =>
    simp only [onTools]
    refine runs_ask _ _ _ (fit_rows _) (fun _ => rfl) _ _ evs r _ fun rw rest => ?_
    cases rw with
    | error why => simp only [runs_pstop, infra_eq]
    | ok rows => exact runs_ok _ rest r

theorem runs_captureStage (c : Ctx) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (captureStage c) evs (some r) ↔ CaptureRun c evs r := by
  unfold captureStage CaptureRun
  have hp : (c.entries.any isProof) = (c.entries.any fun e => decide (e.decl.kind = .proof)) := rfl
  rw [hp]
  split
  · rw [captureMods_eq]
    refine runs_ask _ _ _ (fit_capture _ _) (fun _ => rfl) _ _ evs r _ fun fs rest => ?_
    cases fs with
    | error d => simp only [onCapture, runs_pstop, infra_eq]
    | ok files =>
      simp only [onCapture]
      refine runs_ask _ _ _ (fit_tools _) (fun _ => rfl) _ _ rest r _ fun t rest2 => ?_
      exact runs_onTools _ t rest2 r
  · by_cases he : c.entries = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte]
      exact runs_ok _ evs r
    · have hne : c.entries.isEmpty = false := by
        cases h : c.entries with
        | nil => exact absurd h he
        | cons _ _ => rfl
      simp only [hne, he, Bool.false_eq_true, ↓reduceIte]
      refine runs_ask _ _ _ (fit_tools _) (fun _ => rfl) _ _ evs r _ fun t rest => ?_
      cases t with
      | error k => simp only [runs_pstop, infra_eq, publicOf_eq]
      | ok fp => exact runs_ok _ rest r

theorem lines_eq (ms : List String) : FvdepCore.Index.Command.lines ms = Out ms := rfl

/-! ## The chain's steps: `S` = the command's stop, `K` = the rest -/

section Steps

variable {α : Type} (stop : Stop → Plan α) (S : Stop → Evs → α → Prop)
  (hs : ∀ st evs v, Plan.Runs (stop st) evs (some v) ↔ S st evs v)

include hs

theorem runs_projectStep (project : Option String) (k : String → Plan α)
    (K : String → Evs → α → Prop) (hk : ∀ dir evs v, Plan.Runs (k dir) evs (some v) ↔ K dir evs v)
    (evs : Evs) (v : α) :
    Plan.Runs (projectStep stop project k) evs (some v) ↔
      ∃ seen rest,
        evs = (.project project, .project seen) :: rest ∧
          match projectS (selectProject seen) with
          | .error st => S st rest v
          | .ok dir => K dir rest v := by
  unfold projectStep
  rw [runs_fit (fits_project _)]
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [projectDir_eq]
  cases projectS (selectProject seen) with
  | error st => exact hs st rest v
  | ok dir => exact hk dir rest v

theorem runs_manifestStep (dir : String) (k : FvdepCore.Manifest.ManifestFile → Plan α)
    (K : FvdepCore.Manifest.ManifestFile → Evs → α → Prop)
    (hk : ∀ mf evs v, Plan.Runs (k mf) evs (some v) ↔ K mf evs v) (evs : Evs) (v : α) :
    Plan.Runs (manifestStep stop dir k) evs (some v) ↔
      ∃ o rest,
        evs = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest ∧
          match manifestTextS dir o with
          | .error st => S st rest v
          | .ok text =>
            ∃ pr rest2,
              rest = (.parse text, .parse pr) :: rest2 ∧
                match manifestOfS dir pr with
                | .error st => S st rest2 v
                | .ok mf => K mf rest2 v := by
  unfold manifestStep
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [manifestText_eq]
  cases manifestTextS dir o with
  | error st => exact hs st rest v
  | ok text =>
    simp only
    rw [runs_fit (fits_parse _)]
    refine exists_congr fun pr => exists_congr fun rest2 => and_congr_right fun _ => ?_
    simp only [manifestOf_eq]
    cases manifestOfS dir pr with
    | error st => exact hs st rest2 v
    | ok mf => exact hk mf rest2 v

theorem runs_lockStep (dir : String) (k : Option Lock → Plan α) (K : Option Lock → Evs → α → Prop)
    (hk : ∀ lock evs v, Plan.Runs (k lock) evs (some v) ↔ K lock evs v) (evs : Evs) (v : α) :
    Plan.Runs (lockStep stop dir k) evs (some v) ↔
      ∃ lo rest,
        evs = (.file dir "fvdep.lock" lockBytes, .file lo) :: rest ∧
          match lockOfS dir lo with
          | .error st => S st rest v
          | .ok lock => K lock rest v := by
  unfold lockStep
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun lo => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [lockOf_eq]
  cases lockOfS dir lo with
  | error st => exact hs st rest v
  | ok lock => exact hk lock rest v

theorem runs_destStep (dir : String) (k : Plan α) (K : Evs → α → Prop)
    (hk : ∀ evs v, Plan.Runs k evs (some v) ↔ K evs v) (evs : Evs) (v : α) :
    Plan.Runs (destStep stop dir k) evs (some v) ↔
      Asked (.dest dir) Workflow.Response.dest evs fun d rest =>
        match d with
        | .error why => S (infraS .io why) rest v
        | .ok dd =>
          match FvdepCore.Admit.Plan.overlap dd with
          | some x =>
            S (infraS .io s!"the cache directory {x} overlaps the project {dd.library}") rest v
          | none => K rest v := by
  unfold destStep
  refine runs_ask _ _ _ (fit_dest _) (fun _ => rfl) _ _ evs v _ fun d rest => ?_
  cases d with
  | error why => simp only [hs, infra_eq]
  | ok dd =>
    simp only
    cases FvdepCore.Admit.Plan.overlap dd with
    | some x => simp only [hs, infra_eq]
    | none => exact hk rest v

theorem runs_pinStep (lim : Limits) (pin : String) (k : Snap → Plan α) (K : Snap → Evs → α → Prop)
    (hk : ∀ s evs v, Plan.Runs (k s) evs (some v) ↔ K s evs v) (evs : Evs) (v : α) :
    Plan.Runs (pinStep stop lim pin k) evs (some v) ↔
      ∃ sr rest,
        evs = (.snapshot (some pin) lim.library, .snapshot sr) :: rest ∧
          match sr with
          | .error x => S (snapStopS x) rest v
          | .ok s =>
            match s.notice with
            | some n => ∃ rest2, rest = (.err (Out [n]), .done) :: rest2 ∧ K s rest2 v
            | none => K s rest v := by
  unfold pinStep
  rw [runs_fit (fits_snapshot _ _)]
  refine exists_congr fun sr => exists_congr fun rest => and_congr_right fun _ => ?_
  cases sr with
  | error x => simp only [hs, snapStop_eq]
  | ok s =>
    simp only
    cases s.notice with
    | some n =>
      simp only
      rw [runs_then (Plan.fits_err _)]
      simp only [lines_eq, hk]
    | none => exact hk s rest v

end Steps

section Tail

variable (tail : Ctx → P) (Tail : Ctx → Evs → Except Stop Ctx → Prop)
  (htail : ∀ c evs r, Plan.Runs (tail c) evs (some r) ↔ Tail c evs r)

include htail

theorem runs_onLake (c : Ctx) (o : FileObs) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (onLake tail c (.file o)) evs (some r) ↔
      match lakeLineS (toString c.mf.library) o with
      | some l => ∃ rest2, evs = (.err (Out [l]), .done) :: rest2 ∧ Tail c rest2 r
      | none => Tail c evs r := by
  simp only [onLake, lakeLine_eq]
  cases lakeLineS (toString c.mf.library) o with
  | some l =>
    simp only
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq, htail]
  | none => exact htail c evs r

theorem runs_lakeStep (c : Ctx) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (lakeStep tail c) evs (some r) ↔ LakeRun Tail c evs r := by
  unfold lakeStep LakeRun
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  exact runs_onLake tail Tail htail c o rest r

theorem runs_onRecord (c : Ctx) (id : Workflow.StoreId) (o : FileObs) (evs : Evs)
    (r : Except Stop Ctx) :
    Plan.Runs (onRecord tail c id (.file o)) evs (some r) ↔
      match FvdepCore.Lifecycle.readRecord id.key o with
      | .damaged why => Ends evs r (.error (infraS .io (FvdepCore.Library.damaged id.source why)))
      | .absent => LakeRun Tail c evs r
      | .valid rec => LakeRun Tail { c with record := some rec } evs r := by
  simp only [onRecord]
  cases FvdepCore.Lifecycle.readRecord id.key o with
  | damaged why => simp only [runs_pstop, infra_eq]
  | absent => exact runs_lakeStep tail Tail htail c evs r
  | valid rec => exact runs_lakeStep tail Tail htail _ evs r

theorem runs_served (g : Got) (s : Snap) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (served tail g s) evs (some r) ↔ ServedRun Tail g s evs r := by
  unfold served ServedRun RecordRun
  rw [libraryOf_eq]
  cases libraryOfS s with
  | error st => exact runs_pstop st evs r
  | ok i =>
    simp only
    refine runs_ask _ _ _ fit_store (fun _ => rfl) _ _ evs r _ fun sid rest => ?_
    cases sid with
    | error why => simp only [onStore, runs_pstop, infra_eq]
    | ok id =>
      simp only [onStore]
      rw [runs_fit (fits_file _ _ _)]
      refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
      exact runs_onRecord tail Tail htail _ id o rest2 r

theorem runs_pinned (lim : Limits) (g : Got) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (pinStep pstop lim (toString g.mf.library) (served tail g)) evs (some r) ↔
      ∃ sr rest,
        evs = (.snapshot (some (toString g.mf.library)) lim.library, .snapshot sr) :: rest ∧
          SnapRun Tail g sr rest r :=
  runs_pinStep pstop (fun st evs r => Ends evs r (.error st)) runs_pstop lim _ _ (ServedRun Tail g)
    (runs_served tail Tail htail g) evs r

/-- C2 from the project directory on through Q6, then `tail`: Q3's read, then `ManifestRunWith`. -/
theorem runs_fromDirWith (lim : Limits) (a : Args) (dir : String) (evs : Evs)
    (r : Except Stop Ctx) :
    Plan.Runs (fromDirWith tail lim a dir) evs (some r) ↔
      ∃ o rest,
        evs = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest ∧
          ManifestRunWith Tail lim a dir o rest r := by
  refine
    runs_manifestStep pstop (fun st evs r => Ends evs r (.error st)) runs_pstop dir _
      (fun mf evs r =>
        match requestedS mf a.ids with
        | .error st => Ends evs r (.error st)
        | .ok es =>
          ∃ lo rest,
            evs = (.file dir "fvdep.lock" lockBytes, .file lo) :: rest ∧
              match lockOfS dir lo with
              | .error st => Ends rest r (.error st)
              | .ok lock =>
                Asked (.dest dir) Workflow.Response.dest rest fun d rest2 =>
                  DestRun Tail lim ⟨dir, mf, lock, es⟩ d rest2 r)
      (fun mf evs r => ?_) evs r
  simp only [requested_eq]
  cases requestedS mf a.ids with
  | error st => exact runs_pstop st evs r
  | ok es =>
    exact
      runs_lockStep pstop (fun st evs r => Ends evs r (.error st)) runs_pstop dir _ _
        (fun lock =>
          runs_destStep pstop (fun st evs r => Ends evs r (.error st)) runs_pstop dir _ _
            (runs_pinned tail Tail htail lim ⟨dir, mf, lock, es⟩))
        evs r

/-- Q1 through Q6, then `tail` = `PreflightRunWith`. -/
theorem runs_preflightWith (lim : Limits) (a : Args) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (preflightWith tail lim a) evs (some r) ↔ PreflightRunWith Tail lim a evs r := by
  exact
    runs_projectStep pstop (fun st evs r => Ends evs r (.error st)) runs_pstop _ _ _
      (runs_fromDirWith tail Tail htail lim a) evs r

end Tail

/-- C2 from the project directory on (`lock` reaches it after K1's guard): Q3's read, then
`ManifestRun`. -/
theorem runs_fromDir (lim : Limits) (a : Args) (dir : String) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (fromDir lim a dir) evs (some r) ↔
      ∃ o rest,
        evs = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest ∧
          ManifestRun lim a dir o rest r :=
  runs_fromDirWith captureStage CaptureRun runs_captureStage lim a dir evs r

theorem runs_preflight (lim : Limits) (a : Args) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (preflight lim a) evs (some r) ↔ PreflightRun lim a evs r :=
  runs_preflightWith captureStage CaptureRun runs_captureStage lim a evs r

end FvdepAudit.Workflow.Check.Proof
