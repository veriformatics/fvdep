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

theorem runs_onSnapshot (g : Got) (sr : Except FvdepCore.Library.Refusal Snap) (evs : Evs)
    (r : Except Stop Ctx) :
    Plan.Runs (onSnapshot tail g (.snapshot sr)) evs (some r) ↔ SnapRun Tail g sr evs r := by
  unfold onSnapshot SnapRun
  cases sr with
  | error
    x =>
    show Plan.Runs (pstop (snapStop x)) evs (some r) ↔ Ends evs r (.error (snapStopS x))
    rw [snapStop_eq]
    exact runs_pstop _ evs r
  | ok s =>
    simp only
    cases s.notice with
    | some n =>
      simp only
      rw [runs_then (Plan.fits_err _)]
      simp only [lines_eq, runs_served tail Tail htail]
    | none => exact runs_served tail Tail htail g s evs r

theorem runs_onDest (lim : Limits) (g : Got) (d : Except String FvdepCore.Admit.Dest) (evs : Evs)
    (r : Except Stop Ctx) :
    Plan.Runs (onDest tail lim g d) evs (some r) ↔ DestRun Tail lim g d evs r := by
  unfold onDest DestRun
  cases d with
  | error why => simp only [runs_pstop, infra_eq]
  | ok dd =>
    simp only
    cases FvdepCore.Admit.Plan.overlap dd with
    | some x => simp only [runs_pstop, infra_eq]
    | none =>
      simp only
      rw [runs_fit (fits_snapshot _ _)]
      refine exists_congr fun sr => exists_congr fun rest => and_congr_right fun _ => ?_
      exact runs_onSnapshot tail Tail htail g sr rest r

theorem runs_onLock (lim : Limits) (mf : FvdepCore.Manifest.ManifestFile) (dir : String)
    (es : List FvdepCore.Manifest.Entry) (lo : FileObs) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (onLock tail lim mf dir es (.file lo)) evs (some r) ↔
      match lockOfS dir lo with
      | .error st => Ends evs r (.error st)
      | .ok lock =>
        Asked (.dest dir) Workflow.Response.dest evs fun d rest3 =>
          DestRun Tail lim ⟨dir, mf, lock, es⟩ d rest3 r := by
  simp only [onLock, lockOf_eq]
  cases lockOfS dir lo with
  | error st => exact runs_pstop st evs r
  | ok lock =>
    simp only
    exact
      runs_ask _ _ _ (fit_dest _) (fun _ => rfl) _ _ evs r _ fun d rest =>
        runs_onDest tail Tail htail lim _ d rest r

theorem runs_onParse (lim : Limits) (a : Args) (dir : String)
    (pr : Except FvdepCore.Manifest.ParseError FvdepCore.Manifest.Tree) (evs : Evs)
    (r : Except Stop Ctx) :
    Plan.Runs (onParse tail lim a dir (.parse pr)) evs (some r) ↔
      match manifestOfS dir pr with
      | .error st => Ends evs r (.error st)
      | .ok mf =>
        match requestedS mf a.ids with
        | .error st => Ends evs r (.error st)
        | .ok es =>
          ∃ lo rest2,
            evs = (.file dir "fvdep.lock" lockBytes, .file lo) :: rest2 ∧
              match lockOfS dir lo with
              | .error st => Ends rest2 r (.error st)
              | .ok lock =>
                Asked (.dest dir) Workflow.Response.dest rest2 fun d rest3 =>
                  DestRun Tail lim ⟨dir, mf, lock, es⟩ d rest3 r := by
  simp only [onParse, manifestOf_eq]
  cases manifestOfS dir pr with
  | error st => exact runs_pstop st evs r
  | ok mf =>
    simp only [requested_eq]
    cases requestedS mf a.ids with
    | error st => exact runs_pstop st evs r
    | ok es =>
      simp only
      rw [runs_fit (fits_file _ _ _)]
      refine exists_congr fun lo => exists_congr fun rest => and_congr_right fun _ => ?_
      exact runs_onLock tail Tail htail lim mf dir es lo rest r

theorem runs_onManifest (lim : Limits) (a : Args) (dir : String) (o : FileObs) (evs : Evs)
    (r : Except Stop Ctx) :
    Plan.Runs (onManifest tail lim a dir (.file o)) evs (some r) ↔
      ManifestRunWith Tail lim a dir o evs r := by
  unfold ManifestRunWith
  simp only [onManifest, manifestText_eq]
  cases manifestTextS dir o with
  | error st => exact runs_pstop st evs r
  | ok text =>
    simp only
    rw [runs_fit (fits_parse _)]
    refine exists_congr fun pr => exists_congr fun rest => and_congr_right fun _ => ?_
    exact runs_onParse tail Tail htail lim a dir pr rest r

/-- C2 from the project directory on through Q6, then `tail`: Q3's read, then `ManifestRunWith`. -/
theorem runs_fromDirWith (lim : Limits) (a : Args) (dir : String) (evs : Evs)
    (r : Except Stop Ctx) :
    Plan.Runs (fromDirWith tail lim a dir) evs (some r) ↔
      ∃ o rest,
        evs = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest ∧
          ManifestRunWith Tail lim a dir o rest r := by
  unfold fromDirWith
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
  exact runs_onManifest tail Tail htail lim a dir o rest2 r

/-- Q1 through Q6, then `tail` = `PreflightRunWith`. -/
theorem runs_preflightWith (lim : Limits) (a : Args) (evs : Evs) (r : Except Stop Ctx) :
    Plan.Runs (preflightWith tail lim a) evs (some r) ↔ PreflightRunWith Tail lim a evs r := by
  unfold preflightWith PreflightRunWith
  rw [runs_fit (fits_project _)]
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [onProject, projectDir_eq]
  cases projectS (selectProject seen) with
  | error st => exact runs_pstop st rest r
  | ok dir =>
    simp only
    exact runs_fromDirWith tail Tail htail lim a dir rest r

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
