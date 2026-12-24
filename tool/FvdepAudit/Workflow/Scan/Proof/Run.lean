import FvdepAudit.Workflow.Check.Proof.Preflight
import FvdepAudit.Workflow.Report.Proof.Run
import FvdepAudit.Workflow.Scan.Spec

/-! `fvdep scan`'s runs (contract `docs/contracts/U12-scan.md` A3): each stage's runs = its relation
written apart, bottom-up — O's writes, K + L8 + B4, A3's reads (induction over the formats), E2,
E1 (b) + (c) over R1's selection (`runs_select`), E1 (a); a completed run = `ScanRun`, an
interrupted one a prefix of one. -/

namespace FvdepAudit.Workflow.Scan.Proof

open FvdepCore FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits StatusHead)
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Workflow.Scan (Args Format)
open FvdepAudit.Workflow.Scan.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked plainS infraS internalS)
open FvdepAudit.Workflow.Check.Proof (lines_eq fits_file runs_ask fit_store internalStop_eq)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then runs_stop)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepAudit.Workflow.Report.Spec (SelectRun)
open FvdepAudit.Workflow.Report.Proof (StopOk ContOk runs_select)

theorem fit_place (d : String) (r : Workflow.Response) :
    Workflow.Fits (.place d) r ↔ ∃ x, r = .place x := by cases r <;> simp [Workflow.Fits]

/-! ## Shared data = its statement -/

theorem name_eq (f : Format) : f.name = nameS f := by cases f <;> rfl

theorem read_eq (f : Format) : f.read = readS f := by cases f <;> rfl

theorem label_eq (dir : Option String) (f : Format) :
    FvdepCore.Workflow.Scan.label dir f = labelS dir f := by
  cases dir <;> simp [FvdepCore.Workflow.Scan.label, labelS, name_eq]

theorem kind_eq (k : Phase.Kind) : FvdepCore.Workflow.Scan.kindText k = kindS k := by
  unfold FvdepCore.Workflow.Scan.kindText kindS
  by_cases h : k = .link <;> simp [h]

theorem join_eq (d n : String) : FvdepCore.Workflow.Scan.join d n = joinS d n := rfl

theorem formats_eq : FvdepCore.Workflow.Scan.formats = formatsS := rfl

theorem cap_eq : FvdepCore.Workflow.Scan.fileCap = capS := rfl

theorem placeStop_eq (s : String) (f : PlaceFault) :
    FvdepCore.Workflow.Scan.placeStop s f = placeStopS s f := by cases f <;> rfl

theorem notices_eq (r : Option Lifecycle.Record) (i : Index.IndexFile) :
    FvdepCore.Workflow.Scan.noticesOf r i = noticesS r i := by cases r <;> rfl

theorem head_eq (r : Option Lifecycle.Record) (c : Ids.Commit) :
    FvdepCore.Workflow.Scan.headOf r c = headS r c := by cases r <;> rfl

theorem inside_iff (a b : String) : Admit.Plan.inside a b = true ↔ BelowS a b := by
  have hf : (fun c : String => c != "") = fun c => decide (c ≠ "") := by
    funext c
    by_cases h : c = "" <;> simp [h]
  unfold Admit.Plan.inside BelowS compsS
  rw [hf, List.isPrefixOf_iff_prefix]

/-! ## O's writes + the stops -/

theorem runs_stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.stopped json st) evs (some code) ↔
      Stopped json st evs code := by
  have he : FvdepCore.Workflow.Scan.stopEnvelope st = stopEnvelopeS st := rfl
  unfold FvdepCore.Workflow.Scan.stopped Stopped
  rw [he]
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_stop _ (List.cons_ne_nil _ _)]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [runs_then (Plan.fits_outBytes _)] at hr
      obtain ⟨rest2, rfl, hr⟩ := hr
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, rfl, ?_⟩
      rw [runs_then (Plan.fits_outBytes _)]
      exact ⟨[], rfl, Plan.Runs.done _⟩

theorem stopOk (json : Bool) :
    StopOk (FvdepCore.Workflow.Scan.stopped json) (Stopped json) := runs_stopped json

theorem runs_finish (json : Bool) (head : StatusHead)
    (files : List (String × List FvdepCore.Scan.Occurrence)) (rs : List FvdepCore.Scan.Row)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.finish json head files rs) evs (some code) ↔
      FinishedS json head files rs evs code := by
  unfold FvdepCore.Workflow.Scan.finish FinishedS
  rw [runs_then (Plan.fits_err _)]
  simp only [lines_eq]
  refine exists_congr fun rest => and_congr_right fun _ => ?_
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_out _)]
    constructor
    · rintro ⟨rest2, rfl, hr⟩
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Plan.Runs.done _⟩
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_outBytes _)]
    constructor
    · rintro ⟨rest2, rfl, hr⟩
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Plan.Runs.done _⟩

theorem runs_report (json : Bool) (head : StatusHead) (ns : List Index.Notice) (i : Index.IndexFile)
    (files : List (String × List FvdepCore.Scan.Occurrence)) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.report json head ns i files) evs (some code) ↔
      ReportS (Stopped json) json head ns i files evs code := by
  unfold FvdepCore.Workflow.Scan.report ReportS
  dsimp only
  cases
    FvdepCore.Scan.budget
      (files.flatMap fun x =>
        FvdepCore.Scan.rows
          (FvdepCore.Scan.classify
            (FvdepCore.Scan.cands (Report.currentRows true (i.profiles.getD [])) ns))
          x.1 x.2) with
  | none => exact runs_finish json head files _ evs code
  | some b => cases b <;> exact runs_stopped json _ evs code

theorem runs_afterReads (json : Bool) (shown : String) (head : StatusHead) (ns : List Index.Notice)
    (i : Index.IndexFile) (files : List (String × List FvdepCore.Scan.Occurrence)) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.afterReads json shown head ns i files) evs (some code) ↔
      AfterReadsS (Stopped json) json shown head ns i files evs code := by
  unfold FvdepCore.Workflow.Scan.afterReads AfterReadsS
  by_cases h : files = []
  · subst h
    simp only [List.isEmpty_nil, ↓reduceIte]
    exact runs_stopped json _ evs code
  · have he : files.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
    simp only [he, h, Bool.false_eq_true, ↓reduceIte]
    exact runs_report json head ns i files evs code

/-! ## A3: the reads -/

theorem runs_readFrom (json : Bool) (dir : Option String) (d : String)
    (k : List (String × List FvdepCore.Scan.Occurrence) → Plan UInt32)
    (K : List (String × List FvdepCore.Scan.Occurrence) → Evs → UInt32 → Prop)
    (hk : ∀ files evs code, Plan.Runs (k files) evs (some code) ↔ K files evs code) :
    ∀ (fs : List Format) (files : List (String × List FvdepCore.Scan.Occurrence)) (evs : Evs)
      (code : UInt32),
      Plan.Runs (FvdepCore.Workflow.Scan.readFrom json dir d k fs files) evs (some code) ↔
        ReadsS (Stopped json) dir d K fs files evs code
  | [], files, evs, code => by
    simp only [FvdepCore.Workflow.Scan.readFrom, ReadsS]
    exact hk files evs code
  | f :: fs, files, evs, code => by
    simp only [FvdepCore.Workflow.Scan.readFrom, ReadsS]
    rw [runs_fit (fits_file _ _ _)]
    simp only [name_eq, cap_eq]
    refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
    cases o with
    | absent => exact runs_readFrom json dir d k K hk fs files rest code
    | bytes b =>
      simp only [read_eq]
      cases readS f b with
      | ok occs =>
        simp only [label_eq]
        exact runs_readFrom json dir d k K hk fs _ rest code
      | error cause =>
        simp only [label_eq]
        exact runs_stopped json _ rest code
    | tooLarge =>
      simp only [label_eq]
      exact runs_stopped json _ rest code
    | nonregular kd =>
      simp only [label_eq, kind_eq]
      exact runs_stopped json _ rest code
    | fault r =>
      simp only [label_eq]
      exact runs_stopped json _ rest code

/-! ## E2 -/

theorem runs_status (json : Bool) (k : Option Lifecycle.Record → Plan UInt32)
    (K : Option Lifecycle.Record → Evs → UInt32 → Prop)
    (hk : ∀ r evs code, Plan.Runs (k r) evs (some code) ↔ K r evs code) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.status json k) evs (some code) ↔
      StatusS (Stopped json) K evs code := by
  unfold FvdepCore.Workflow.Scan.status StatusS
  refine runs_ask _ _ _ fit_store (fun _ => rfl) _ _ evs code _ fun sid rest => ?_
  cases sid with
  | error why => exact runs_stopped json _ rest code
  | ok id =>
    simp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
    simp only [FvdepCore.Workflow.Scan.onRecord]
    cases FvdepCore.Lifecycle.readRecord id.key o with
    | damaged why => exact runs_stopped json _ rest2 code
    | absent => exact hk none rest2 code
    | valid r => exact hk (some r) rest2 code

/-! ## E1 + R1 -/

/-- R1's continuation (E2 → A3 → the report) = its relation. -/
theorem contOk (a : Args) (p : Place) :
    ContOk
      (fun c i _ =>
        FvdepCore.Workflow.Scan.status a.json fun r =>
          FvdepCore.Workflow.Scan.readFrom a.json a.dir p.dir
            (FvdepCore.Workflow.Scan.afterReads a.json (a.dir.getD p.dir)
              (FvdepCore.Workflow.Scan.headOf r c) (FvdepCore.Workflow.Scan.noticesOf r i) i)
            FvdepCore.Workflow.Scan.formats [])
      (fun c i _ =>
        StatusS (Stopped a.json) fun rec =>
          ReadsS (Stopped a.json) a.dir p.dir
            (AfterReadsS (Stopped a.json) a.json (a.dir.getD p.dir) (headS rec c) (noticesS rec i)
              i)
            formatsS []) := by
  intro c i _ evs code
  refine runs_status a.json _ _ (fun r evs2 code2 => ?_) evs code
  rw [formats_eq, head_eq, notices_eq]
  exact
    runs_readFrom a.json a.dir p.dir _ _
      (runs_afterReads a.json (a.dir.getD p.dir) (headS r c) (noticesS r i) i) formatsS [] evs2
      code2

theorem runs_afterPlace (lim : Limits) (a : Args) (p : Place) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.afterPlace lim a p) evs (some code) ↔
      PlaceS (Stopped a.json)
        (SelectRun (Stopped a.json)
          (fun c i _ =>
            StatusS (Stopped a.json) fun rec =>
              ReadsS (Stopped a.json) a.dir p.dir
                (AfterReadsS (Stopped a.json) a.json (a.dir.getD p.dir) (headS rec c)
                  (noticesS rec i) i)
                formatsS [])
          lim a.project)
        p evs code := by
  have hsel := runs_select (stopOk a.json) (contOk a p) lim a.project
  unfold FvdepCore.Workflow.Scan.afterPlace FvdepCore.Workflow.Scan.placeCheck PlaceS
  rw [formats_eq] at hsel ⊢
  cases hf :
    formatsS.find? fun f =>
      Admit.Plan.inside p.cache (FvdepCore.Workflow.Scan.join p.dir f.name) with
  | some f =>
    obtain ⟨hfb, pre, post, hl, hpre⟩ := List.find?_eq_some_iff_append.mp hf
    have hbelow : BelowS p.cache (joinS p.dir (nameS f)) := by
      rw [← inside_iff, ← name_eq]
      exact hfb
    simp only
    rw [runs_stopped, join_eq, name_eq]
    constructor
    · intro h
      refine .inl ⟨pre, f, post, hl, fun g hg hb => ?_, hbelow, h⟩
      have h1 := hpre g hg
      have h2 : Admit.Plan.inside p.cache (FvdepCore.Workflow.Scan.join p.dir g.name) = true := by
        rw [join_eq, name_eq, inside_iff]
        exact hb
      rw [h2] at h1
      exact absurd h1 (by decide)
    · rintro (⟨pre', f', post', hl', hpre', hb', h⟩ | ⟨hall, -⟩)
      · have hf' :
          (formatsS.find? fun f =>
              Admit.Plan.inside p.cache (FvdepCore.Workflow.Scan.join p.dir f.name)) =
            some f' := by
          refine List.find?_eq_some_iff_append.mpr ⟨?_, pre', post', hl', fun g hg => ?_⟩
          · rw [join_eq, name_eq, inside_iff]
            exact hb'
          · have h3 := hpre' g hg
            cases h4 : Admit.Plan.inside p.cache (FvdepCore.Workflow.Scan.join p.dir g.name)
            · rfl
            · rw [join_eq, name_eq, inside_iff] at h4
              exact absurd h4 h3
        rw [hf] at hf'
        cases hf'
        exact h
      · exact
          absurd hbelow
            (hall f
              (by
                rw [hl]; simp))
  | none =>
    have hall : ∀ g ∈ formatsS, ¬BelowS p.cache (joinS p.dir (nameS g)) := by
      intro g hg hb
      have := List.find?_eq_none.mp hf g hg
      rw [join_eq, name_eq, inside_iff] at this
      exact this hb
    simp only
    have hno :
      ¬∃ pre f post,
          formatsS = pre ++ f :: post ∧
            (∀ g ∈ pre, ¬BelowS p.cache (joinS p.dir (nameS g))) ∧
            BelowS p.cache (joinS p.dir (nameS f)) ∧
            Stopped a.json
              (plainS .io s!"The fvdep cache {p.cache} lies at or below {joinS p.dir (nameS f)}.")
              evs code := by
      rintro ⟨pre, f, post, hl, -, hb, -⟩
      exact
        hall f
          (by
            rw [hl]; simp)
          hb
    by_cases hin : Admit.Plan.inside p.dir p.cache = true
    · have hb : BelowS p.dir p.cache := (inside_iff _ _).mp hin
      simp only [hin, ↓reduceIte]
      rw [runs_stopped]
      constructor
      · intro h
        exact .inr ⟨hall, .inl ⟨hb, h⟩⟩
      · rintro (h | ⟨-, ⟨-, h⟩ | ⟨hnb, -⟩⟩)
        · exact absurd h hno
        · exact h
        · exact absurd hb hnb
    · have hb : ¬BelowS p.dir p.cache := fun h => hin ((inside_iff _ _).mpr h)
      have hin' : Admit.Plan.inside p.dir p.cache = false := by simpa using hin
      simp only [hin', Bool.false_eq_true, ↓reduceIte]
      rw [hsel]
      constructor
      · intro h
        exact .inr ⟨hall, .inr ⟨hb, h⟩⟩
      · rintro (h | ⟨-, ⟨hb', -⟩ | ⟨-, h⟩⟩)
        · exact absurd h hno
        · exact absurd hb' hb
        · exact h

/-- U12 A3: a completed run of `fvdep scan` = exactly `ScanRun`. -/
theorem scan_exact (lim : Limits) (a : Args) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs (some code) ↔ ScanRun lim a evs code := by
  unfold FvdepCore.Workflow.Scan.plan ScanRun
  refine runs_ask _ _ _ (fit_place _) (fun _ => rfl) _ _ evs code _ fun r rest => ?_
  cases r with
  | error f =>
    simp only [placeStop_eq]
    exact runs_stopped a.json _ rest code
  | ok p => exact runs_afterPlace lim a p rest code

/-- U12 A3: an interrupted run of `fvdep scan` = a prefix of a complete one. -/
theorem scan_prefix (lim : Limits) (a : Args) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs none) :
    ∃ rest code, ScanRun lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (scan_exact lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Scan.Proof
