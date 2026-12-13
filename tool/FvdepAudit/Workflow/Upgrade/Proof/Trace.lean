import FvdepAudit.Workflow.Fetch.Proof.Trace
import FvdepAudit.Workflow.Lock.Proof.Trace
import FvdepAudit.Workflow.Upgrade.Proof.Run

/-! The trace claims over `fvdep upgrade`'s plan (contract `docs/contracts/U11-updates.md` U2, U4,
interface §1): every effect of every run is one `UpgradeAllowed` names; the run replaces
`fvdep.lock`, then `fvdep.toml`, at most once each, each replace placed + filled as `Decided` says;
every text write = escaped lines. Each from the run written apart (`upgrade_exact`,
`upgrade_prefix`): a run = quiet events, then one call of its tails (`Zip`); the same events, then
another tails' call of the same arguments = a run under those tails. `check`'s monitor reads the
shared chain (`served`, `lakeStep`, `loop`), F2's events the refresh. -/

namespace FvdepAudit.Workflow.Upgrade.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
  FvdepCore.Workflow.Check
open FvdepCore.Lifecycle (Record)
open FvdepCore.Workflow.Fetch (Refreshed)
open FvdepCore.Workflow.Upgrade (Base Outcome targetOf)
open FvdepAudit.Workflow.Check.Spec (Evs Asked Allowed LakeRun ServedRun CaptureRun LoopRun projectS
  manifestTextS manifestOfS lockOfS libraryOfS)
open FvdepAudit.Workflow.Check.Proof (Mon MonV Vpre monV_runs monV_value mon_served mon_lakeStep
  runs_served runs_lakeStep runs_captureStage runs_loop)
open FvdepAudit.Workflow.Upgrade.Spec
open FvdepAudit.Workflow.Lock.Spec (guardStopS)
open FvdepAudit.Workflow.Outdated.Spec (pinFeedS)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepCore.Project (FileObs selectProject)

/-! ## Events -/

/-- An event fit for an `upgrade` run: its effect allowed (U4), a text write = escaped lines. -/
def UEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  UpgradeAllowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

/-- A fit event that replaces no file. -/
def Quiet (x : FvdepCore.Eff × FvdepCore.Response) : Prop := UEv x ∧ ∀ f b, x.1 ≠ .replace f b

theorem quiet_of {x : FvdepCore.Eff × FvdepCore.Response} (ha : Allowed x.1)
    (hl : ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms) :
    Quiet x :=
  ⟨⟨.inl ha, hl⟩, fun f b he => FvdepAudit.Workflow.Lock.Proof.allowed_not_replace ha ⟨f, b, he⟩⟩

theorem quiet_silent {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : Allowed e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : Quiet (e, r) :=
  quiet_of (x := (e, r)) ha fun s hs => hs.elim (fun h => absurd h (ho s)) fun h => absurd h (he s)

theorem quiet_project {p} (r : FvdepCore.Response) : Quiet (.project p, r) :=
  quiet_silent r (.inl ⟨p, rfl⟩) (fun _ h => by cases h) fun _ h => by cases h

theorem quiet_file {d n c} (r : FvdepCore.Response) : Quiet (.file d n c, r) :=
  quiet_silent r (.inr (.inl ⟨d, n, c, rfl⟩)) (fun _ h => by cases h) fun _ h => by cases h

theorem quiet_parse {t} (r : FvdepCore.Response) : Quiet (.parse t, r) :=
  quiet_silent r (.inr (.inr (.inl ⟨t, rfl⟩))) (fun _ h => by cases h) fun _ h => by cases h

theorem quiet_snapshot {p l} (r : FvdepCore.Response) : Quiet (.snapshot p l, r) :=
  quiet_silent r (.inr (.inr (.inr (.inl ⟨p, l, rfl⟩)))) (fun _ h => by cases h) fun _ h => by
    cases h

theorem quiet_wf (w : Workflow.Eff) (r : FvdepCore.Response) (hw : ∀ d, w ≠ .guard d) :
    Quiet (.workflow w, r) :=
  quiet_silent r (.inr (.inr (.inr (.inr (.inl ⟨w, rfl, hw⟩))))) (fun _ h => by cases h) fun _ h =>
    by cases h

theorem quiet_bytes (b : ByteArray) (r : FvdepCore.Response) : Quiet (.outBytes b, r) :=
  quiet_silent r (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, rfl⟩))))))) (fun _ h => by cases h)
    fun _ h => by cases h

theorem quiet_err (ms : List String) (r : FvdepCore.Response) : Quiet (.err (Out ms), r) := by
  refine
    quiet_of (x := (.err (Out ms), r)) (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩)))))))
      fun s hs => ?_
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem quiet_out (ms : List String) (r : FvdepCore.Response) : Quiet (.out (Out ms), r) := by
  refine
    quiet_of (x := (.out (Out ms), r)) (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))
      fun s hs => ?_
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem quiet_guard (d : String) (r : FvdepCore.Response) : Quiet (.workflow (.guard d), r) := by
  refine ⟨⟨.inr (.inl ⟨d, rfl⟩), fun s hs => ?_⟩, fun f b he => by cases he⟩
  rcases hs with hs | hs <;> cases hs

theorem allowed_fetch {e : FvdepCore.Eff} (h : FvdepAudit.Workflow.Fetch.Spec.FetchAllowed e) :
    Allowed e := by
  rcases h with rfl | ⟨d, s, rfl⟩ | ⟨d, rfl⟩ | ⟨s, l, rfl⟩ | ⟨d, c, rfl⟩ | ⟨d, b, rfl⟩ | rfl |
    ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ h => by cases h⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ h => by cases h⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ h => by cases h⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ h => by cases h⟩))))
  · exact .inr (.inl ⟨_, _, _, rfl⟩)
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ h => by cases h⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ h => by cases h⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))

theorem quiet_fev {x : FvdepCore.Eff × FvdepCore.Response}
    (h : FvdepAudit.Workflow.Fetch.Proof.FEv x) : Quiet x := quiet_of (allowed_fetch h.1) h.2

theorem quiet_lock {x : FvdepCore.Eff × FvdepCore.Response}
    (h : FvdepAudit.Workflow.Lock.Proof.EvOk x ∧ ¬FvdepAudit.Workflow.Lock.Proof.IsReplace x.1) :
    Quiet x := by
  obtain ⟨⟨ha, hl⟩, hn⟩ := h
  refine ⟨⟨?_, hl⟩, fun f b he => hn ⟨f, b, he⟩⟩
  rcases ha with ha | ⟨d, he⟩ | ⟨b, he⟩
  · exact .inl ha
  · exact .inr (.inl ⟨d, he⟩)
  · exact .inr (.inr (.inl ⟨b, he⟩))

/-- `check`'s chain stage, completed: each event quiet; the monitor's value in the state reached. -/
theorem chain_events (h : ByteArray → String) (p : Plan (Except Stop Ctx)) (evs : Evs)
    (r : Except Stop Ctx) (hm : MonV h Vpre ⟨false, none, fun _ => False⟩ p)
    (hr : Plan.Runs p evs (some r)) :
    (∀ x ∈ evs, Quiet x) ∧
      Vpre (evs.foldl (fun m y => m.next h y.1 y.2) ⟨false, none, fun _ => False⟩) r := by
  refine ⟨fun x hx => ?_, monV_value h Vpre _ _ evs r hm hr⟩
  obtain ⟨pre, post, he⟩ := List.append_of_mem hx
  have hg := monV_runs h Vpre _ _ evs (some r) hm hr pre x post he
  exact quiet_of hg.1 hg.2.1

-- `served`'s matches make the monitor's `exact` costly (as `mon_onSnapshot`'s,
-- `Check.Proof.Trace`).
set_option maxHeartbeats 1000000 in
/-- C2's chain from the status record (L3's read), completed: quiet events, the monitor's value. -/
theorem served_quiet (h : ByteArray → String) (g : Got) (s : FvdepCore.Oracle.Snap) (evs : Evs)
    (r : Except Stop Ctx) (hr : ServedRun CaptureRun g s evs r) :
    (∀ x ∈ evs, Quiet x) ∧
      Vpre (evs.foldl (fun m y => m.next h y.1 y.2) ⟨false, none, fun _ => False⟩) r :=
  chain_events h _ evs r (mon_served h g s _ rfl)
    ((runs_served captureStage CaptureRun runs_captureStage g s evs r).mpr hr)

/-- C2's chain from Q6 with a record, completed: quiet events, the monitor's value. -/
theorem lake_quiet (h : ByteArray → String) (c : Ctx) (evs : Evs) (r : Except Stop Ctx)
    (hr : LakeRun CaptureRun c evs r) :
    (∀ x ∈ evs, Quiet x) ∧
      Vpre (evs.foldl (fun m y => m.next h y.1 y.2) ⟨false, none, fun _ => False⟩) r :=
  chain_events h _ evs r (mon_lakeStep h c _ rfl)
    ((runs_lakeStep captureStage CaptureRun runs_captureStage c evs r).mpr hr)

/-! ## A run = quiet events, then one call of its tails -/

/-- Where a run ends: the tail it calls + its arguments. -/
inductive Call where
  | stop (st : Stop)
  | clock (errs : List Stop)
  | fin (r : Report) (k : Outcome) (moved : Option (Commit × Commit)) (done : String)
  |
  replace (r : Report) (moved : Option (Commit × Commit)) (done : String)
    (fs : List (ProjectFile × ByteArray))

/-- The tails' end for the call. -/
def Call.Holds (T : Tails) : Call → Evs → UInt32 → Prop
  | .stop st => T.stop st
  | .clock errs => T.clock errs
  | .fin r k moved done => T.fin r k moved done
  | .replace r moved done fs => T.replace r moved done fs

/-- The files a call replaces, in order: the lock, then the manifest when it changed. -/
def Call.Files : Call → Prop
  | .replace _ _ _ fs => fs.map (·.1) = [.lock] ∨ fs.map (·.1) = [.lock, .manifest]
  | _ => True

/-- A run of stage `S` under `T`: quiet events, then one call of `T`; the same events, then any
tails' call of the same arguments = a run of `S` under those tails. -/
def Zip (S : Tails → Evs → UInt32 → Prop) (T : Tails) (evs : Evs) (code : UInt32) : Prop :=
  ∃ (pre post : Evs) (c : Call),
    evs = pre ++ post ∧
      (∀ x ∈ pre, Quiet x) ∧
      c.Files ∧
      c.Holds T post code ∧ ∀ T' post' code', c.Holds T' post' code' → S T' (pre ++ post') code'

theorem zip_call {S : Tails → Evs → UInt32 → Prop} {T : Tails} {evs : Evs} {code : UInt32}
    (c : Call) (hf : c.Files) (hc : c.Holds T evs code)
    (hb : ∀ T' post code', c.Holds T' post code' → S T' post code') : Zip S T evs code :=
  ⟨[], evs, c, rfl, (fun _ hx => nomatch hx), hf, hc, hb⟩

theorem zip_mono {S S' : Tails → Evs → UInt32 → Prop} {T : Tails} {evs : Evs} {code : UInt32}
    (hz : Zip S' T evs code) (hb : ∀ T' post code', S' T' post code' → S T' post code') :
    Zip S T evs code := by
  obtain ⟨pre, post, c, rfl, hq, hf, hc, hk⟩ := hz
  exact ⟨pre, post, c, rfl, hq, hf, hc, fun T' post' code' h => hb T' _ code' (hk T' post' code' h)⟩

theorem zip_cons {S S' : Tails → Evs → UInt32 → Prop} {T : Tails}
    {x : FvdepCore.Eff × FvdepCore.Response} {rest : Evs} {code : UInt32} (hx : Quiet x)
    (hz : Zip S' T rest code) (hb : ∀ T' post code', S' T' post code' → S T' (x :: post) code') :
    Zip S T (x :: rest) code := by
  obtain ⟨pre, post, c, rfl, hq, hf, hc, hk⟩ := hz
  refine
    ⟨x :: pre, post, c, rfl, fun y hy => ?_, hf, hc, fun T' post' code' h =>
      hb T' _ code' (hk T' post' code' h)⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hq y hy

theorem zip_app {S S' : Tails → Evs → UInt32 → Prop} {T : Tails} {e₁ rest : Evs} {code : UInt32}
    (h1 : ∀ x ∈ e₁, Quiet x) (hz : Zip S' T rest code)
    (hb : ∀ T' post code', S' T' post code' → S T' (e₁ ++ post) code') :
    Zip S T (e₁ ++ rest) code := by
  obtain ⟨pre, post, c, rfl, hq, hf, hc, hk⟩ := hz
  refine
    ⟨e₁ ++ pre, post, c, (List.append_assoc _ _ _).symm, fun y hy => ?_, hf, hc,
      fun T' post' code' h => ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact h1 y hy
    · exact hq y hy
  · rw [List.append_assoc]
    exact hb T' _ code' (hk T' post' code' h)

/-- One event with any answer of kind `inj`, then `P`. -/
theorem zip_ex {β : Type} {e : FvdepCore.Eff} {inj : β → FvdepCore.Response}
    {P : β → Tails → Evs → UInt32 → Prop} {T : Tails} {x : β} {rest : Evs} {code : UInt32}
    (hq : Quiet (e, inj x)) (hz : Zip (P x) T rest code) :
    Zip (fun T' evs code => ∃ y rest, evs = (e, inj y) :: rest ∧ P y T' rest code) T
      ((e, inj x) :: rest) code := zip_cons hq hz fun _ post _ h => ⟨x, post, rfl, h⟩

/-- `Asked`'s workflow effect, then `P`. -/
theorem zip_asked {β : Type} {e : Workflow.Eff} {inj : β → Workflow.Response}
    {P : β → Tails → Evs → UInt32 → Prop} {T : Tails} {x : β} {rest : Evs} {code : UInt32}
    (hq : Quiet (.workflow e, .workflow (inj x))) (hz : Zip (P x) T rest code) :
    Zip (fun T' evs code => Asked e inj evs fun y rest => P y T' rest code) T
      ((.workflow e, .workflow (inj x)) :: rest) code :=
  zip_cons hq hz fun _ post _ h => ⟨x, post, rfl, h⟩

/-- A snapshot's notice first (when it carries one), then `P`. -/
theorem zip_notice {n : Option String} {P : Tails → Evs → UInt32 → Prop} {T : Tails} {evs : Evs}
    {code : UInt32} (hr : NoticeThen n evs fun rest => P T rest code)
    (hz : ∀ rest, P T rest code → Zip P T rest code) :
    Zip (fun T' evs code => NoticeThen n evs fun rest => P T' rest code) T evs code := by
  cases n with
  | some l =>
    obtain ⟨rest, rfl, hp⟩ := hr
    exact zip_cons (quiet_err [l] .done) (hz rest hp) fun _ post _ h => ⟨post, rfl, h⟩
  | none => exact zip_mono (hz evs hr) fun _ _ _ h => h

/-! ## The stages, from the commit step up -/

theorem zip_laidOut (T : Tails) (r : Report) (moved : Option (Commit × Commit)) (done : String)
    (fs : List (ProjectFile × ByteArray)) (hfs : (Call.replace r moved done fs).Files) (evs : Evs)
    (code : UInt32) (hr : LaidOutS T r moved done fs evs code) :
    Zip (fun T' evs code => LaidOutS T' r moved done fs evs code) T evs code := by
  unfold LaidOutS at hr ⊢
  cases hl : FvdepCore.Workflow.Upgrade.layoutOk r moved (fs.map (·.1)) with
  | true =>
    simp only [hl, ↓reduceIte] at hr ⊢
    exact zip_call (.replace r moved done fs) hfs hr fun _ _ _ hc => hc
  | false =>
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    exact
      zip_call (.fin r (.failed [] FvdepCore.Workflow.Upgrade.layoutStop) moved done) trivial hr
        fun _ _ _ hc => hc

theorem zip_readBack (T : Tails) (dir : String) (r : Report) (moved : Option (Commit × Commit))
    (done : String) (mf' : FvdepCore.Manifest.ManifestFile) (mb : ByteArray)
    (fs : List (ProjectFile × ByteArray)) (hfs : (Call.replace r moved done fs).Files) (evs : Evs)
    (code : UInt32) (hr : ReadBackS T dir r moved done mf' mb fs evs code) :
    Zip (fun T' evs code => ReadBackS T' dir r moved done mf' mb fs evs code) T evs code := by
  unfold ReadBackS at hr ⊢
  cases ht : manifestTextS dir (.bytes mb) with
  | error e =>
    simp only [ht] at hr ⊢
    exact zip_call (.fin r (.failed [] readBackStopS) moved done) trivial hr fun _ _ _ hc => hc
  | ok text =>
    simp only [ht] at hr ⊢
    obtain ⟨pr, rest, rfl, hr⟩ := hr
    refine zip_ex (quiet_parse _) ?_
    cases hm : manifestOfS dir pr with
    | ok m' =>
      simp only [hm] at hr ⊢
      by_cases he : m' = mf'
      · simp only [eq_true he, ↓reduceIte] at hr ⊢
        exact zip_laidOut T r moved done fs hfs rest code hr
      · simp only [eq_false he, ↓reduceIte] at hr ⊢
        exact zip_call (.fin r (.failed [] readBackStopS) moved done) trivial hr fun _ _ _ hc => hc
    | error _ =>
      simp only [hm] at hr ⊢
      exact zip_call (.fin r (.failed [] readBackStopS) moved done) trivial hr fun _ _ _ hc => hc

theorem zip_commit (T : Tails) (b : Base) (moved : Option (Commit × Commit)) (w : EntryVersion)
    (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) (evs : Evs)
    (code : UInt32) (hr : CommitS T b moved w c t outs evs code) :
    Zip (fun T' evs code => CommitS T' b moved w c t outs evs code) T evs code := by
  unfold CommitS at hr ⊢
  simp only at hr ⊢
  by_cases hall :
    ((outs.map fun x =>
            (FvdepAudit.Workflow.Check.Spec.resultS x.2,
              retraction (FvdepAudit.Workflow.Check.Spec.ctxSnapshotS c) x.1.decl.module
                x.1.decl.version)).all
        fun x => meets c.mf.policy x.1 x.2) =
      true
  case neg =>
    simp only [eq_false hall, ↓reduceIte] at hr ⊢
    exact zip_call (.fin _ .refused moved _) trivial hr fun _ _ _ hc => hc
  simp only [eq_true hall, ↓reduceIte] at hr ⊢
  cases hm : outs.mapM fun x => FvdepAudit.Workflow.Check.Spec.freshS c t x.2 with
  | none =>
    simp only [hm] at hr ⊢
    exact zip_call (.fin _ _ moved _) trivial hr fun _ _ _ hc => hc
  | some recs =>
    simp only [hm] at hr ⊢
    by_cases hw : ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = false
    · simp only [eq_true hw, ↓reduceIte] at hr ⊢
      exact zip_call (.fin _ _ moved _) trivial hr fun _ _ _ hc => hc
    simp only [eq_false hw, ↓reduceIte] at hr ⊢
    by_cases hs :
      lockBytes <
        (FvdepCore.Doc.encodeLock ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize)).size
    · simp only [eq_true hs, ↓reduceIte] at hr ⊢
      exact zip_call (.fin _ _ moved _) trivial hr fun _ _ _ hc => hc
    simp only [eq_false hs, ↓reduceIte] at hr ⊢
    by_cases hmf : c.mf = b.mf
    · simp only [eq_true hmf, ↓reduceIte] at hr ⊢
      refine zip_laidOut T _ moved _ _ ?_ evs code hr
      exact .inl rfl
    simp only [eq_false hmf, ↓reduceIte] at hr ⊢
    by_cases hp : FvdepCore.Manifest.maxBytes < (FvdepCore.Manifest.printManifest c.mf).size
    · simp only [eq_true hp, ↓reduceIte] at hr ⊢
      exact zip_call (.fin _ _ moved _) trivial hr fun _ _ _ hc => hc
    simp only [eq_false hp, ↓reduceIte] at hr ⊢
    generalize FvdepAudit.Workflow.Check.Spec.reportS { c with lock := none } t outs = rr at hr ⊢
    generalize FvdepCore.Workflow.Upgrade.doneLine b c.mf w moved = dd at hr ⊢
    generalize FvdepCore.Manifest.printManifest c.mf = mb at hr ⊢
    generalize FvdepCore.Doc.encodeLock ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize) =
      lb at hr ⊢
    exact
      zip_readBack T b.dir rr moved dd c.mf mb [(.lock, lb), (.manifest, mb)] (.inr rfl) evs code hr

theorem zip_chain (T : Tails) (h : ByteArray → String) (lim : Limits) (b : Base) (w : EntryVersion)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (pin : Commit)
    (prior : List FvdepCore.Status.Notice) (rec : Option Record) (pf : Option EntryVersion)
    (evs : Evs) (code : UInt32) (hr : ChainS T h lim b w s i pin prior rec pf evs code) :
    Zip (fun T' evs code => ChainS T' h lim b w s i pin prior rec pf evs code) T evs code := by
  unfold ChainS at hr ⊢
  simp only at hr ⊢
  obtain ⟨evs₁, evs₂, r, rfl, h1, h2⟩ := hr
  have hc1 :
    (∀ x ∈ evs₁, Quiet x) ∧
      Vpre (evs₁.foldl (fun m y => m.next h y.1 y.2) ⟨false, none, fun _ => False⟩) r := by
    cases rec with
    | some rr => exact lake_quiet h _ evs₁ r h1
    | none => exact served_quiet h _ s evs₁ r h1
  cases r with
  | error st =>
    exact
      ⟨evs₁, evs₂, .stop st, rfl, hc1.1, trivial, h2, fun T' post code' hc =>
        ⟨evs₁, post, .error st, rfl, h1, hc⟩⟩
  | ok c =>
    obtain ⟨evs₃, evs₄, outs, rfl, hloop, t, rest, rfl, hpost⟩ := h2
    have hq3 : ∀ x ∈ evs₃, Quiet x := fun x hx =>
      quiet_lock
        (FvdepAudit.Workflow.Lock.Proof.loop_events h lim c _ hc1.2 evs₃ outs
          ((runs_loop h lim c 0 c.entries evs₃ outs).mpr hloop) x hx)
    have hqc : Quiet (.workflow .clock, .workflow (.clock t)) := quiet_wf _ _ fun _ h => by cases h
    rcases hpost with ⟨hU, hclk⟩ | ⟨hU, hcm⟩
    · refine
        ⟨evs₁ ++ (evs₃ ++ [(.workflow .clock, .workflow (.clock t))]), rest, .clock _, by simp,
          fun x hx => ?_, trivial, hclk, fun T' post code' hc =>
          ⟨evs₁, evs₃ ++ (.workflow .clock, .workflow (.clock t)) :: post, .ok c, by simp, h1, evs₃,
            _, outs, rfl, hloop, t, post, rfl, .inl ⟨hU, hc⟩⟩⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx | rfl
      · exact hc1.1 x hx
      · exact hq3 x hx
      · exact hqc
    · obtain ⟨pre, post, cl, rfl, hq, hf, hc, hk⟩ := zip_commit T b _ w c t outs rest code hcm
      refine
        ⟨evs₁ ++ (evs₃ ++ (.workflow .clock, .workflow (.clock t)) :: pre), post, cl, by simp,
          fun x hx => ?_, hf, hc, fun T' post' code' h' =>
          ⟨evs₁, evs₃ ++ (.workflow .clock, .workflow (.clock t)) :: (pre ++ post'), .ok c, by simp,
            h1, evs₃, _, outs, rfl, hloop, t, pre ++ post', rfl, .inr ⟨hU, hk T' post' code' h'⟩⟩⟩
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | hx | rfl | hx
      · exact hc1.1 x hx
      · exact hq3 x hx
      · exact hqc
      · exact hq x hx

theorem zip_withTarget (T : Tails) (h : ByteArray → String) (lim : Limits) (b : Base)
    (w : EntryVersion) (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (pin : Commit)
    (prior : List FvdepCore.Status.Notice) (rec : Option Record) (evs : Evs) (code : UInt32)
    (hr : WithTargetS T h lim b w s i pin prior rec evs code) :
    Zip (fun T' evs code => WithTargetS T' h lim b w s i pin prior rec evs code) T evs code := by
  unfold WithTargetS at hr ⊢
  by_cases hn : b.entry.decl.kind = .proof ∧ originS b.entry ≠ w
  · simp only [eq_true hn, ↓reduceIte] at hr ⊢
    obtain ⟨o, rest, rfl, hr⟩ := hr
    refine zip_ex (quiet_file _) ?_
    cases hp : pinFeedS s o with
    | ok f =>
      simp only [hp] at hr ⊢
      exact zip_chain T h lim b w s i pin prior rec _ rest code hr
    | error st =>
      simp only [hp] at hr ⊢
      exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
  · simp only [eq_false hn, ↓reduceIte] at hr ⊢
    exact zip_chain T h lim b w s i pin prior rec none evs code hr

theorem zip_after (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base) (s : FvdepCore.Oracle.Snap)
    (i : FvdepCore.Index.IndexFile) (res : Refreshed) (evs : Evs) (code : UInt32)
    (hr : AfterS T h lim a b s i res evs code) :
    Zip (fun T' evs code => AfterS T' h lim a b s i res evs code) T evs code := by
  cases res with
  | failed why prev =>
    simp only [AfterS] at hr ⊢
    exact zip_call (.stop _) trivial hr fun _ _ _ hc => hc
  | stop st =>
    simp only [AfterS] at hr ⊢
    exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
  | ok r =>
    simp only [AfterS] at hr ⊢
    cases ht : targetOf b.entry.decl.module i a.to r with
    | error st =>
      simp only [ht] at hr ⊢
      exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
    | ok w =>
      simp only [ht] at hr ⊢
      by_cases hl : ListedS i b.entry.decl.module w
      · simp only [eq_true hl, ↓reduceIte] at hr ⊢
        exact zip_withTarget T h lim b w s i b.mf.library [] (some r) evs code hr
      simp only [eq_false hl, ↓reduceIte] at hr ⊢
      obtain ⟨sr, rest, rfl, hr⟩ := hr
      refine zip_ex (quiet_snapshot _) ?_
      cases sr with
      | error x =>
        simp only at hr ⊢
        exact zip_call (.stop _) trivial hr fun _ _ _ hc => hc
      | ok s' =>
        simp only at hr ⊢
        refine zip_notice ?_ fun rest2 hr2 => ?_
        · exact hr
        cases hli : libraryOfS s' with
        | error st =>
          simp only [hli] at hr2 ⊢
          exact zip_call (.stop st) trivial hr2 fun _ _ _ hc => hc
        | ok i' =>
          simp only [hli] at hr2 ⊢
          by_cases hl' : ListedS i' b.entry.decl.module w
          · simp only [eq_true hl', ↓reduceIte] at hr2 ⊢
            exact zip_withTarget T h lim b w s' i' r.commit _ (some r) rest2 code hr2
          · simp only [eq_false hl', ↓reduceIte] at hr2 ⊢
            exact zip_call (.stop _) trivial hr2 fun _ _ _ hc => hc

theorem zip_refreshed (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base) (s : FvdepCore.Oracle.Snap)
    (i : FvdepCore.Index.IndexFile) (evs : Evs) (code : UInt32)
    (hr : RefreshedS T h lim a b s i evs code) :
    Zip (fun T' evs code => RefreshedS T' h lim a b s i evs code) T evs code := by
  obtain ⟨evs₁, evs₂, res, rfl, h1, h2⟩ := hr
  exact
    zip_app (fun x hx => quiet_fev (FvdepAudit.Workflow.Fetch.Proof.refreshRun_ev h1 x hx))
      (zip_after T h lim a b s i res evs₂ code h2) fun _ post _ h' => ⟨evs₁, post, res, rfl, h1, h'⟩

theorem zip_pinned (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base)
    (sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap) (evs : Evs) (code : UInt32)
    (hr : PinnedS T h lim a b sr evs code) :
    Zip (fun T' evs code => PinnedS T' h lim a b sr evs code) T evs code := by
  unfold PinnedS at hr ⊢
  cases sr with
  | error x =>
    simp only at hr ⊢
    exact zip_call (.stop _) trivial hr fun _ _ _ hc => hc
  | ok s =>
    simp only at hr ⊢
    refine zip_notice ?_ fun rest hr2 => ?_
    · exact hr
    cases hli : libraryOfS s with
    | error st =>
      simp only [hli] at hr2 ⊢
      exact zip_call (.stop st) trivial hr2 fun _ _ _ hc => hc
    | ok i =>
      simp only [hli] at hr2 ⊢
      cases hto : a.to with
      | none =>
        simp only [hto] at hr2 ⊢
        exact zip_refreshed T h lim a b s i rest code hr2
      | some w =>
        simp only [hto] at hr2 ⊢
        by_cases hl : ListedS i b.entry.decl.module w
        · simp only [eq_true hl, ↓reduceIte] at hr2 ⊢
          exact zip_withTarget T h lim b w s i b.mf.library [] none rest code hr2
        · simp only [eq_false hl, ↓reduceIte] at hr2 ⊢
          exact zip_refreshed T h lim a b s i rest code hr2

theorem zip_dest (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base) (d : Except String FvdepCore.Admit.Dest)
    (evs : Evs) (code : UInt32) (hr : DestS T h lim a b d evs code) :
    Zip (fun T' evs code => DestS T' h lim a b d evs code) T evs code := by
  unfold DestS at hr ⊢
  cases d with
  | error why =>
    simp only at hr ⊢
    exact zip_call (.stop _) trivial hr fun _ _ _ hc => hc
  | ok dd =>
    simp only at hr ⊢
    cases ho : FvdepCore.Admit.Plan.overlap dd with
    | some x =>
      simp only [ho] at hr ⊢
      exact zip_call (.stop _) trivial hr fun _ _ _ hc => hc
    | none =>
      simp only [ho] at hr ⊢
      obtain ⟨sr, rest, rfl, hr⟩ := hr
      exact zip_ex (quiet_snapshot _) (zip_pinned T h lim a b sr rest code hr)

theorem zip_manifest (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (dir : String) (o : FileObs) (evs : Evs) (code : UInt32)
    (hr : ManifestS T h lim a dir o evs code) :
    Zip (fun T' evs code => ManifestS T' h lim a dir o evs code) T evs code := by
  unfold ManifestS at hr ⊢
  cases ht : manifestTextS dir o with
  | error st =>
    simp only [ht] at hr ⊢
    exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
  | ok text =>
    simp only [ht] at hr ⊢
    obtain ⟨pr, rest, rfl, hr⟩ := hr
    refine zip_ex (quiet_parse _) ?_
    cases hm : manifestOfS dir pr with
    | error st =>
      simp only [hm] at hr ⊢
      exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
    | ok mf =>
      simp only [hm] at hr ⊢
      cases hf : mf.modules.find? fun e => decide (e.decl.module = a.id) with
      | none =>
        simp only [hf] at hr ⊢
        exact zip_call (.stop _) trivial hr fun _ _ _ hc => hc
      | some e =>
        simp only [hf] at hr ⊢
        obtain ⟨lo, rest2, rfl, hr⟩ := hr
        refine zip_ex (quiet_file _) ?_
        cases hl : lockOfS dir lo with
        | error st =>
          simp only [hl] at hr ⊢
          exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
        | ok lock =>
          simp only [hl] at hr ⊢
          obtain ⟨d, rest3, rfl, hr⟩ := hr
          exact
            zip_asked (quiet_wf _ _ fun _ h => by cases h)
              (zip_dest T h lim a ⟨dir, mf, lock, e⟩ d rest3 code hr)

theorem zip_run (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs) (code : UInt32)
    (hr : UpgradeRunWith T h lim a evs code) :
    Zip (fun T' evs code => UpgradeRunWith T' h lim a evs code) T evs code := by
  unfold UpgradeRunWith at hr ⊢
  obtain ⟨seen, rest, rfl, hr⟩ := hr
  refine zip_ex (quiet_project _) ?_
  cases hd : projectS (selectProject seen) with
  | error st =>
    simp only [hd] at hr ⊢
    exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
  | ok dir =>
    simp only [hd] at hr ⊢
    obtain ⟨g, rest2, rfl, hr⟩ := hr
    refine zip_asked (quiet_guard dir _) ?_
    cases hg : guardStopS dir g with
    | some st =>
      simp only [hg] at hr ⊢
      exact zip_call (.stop st) trivial hr fun _ _ _ hc => hc
    | none =>
      simp only [hg] at hr ⊢
      obtain ⟨o, rest3, rfl, hr⟩ := hr
      exact zip_ex (quiet_file _) (zip_manifest T h lim a dir o rest3 code hr)

/-! ## The ends of a complete run -/

theorem replaced_quiet : ∀ {evs : Evs}, (∀ x ∈ evs, Quiet x) → replacedS evs = []
  | [], _ => rfl
  | (e, r) :: evs, hq => by
    have ih := replaced_quiet fun y hy => hq y (List.mem_cons_of_mem _ hy)
    have hx : ∀ f b, e ≠ .replace f b := (hq (e, r) (List.mem_cons_self ..)).2
    unfold replacedS at ih ⊢
    cases e with
    | replace f b => exact absurd rfl (hx f b)
    | _ => simpa [List.filterMap_cons] using ih

theorem replacedS_append (a b : Evs) : replacedS (a ++ b) = replacedS a ++ replacedS b := by
  simp [replacedS, List.filterMap_append]

/-- U2: the replaces' events — the `j`-th = the replace of the `j`-th decided file with its decided
bytes, after the acknowledged replaces of the files before it. -/
theorem replaces_at :
    ∀ (fs : List (ProjectFile × ByteArray)) (acked : List ProjectFile) (e : Evs) (k : Outcome),
      ReplacesS fs acked e k →
        ∀ (A : Evs) (x : FvdepCore.Eff × FvdepCore.Response) (B : Evs),
          e = A ++ x :: B →
            ∃ f b,
              fs[A.length]? = some (f, b) ∧
                x.1 = .replace f b ∧
                A = (fs.take A.length).map fun y => (.replace y.1 y.2, .replace (.ok ()))
  | [], acked, e, k, hr => by
    intro A x B he
    obtain ⟨rfl, -⟩ := hr
    cases A <;> simp at he
  | (f, b) :: fs, acked, e, k, hr => by
    obtain ⟨res, rest, rfl, hr⟩ := hr
    intro A x B he
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨f, b, rfl, rfl, rfl⟩
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      cases res with
      | ok u =>
        cases u
        obtain ⟨f', b', h1, h2, h3⟩ := replaces_at fs (acked ++ [f]) rest k hr A x B he
        refine ⟨f', b', by simpa using h1, h2, ?_⟩
        rw [List.length_cons, List.take_succ_cons, List.map_cons]
        exact congrArg (List.cons _) h3
      | error err =>
        obtain ⟨rfl, -⟩ := hr
        cases A <;> simp at he

/-- U2: the replaced files = a prefix of the decided files. -/
theorem replaces_replaced :
    ∀ (fs : List (ProjectFile × ByteArray)) (acked : List ProjectFile) (e : Evs) (k : Outcome),
      ReplacesS fs acked e k → ∃ n, replacedS e = (fs.map (·.1)).take n
  | [], acked, e, k, hr => by
    obtain ⟨rfl, -⟩ := hr
    exact ⟨0, rfl⟩
  | (f, b) :: fs, acked, e, k, hr => by
    obtain ⟨res, rest, rfl, hr⟩ := hr
    cases res with
    | ok u =>
      obtain ⟨n, hn⟩ := replaces_replaced fs (acked ++ [f]) rest k hr
      exact ⟨n + 1, congrArg (List.cons f) hn⟩
    | error err =>
      obtain ⟨rfl, -⟩ := hr
      exact ⟨1, rfl⟩

theorem files_mem {fs : List (ProjectFile × ByteArray)}
    (hf : fs.map (·.1) = [.lock] ∨ fs.map (·.1) = [.lock, .manifest]) {j : Nat} {f : ProjectFile}
    {b : ByteArray} (hj : fs[j]? = some (f, b)) : f = .lock ∨ f = .manifest := by
  have hm : f ∈ fs.map (·.1) := List.mem_map.mpr ⟨(f, b), List.mem_iff_getElem?.mpr ⟨j, hj⟩, rfl⟩
  rcases hf with hf | hf <;> rw [hf] at hm <;> simp at hm <;> simp [hm]

theorem files_prefix {fs : List (ProjectFile × ByteArray)}
    (hf : fs.map (·.1) = [.lock] ∨ fs.map (·.1) = [.lock, .manifest]) (n : Nat) :
    (fs.map (·.1)).take n <+: [.lock, .manifest] := by
  rcases hf with hf | hf <;> rw [hf]
  · exact (List.take_prefix n _).trans ⟨[.manifest], rfl⟩
  · exact List.take_prefix n _

theorem stopped_ev (json : Bool) (st : Stop) (evs : Evs)
    (hs : FvdepAudit.Workflow.Upgrade.Spec.Stopped json st evs) : ∀ x ∈ evs, Quiet x := by
  intro x hx
  unfold FvdepAudit.Workflow.Upgrade.Spec.Stopped at hs
  cases json with
  | true =>
    simp only [↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact quiet_err _ _
    · exact quiet_bytes _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact quiet_err _ _

theorem clockStopped_ev (json : Bool) (errs : List Stop) (evs : Evs)
    (hs : FvdepAudit.Workflow.Upgrade.Spec.ClockStopped json errs evs) : ∀ x ∈ evs, Quiet x := by
  intro x hx
  unfold FvdepAudit.Workflow.Upgrade.Spec.ClockStopped at hs
  cases json with
  | true =>
    simp only [↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact quiet_err _ _
    · exact quiet_bytes _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact quiet_err _ _

theorem finished_ev (json : Bool) (r : Report) (k : Outcome) (moved : Option (Commit × Commit))
    (done : String) (evs : Evs) (code : UInt32)
    (hf : FvdepAudit.Workflow.Upgrade.Spec.Finished json r k moved done evs code) :
    ∀ x ∈ evs, Quiet x := by
  intro x hx
  unfold FvdepAudit.Workflow.Upgrade.Spec.Finished at hf
  simp only at hf
  cases json with
  | true =>
    simp only [↓reduceIte] at hf
    obtain ⟨rfl, _⟩ := hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl
    · split at hx
      · cases hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact quiet_err _ _
    · exact quiet_bytes _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨rfl, _⟩ := hf
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact quiet_out _ _
    · split at hx
      · cases hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact quiet_err _ _

/-- A complete run's end, read for its events: each fit; the replaced files a prefix of the lock,
then the manifest; each replace = the next decided file's, after the acknowledged ones. -/
theorem tail_shape (json : Bool) (c : Call) (hf : c.Files) (evs : Evs) (code : UInt32)
    (hc : c.Holds (runTails json) evs code) :
    (∀ x ∈ evs, UEv x) ∧
      replacedS evs <+: [.lock, .manifest] ∧
      ∀ A x B,
        evs = A ++ x :: B →
          (∃ f b, x.1 = .replace f b) → ∃ code', c.Holds (decTails x.1) A code' := by
  have quiet :
    (∀ x ∈ evs, Quiet x) →
      (∀ x ∈ evs, UEv x) ∧
        replacedS evs <+: [.lock, .manifest] ∧
        ∀ A x B,
          evs = A ++ x :: B →
            (∃ f b, x.1 = .replace f b) → ∃ code', c.Holds (decTails x.1) A code' := by
    intro hq
    refine ⟨fun x hx => (hq x hx).1, ?_, fun A x B he ⟨f, b, hx⟩ => ?_⟩
    · rw [replaced_quiet hq]
      exact List.nil_prefix
    · exact
        absurd hx
          ((hq x
                (by
                  rw [he]; simp)).2
            f b)
  cases c with
  | stop st => exact quiet (stopped_ev json st evs hc.1)
  | clock errs => exact quiet (clockStopped_ev json errs evs hc.1)
  | fin r k moved done => exact quiet (finished_ev json r k moved done evs code hc)
  | replace r moved done fs =>
    obtain ⟨e₁, e₂, k, rfl, h1, h2⟩ := hc
    have hq2 := finished_ev json r k moved done e₂ code h2
    have hfs : fs.map (·.1) = [.lock] ∨ fs.map (·.1) = [.lock, .manifest] := hf
    refine ⟨fun x hx => ?_, ?_, fun A x B he hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
        obtain ⟨f, b, hj, he, -⟩ := replaces_at fs [] _ k h1 A x B rfl
        refine ⟨?_, fun s hs => ?_⟩
        · rw [he]
          rcases files_mem hfs hj with rfl | rfl
          · exact .inr (.inr (.inl ⟨b, rfl⟩))
          · exact .inr (.inr (.inr ⟨b, rfl⟩))
        · rw [he] at hs
          rcases hs with hs | hs <;> cases hs
      · exact (hq2 x hx).1
    · obtain ⟨n, hn⟩ := replaces_replaced fs [] e₁ k h1
      rw [replacedS_append, replaced_quiet hq2, List.append_nil, hn]
      exact files_prefix hfs n
    · obtain ⟨f, b, hxr⟩ := hx
      rcases List.append_eq_append_iff.mp he with ⟨a', -, h⟩ | ⟨c', rfl, h⟩
      · exact
          absurd hxr
            ((hq2 x
                  (by
                    rw [h]; simp)).2
              f b)
      · cases c' with
        | nil =>
          simp only [List.nil_append] at h
          exact
            absurd hxr
              ((hq2 x
                    (by
                      rw [← h]; simp)).2
                f b)
        | cons y c'' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨f', b', hj, he', hA⟩ := replaces_at fs [] _ k h1 A x c'' rfl
          exact ⟨0, A.length, f', b', hj, he', hA⟩

/-- A complete run written apart, read for its events: each fit; the replaced files a prefix of the
lock, then the manifest; each replace placed + filled as `Decided` says. -/
theorem run_shape (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (evs : Evs) (code : UInt32) (hr : UpgradeRun h lim a evs code) :
    (∀ x ∈ evs, UEv x) ∧
      replacedS evs <+: [.lock, .manifest] ∧
      ∀ A x B, evs = A ++ x :: B → (∃ f b, x.1 = .replace f b) → Decided h lim a A x.1 := by
  obtain ⟨pre, post, c, rfl, hq, hf, hc, hk⟩ := zip_run (runTails a.json) h lim a evs code hr
  obtain ⟨hev, hrep, hdec⟩ := tail_shape a.json c hf post code hc
  refine ⟨fun x hx => ?_, ?_, fun A x B he hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact (hq x hx).1
    · exact hev x hx
  · rw [replacedS_append, replaced_quiet hq, List.nil_append]
    exact hrep
  · obtain ⟨f, b, hxr⟩ := hx
    rcases List.append_eq_append_iff.mp he with ⟨a', rfl, h⟩ | ⟨c', hpre, h⟩
    · obtain ⟨code', hd⟩ := hdec a' x B h ⟨f, b, hxr⟩
      exact ⟨code', hk (decTails x.1) a' code' hd⟩
    · cases c' with
      | nil =>
        simp only [List.nil_append] at h
        simp only [List.append_nil] at hpre
        subst hpre
        obtain ⟨code', hd⟩ := hdec [] x B h.symm ⟨f, b, hxr⟩
        exact ⟨code', by simpa using hk (decTails x.1) [] code' hd⟩
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact
          absurd hxr
            ((hq x
                  (by
                    rw [hpre]; simp)).2
              f b)

theorem upgrade_covered (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs r) :
    ∃ rest code, UpgradeRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact upgrade_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (upgrade_exact h lim a evs code).mp hr⟩

/-! ## The claims -/

/-- U11 U4 `upgradeWriteSet`: every effect of every run of `fvdep upgrade`, completed or
interrupted, is one `UpgradeAllowed` names (`check`'s, F2's, the writer lock's guard, a `replace` of
`fvdep.lock` or `fvdep.toml`); the files it replaces, in order = a prefix of `fvdep.lock`, then
`fvdep.toml`. -/
theorem upgrade_write_set (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs r →
      (∀ x ∈ evs, UpgradeAllowed x.1) ∧ replacedS evs <+: [.lock, .manifest] := by
  intro hr
  obtain ⟨rest, code, hl⟩ := upgrade_covered h lim a evs r hr
  obtain ⟨hev, hrep, -⟩ := run_shape h lim a _ code hl
  refine ⟨fun x hx => (hev x (List.mem_append_left _ hx)).1, ?_⟩
  rw [replacedS_append] at hrep
  exact (List.prefix_append _ _).trans hrep

/-- U11 U1 + U2 `upgradeNoWriteBeforeDecision`: in every run of `fvdep upgrade`, completed or
interrupted, a `replace` comes after the guard held, the target, M′'s chain, every module, the
clock, P9's commit + the decided bytes, after the acknowledged replaces of the files before it, with
its file's decided bytes (`Decided`) ⇒ a refusal or an earlier stop replaces nothing. -/
theorem upgrade_no_write_before_decision (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs r →
      ∀ pre x post,
        evs = pre ++ x :: post → ∀ f b, x.1 = .replace f b → Decided h lim a pre x.1 := by
  intro hr pre x post he f b hx
  obtain ⟨rest, code, hl⟩ := upgrade_covered h lim a evs r hr
  exact
    (run_shape h lim a _ code hl).2.2 pre x (post ++ rest)
      (by
        rw [he]; simp)
      ⟨f, b, hx⟩

/-- Interface §1's line rule for `fvdep upgrade`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line; `--json`'s envelope
(`outBytes`) = J's canonical text + LF, outside this premise. -/
theorem upgrade_lines (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := upgrade_covered h lim a evs r hr
  obtain ⟨ms, rfl⟩ := ((run_shape h lim a _ code hl).1 x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Workflow.Upgrade.Proof
