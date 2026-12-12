import FvdepAudit.Workflow.Check.Proof.Claims

/-! The check plan's trace claims (contract `docs/contracts/U8-workflow.md` C2, C3, O1) through one
monitor over the plan: each effect it may issue, given what the run has seen so far, is allowed (a
read, discovery, a step, a view, an export, the kernels, the clock or an output — escaped lines or
`--json`'s envelope bytes; no project write), a later effect of entry `i` (its view, export,
phases, kernels) only after `i`'s barrier answered accepted, the one capture issued once (each
barrier's + phases request's files = its entry's exact projection of the capture: `Lineage.lean`,
over `CheckRun`). -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec
open FvdepCore.Oracle (Cause Snap)
open FvdepCore.Project (Choice FileObs selectProject)

/-! ## The monitor -/

/-- What the run has seen: the capture issued, its answer's files, the entries whose barrier
answered accepted. -/
structure Mon where
  seen : Bool
  cap : Option (List (String × ByteArray))
  ok : Nat → Prop

def capOf (e : FvdepCore.Eff) (r : FvdepCore.Response) (c : Option (List (String × ByteArray))) :
    Option (List (String × ByteArray)) :=
  match e, r with
  | .workflow (.capture _ _), .workflow (.capture (.ok fs)) => some fs
  | _, _ => c

def isCapture : FvdepCore.Eff → Bool
  | .workflow (.capture _ _) => true
  | _ => false

def Mon.next (h : ByteArray → String) (m : Mon) (e : FvdepCore.Eff) (r : FvdepCore.Response) :
    Mon := ⟨m.seen || isCapture e, capOf e r m.cap, fun j => m.ok j ∨ BarrierOk h (e, r) j⟩

/-- An effect allowed in state `m`. -/
def Good (m : Mon) (e : FvdepCore.Eff) : Prop :=
  Allowed e ∧
    (∀ s, e = .out s ∨ e = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms) ∧
    (∀ i, EntryLater i e → m.ok i) ∧
    (∀ d ms, e = .workflow (.capture d ms) → m.seen = false) ∧
    (∀ i rb fs, e = .workflow (.barrier i rb fs) → ∃ cs, m.cap = some cs ∧ ∀ y ∈ fs, y ∈ cs) ∧
    ∀ i q,
      e = .workflow (.phases i q) →
        ∃ cs, m.cap = some cs ∧ (∀ y ∈ q.impl, y ∈ cs) ∧ ∃ p x, q.proof = p ++ x ∧ ∀ y ∈ p, y ∈ cs

/-- Every effect the plan may issue is good in the state its run reached; the value `V`. -/
def MonV {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) : Mon → Plan α → Prop
  | m, .pure a => V m a
  | m, .step e k => Good m e ∧ ∀ r, FvdepCore.Fits e r → MonV h V (m.next h e r) (k r)

theorem monV_runs {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) :
    ∀ (p : Plan α) (m : Mon) (evs : Evs) (r : Option α),
      MonV h V m p →
        Plan.Runs p evs r →
        ∀ pre x post,
          evs = pre ++ x :: post → Good (pre.foldl (fun m y => m.next h y.1 y.2) m) x.1 := by
  intro p m evs r hp hr
  induction hr generalizing m with
  | done =>
    intro pre x post he; simp at he
  | stop =>
    intro pre x post he; simp at he
  | step e k resp evs r hf _ ih =>
    intro pre x post he
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, _⟩ := he
      exact hp.1
    | cons y pre =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact ih (m.next h e resp) (hp.2 resp hf) pre x post he

/-- A completed run's value holds `V` in the state the run reached. -/
theorem monV_value {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) :
    ∀ (p : Plan α) (m : Mon) (evs : Evs) (a : α),
      MonV h V m p →
        Plan.Runs p evs (some a) → V (evs.foldl (fun m y => m.next h y.1 y.2) m) a := by
  intro p m evs a hp hr
  generalize hs : some a = r at hr
  induction hr generalizing m with
  | done b =>
    cases hs
    exact hp
  | stop => cases hs
  | step e k resp evs r hf _ ih => exact ih (m.next h e resp) (hp.2 resp hf) hs

theorem monV_bind {α β : Type} (h : ByteArray → String) (V : Mon → α → Prop) (W : Mon → β → Prop)
    (p : Plan α) (f : α → Plan β) (m : Mon) (hp : MonV h V m p)
    (hf : ∀ m' a, V m' a → MonV h W m' (f a)) : MonV h W m (p.bind f) := by
  induction p generalizing m with
  | pure a => exact hf m a hp
  | step e k ih => exact ⟨hp.1, fun r hr => ih r _ (hp.2 r hr)⟩

theorem fold_ok (h : ByteArray → String) (pre : Evs) (m : Mon) (i : Nat) :
    (pre.foldl (fun m y => m.next h y.1 y.2) m).ok i → m.ok i ∨ ∃ y ∈ pre, BarrierOk h y i := by
  induction pre generalizing m with
  | nil => exact .inl
  | cons y pre ih =>
    intro hk
    rcases ih _ hk with hm | ⟨z, hz, hb⟩
    · rcases hm with hm | hb
      · exact .inl hm
      · exact .inr ⟨y, List.mem_cons_self .., hb⟩
    · exact .inr ⟨z, List.mem_cons_of_mem _ hz, hb⟩

theorem fold_cap (h : ByteArray → String) (pre : Evs) (m : Mon) (cs : List (String × ByteArray)) :
    (pre.foldl (fun m y => m.next h y.1 y.2) m).cap = some cs →
      m.cap = some cs ∨
        ∃ d ms,
          (FvdepCore.Eff.workflow (.capture d ms),
              FvdepCore.Response.workflow (.capture (.ok cs))) ∈
            pre := by
  induction pre generalizing m with
  | nil => exact .inl
  | cons y pre ih =>
    intro hk
    rcases ih _ hk with hm | ⟨d, ms, hy⟩
    · obtain ⟨e, r⟩ := y
      simp only [Mon.next, capOf] at hm
      split at hm
      · rename_i d ms fs
        cases hm
        exact .inr ⟨d, ms, List.mem_cons_self ..⟩
      · exact .inl hm
    · exact .inr ⟨d, ms, List.mem_cons_of_mem _ hy⟩

theorem fold_seen (h : ByteArray → String) (pre : Evs) (m : Mon) :
    (pre.foldl (fun m y => m.next h y.1 y.2) m).seen = false →
      m.seen = false ∧ ∀ y ∈ pre, isCapture y.1 = false := by
  induction pre generalizing m with
  | nil =>
    intro hk; exact ⟨hk, fun _ hy => by cases hy⟩
  | cons y pre ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih _ hk
    simp only [Mon.next, Bool.or_eq_false_iff] at h1
    refine ⟨h1.1, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h1.2
    · exact h2 z hz

/-! ## Good steps -/

theorem next_cap (h : ByteArray → String) (m : Mon) (e : FvdepCore.Eff) (r : FvdepCore.Response)
    (he : isCapture e = false) : (m.next h e r).cap = m.cap := by
  unfold Mon.next capOf
  split
  · simp [isCapture] at he
  · rfl

theorem next_seen (h : ByteArray → String) (m : Mon) (e : FvdepCore.Eff) (r : FvdepCore.Response)
    (he : isCapture e = false) : (m.next h e r).seen = m.seen := by simp [Mon.next, he]

theorem next_ok (h : ByteArray → String) (m : Mon) (e : FvdepCore.Eff) (r : FvdepCore.Response)
    (i : Nat) (hi : m.ok i) : (m.next h e r).ok i := .inl hi

/-- A top-level observation (`project`, `file`, `parse`, `snapshot`): good in every state. -/
theorem good_top (m : Mon) (e : FvdepCore.Eff)
    (he :
      (∃ x, e = .project x) ∨
        (∃ d n c, e = .file d n c) ∨ (∃ t, e = .parse t) ∨ ∃ p l, e = .snapshot p l) :
    Good m e := by
  rcases he with ⟨x, rfl⟩ | ⟨d, n, c, rfl⟩ | ⟨t, rfl⟩ | ⟨p, l, rfl⟩ <;>
    refine ⟨by simp [Allowed], ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [EntryLater]

/-- An output of escaped lines: good in every state. -/
theorem good_lines (m : Mon) (ms : List String) (err : Bool) :
    Good m
      (if err then .err (FvdepCore.Index.Command.lines ms)
      else .out (FvdepCore.Index.Command.lines ms)) := by
  cases err <;> refine ⟨by simp [Allowed], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [EntryLater]
  all_goals exact ⟨ms, rfl⟩

/-- A workflow effect other than the capture, a barrier, the guard, the phases or a later
effect. -/
theorem good_wf (m : Mon) (w : Workflow.Eff) (hc : ∀ d ms, w ≠ .capture d ms)
    (hb : ∀ i rb fs, w ≠ .barrier i rb fs) (hg : ∀ d, w ≠ .guard d)
    (hl : ∀ i, ¬EntryLater i (.workflow w)) : Good m (.workflow w) := by
  refine
    ⟨.inr (.inr (.inr (.inr (.inl ⟨w, rfl, hg⟩)))), by simp, fun i hi => absurd hi (hl i),
      fun d ms he => absurd (FvdepCore.Eff.workflow.inj he) (hc d ms), fun i rb fs he =>
      absurd (FvdepCore.Eff.workflow.inj he) (hb i rb fs), fun i q he => ?_⟩
  exact absurd (.inr (.inr (.inl ⟨q, he⟩))) (hl i)

theorem monV_pure {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon) (a : α) :
    MonV h V m (.pure a) ↔ V m a := Iff.rfl

theorem monV_step {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon)
    (e : FvdepCore.Eff) (k : FvdepCore.Response → Plan α) :
    MonV h V m (.step e k) ↔ Good m e ∧ ∀ r, FvdepCore.Fits e r → MonV h V (m.next h e r) (k r) :=
  Iff.rfl

/-- A workflow `ask`: its effect good, every fitting answer's continuation. -/
theorem monV_ask {α β : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon)
    (e : Workflow.Eff) (proj : Workflow.Response → Option β) (inj : β → Workflow.Response)
    (hfit : ∀ r, Workflow.Fits e r ↔ ∃ x, r = inj x) (hproj : ∀ x, proj (inj x) = some x)
    (other : Plan α) (k : β → Plan α) (hg : Good m (.workflow e))
    (hk : ∀ x, MonV h V (m.next h (.workflow e) (.workflow (inj x))) (k x)) :
    MonV h V m (ask e proj other k) := by
  refine ⟨hg, fun r hr => ?_⟩
  obtain ⟨r', rfl, hr'⟩ := (fits_workflow e r).mp hr
  obtain ⟨x, rfl⟩ := (hfit r').mp hr'
  simp only [hproj]
  exact hk x

/-- A top-level effect answered by `C`: its effect good, every fitting answer's continuation. -/
theorem monV_top {α β : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon)
    (e : FvdepCore.Eff) (C : β → FvdepCore.Response) (hC : ∀ r, FvdepCore.Fits e r ↔ ∃ x, r = C x)
    (k : FvdepCore.Response → Plan α) (hg : Good m e)
    (hk : ∀ x, MonV h V (m.next h e (C x)) (k (C x))) : MonV h V m (.step e k) := by
  refine ⟨hg, fun r hr => ?_⟩
  obtain ⟨x, rfl⟩ := (hC r).mp hr
  exact hk x

/-- An output write of escaped lines, then `p`. -/
theorem monV_out {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon)
    (ms : List String) (err : Bool) (p : Plan α)
    (hp : ∀ r, MonV h V (m.next h (if err then .err (FvdepCore.Index.Command.lines ms)
      else .out (FvdepCore.Index.Command.lines ms)) r) p) :
    MonV h V m (.step (if err then .err (FvdepCore.Index.Command.lines ms)
      else .out (FvdepCore.Index.Command.lines ms)) fun _ => p) :=
  ⟨good_lines m ms err, fun r _ => hp r⟩

theorem monV_err {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon)
    (ms : List String) (p : Plan α)
    (hp : ∀ r, MonV h V (m.next h (.err (FvdepCore.Index.Command.lines ms)) r) p) :
    MonV h V m (.step (.err (FvdepCore.Index.Command.lines ms)) fun _ => p) :=
  ⟨good_lines m ms true, fun r _ => hp r⟩

theorem monV_outL {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon)
    (ms : List String) (p : Plan α)
    (hp : ∀ r, MonV h V (m.next h (.out (FvdepCore.Index.Command.lines ms)) r) p) :
    MonV h V m (.step (.out (FvdepCore.Index.Command.lines ms)) fun _ => p) :=
  ⟨good_lines m ms false, fun r _ => hp r⟩

/-- `--json`'s envelope write: good in every state (J text, outside the line rule's premise). -/
theorem good_bytes (m : Mon) (b : ByteArray) : Good m (.outBytes b) := by
  refine ⟨by simp [Allowed], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [EntryLater]

theorem monV_bytes {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (m : Mon)
    (b : ByteArray) (p : Plan α) (hp : ∀ r, MonV h V (m.next h (.outBytes b) r) p) :
    MonV h V m (.step (.outBytes b) fun _ => p) :=
  ⟨good_bytes m b, fun r _ => hp r⟩

/-! ## The preflight -/

/-- The preflight's value: a context holding a proof entry carries the capture's answer. -/
def Vpre (m : Mon) (r : Except Stop Ctx) : Prop :=
  ∀ c, r = .ok c → c.entries.any isProof = true → m.cap = some c.files ∧ m.seen = true

theorem mon_pstop (h : ByteArray → String) (m : Mon) (st : Stop) : MonV h Vpre m (pstop st) :=
  fun _ he => by cases he

theorem notLater_wf (w : Workflow.Eff)
    (hw : ∀ i, (∀ t rs, w ≠ .view i t rs) ∧ (∀ v im rs, w ≠ .leanexport i v im rs) ∧
      (∀ q, w ≠ .phases i q) ∧ ∀ e2 d, w ≠ .kernels i e2 d) (i : Nat) :
    ¬EntryLater i (.workflow w) := by
  rintro (⟨t, rs, he⟩ | ⟨v, im, rs, he⟩ | ⟨q, he⟩ | ⟨e2, d, he⟩)
  · exact (hw i).1 t rs (FvdepCore.Eff.workflow.inj he)
  · exact (hw i).2.1 v im rs (FvdepCore.Eff.workflow.inj he)
  · exact (hw i).2.2.1 q (FvdepCore.Eff.workflow.inj he)
  · exact (hw i).2.2.2 e2 d (FvdepCore.Eff.workflow.inj he)

/-- A preflight workflow effect (W1's, T1's, the rows'): good. -/
theorem good_pre (m : Mon) (w : Workflow.Eff)
    (hw : (∃ d, w = .dest d) ∨ (∃ p, w = .tools p) ∨ ∃ t, w = .rows t) : Good m (.workflow w) := by
  refine good_wf m w ?_ ?_ ?_ (notLater_wf w ?_)
  · rcases hw with ⟨d, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ <;> intro _ _ he <;> cases he
  · rcases hw with ⟨d, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ <;> intro _ _ _ he <;> cases he
  · rcases hw with ⟨d, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ <;> intro _ he <;> cases he
  · intro i
    rcases hw with ⟨d, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ <;>
      exact ⟨(fun _ _ he => by cases he), (fun _ _ _ he => by cases he), (fun _ he => by cases he),
        (fun _ _ he => by cases he)⟩

/-- U11 S1's store query: good in every state. -/
theorem good_store (m : Mon) : Good m (.workflow .store) :=
  good_wf m .store (fun _ _ he => by cases he) (fun _ _ _ he => by cases he)
    (fun _ he => by cases he)
    (notLater_wf .store fun _ =>
      ⟨(fun _ _ he => by cases he), (fun _ _ _ he => by cases he), (fun _ he => by cases he),
        (fun _ _ he => by cases he)⟩)

theorem mon_onTools (h : ByteArray → String) (c : Ctx) (t : Except Cause String) (m : Mon)
    (hc : m.cap = some c.files) (hs : m.seen = true) : MonV h Vpre m (onTools c t) := by
  cases t with
  | error k => exact mon_pstop h m _
  | ok fp =>
    refine monV_ask h Vpre m _ _ _ (fit_rows _) (fun _ => rfl) _ _
      (good_pre m _ (.inr (.inr ⟨_, rfl⟩)))
      fun rw => ?_
    cases rw with
    | error why => exact mon_pstop h _ _
    | ok rows =>
      intro c' he _
      cases he
      rw [next_cap _ _ _ _ (by rfl), next_seen _ _ _ _ (by rfl)]
      exact ⟨hc, hs⟩

theorem mon_captureStage (h : ByteArray → String) (c : Ctx) (m : Mon) (hs : m.seen = false) :
    MonV h Vpre m (captureStage c) := by
  unfold captureStage
  split
  · refine monV_ask h Vpre m _ _ _ (fit_capture _ _) (fun _ => rfl) _ _ ?_ fun fs => ?_
    · refine ⟨.inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ he => by cases he⟩)))), by simp,
        fun i hi => ?_, fun _ _ _ => hs, (fun _ _ _ he => by cases he),
        (fun _ _ he => by cases he)⟩
      exact absurd hi (notLater_wf _ (fun _ => ⟨(fun _ _ he => by cases he),
        (fun _ _ _ he => by cases he), (fun _ he => by cases he), (fun _ _ he => by cases he)⟩) i)
    · cases fs with
      | error d => exact mon_pstop h _ _
      | ok files =>
        simp only [onCapture]
        refine monV_ask h Vpre _ _ _ _ (fit_tools _) (fun _ => rfl) _ _
          (good_pre _ _ (.inr (.inl ⟨_, rfl⟩))) fun t => ?_
        refine mon_onTools h _ t _ ?_ ?_
        · rw [next_cap _ _ _ _ (by rfl)]
          rfl
        · rw [next_seen _ _ _ _ (by rfl)]
          simp [Mon.next, isCapture]
  · rename_i hn
    split
    · intro c' he hp
      cases he
      exact absurd hp hn
    · refine monV_ask h Vpre m _ _ _ (fit_tools _) (fun _ => rfl) _ _
        (good_pre m _ (.inr (.inl ⟨_, rfl⟩))) fun t => ?_
      cases t with
      | error k => exact mon_pstop h _ _
      | ok fp =>
        intro c' he hp
        cases he
        exact absurd hp hn

theorem mon_onLake (h : ByteArray → String) (c : Ctx) (o : FileObs) (m : Mon)
    (hs : m.seen = false) : MonV h Vpre m (onLake captureStage c (.file o)) := by
  simp only [onLake]
  cases lakeLine (toString c.mf.library) o with
  | some l =>
    refine monV_err h Vpre m [l] _ fun r => mon_captureStage h c _ ?_
    rw [next_seen _ _ _ _ (by rfl)]
    exact hs
  | none => exact mon_captureStage h c m hs

theorem mon_lakeStep (h : ByteArray → String) (c : Ctx) (m : Mon) (hs : m.seen = false) :
    MonV h Vpre m (lakeStep captureStage c) := by
  unfold lakeStep
  refine monV_top h Vpre m _ _ (fits_file _ _ _) _ (good_top m _ (.inr (.inl ⟨_, _, _, rfl⟩)))
    fun o => mon_onLake h _ o _ ?_
  rw [next_seen _ _ _ _ (by rfl)]
  exact hs

theorem mon_onRecord (h : ByteArray → String) (c : Ctx) (id : Workflow.StoreId) (o : FileObs)
    (m : Mon) (hs : m.seen = false) : MonV h Vpre m (onRecord captureStage c id (.file o)) := by
  simp only [onRecord]
  cases FvdepCore.Lifecycle.readRecord id.key o with
  | damaged why => exact mon_pstop h m _
  | absent => exact mon_lakeStep h c m hs
  | valid rec => exact mon_lakeStep h _ m hs

theorem mon_served (h : ByteArray → String) (g : Got) (s : Snap) (m : Mon) (hs : m.seen = false) :
    MonV h Vpre m (served captureStage g s) := by
  unfold served
  cases libraryOf s with
  | error st => exact mon_pstop h m st
  | ok i =>
    refine monV_ask h Vpre m _ _ _ fit_store (fun _ => rfl) _ _ (good_store m) fun sid => ?_
    cases sid with
    | error why => exact mon_pstop h _ _
    | ok id =>
      simp only [onStore]
      refine monV_top h Vpre _ _ _ (fits_file _ _ _) _ (good_top _ _ (.inr (.inl ⟨_, _, _, rfl⟩)))
        fun o => mon_onRecord h _ id o _ ?_
      rw [next_seen _ _ _ _ (by rfl), next_seen _ _ _ _ (by rfl)]
      exact hs

/-- The served stage after an output line, in any state the line's write reached. -/
theorem mon_served_after (h : ByteArray → String) (g : Got) (s : Snap) (m : Mon) (n : String)
    (hs : m.seen = false) (r : FvdepCore.Response) :
    MonV h Vpre (m.next h (.err (FvdepCore.Index.Command.lines [n])) r)
      (served captureStage g s) := by
  apply mon_served
  simp only [Mon.next, isCapture, Bool.or_false]
  exact hs

-- The snapshot's `Snap` + `served`'s matches make each `exact` against the split goal costly.
set_option maxHeartbeats 1000000 in
theorem mon_onSnapshot (h : ByteArray → String) (g : Got)
    (sr : Except FvdepCore.Library.Refusal Snap) (m : Mon) (hs : m.seen = false) :
    MonV h Vpre m (onSnapshot captureStage g (.snapshot sr)) := by
  cases sr with
  | error x => exact mon_pstop h m _
  | ok s =>
    show
      MonV h Vpre m
        (match s.notice with
        | some n =>
          Plan.step (.err (FvdepCore.Index.Command.lines [n])) fun _ => served captureStage g s
        | none => served captureStage g s)
    split
    · rename_i n _
      exact monV_err h Vpre m [n] _ (mon_served_after h g s m n hs)
    · exact mon_served h g s m hs

theorem mon_onDest (h : ByteArray → String) (lim : Limits) (g : Got)
    (d : Except String FvdepCore.Admit.Dest) (m : Mon) (hs : m.seen = false) :
    MonV h Vpre m (onDest captureStage lim g d) := by
  unfold onDest
  cases d with
  | error why => exact mon_pstop h m _
  | ok dd =>
    simp only
    cases FvdepCore.Admit.Plan.overlap dd with
    | some x => exact mon_pstop h m _
    | none =>
      refine monV_top h Vpre m _ _ (fits_snapshot _ _) _
        (good_top m _ (.inr (.inr (.inr ⟨_, _, rfl⟩)))) fun sr => mon_onSnapshot h g sr _ ?_
      rw [next_seen _ _ _ _ (by rfl)]
      exact hs

/-- C2 from the project directory on (shared with `lock`): the manifest, the lock, W1, the
snapshot, the capture stage. -/
theorem mon_fromDir (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String) (m : Mon)
    (hs1 : m.seen = false) : MonV h Vpre m (fromDir lim a dir) := by
  unfold fromDir fromDirWith
  refine monV_top h Vpre _ _ _ (fits_file _ _ _) _ (good_top _ _ (.inr (.inl ⟨_, _, _, rfl⟩)))
    fun o => ?_
  have hs2 := (next_seen h _ (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1)) (.file o)
    (by rfl)).trans hs1
  simp only [onManifest]
  cases manifestText dir o with
  | error st => exact mon_pstop h _ st
  | ok text =>
    refine monV_top h Vpre _ _ _ (fits_parse _) _ (good_top _ _ (.inr (.inr (.inl ⟨_, rfl⟩))))
      fun pr => ?_
    have hs3 := (next_seen h _ (.parse text) (.parse pr) (by rfl)).trans hs2
    simp only [onParse]
    cases manifestOf dir pr with
    | error st => exact mon_pstop h _ st
    | ok mf =>
      simp only
      cases requested mf a.ids with
      | error st => exact mon_pstop h _ st
      | ok es =>
        refine monV_top h Vpre _ _ _ (fits_file _ _ _) _
          (good_top _ _ (.inr (.inl ⟨_, _, _, rfl⟩))) fun lo => ?_
        have hs4 :=
          (next_seen h _ (.file dir "fvdep.lock" lockBytes) (.file lo) (by rfl)).trans hs3
        simp only [onLock]
        cases lockOf dir lo with
        | error st => exact mon_pstop h _ st
        | ok lock =>
          refine monV_ask h Vpre _ _ _ _ (fit_dest _) (fun _ => rfl) _ _
            (good_pre _ _ (.inl ⟨_, rfl⟩)) fun d => mon_onDest h lim _ d _ ?_
          exact (next_seen h _ _ _ (by rfl)).trans hs4

theorem mon_preflight (h : ByteArray → String) (lim : Limits) (a : Args) (m : Mon)
    (hs : m.seen = false) : MonV h Vpre m (preflight lim a) := by
  unfold preflight preflightWith
  refine monV_top h Vpre m _ _ (fits_project _) _ (good_top m _ (.inl ⟨_, rfl⟩)) fun seen => ?_
  have hs1 : (m.next h (.project a.project) (.project seen)).seen = false := by
    rw [next_seen _ _ _ _ (by rfl)]; exact hs
  simp only [onProject]
  cases projectDir (selectProject seen) with
  | error st => exact mon_pstop h _ st
  | ok dir => exact mon_fromDir h lim a dir _ hs1

/-! ## The entries -/

theorem mem_of_lookup {files : List (String × ByteArray)} {m : String} {b : ByteArray}
    (h : files.lookup m = some b) : (m, b) ∈ files := by
  induction files with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : m = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hk' : (m == k) = false := by simpa using hk
      simp only [List.lookup, hk'] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The entries' value: none required. -/
def Vany {α : Type} (_ : Mon) (_ : α) : Prop := True

theorem projS_sub (files : List (String × ByteArray)) :
    ∀ (ms : List String) (xs : List (String × ByteArray)),
      projS files ms = some xs → ∀ y ∈ xs, y ∈ files := by
  intro ms
  induction ms with
  | nil => intro xs hx; simp [projS] at hx; subst hx; intro y hy; cases hy
  | cons m ms ih =>
    intro xs hx y hy
    simp only [projS, List.mapM_cons, Option.bind_eq_bind] at hx
    cases hl : files.lookup m with
    | none => simp [hl] at hx
    | some b =>
      simp only [hl, Option.map_some, Option.bind_some] at hx
      cases hr : List.mapM (fun m => (files.lookup m).map fun b => (m, b)) ms with
      | none => simp [hr] at hx
      | some rest =>
        simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
        subst hx
        rcases List.mem_cons.mp hy with rfl | hy
        · exact mem_of_lookup hl
        · exact ih rest hr y hy

/-- A later effect of entry `i` other than its phases, once `i`'s barrier accepted: good. -/
theorem good_later (m : Mon) (i : Nat) (w : Workflow.Eff) (hok : m.ok i)
    (hw : EntryLater i (.workflow w)) (hp : ∀ j q, w ≠ .phases j q) : Good m (.workflow w) := by
  refine ⟨.inr (.inr (.inr (.inr (.inl ⟨w, rfl, fun d he => ?_⟩)))), by simp, fun j hj => ?_,
    fun d ms he => ?_, fun j rb fs he => ?_,
    fun j q he => absurd (FvdepCore.Eff.workflow.inj he) (hp j q)⟩
  · rcases hw with ⟨t, rs, he'⟩ | ⟨v, im, rs, he'⟩ | ⟨q, he'⟩ | ⟨e2, d', he'⟩ <;>
    (subst he; cases he')
  · rcases hw with ⟨t, rs, he⟩ | ⟨v, im, rs, he⟩ | ⟨q, he⟩ | ⟨e2, d, he⟩ <;>
    rcases hj with ⟨t', rs', he'⟩ | ⟨v', im', rs', he'⟩ | ⟨q', he'⟩ | ⟨e2', d', he'⟩ <;>
    (rw [he] at he'; cases he') <;> exact hok
  · rcases hw with ⟨t, rs, he'⟩ | ⟨v, im, rs, he'⟩ | ⟨q, he'⟩ | ⟨e2, d, he'⟩ <;>
    (rw [he'] at he; cases he)
  · rcases hw with ⟨t, rs, he'⟩ | ⟨v, im, rs, he'⟩ | ⟨q, he'⟩ | ⟨e2, d, he'⟩ <;>
    (rw [he'] at he; cases he)

theorem good_phases (m : Mon) (i : Nat) (q : PhaseReq) (hok : m.ok i)
    (cs : List (String × ByteArray)) (hcap : m.cap = some cs) (hi : ∀ y ∈ q.impl, y ∈ cs)
    (p x : List (String × ByteArray)) (hq : q.proof = p ++ x) (hp : ∀ y ∈ p, y ∈ cs) :
    Good m (.workflow (.phases i q)) := by
  refine ⟨.inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ he => by cases he⟩)))), by simp,
    fun j hj => ?_, (fun d ms he => by cases he), (fun j rb fs he => by cases he),
    fun j q' he => ?_⟩
  · rcases hj with ⟨t', rs', he'⟩ | ⟨v', im', rs', he'⟩ | ⟨q', he'⟩ | ⟨e2', d', he'⟩ <;> cases he'
    exact hok
  · cases he
    exact ⟨cs, hcap, hi, p, x, hq, hp⟩

theorem mon_onPhases (h : ByteArray → String) (j : Job) (pr : Except Cause PhaseOut) (m : Mon)
    (hok : m.ok j.i) : MonV h Vany m (onPhases h j pr) := by
  unfold onPhases
  cases pr with
  | error k => exact trivial
  | ok out =>
    simp only
    split
    · split
      · exact trivial
      · split
        · refine monV_ask h Vany m _ _ _ (fit_kernels _ _ _) (fun _ => rfl) _ _
            (good_later m j.i _ hok (.inr (.inr (.inr ⟨_, _, rfl⟩))) (fun _ _ he => by cases he))
            fun ks => ?_
          cases ks <;> exact trivial
        · exact trivial
    · exact trivial
    · exact trivial

theorem mon_resolved (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure implD proofD : String) (impl proof : List (String × ByteArray))
    (tr : Option FvdepCore.Lifecycle.Transport) (spec : Name) (abi : Option (Name × Name)) (m : Mon)
    (hcap : m.cap = some c.files) (hok : m.ok i) (hi : ∀ y ∈ impl, y ∈ c.files)
    (hp : ∀ y ∈ proof, y ∈ c.files) :
    MonV h Vany m (resolved h c i e s specClosure implD proofD impl proof tr spec abi) := by
  unfold resolved
  cases e.decl.impl with
  | none => exact trivial
  | some implC =>
    cases e.decl.proof with
    | none => exact trivial
    | some proofC =>
      cases e.decl.shape with
      | none => exact trivial
      | some shape =>
        simp only
        by_cases hc : shape = .abi ∧ abi = none
        · simp only [hc, and_self, ↓reduceIte]
          exact trivial
        · simp only [hc, ↓reduceIte]
          generalize trustedNames spec ((if shape = .abi then abi else none).map (·.2)) = tn
          by_cases h1 : FvdepCore.Oracle.nameOf implC ∈ tn
          · simp only [h1, ↓reduceIte]
            exact trivial
          · by_cases h2 : FvdepCore.Oracle.nameOf proofC ∈ tn
            · simp only [h1, h2, ↓reduceIte]
              exact trivial
            · simp only [h1, h2, ↓reduceIte]
              cases transported tr implC proofC spec
                  ((if shape = .abi then abi else none).map (·.2)) with
              | error st => exact trivial
              | ok pe =>
                obtain ⟨proofT, extra⟩ := pe
                refine monV_ask h Vany m _ _ _ (fit_phases _ _) (fun _ => rfl) _ _ ?_ fun pr => ?_
                · exact good_phases m i _ hok c.files hcap hi proof extra rfl hp
                · exact mon_onPhases h _ pr _ (next_ok h m _ _ i hok)

theorem mon_onEntryExport (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (tr : Option FvdepCore.Lifecycle.Transport)
    (mods : List Name) (ex : Except Cause ByteArray) (m : Mon) (hcap : m.cap = some c.files)
    (hok : m.ok i) (hi : ∀ y ∈ impl, y ∈ c.files) (hp : ∀ y ∈ proof, y ∈ c.files) :
    MonV h Vany m (onEntryExport h lim c i e s specClosure implD proofD impl proof tr mods ex) := by
  unfold onEntryExport
  cases ex with
  | error k => exact trivial
  | ok b3 =>
    simp only
    split
    · exact trivial
    · split
      · exact mon_resolved h c i e s _ _ _ impl proof tr _ _ m hcap hok hi hp
      · exact trivial
      · exact trivial

theorem mon_afterBarrier (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (tr : Option FvdepCore.Lifecycle.Transport)
    (mods : List Name) (m : Mon) (hcap : m.cap = some c.files) (hok : m.ok i)
    (hi : ∀ y ∈ impl, y ∈ c.files) (hp : ∀ y ∈ proof, y ∈ c.files) :
    MonV h Vany m (afterBarrier h lim c i e s specClosure implD proofD impl proof tr mods) := by
  unfold afterBarrier
  refine monV_ask h Vany m _ _ _ (fit_view _ _ _) (fun _ => rfl) _ _
    (good_later m i _ hok (.inl ⟨_, _, rfl⟩) (fun _ _ he => by cases he)) fun vw => ?_
  cases vw with
  | error k => exact trivial
  | ok view =>
    refine monV_ask h Vany _ _ _ _ (fit_leanexport _ _ _ _) (fun _ => rfl) _ _
      (good_later _ i _ (next_ok h m _ _ i hok) (.inr (.inl ⟨_, _, _, rfl⟩))
        (fun _ _ he => by cases he)) fun ex => ?_
    refine mon_onEntryExport h lim c i e s specClosure implD proofD impl proof tr mods ex _ ?_
      (next_ok h _ _ _ i (next_ok h m _ _ i hok)) hi hp
    rw [next_cap _ _ _ _ (by rfl), next_cap _ _ _ _ (by rfl)]
    exact hcap

/-- U11 T3 + T4: the transport stage's effects (the feed's read, one discovery) are good in every
state + keep the capture; its stop + continuation hold from any state with the same capture. -/
theorem mon_transportWith {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (c : Ctx)
    (i : Nat) (e : FvdepCore.Manifest.Entry) (s : String) (stop : Stop → Plan α)
    (k : Option FvdepCore.Lifecycle.Transport → Plan α) (m : Mon)
    (hs : ∀ m' st, m'.cap = m.cap → MonV h V m' (stop st))
    (hk : ∀ m' tr, m'.cap = m.cap → MonV h V m' (k tr)) :
    MonV h V m (transportWith c i e s stop k) := by
  unfold transportWith
  cases e.proofFor with
  | none => exact hk m none rfl
  | some u =>
    simp only
    cases FvdepCore.Lifecycle.originStop c.index c.mf.library e.decl.module u with
    | some st => exact hs m st rfl
    | none =>
      simp only
      refine monV_top h V m _ _ (fits_file _ _ _) _ (good_top m _ (.inr (.inl ⟨_, _, _, rfl⟩)))
        fun fo => ?_
      simp only
      cases FvdepCore.Lifecycle.descriptorOf c.index c.mf.library c.snap.tree e u fo with
      | error st => exact hs _ st (by rw [next_cap _ _ _ _ (by rfl)])
      | ok d =>
        simp only
        refine monV_ask h V _ _ _ _ (fit_closure _ _ _) (fun _ => rfl) _ _ ?_ fun cl => ?_
        · refine good_wf _ _ (fun _ _ he => by cases he) (fun _ _ _ he => by cases he)
            (fun _ he => by cases he) ?_
          exact notLater_wf _ fun _ => ⟨(fun _ _ he => by cases he), (fun _ _ _ he => by cases he),
            (fun _ he => by cases he), (fun _ _ he => by cases he)⟩
        · cases cl with
          | error why =>
            exact hs _ _ (by rw [next_cap _ _ _ _ (by rfl), next_cap _ _ _ _ (by rfl)])
          | ok srcs =>
            simp only
            cases FvdepCore.Lifecycle.selection c.mf.library
                (FvdepCore.Lifecycle.registryModules d.id (d.steps.map (·.1))) srcs with
            | error st =>
              exact hs _ st (by rw [next_cap _ _ _ _ (by rfl), next_cap _ _ _ _ (by rfl)])
            | ok lib =>
              exact hk _ _ (by rw [next_cap _ _ _ _ (by rfl), next_cap _ _ _ _ (by rfl)])

theorem mon_entryProof (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (m : Mon) (hcap : m.cap = some c.files) :
    MonV h Vany m (entryProof h lim c i e) := by
  unfold entryProof
  simp only
  split
  · split <;> exact trivial
  · refine mon_transportWith h Vany c i e _ _ _ m (fun _ _ _ => trivial) fun m tr hm => ?_
    replace hcap : m.cap = some c.files := hm.trans hcap
    refine monV_ask h Vany m _ _ _ (fit_closure _ _ _) (fun _ => rfl) _ _ ?_ fun cl => ?_
    · refine good_wf m _ (fun _ _ he => by cases he) (fun _ _ _ he => by cases he)
        (fun _ he => by cases he) ?_
      exact notLater_wf _ fun _ => ⟨(fun _ _ he => by cases he), (fun _ _ _ he => by cases he),
        (fun _ he => by cases he), (fun _ _ he => by cases he)⟩
    cases cl with
    | error why => exact trivial
    | ok srcs =>
      simp only
      split
      · exact trivial
      · split
        · rename_i impl proof hi hp
          have hsi := projS_sub c.files e.implModules impl hi
          have hsp := projS_sub c.files e.proofModules proof hp
          have hc1 :
              (m.next h
                    (.workflow
                      (.closure i c.snap.tree
                        [FvdepCore.Oracle.Command.dotted
                            (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version)]))
                    (.workflow (.closure (.ok srcs)))).cap =
                some c.files := by
            rw [next_cap _ _ _ _ (by rfl)]
            exact hcap
          refine monV_ask h Vany _ _ _ _ (fit_barrier _ _ _) (fun _ => rfl) _ _ ?_ fun bv => ?_
          · refine ⟨.inr (.inr (.inr (.inr (.inl ⟨_, rfl, fun _ he => by cases he⟩)))),
              by simp, fun j hj => ?_, (fun d ms he => by cases he), fun j rb fs he => ?_,
              (fun j q he => by cases he)⟩
            · rcases hj with ⟨t', rs', he'⟩ | ⟨v', im', rs', he'⟩ | ⟨q', he'⟩ | ⟨e2', d', he'⟩ <;>
                cases he'
            · cases he
              exact ⟨c.files, hc1, hsi⟩
          · cases bv with
            | error kd => exact trivial
            | ok b =>
              simp only [onBarrier]
              split
              · rename_i r hv
                refine mon_afterBarrier h lim c i e _ _ _ _ impl proof tr _ _ ?_ ?_ hsi hsp
                · rw [next_cap _ _ _ _ (by rfl)]
                  exact hc1
                · exact .inr ⟨_, _, b, _, r, rfl, rfl, hv⟩
              · exact trivial
              · exact trivial
        · exact trivial

/-- A workflow effect that is no capture, barrier, guard or later effect of an entry: good. -/
macro "good_plain" : tactic =>
  `(tactic|
    exact
      good_wf _ _ (fun _ _ he => by cases he) (fun _ _ _ he => by cases he)
        (fun _ he => by cases he)
        (notLater_wf _ fun _ =>
          ⟨(fun _ _ he => by cases he), (fun _ _ _ he => by cases he), (fun _ he => by cases he),
            (fun _ _ he => by cases he)⟩))

/-- C7: a differential entry's effects (the discovery, the view, two exports, the oracle's step,
the adapter step) are good in every state: none is a capture, a barrier or a later effect. -/
theorem mon_entryDiff (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (m : Mon) : MonV h Vany m (entryDiff h lim c i e) := by
  unfold entryDiff
  simp only
  cases e.decl.adapter with
  | none => exact trivial
  | some argv =>
    cases FvdepCore.Oracle.rowOf c.index e.decl.module e.decl.version with
    | none =>
      simp only
      split <;> exact trivial
    | some row =>
      simp only
      refine monV_ask h Vany m _ _ _ (fit_closure _ _ _) (fun _ => rfl) _ _ (by good_plain)
        fun cl => ?_
      cases cl with
      | error why => exact trivial
      | ok srcs =>
        simp only
        cases
          FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain)
            c.index row (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version) srcs with
        | some why => exact trivial
        | none =>
          simp only
          refine monV_ask h Vany _ _ _ _ (fit_diffView _ _ _) (fun _ => rfl) _ _ (by good_plain)
            fun vw => ?_
          cases vw with
          | error k => exact trivial
          | ok view =>
            refine
              monV_ask h Vany _ _ _ _ (fit_diffExport _ _ _ _) (fun _ => rfl) _ _ (by good_plain)
                fun ex => ?_
            cases ex with
            | error k => exact trivial
            | ok b3 =>
              simp only [onDiffEntry]
              cases Export.read Lean.githash Lean.versionString b3 with
              | error r => exact trivial
              | ok ds =>
                simp only
                cases
                  FvdepCore.Oracle.entrySpec lim.decodeNodes e.decl.module e.decl.version
                    (FvdepCore.Index.Rules.closure _ _) ds with
                | error w => exact trivial
                | ok spec =>
                  simp only
                  refine
                    monV_ask h Vany _ _ _ _ (fit_diffExport _ _ _ _) (fun _ => rfl) _ _
                      (by good_plain) fun sx => ?_
                  cases sx with
                  | error k => exact trivial
                  | ok b =>
                    simp only [onSpecExport]
                    cases Export.read Lean.githash Lean.versionString b with
                    | error r => exact trivial
                    | ok ds2 =>
                      simp only
                      cases FvdepCore.Oracle.specSig spec ds2 with
                      | error w => exact trivial
                      | ok sig =>
                        simp only
                        cases
                          FvdepCore.Oracle.Command.stageFrom lim.oracle sig
                            (Differential.batch sig (FvdepCore.Workflow.Adapter.of sig)) 0 {} with
                        | error x => exact trivial
                        | ok st =>
                          refine
                            monV_ask h Vany _ _ _ _ (fit_evaluate _ _ _ _ _) (fun _ => rfl) _ _
                              (by good_plain) fun ev => ?_
                          cases ev with
                          | error k => exact trivial
                          | ok out =>
                            simp only [onEvaluate]
                            cases FvdepCore.Oracle.merge sig.result st.reqs.reverse out with
                            | error k => exact trivial
                            | ok ws =>
                              refine
                                monV_ask h Vany _ _ _ _ (fit_adapter _ _ _ _) (fun _ => rfl) _ _
                                  (by good_plain) fun ad => ?_
                              cases ad <;> exact trivial

theorem mon_entryOut (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (m : Mon) (hcap : isProof e = true → m.cap = some c.files) :
    MonV h Vany m (entryOut h lim c i e) := by
  unfold entryOut
  split
  · rename_i hp
    exact mon_entryProof h lim c i e m (hcap hp)
  · exact mon_entryDiff h lim c i e m

/-- A property every good step keeps, added to the value. -/
theorem monV_keep {α : Type} (h : ByteArray → String) (V : Mon → α → Prop) (P : Mon → Prop)
    (hP : ∀ m e r, Good m e → P m → P (m.next h e r)) :
    ∀ (p : Plan α) (m : Mon), P m → MonV h V m p → MonV h (fun m' a => V m' a ∧ P m') m p := by
  intro p
  induction p with
  | pure a => intro m hm hv; exact ⟨hv, hm⟩
  | step e k ih => intro m hm hv; exact ⟨hv.1, fun r hr => ih r _ (hP m e r hv.1 hm) (hv.2 r hr)⟩

theorem monV_weaken {α : Type} (h : ByteArray → String) (V W : Mon → α → Prop)
    (hw : ∀ m a, V m a → W m a) : ∀ (p : Plan α) (m : Mon), MonV h V m p → MonV h W m p := by
  intro p
  induction p with
  | pure a => intro m hv; exact hw m a hv
  | step e k ih => intro m hv; exact ⟨hv.1, fun r hr => ih r _ (hv.2 r hr)⟩

/-- The capture done, its answer's files `cs`. -/
def Captured (cs : List (String × ByteArray)) (m : Mon) : Prop := m.cap = some cs ∧ m.seen = true

theorem captured_keep (h : ByteArray → String) (cs : List (String × ByteArray)) :
    ∀ m e r, Good m e → Captured cs m → Captured cs (m.next h e r) := by
  intro m e r hg hc
  cases he : isCapture e with
  | false => exact ⟨(next_cap h m e r he).trans hc.1, (next_seen h m e r he).trans hc.2⟩
  | true =>
    match e, he with
    | .workflow (.capture d ms), _ =>
      have := hg.2.2.2.1 d ms rfl
      rw [hc.2] at this
      cases this

/-- U8 C6 (a request holding a proof entry): every entry in order, the capture's state kept. -/
theorem mon_loopP (h : ByteArray → String) (lim : Limits) (c : Ctx) :
    ∀ (i : Nat) (es : List FvdepCore.Manifest.Entry) (m : Mon),
      Captured c.files m →
        MonV h (fun m' (_ : List (FvdepCore.Manifest.Entry × ModOut)) => Captured c.files m') m
          (loop h lim c i es) := by
  intro i es
  induction es generalizing i with
  | nil => intro m hm; exact hm
  | cons e es ih =>
    intro m hm
    simp only [loop]
    refine monV_bind h _ _ _ _ m
      (monV_keep h Vany (Captured c.files) (captured_keep h c.files) _ m hm
        (mon_entryOut h lim c i e m fun _ => hm.1)) fun m' o ho => ?_
    exact monV_bind h _ _ _ _ m' (ih (i + 1) m' ho.2) fun m'' rest hr => hr

/-- U8 C6 (no proof entry requested): each entry C7's (`mon_entryDiff`). -/
theorem mon_loop0 (h : ByteArray → String) (lim : Limits) (c : Ctx) :
    ∀ (i : Nat) (es : List FvdepCore.Manifest.Entry) (m : Mon),
      (∀ e ∈ es, isProof e = false) → MonV h Vany m (loop h lim c i es) := by
  intro i es
  induction es generalizing i with
  | nil => intro m _; exact trivial
  | cons e es ih =>
    intro m hm
    have he := hm e (List.mem_cons_self ..)
    simp only [loop, entryOut, he, Bool.false_eq_true, ↓reduceIte]
    exact monV_bind h Vany Vany _ _ m (mon_entryDiff h lim c i e m) fun m' _ _ =>
      monV_bind h Vany Vany _ _ m' (ih (i + 1) m' fun x hx => hm x (List.mem_cons_of_mem _ hx))
        fun _ _ _ => trivial

theorem mon_stop (h : ByteArray → String) (m : Mon) (ms : List String) (code : UInt32) :
    MonV h Vany m (FvdepCore.Index.Command.stop ms code) := by
  unfold FvdepCore.Index.Command.stop
  split
  · exact trivial
  · exact monV_err h Vany m ms _ fun _ => trivial

theorem mon_stopped (h : ByteArray → String) (m : Mon) (json : Bool) (st : Stop) :
    MonV h Vany m (stopped json st) := by
  unfold stopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mon_stop h m _ _
  | true =>
    simp only [↓reduceIte]
    exact monV_err h Vany m _ _ fun _ => monV_bytes h Vany _ _ _ fun _ => trivial

theorem mon_clockStopped (h : ByteArray → String) (m : Mon) (json : Bool) (errs : List Stop) :
    MonV h Vany m (clockStopped json errs) := by
  unfold clockStopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mon_stop h m _ _
  | true =>
    simp only [↓reduceIte]
    exact monV_err h Vany m _ _ fun _ => monV_bytes h Vany _ _ _ fun _ => trivial

theorem mon_finish (h : ByteArray → String) (json : Bool) (c : Ctx) (t : String)
    (outs : List (FvdepCore.Manifest.Entry × ModOut)) (m : Mon) :
    MonV h Vany m (finish json c t outs) := by
  unfold finish
  split
  · exact mon_clockStopped h m json _
  simp only
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact monV_outL h Vany m _ _ fun r => mon_stop h _ _ _
  | true =>
    simp only [↓reduceIte]
    split
    · exact monV_bytes h Vany m _ _ fun _ => trivial
    · exact monV_err h Vany m _ _ fun _ => monV_bytes h Vany _ _ _ fun _ => trivial

/-- The whole plan, from the start: no capture seen, none answered, no barrier accepted. -/
theorem mon_plan (h : ByteArray → String) (lim : Limits) (a : Args) :
    MonV h Vany ⟨false, none, fun _ => False⟩ (Check.plan h lim a) := by
  unfold Check.plan
  refine monV_bind h Vpre Vany _ _ _ (mon_preflight h lim a _ rfl) fun m r hr => ?_
  cases r with
  | error st => exact mon_stopped h m a.json st
  | ok c =>
    simp only
    have hclock (m' : Mon) (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
        MonV h Vany m' (ask .clock Workflow.Response.clock?
          (stopped a.json (internalStop "the clock"))
          (finish a.json c · outs)) := by
      refine monV_ask h Vany m' _ _ _ fit_clock (fun _ => rfl) _ _ ?_ fun t =>
        mon_finish h a.json c t outs _
      refine good_wf m' _ (fun _ _ he => by cases he) (fun _ _ _ he => by cases he)
        (fun _ he => by cases he) ?_
      exact notLater_wf _ fun _ => ⟨(fun _ _ he => by cases he), (fun _ _ _ he => by cases he),
        (fun _ he => by cases he), (fun _ _ he => by cases he)⟩
    cases hp : c.entries.any isProof with
    | true =>
      exact monV_bind h _ _ _ _ m (mon_loopP h lim c 0 c.entries m (hr c rfl hp))
        fun m' outs _ => hclock m' outs
    | false =>
      have h0 : ∀ e ∈ c.entries, isProof e = false := by
        intro e he
        cases hpe : isProof e with
        | false => rfl
        | true => exact absurd (List.any_eq_true.mpr ⟨e, he, hpe⟩) (by simp [hp])
      exact monV_bind h _ _ _ _ m (mon_loop0 h lim c 0 c.entries m h0) fun m' outs _ =>
        hclock m' outs

/-! ## The claims -/

theorem good_at (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (Check.plan h lim a) evs r) (pre : Evs) (x : FvdepCore.Eff × FvdepCore.Response)
    (post : Evs) (he : evs = pre ++ x :: post) :
    Good (pre.foldl (fun m y => m.next h y.1 y.2) ⟨false, none, fun _ => False⟩) x.1 :=
  monV_runs h Vany _ _ evs r (mon_plan h lim a) hr pre x post he

/-- U8 C2 `checkNoWrite`: every effect of every run of `fvdep check`, completed or interrupted, is
the project's selection, a project file's read, Lake's parse, the snapshot, a workflow effect
(discovery, the capture, T1 + K4, the rows, the barrier, views, exports, the phases, the kernels,
the clock — none writes a project file) or an output; no `replace`, no writer lock. -/
theorem check_no_write (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) : Plan.Runs (Check.plan h lim a) evs r → ∀ x ∈ evs, Allowed x.1 := by
  intro hr x hx
  obtain ⟨pre, post, he⟩ := List.append_of_mem hx
  exact (good_at h lim a evs r hr pre x post he).1

/-- Interface §1's line rule for `fvdep check`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line; `--json`'s envelope
(`outBytes`) = J's canonical text + LF, outside this premise (U4 C: JSON keeps J4's escaping). -/
theorem check_lines (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Check.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨pre, post, he⟩ := List.append_of_mem hx
  obtain ⟨ms, rfl⟩ := (good_at h lim a evs r hr pre x post he).2.1 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl
    exact FvdepAudit.Index.Command.Proof.isControl_false.mp
      (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

/-- U8 C3 `checkBarrierFirst`: in every run of `fvdep check`, a later effect of entry `i` (its
view, export, phases or kernels) comes after `i`'s barrier answered accepted. -/
theorem check_barrier_first (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Check.plan h lim a) evs r →
      ∀ pre x post,
        evs = pre ++ x :: post → ∀ i, EntryLater i x.1 → ∃ y ∈ pre, BarrierOk h y i := by
  intro hr pre x post he i hl
  rcases fold_ok h pre _ i ((good_at h lim a evs r hr pre x post he).2.2.1 i hl) with hf | hb
  · exact absurd hf id
  · exact hb

end FvdepAudit.Workflow.Check.Proof
