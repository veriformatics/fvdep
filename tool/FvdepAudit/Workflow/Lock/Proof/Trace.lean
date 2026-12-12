import FvdepAudit.Workflow.Check.Proof.Trace
import FvdepAudit.Workflow.Lock.Proof.Run

/-! The trace claims over `fvdep lock`'s plan (contract `docs/contracts/U8-workflow.md` K1 + K2):
every run's effects, the one write's place — after the guard, the chain + the decision — + its
bytes, the line rule. Each from the run written apart (`lock_exact`, `lock_prefix`) + `check`'s
monitor over the shared chain (`fromDir`, `loop`). -/

namespace FvdepAudit.Workflow.Lock.Proof

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow FvdepCore.Workflow.Check
open FvdepAudit.Workflow.Check.Spec FvdepAudit.Workflow.Lock.Spec
open FvdepAudit.Workflow.Check.Proof
open FvdepAudit.Index.Command.Spec (Out)
open FvdepCore.Project (selectProject)

/-- An event fit for a `lock` run: its effect allowed, a text write = escaped lines. -/
def EvOk (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  LockAllowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

def IsReplace (e : FvdepCore.Eff) : Prop := ∃ f b, e = .replace f b

theorem allowed_not_replace {e : FvdepCore.Eff} (h : Allowed e) : ¬IsReplace e := by
  rintro ⟨f, b, rfl⟩
  rcases h with ⟨x, he⟩ | ⟨d, n, c, he⟩ | ⟨t, he⟩ | ⟨p, l, he⟩ | ⟨w, he, _⟩ | ⟨s, he⟩ | ⟨b', he⟩ |
      ⟨s, he⟩ <;>
    cases he

theorem good_ok {m : Mon} {x : FvdepCore.Eff × FvdepCore.Response} (hg : Good m x.1) :
    EvOk x ∧ ¬IsReplace x.1 := ⟨⟨.inl hg.1, hg.2.1⟩, allowed_not_replace hg.1⟩

theorem err_ok (ms : List String) (r : FvdepCore.Response) :
    EvOk (.err (Out ms), r) ∧ ¬IsReplace (FvdepCore.Eff.err (Out ms)) := by
  refine
    ⟨⟨.inl (by simp [Allowed]), fun s hs => ?_⟩, by
      rintro ⟨f, b, he⟩; cases he⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem out_ok (ms : List String) (r : FvdepCore.Response) :
    EvOk (.out (Out ms), r) ∧ ¬IsReplace (FvdepCore.Eff.out (Out ms)) := by
  refine
    ⟨⟨.inl (by simp [Allowed]), fun s hs => ?_⟩, by
      rintro ⟨f, b, he⟩; cases he⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem bytes_ok (b : ByteArray) (r : FvdepCore.Response) :
    EvOk (.outBytes b, r) ∧ ¬IsReplace (FvdepCore.Eff.outBytes b) := by
  refine
    ⟨⟨.inl (by simp [Allowed]), fun s hs => ?_⟩, by
      rintro ⟨f, b', he⟩; cases he⟩
  rcases hs with hs | hs <;> cases hs

/-- C2's chain from the project directory, completed: every event good for `check`'s monitor, its
value in the state reached. -/
theorem fromDir_events (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String) (evs : Evs)
    (r : Except Stop Ctx) (hr : Plan.Runs (fromDir lim a dir) evs (some r)) :
    (∀ x ∈ evs, EvOk x ∧ ¬IsReplace x.1) ∧
      Vpre (evs.foldl (fun m y => m.next h y.1 y.2) ⟨false, none, fun _ => False⟩) r := by
  have hm := mon_fromDir h lim a dir ⟨false, none, fun _ => False⟩ rfl
  refine ⟨fun x hx => ?_, monV_value h Vpre _ _ evs r hm hr⟩
  obtain ⟨pre, post, he⟩ := List.append_of_mem hx
  exact good_ok (monV_runs h Vpre _ _ evs (some r) hm hr pre x post he)

/-- The entry loop after a preflight, completed: every event good for `check`'s monitor. -/
theorem loop_events (h : ByteArray → String) (lim : Limits) (c : Ctx) (m : Mon)
    (hv : Vpre m (.ok c)) (evs : Evs) (outs : List (FvdepCore.Manifest.Entry × ModOut))
    (hr : Plan.Runs (loop h lim c 0 c.entries) evs (some outs)) :
    ∀ x ∈ evs, EvOk x ∧ ¬IsReplace x.1 := by
  intro x hx
  obtain ⟨pre, post, he⟩ := List.append_of_mem hx
  cases hp : c.entries.any isProof with
  | true =>
    exact
      good_ok
        (monV_runs h _ _ m evs (some outs) (mon_loopP h lim c 0 c.entries m (hv c rfl hp)) hr pre x
          post he)
  | false =>
    have h0 : ∀ e ∈ c.entries, isProof e = false := fun e he' => by
      have := List.any_eq_false.mp hp e he'
      simpa using this
    exact
      good_ok
        (monV_runs h Vany _ m evs (some outs) (mon_loop0 h lim c 0 c.entries m h0) hr pre x post he)

theorem stopped_events (json : Bool) (st : Stop) (evs : Evs)
    (hs : FvdepAudit.Workflow.Lock.Spec.Stopped json st evs) :
    ∀ x ∈ evs, EvOk x ∧ ¬IsReplace x.1 := by
  intro x hx
  unfold FvdepAudit.Workflow.Lock.Spec.Stopped at hs
  cases json with
  | true =>
    simp only [↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact err_ok _ _
    · exact bytes_ok _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact err_ok _ _

theorem clockStopped_events (json : Bool) (errs : List Stop) (evs : Evs)
    (hs : FvdepAudit.Workflow.Lock.Spec.ClockStopped json errs evs) :
    ∀ x ∈ evs, EvOk x ∧ ¬IsReplace x.1 := by
  intro x hx
  unfold FvdepAudit.Workflow.Lock.Spec.ClockStopped at hs
  cases json with
  | true =>
    simp only [↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact err_ok _ _
    · exact bytes_ok _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact err_ok _ _

theorem finished_events (json : Bool) (r : Report) (k : FvdepCore.Workflow.Lock.Commit) (evs : Evs)
    (code : UInt32) (hf : FvdepAudit.Workflow.Lock.Spec.Finished json r k evs code) :
    ∀ x ∈ evs, EvOk x ∧ ¬IsReplace x.1 := by
  intro x hx
  unfold FvdepAudit.Workflow.Lock.Spec.Finished at hf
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
        exact err_ok _ _
    · exact bytes_ok _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨rfl, _⟩ := hf
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact out_ok _ _
    · split at hx
      · cases hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact err_ok _ _

/-- The commit step's events: none, or the one `replace` of `fvdep.lock` after the decision. -/
theorem commit_events (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut))
    (evs : Evs) (k : FvdepCore.Workflow.Lock.Commit) (hc : CommitRun c t outs evs k) :
    evs = [] ∨
      ∃ recs resp,
        ((outs.map fun x =>
                  (resultS x.2,
                    retraction (snapshotS c.record c.index) x.1.decl.module x.1.decl.version)).all
              fun x => meets c.mf.policy x.1 x.2) =
            true ∧
          (outs.mapM fun x => freshS c t x.2) = some recs ∧
          ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = true ∧
          (FvdepCore.Doc.encodeLock (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).size ≤
            lockBytes ∧
          evs =
            [(.replace .lock
                  (FvdepCore.Doc.encodeLock
                    (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize),
                resp)] := by
  unfold CommitRun at hc
  simp only at hc
  split at hc
  · rename_i hall
    split at hc
    · exact .inl hc.1
    · rename_i recs hrecs
      split at hc
      · exact .inl hc.1
      · rename_i hwf
        split at hc
        · exact .inl hc.1
        · rename_i hsz
          obtain ⟨r, he, _⟩ := hc
          exact .inr ⟨recs, .replace r, hall, hrecs, by simpa using hwf, Nat.le_of_not_lt hsz, he⟩
  · exact .inl hc.1

theorem all_parts {P : FvdepCore.Eff × FvdepCore.Response → Prop}
    {p gd ck : FvdepCore.Eff × FvdepCore.Response} {e1 e3 e5 e6 : Evs} (hp : P p) (hg : P gd)
    (h1 : ∀ x ∈ e1, P x) (h3 : ∀ x ∈ e3, P x) (hc : P ck) (h5 : ∀ x ∈ e5, P x)
    (h6 : ∀ x ∈ e6, P x) : ∀ x ∈ p :: gd :: (e1 ++ (e3 ++ ck :: (e5 ++ e6))), P x := by
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | rfl | hx | hx
  · exact hp
  · exact hg
  · exact h1 x hx
  · exact h3 x hx
  · exact hc
  · exact h5 x hx
  · exact h6 x hx

/-- The run written apart, read for its events: each fit for a `lock` run; the run holds no
replace, or exactly one, placed + filled as `Decided` says. -/
theorem lockRun_shape (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args)
    (evs : Evs) (code : UInt32) (hr : LockRun h lim a evs code) :
    (∀ x ∈ evs, EvOk x) ∧
      ((∀ x ∈ evs, ¬IsReplace x.1) ∨
        ∃ A y B,
          evs = A ++ y :: B ∧
            (∀ x ∈ A, ¬IsReplace x.1) ∧ (∀ x ∈ B, ¬IsReplace x.1) ∧ Decided h lim a A y.1) := by
  obtain ⟨seen, rest, rfl, hm⟩ := hr
  have hp :
    EvOk (FvdepCore.Eff.project a.project, FvdepCore.Response.project seen) ∧
      ¬IsReplace (FvdepCore.Eff.project a.project) :=
    ⟨⟨.inl (by simp [Allowed]), by simp⟩, by
      rintro ⟨f, b, he⟩; cases he⟩
  revert hm
  cases hd : projectS (selectProject seen) with
  | error st =>
    intro hm
    have hs := stopped_events a.json st rest hm.1
    refine ⟨fun x hx => ?_, .inl fun x hx => ?_⟩ <;> rcases List.mem_cons.mp hx with rfl | hx
    · exact hp.1
    · exact (hs x hx).1
    · exact hp.2
    · exact (hs x hx).2
  | ok dir =>
    intro hm
    obtain ⟨g, rest2, rfl, hg⟩ := hm
    have hgd :
      EvOk (FvdepCore.Eff.workflow (.guard dir), FvdepCore.Response.workflow (.guard g)) ∧
        ¬IsReplace (FvdepCore.Eff.workflow (.guard dir)) :=
      ⟨⟨.inr (.inl ⟨dir, rfl⟩), by simp⟩, by
        rintro ⟨f, b, he⟩; cases he⟩
    revert hg
    cases hgs : guardStopS dir g with
    | some st =>
      intro hg
      have hs := stopped_events a.json st rest2 hg.1
      refine ⟨fun x hx => ?_, .inl fun x hx => ?_⟩ <;> simp only [List.mem_cons] at hx <;>
        rcases hx with rfl | rfl | hx
      · exact hp.1
      · exact hgd.1
      · exact (hs x hx).1
      · exact hp.2
      · exact hgd.2
      · exact (hs x hx).2
    | none =>
      intro hg
      have hheld : g = .held := by
        cases g <;> simp [guardStopS] at hgs
        rfl
      subst hheld
      obtain ⟨evs₁, evs₂, r, rfl, hman, hrest⟩ := hg
      obtain ⟨hev1, hv⟩ :=
        fromDir_events h lim _ dir evs₁ r ((runs_fromDir lim _ dir evs₁ r).mpr hman)
      revert hrest
      cases r with
      | error st =>
        intro hrest
        have hs := stopped_events a.json st evs₂ hrest.1
        refine ⟨fun x hx => ?_, .inl fun x hx => ?_⟩ <;>
          simp only [List.mem_cons, List.mem_append] at hx <;>
          rcases hx with rfl | rfl | hx | hx
        · exact hp.1
        · exact hgd.1
        · exact (hev1 x hx).1
        · exact (hs x hx).1
        · exact hp.2
        · exact hgd.2
        · exact (hev1 x hx).2
        · exact (hs x hx).2
      | ok c =>
        intro hrest
        obtain ⟨evs₃, evs₄, outs, rfl, hloop, hclock⟩ := hrest
        have hev3 :=
          loop_events h lim c _ hv evs₃ outs ((runs_loop h lim c 0 c.entries evs₃ outs).mpr hloop)
        obtain ⟨t, rest4, rfl, hpost⟩ := hclock
        have hck :
          EvOk (FvdepCore.Eff.workflow .clock, FvdepCore.Response.workflow (.clock t)) ∧
            ¬IsReplace (FvdepCore.Eff.workflow .clock) :=
          ⟨⟨.inl (.inr (.inr (.inr (.inr (.inl ⟨.clock, rfl, fun _ he => by cases he⟩))))), by
              simp⟩,
            by
            rintro ⟨f, b, he⟩; cases he⟩
        rcases hpost with ⟨-, hst, -⟩ | ⟨hU, evs₅, evs₆, k, rfl, hcommit, hfin⟩
        · have hs := clockStopped_events a.json _ rest4 hst
          refine ⟨fun x hx => ?_, .inl fun x hx => ?_⟩ <;>
            simp only [List.mem_cons, List.mem_append] at hx <;>
            rcases hx with rfl | rfl | hx | hx | rfl | hx
          · exact hp.1
          · exact hgd.1
          · exact (hev1 x hx).1
          · exact (hev3 x hx).1
          · exact hck.1
          · exact (hs x hx).1
          · exact hp.2
          · exact hgd.2
          · exact (hev1 x hx).2
          · exact (hev3 x hx).2
          · exact hck.2
          · exact (hs x hx).2
        have hev6 := finished_events a.json _ k evs₆ code hfin
        rcases commit_events c t outs evs₅ k hcommit with rfl |
          ⟨recs, resp, hall, hrecs, hwf, hsz, rfl⟩
        · exact
            ⟨all_parts hp.1 hgd.1 (fun x hx => (hev1 x hx).1) (fun x hx => (hev3 x hx).1) hck.1
                (fun x hx => by cases hx) fun x hx => (hev6 x hx).1,
              .inl
                (all_parts (P := fun x => ¬IsReplace x.1) hp.2 hgd.2 (fun x hx => (hev1 x hx).2)
                  (fun x hx => (hev3 x hx).2) hck.2 (fun x hx => by cases hx) fun x hx =>
                  (hev6 x hx).2)⟩
        · have hrep :
            EvOk
              (FvdepCore.Eff.replace .lock
                  (FvdepCore.Doc.encodeLock
                    (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize),
                resp) :=
            ⟨.inr (.inr ⟨_, rfl⟩), by simp⟩
          refine
            ⟨all_parts hp.1 hgd.1 (fun x hx => (hev1 x hx).1) (fun x hx => (hev3 x hx).1) hck.1
                (fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  subst hx
                  exact hrep)
                fun x hx => (hev6 x hx).1,
              .inr
                ⟨(.project a.project, .project seen) ::
                    (.workflow (.guard dir), .workflow (.guard .held)) ::
                    (evs₁ ++ evs₃ ++ [(.workflow .clock, .workflow (.clock t))]),
                  (.replace .lock
                      (FvdepCore.Doc.encodeLock
                        (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize),
                    resp),
                  evs₆, by simp, ?_, fun x hx => (hev6 x hx).2, ?_⟩⟩
          · intro x hx
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | (hx | hx) | rfl
            · exact hp.2
            · exact hgd.2
            · exact (hev1 x hx).2
            · exact (hev3 x hx).2
            · exact hck.2
          · exact
              ⟨seen, dir, evs₁, c, evs₃, outs, t, recs, rfl, hd,
                (runs_fromDir lim _ dir evs₁ (.ok c)).mp
                  ((runs_fromDir lim _ dir evs₁ (.ok c)).mpr hman),
                hloop, hU, hall, hrecs, hwf, hsz, rfl⟩

theorem split_unique {α : Type} {P : α → Prop} {pre A post B : List α} {x y : α}
    (he : pre ++ x :: post = A ++ y :: B) (hx : P x) (hA : ∀ z ∈ A, ¬P z) (hB : ∀ z ∈ B, ¬P z) :
    pre = A ∧ x = y ∧ post = B := by
  rcases List.append_eq_append_iff.mp he with ⟨as, rfl, h2⟩ | ⟨bs, rfl, h2⟩
  · cases as with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact ⟨by simp, h2.1, h2.2⟩
    | cons z as =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd hx (hA x (by simp [h2.1]))
  · cases bs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact ⟨by simp, h2.1.symm, h2.2.symm⟩
    | cons z bs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd hx (hB x (by simp [h2.2]))

/-- Every run, completed or interrupted = a prefix of a run written apart. -/
theorem lock_covered (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args)
    (evs : Evs) (r : Option UInt32) (hr : Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs r) :
    ∃ rest code, LockRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact lock_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (lock_exact h lim a evs code).mp hr⟩

/-- U8 K1 `lockWriteSet`: every effect of every run of `fvdep lock`, completed or interrupted, is
one `check` may issue (no project write), the writer lock's guard or a `replace` of `fvdep.lock`;
a run holds at most one `replace`. -/
theorem lock_write_set (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args)
    (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs r →
      (∀ x ∈ evs, LockAllowed x.1) ∧
        ∀ pre x post,
          evs = pre ++ x :: post →
            (∃ f b, x.1 = .replace f b) → ∀ y, y ∈ pre ∨ y ∈ post → ∀ f b, y.1 ≠ .replace f b := by
  intro hr
  obtain ⟨rest, code, hl⟩ := lock_covered h lim a evs r hr
  obtain ⟨hok, hrep⟩ := lockRun_shape h lim a _ code hl
  refine ⟨fun x hx => (hok x (List.mem_append_left _ hx)).1, ?_⟩
  rintro pre x post rfl hx y hy f b hyr
  rcases hrep with hno | ⟨A, z, B, hAB, hA, hB, _⟩
  · exact hno x (by simp) hx
  · have he : pre ++ x :: (post ++ rest) = A ++ z :: B := by simpa using hAB
    obtain ⟨rfl, _, rfl⟩ :=
      split_unique (P := fun e => IsReplace e.1) he (show IsReplace x.1 from hx) hA hB
    rcases hy with hy | hy
    · exact hA y hy ⟨f, b, hyr⟩
    · exact hB y (List.mem_append_left _ hy) ⟨f, b, hyr⟩

/-- U8 K1 + K2 `lockNoWriteBeforeDecision`: in every run of `fvdep lock`, completed or interrupted,
a `replace` comes after the guard held, the whole chain + the decision, with the lock's exact
bytes (`Decided`) ⇒ a refusal or an earlier stop replaces nothing. -/
theorem lock_no_write_before_decision (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Lock.Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs r →
      ∀ pre x post,
        evs = pre ++ x :: post → ∀ f b, x.1 = .replace f b → Decided h lim a pre x.1 := by
  intro hr
  obtain ⟨rest, code, hl⟩ := lock_covered h lim a evs r hr
  obtain ⟨_, hrep⟩ := lockRun_shape h lim a _ code hl
  rintro pre x post rfl f b hx
  rcases hrep with hno | ⟨A, z, B, hAB, hA, hB, hdec⟩
  · exact absurd ⟨f, b, hx⟩ (hno x (by simp))
  · have he : pre ++ x :: (post ++ rest) = A ++ z :: B := by simpa using hAB
    obtain ⟨rfl, rfl, _⟩ :=
      split_unique (P := fun e => IsReplace e.1) he (show IsReplace x.1 from ⟨f, b, hx⟩) hA hB
    exact hdec

/-- Interface §1's line rule for `fvdep lock`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line; `--json`'s envelope
(`outBytes`) = J's canonical text + LF, outside this premise. -/
theorem lock_lines (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args)
    (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := lock_covered h lim a evs r hr
  obtain ⟨ms, rfl⟩ := ((lockRun_shape h lim a _ code hl).1 x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Workflow.Lock.Proof
