import FvdepAudit.Index.Command.Proof.Basic
import FvdepAudit.Workflow.Status.Proof.Run

/-! The trace claims over `fvdep status`'s plan (contract `docs/contracts/U8-workflow.md` S1,
O1): every effect of every run is one `StatusAllowed` names (the adapter frame's reads, no step,
view, fill, compile, kernel, adapter run, `replace`, writer lock or clock), every text write =
escaped lines. Each from
the run written apart (`status_exact`, `status_prefix`): the events of each relation, bottom-up. -/

namespace FvdepAudit.Workflow.Status.Proof

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits Got)
open FvdepCore.Workflow.Status
open FvdepAudit.Workflow.Status.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Ends Asked ServedRun RecordRun LakeRun SnapRun DestRun
  ManifestRunWith PreflightRunWith)
open FvdepAudit.Index.Command.Spec (Out)

/-- An event fit for a `status` run: its effect allowed (S1), a text write = escaped lines. -/
def SEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  StatusAllowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

theorem noText {e : FvdepCore.Eff} (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) :
    ∀ s, e = .out s ∨ e = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms := by
  rintro s (h | h)
  · exact absurd h (ho s)
  · exact absurd h (he s)

theorem ev_project (x : Option String) (r : FvdepCore.Response) : SEv (.project x, r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_file (d n : String) (c : Nat) (r : FvdepCore.Response) : SEv (.file d n c, r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_parse (t : String) (r : FvdepCore.Response) : SEv (.parse t, r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_snapshot (p : Option String) (l : FvdepCore.Library.Limits) (r : FvdepCore.Response) :
    SEv (.snapshot p l, r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_dest (d : String) (r : FvdepCore.Response) : SEv (.workflow (.dest d), r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_capture (d : String) (ms : List String) (r : FvdepCore.Response) :
    SEv (.workflow (.capture d ms), r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_closure (i : Nat) (t : String) (rs : List String) (r : FvdepCore.Response) :
    SEv (.workflow (.closure i t rs), r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_frame (d : String) (a : List String) (r : FvdepCore.Response) :
    SEv (.workflow (.frame d a), r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_store (r : FvdepCore.Response) : SEv (.workflow .store, r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

theorem ev_err (ms : List String) (r : FvdepCore.Response) : SEv (.err (Out ms), r) := by
  refine ⟨by simp [StatusAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem ev_out (ms : List String) (r : FvdepCore.Response) : SEv (.out (Out ms), r) := by
  refine ⟨by simp [StatusAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem ev_bytes (b : ByteArray) (r : FvdepCore.Response) : SEv (.outBytes b, r) :=
  ⟨by simp [StatusAllowed], noText (fun _ h => by cases h) (fun _ h => by cases h)⟩

/-! ## The preflight (Q1 through Q6, `Tail`'s events aside) -/

section Tail

variable {Tail : Ctx → Evs → Except Stop Ctx → Prop} (hT : ∀ c L r, Tail c L r → ∀ x ∈ L, SEv x)

include hT

theorem lake_ev {c : Ctx} {L : Evs} {r : Except Stop Ctx} (hr : LakeRun Tail c L r) :
    ∀ x ∈ L, SEv x := by
  obtain ⟨o, rest, rfl, hr⟩ := hr
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ev_file _ _ _ _
  · split at hr
    · obtain ⟨rest2, rfl, hr⟩ := hr
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ev_err _ _
      · exact hT _ _ _ hr x hx
    · exact hT _ _ _ hr x hx

theorem record_ev {c : Ctx} {L : Evs} {r : Except Stop Ctx} (hr : RecordRun Tail c L r) :
    ∀ x ∈ L, SEv x := by
  unfold RecordRun Asked at hr
  obtain ⟨sid, rest, rfl, hr⟩ := hr
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ev_store _
  · split at hr
    · obtain ⟨rfl, -⟩ := hr
      cases hx
    · obtain ⟨o, rest2, rfl, hr⟩ := hr
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ev_file _ _ _ _
      · split at hr
        · obtain ⟨rfl, -⟩ := hr
          cases hx
        · exact lake_ev hT hr x hx
        · exact lake_ev hT hr x hx

theorem served_ev {g : Got} {s : FvdepCore.Oracle.Snap} {L : Evs} {r : Except Stop Ctx}
    (hr : ServedRun Tail g s L r) : ∀ x ∈ L, SEv x := by
  unfold ServedRun at hr
  split at hr
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  · exact record_ev hT hr

theorem snap_ev {g : Got} {sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap} {L : Evs}
    {r : Except Stop Ctx} (hr : SnapRun Tail g sr L r) : ∀ x ∈ L, SEv x := by
  unfold SnapRun at hr
  split at hr
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  · split at hr
    · obtain ⟨rest, rfl, hr⟩ := hr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ev_err _ _
      · exact served_ev hT hr x hx
    · exact served_ev hT hr

theorem dest_ev {lim : Limits} {g : Got} {d : Except String FvdepCore.Admit.Dest} {L : Evs}
    {r : Except Stop Ctx} (hr : DestRun Tail lim g d L r) : ∀ x ∈ L, SEv x := by
  unfold DestRun at hr
  split at hr
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  · split at hr
    · obtain ⟨rfl, -⟩ := hr
      intro x hx
      cases hx
    · obtain ⟨sr, rest, rfl, hr⟩ := hr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ev_snapshot _ _ _
      · exact snap_ev hT hr x hx

theorem manifest_ev {lim : Limits} {a : FvdepCore.Workflow.Check.Args} {dir : String}
    {o : FvdepCore.Project.FileObs} {L : Evs} {r : Except Stop Ctx}
    (hr : ManifestRunWith Tail lim a dir o L r) : ∀ x ∈ L, SEv x := by
  unfold ManifestRunWith at hr
  split at hr
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  · obtain ⟨pr, rest, rfl, hr⟩ := hr
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ev_parse _ _
    · split at hr
      · obtain ⟨rfl, -⟩ := hr
        cases hx
      · split at hr
        · obtain ⟨rfl, -⟩ := hr
          cases hx
        · obtain ⟨lo, rest2, rfl, hr⟩ := hr
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ev_file _ _ _ _
          · split at hr
            · obtain ⟨rfl, -⟩ := hr
              cases hx
            · obtain ⟨dd, rest3, rfl, hr⟩ := hr
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ev_dest _ _
              · exact dest_ev hT hr x hx

theorem preflight_ev {lim : Limits} {a : FvdepCore.Workflow.Check.Args} {L : Evs}
    {r : Except Stop Ctx} (hr : PreflightRunWith Tail lim a L r) : ∀ x ∈ L, SEv x := by
  unfold PreflightRunWith at hr
  obtain ⟨seen, rest, rfl, hr⟩ := hr
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ev_project _ _
  · split at hr
    · obtain ⟨rfl, -⟩ := hr
      cases hx
    · obtain ⟨o, rest2, rfl, hr⟩ := hr
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ev_file _ _ _ _
      · exact manifest_ev hT hr x hx

end Tail

/-! ## The modules + the writes -/

theorem inputs_ev {h : ByteArray → String} {c : Ctx} {files : List (String × ByteArray)} {i : Nat}
    {e : FvdepCore.Manifest.Entry} {L : Evs} {o : ModIn} (hr : InputsRun h c files i e L o) :
    ∀ x ∈ L, SEv x := by
  unfold InputsRun at hr
  simp only at hr
  split at hr
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  · refine
      FvdepAudit.Workflow.Check.Proof.transport_events hr (fun fo => ev_file _ _ _ _)
        (fun _ _ => ev_closure _ _ _ _) (fun st rest hp x hx => ?_) fun tr evs0 hp => ?_
    · rw [hp.1] at hx
      cases hx
    obtain ⟨cl, rest, rfl, hr⟩ := hp
    have hrest : rest = [] := by
      split at hr
      · exact hr.1
      · split at hr
        · exact hr.1
        · split at hr
          · exact hr.1
          · exact hr.1
    subst hrest
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ev_closure _ _ _ _

theorem diffInputs_ev {h : ByteArray → String} {c : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry}
    {L : Evs} {o : ModIn} (hr : DiffInputsRun h c i e L o) : ∀ x ∈ L, SEv x := by
  unfold DiffInputsRun at hr
  simp only at hr
  split at hr
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  · obtain ⟨cl, rest, rfl, hr⟩ := hr
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ev_closure _ _ _ _
    · split at hr
      · rw [hr.1] at hx
        cases hx
      · split at hr
        · rw [hr.1] at hx
          cases hx
        · obtain ⟨fr, rest2, rfl, hr⟩ := hr
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ev_frame _ _ _
          · rw [hr.1] at hx
            cases hx

theorem entry_ev {h : ByteArray → String} {lk : Lock} {c : Ctx} {files : List (String × ByteArray)}
    {i : Nat} {e : FvdepCore.Manifest.Entry} {L : Evs} {o : ModIn}
    (hr : EntryRun h lk c files i e L o) : ∀ x ∈ L, SEv x := by
  unfold EntryRun at hr
  split at hr
  · split at hr
    · exact inputs_ev hr
    · exact diffInputs_ev hr
  · obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx

theorem loop_ev {h : ByteArray → String} {lk : Lock} {c : Ctx} {files : List (String × ByteArray)} :
    ∀ {i : Nat} {es : List FvdepCore.Manifest.Entry} {L : Evs}
      {outs : List (FvdepCore.Manifest.Entry × ModIn)},
      LoopRun h lk c files i es L outs → ∀ x ∈ L, SEv x
  | _, [], L, outs, hr => by
    obtain ⟨rfl, -⟩ := hr
    intro x hx
    cases hx
  | i, e :: es, L, outs, hr => by
    obtain ⟨evs₁, evs₂, o, rest, rfl, h1, h2, -⟩ := hr
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact entry_ev h1 x hx
    · exact loop_ev h2 x hx

theorem stopped_ev {json : Bool} {st : Stop} {L : Evs}
    (hs : FvdepAudit.Workflow.Status.Spec.Stopped json st L) : ∀ x ∈ L, SEv x := by
  unfold FvdepAudit.Workflow.Status.Spec.Stopped at hs
  intro x hx
  split at hs
  · subst hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ev_err _ _
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ev_bytes _ _
      · cases hx
  · subst hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ev_err _ _
    · cases hx

theorem finished_ev {json : Bool} {r : Report} {L : Evs} {code : UInt32}
    (hf : FvdepAudit.Workflow.Status.Spec.Finished json r L code) : ∀ x ∈ L, SEv x := by
  unfold FvdepAudit.Workflow.Status.Spec.Finished at hf
  simp only at hf
  have herr :
    ∀
      x ∈
        (if r.errs = [] then []
        else [((.err (Out (r.errs.map (·.line))) : FvdepCore.Eff), FvdepCore.Response.done)]),
      SEv x := by
    intro x hx
    split at hx
    · cases hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ev_err _ _
      · cases hx
  intro x hx
  split at hf
  · obtain ⟨rfl, -⟩ := hf
    rcases List.mem_append.mp hx with hx | hx
    · exact herr x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ev_bytes _ _
      · cases hx
  · obtain ⟨rfl, -⟩ := hf
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ev_out _ _
    · exact herr x hx

theorem body_ev {h : ByteArray → String} {json : Bool} {lk : Lock} {c : Ctx}
    {files : List (String × ByteArray)} {L : Evs} {code : UInt32}
    (hr : BodyRun h json lk c files L code) : ∀ x ∈ L, SEv x := by
  obtain ⟨evs₁, evs₂, outs, rfl, h1, h2⟩ := hr
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact loop_ev h1 x hx
  · exact finished_ev h2 x hx

/-- Every event of a complete run of `fvdep status` (`StatusRun`) is fit. -/
theorem statusRun_ev (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args)
    (evs : Evs) (code : UInt32) (hr : StatusRun h lim a evs code) : ∀ x ∈ evs, SEv x := by
  obtain ⟨evs₁, evs₂, r, rfl, hp, hrest⟩ := hr
  have hpre : ∀ x ∈ evs₁, SEv x :=
    preflight_ev (Tail := fun c evs r => Ends evs r (.ok c))
      (fun _ L _ hl => by
        obtain ⟨rfl, -⟩ := hl
        intro x hx
        cases hx)
      hp
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hpre x hx
  · cases r with
    | error st => exact stopped_ev hrest.1 x hx
    | ok c =>
      simp only at hrest
      split at hrest
      · exact finished_ev hrest x hx
      · split at hrest
        · split at hrest
          · exact body_ev hrest x hx
          · obtain ⟨fs, rest, rfl, hcap⟩ := hrest
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ev_capture _ _ _
            · split at hcap
              · exact stopped_ev hcap.1 x hx
              · exact body_ev hcap x hx
        · exact finished_ev hrest x hx

/-- Every run, completed or interrupted = a prefix of a run written apart. -/
theorem status_covered (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args)
    (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs r) :
    ∃ rest code, StatusRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact status_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (status_exact h lim a evs code).mp hr⟩

/-- U8 S1 `statusNoBuild`: every effect of every run of `fvdep status`, completed or interrupted,
is one `StatusAllowed` names. -/
theorem status_no_build (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args)
    (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs r → ∀ x ∈ evs, StatusAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := status_covered h lim a evs r hr
  exact (statusRun_ev h lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep status`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line; `--json`'s envelope
(`outBytes`) = J's canonical text + LF, outside this premise. -/
theorem status_lines (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args)
    (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := status_covered h lim a evs r hr
  obtain ⟨ms, rfl⟩ := (statusRun_ev h lim a _ code hl x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Workflow.Status.Proof
