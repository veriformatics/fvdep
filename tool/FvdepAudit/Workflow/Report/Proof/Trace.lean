import FvdepAudit.Index.Command.Proof.Basic
import FvdepAudit.Workflow.Report.Proof.Brief

/-! The trace claims over R's plans (contract `docs/contracts/U8-workflow.md` R, O1): every effect
of every run is one the command's allowed-predicate names, every text write = escaped lines. R1's
part (`selectRun_ev`) holds for every predicate admitting R1's effects (`R1Fits`) + every command
whose stop + continuation events are fit; `list` (`ListAllowed`) + `show` (`ShowAllowed`)
instantiate it. Each from the run written apart (`list_exact` + `list_prefix`, `show_exact` +
`show_prefix`). -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (ListArgs TargetArgs Target)
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Index.Command.Spec (Out)

/-- An event fit for a run under `A`: its effect allowed, a text write = escaped lines. -/
def LEv (A : FvdepCore.Eff → Prop) (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  A x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

/-- `A` admits R1's effects + a stop's stderr line. -/
structure R1Fits (A : FvdepCore.Eff → Prop) : Prop where
  project : ∀ x, A (.project x)
  file : ∀ d c, A (.file d "fvdep.toml" c)
  parse : ∀ t, A (.parse t)
  snapshot : ∀ p l, A (.snapshot p l)
  err : ∀ s, A (.err s)

theorem lev_err {A : FvdepCore.Eff → Prop} (hA : ∀ s, A (.err s)) (ms : List String)
    (r : FvdepCore.Response) : LEv A (.err (Out ms), r) := by
  refine ⟨hA _, fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem lev_out {A : FvdepCore.Eff → Prop} (hA : ∀ s, A (.out s)) (ms : List String)
    (r : FvdepCore.Response) : LEv A (.out (Out ms), r) := by
  refine ⟨hA _, fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem lev_quiet {A : FvdepCore.Eff → Prop} {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : A e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : LEv A (e, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

/-- The events of a stop relation are all fit. -/
abbrev StopFit (A : FvdepCore.Eff → Prop) (S : StopRel) : Prop :=
  ∀ st evs code, S st evs code → ∀ x ∈ evs, LEv A x

/-- The events of a continuation relation are all fit. -/
abbrev ContFit (A : FvdepCore.Eff → Prop) (K : ContRel) : Prop :=
  ∀ c i s evs code, K c i s evs code → ∀ x ∈ evs, LEv A x

theorem afterNotice_ev {A : FvdepCore.Eff → Prop} {S : StopRel} {K : ContRel} (hS : StopFit A S)
    (hK : ContFit A K) {s : FvdepCore.Oracle.Snap} {L : Evs} {code : UInt32}
    (h : AfterNotice S K s L code) : ∀ x ∈ L, LEv A x := by
  unfold AfterNotice at h
  split at h
  · exact hS _ _ _ h
  · split at h
    · exact hS _ _ _ h
    · exact hK _ _ _ _ _ h

theorem servedRun_ev {A : FvdepCore.Eff → Prop} (hA : R1Fits A) {S : StopRel} {K : ContRel}
    (hS : StopFit A S) (hK : ContFit A K) {s : FvdepCore.Oracle.Snap} {L : Evs} {code : UInt32}
    (h : ServedRun S K s L code) : ∀ x ∈ L, LEv A x := by
  unfold ServedRun at h
  split at h
  · obtain ⟨rest, rfl, h⟩ := h
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lev_err hA.err _ _
    · exact afterNotice_ev hS hK h x hx
  · exact afterNotice_ev hS hK h

theorem fetchRun_ev {A : FvdepCore.Eff → Prop} (hA : R1Fits A) {S : StopRel} {K : ContRel}
    (hS : StopFit A S) (hK : ContFit A K) {lim : Limits} {pin : Option String} {L : Evs}
    {code : UInt32} (h : FetchRun S K lim pin L code) : ∀ x ∈ L, LEv A x := by
  obtain ⟨r, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (hA.snapshot _ _) (fun _ h => by cases h) (fun _ h => by cases h)
  · cases r with
    | ok s => exact servedRun_ev hA hS hK h x hx
    | error e => exact hS _ _ _ h x hx

theorem dirRun_ev {A : FvdepCore.Eff → Prop} (hA : R1Fits A) {S : StopRel} {K : ContRel}
    (hS : StopFit A S) (hK : ContFit A K) {lim : Limits} {dir : String} {L : Evs} {code : UInt32}
    (h : DirRun S K lim dir L code) : ∀ x ∈ L, LEv A x := by
  obtain ⟨o, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (hA.file _ _) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact hS _ _ _ h x hx
  · obtain ⟨r, rest2, rfl, h⟩ := h
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lev_quiet _ (hA.parse _) (fun _ h => by cases h) (fun _ h => by cases h)
    split at h
    · exact hS _ _ _ h x hx
    · exact fetchRun_ev hA hS hK h x hx

/-- R1's events: every effect allowed + every text write = lines, given the command's own. -/
theorem selectRun_ev {A : FvdepCore.Eff → Prop} (hA : R1Fits A) {S : StopRel} {K : ContRel}
    (hS : StopFit A S) (hK : ContFit A K) {lim : Limits} {p : Option String} {L : Evs}
    {code : UInt32} (h : SelectRun S K lim p L code) : ∀ x ∈ L, LEv A x := by
  obtain ⟨seen, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (hA.project _) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact fetchRun_ev hA hS hK h x hx
  · exact dirRun_ev hA hS hK h x hx
  · split at h
    · exact hS _ _ _ h x hx
    · exact hS _ _ _ h x hx

/-- The line rule from a fit trace: every text write = escaped LF-ended lines, no raw Cc. -/
theorem lines_of_ev {A : FvdepCore.Eff → Prop} {x : FvdepCore.Eff × FvdepCore.Response}
    (hx : LEv A x) (s : String) (hs : x.1 = .out s ∨ x.1 = .err s) :
    ∃ ls : List String,
      s = String.join (ls.map (· ++ "\n")) ∧
        ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  obtain ⟨ms, rfl⟩ := hx.2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

/-! ### `list` -/

theorem listR1 : R1Fits ListAllowed where
  project _ := by simp [ListAllowed]
  file _ _ := by simp [ListAllowed]
  parse _ := by simp [ListAllowed]
  snapshot _ _ := by simp [ListAllowed]
  err _ := by simp [ListAllowed]

theorem stopped_ev (json : Bool) : StopFit ListAllowed (Stopped json) := by
  intro st evs code h x hx
  obtain ⟨rfl, -⟩ := h
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_err listR1.err _ _
  | true =>
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact lev_err listR1.err _ _
    · exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem finished_ev (json previews : Bool) :
    ContFit ListAllowed fun c i _ => Finished json previews c i := by
  intro c i s evs code h x hx
  unfold Finished at h
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_out (fun _ => by simp [ListAllowed]) _ _
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem list_covered (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r) :
    ∃ rest code, ListRun lim a (evs ++ rest) code := by
  cases r with
  | none => exact list_prefix lim a evs hr
  | some code => exact ⟨[], code, by simpa using (list_exact lim a evs code).mp hr⟩

theorem listRun_ev (lim : Limits) (a : ListArgs) (L : Evs) (code : UInt32)
    (h : ListRun lim a L code) : ∀ x ∈ L, LEv ListAllowed x :=
  selectRun_ev listR1 (stopped_ev a.json) (finished_ev a.json a.previews) h

/-- U8 R2 `listAllowed`: every effect of every run of `fvdep list`, completed or interrupted, is
one `ListAllowed` names. -/
theorem list_allowed (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r → ∀ x ∈ evs, ListAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := list_covered lim a evs r hr
  exact (listRun_ev lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep list`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem list_lines (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := list_covered lim a evs r hr
  exact lines_of_ev (listRun_ev lim a _ code hl x (List.mem_append_left _ hx)) s hs

/-! ### `show` -/

theorem showR1 : R1Fits ShowAllowed where
  project _ := by simp [ShowAllowed]
  file _ _ := by simp [ShowAllowed]
  parse _ := by simp [ShowAllowed]
  snapshot _ _ := by simp [ShowAllowed]
  err _ := by simp [ShowAllowed]

theorem textStopped_ev : StopFit ShowAllowed TextStopped := by
  intro st evs code h x hx
  obtain ⟨rfl, -⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact lev_err showR1.err _ _

/-- A shown relation's events are all fit. -/
abbrev ShownFit (K : ShownRel) : Prop := ∀ x evs code, K x evs code → ∀ y ∈ evs, LEv ShowAllowed y

theorem out0_ev (ms : List String) (evs : Evs) (code : UInt32)
    (h : evs = [(.out (Out ms), .done)] ∧ code = 0) : ∀ y ∈ evs, LEv ShowAllowed y := by
  obtain ⟨rfl, -⟩ := h
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  exact lev_out (fun _ => by simp [ShowAllowed]) _ _

/-- `A` admits R3's resolution at module index `n` (T1 without kernel pins, the discovery, the
view, an export) + a stop's stderr line. -/
structure ResolveFits (A : FvdepCore.Eff → Prop) (n : Nat) : Prop where
  tools : A (.workflow (.tools false))
  closure : ∀ t rs, A (.workflow (.closure n t rs))
  view : ∀ t rs, A (.workflow (.view n t rs))
  leanexport : ∀ v im rs, A (.workflow (.leanexport n v im rs))
  err : ∀ s, A (.err s)

theorem textStoppedIn_ev {A : FvdepCore.Eff → Prop} (hA : ∀ s, A (.err s)) :
    StopFit A TextStopped := by
  intro st evs code h x hx
  obtain ⟨rfl, -⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact lev_err hA _ _

theorem askedIn_ev {A : FvdepCore.Eff → Prop} {β : Type} {e : Workflow.Eff}
    {inj : β → Workflow.Response} {L : Evs} {P : β → Evs → Prop} (he : A (.workflow e))
    (hP : ∀ x rest, P x rest → ∀ y ∈ rest, LEv A y) (h : Asked e inj L P) : ∀ y ∈ L, LEv A y := by
  obtain ⟨x, rest, rfl, h⟩ := h
  intro y hy
  rw [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact lev_quiet _ he (fun _ h => by cases h) (fun _ h => by cases h)
  · exact hP x rest h y hy

/-- R3's resolution at module index `n`: its events are fit under every `A` admitting them. -/
theorem resolveRunIn_ev {A : FvdepCore.Eff → Prop} {n : Nat} (hA : ResolveFits A n) {K : ShownRel}
    (hK : ∀ x evs code, K x evs code → ∀ y ∈ evs, LEv A y) (h : ByteArray → String) (lim : Limits)
    (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (o : FvdepCore.Index.Operation) (L : Evs) (code : UInt32)
    (hr : ResolveRun h lim n TextStopped K c i s o L code) : ∀ y ∈ L, LEv A y := by
  refine askedIn_ev hA.tools (fun x rest hx => ?_) hr
  cases x with
  | error e => exact textStoppedIn_ev hA.err _ _ _ hx
  | ok _ =>
    refine askedIn_ev (hA.closure _ _) (fun y rest2 hy => ?_) hx
    unfold ClosureRun at hy
    split at hy
    · exact textStoppedIn_ev hA.err _ _ _ hy
    · split at hy
      · exact textStoppedIn_ev hA.err _ _ _ hy
      · refine askedIn_ev (hA.view _ _) (fun z rest3 hz => ?_) hy
        unfold ViewRun at hz
        split at hz
        · exact textStoppedIn_ev hA.err _ _ _ hz
        · refine askedIn_ev (hA.leanexport _ _ _) (fun w rest4 hw => ?_) hz
          unfold EntryExportRun at hw
          split at hw
          · exact textStoppedIn_ev hA.err _ _ _ hw
          · split at hw
            · exact textStoppedIn_ev hA.err _ _ _ hw
            · split at hw
              · refine askedIn_ev (hA.leanexport _ _ _) (fun u rest5 hu => ?_) hw
                unfold SpecExportRun at hu
                split at hu
                · exact textStoppedIn_ev hA.err _ _ _ hu
                · split at hu
                  · exact textStoppedIn_ev hA.err _ _ _ hu
                  · exact hK _ _ _ hu
              · exact textStoppedIn_ev hA.err _ _ _ hw
              · exact textStoppedIn_ev hA.err _ _ _ hw

theorem showResolve : ResolveFits ShowAllowed 0 where
  tools := by simp [ShowAllowed]
  closure _ _ := by simp [ShowAllowed]
  view _ _ := by simp [ShowAllowed]
  leanexport _ _ _ := by simp [ShowAllowed]
  err _ := by simp [ShowAllowed]

theorem resolveRun_ev {K : ShownRel} (hK : ShownFit K) (h : ByteArray → String) (lim : Limits)
    (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (o : FvdepCore.Index.Operation) (L : Evs) (code : UInt32)
    (hr : ResolveRun h lim 0 TextStopped K c i s o L code) : ∀ y ∈ L, LEv ShowAllowed y :=
  resolveRunIn_ev showResolve hK h lim c i s o L code hr

theorem showServed_ev (h : ByteArray → String) (lim : Limits) (t : Target) :
    ContFit ShowAllowed (ShowServedRun h lim t) := by
  intro c i s evs code hr
  unfold ShowServedRun at hr
  split at hr
  · split at hr
    · exact textStopped_ev _ _ _ hr
    · exact out0_ev _ _ _ hr
    · exact out0_ev _ _ _ hr
  · split at hr
    · exact textStopped_ev _ _ _ hr
    · exact out0_ev _ _ _ hr
    · exact resolveRun_ev (fun x evs2 code2 h2 => out0_ev _ evs2 code2 h2) h lim c i s _ evs code hr

theorem show_covered (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (r : Option UInt32) (hr : Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs r) :
    ∃ rest code, ShowRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact show_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (show_exact h lim a evs code).mp hr⟩

theorem showRun_ev (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (L : Evs)
    (code : UInt32) (hr : ShowRun h lim a L code) : ∀ x ∈ L, LEv ShowAllowed x := by
  unfold ShowRun at hr
  split at hr
  · exact textStopped_ev _ _ _ hr
  · exact selectRun_ev showR1 textStopped_ev (showServed_ev h lim _) hr

/-- U8 R3 `showAllowed`: every effect of every run of `fvdep show`, completed or interrupted, is
one `ShowAllowed` names. -/
theorem show_allowed (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs r → ∀ x ∈ evs, ShowAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := show_covered h lim a evs r hr
  exact (showRun_ev h lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep show`. -/
theorem show_lines (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := show_covered h lim a evs r hr
  exact lines_of_ev (showRun_ev h lim a _ code hl x (List.mem_append_left _ hx)) s hs

/-! ### `brief` -/

theorem briefServed_ev (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId)
    (v : Option Ids.EntryVersion) : ContFit ShowAllowed (BriefServedRun h lim m v) := by
  intro c i s evs code hr
  unfold BriefServedRun at hr
  split at hr
  · exact textStopped_ev _ _ _ hr
  · exact textStopped_ev _ _ _ hr
  · exact resolveRun_ev (fun x evs2 code2 h2 => out0_ev _ evs2 code2 h2) h lim c i s _ evs code hr

theorem brief_covered (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (r : Option UInt32) (hr : Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs r) :
    ∃ rest code, BriefRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact brief_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (brief_exact h lim a evs code).mp hr⟩

theorem briefRun_ev (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (L : Evs)
    (code : UInt32) (hr : BriefRun h lim a L code) : ∀ x ∈ L, LEv ShowAllowed x := by
  unfold BriefRun at hr
  split at hr
  · exact textStopped_ev _ _ _ hr
  · exact selectRun_ev showR1 textStopped_ev (briefServed_ev h lim _ _) hr

/-- U8 R4 `briefAllowed`: every effect of every run of `fvdep brief`, completed or interrupted, is
one `BriefAllowed` names. -/
theorem brief_allowed (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs r →
      ∀ x ∈ evs, BriefAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := brief_covered h lim a evs r hr
  exact (briefRun_ev h lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep brief`. -/
theorem brief_lines (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := brief_covered h lim a evs r hr
  exact lines_of_ev (briefRun_ev h lim a _ code hl x (List.mem_append_left _ hx)) s hs

end FvdepAudit.Workflow.Report.Proof
