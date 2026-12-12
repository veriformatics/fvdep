import FvdepAudit.Lifecycle.Classify.Proof
import FvdepAudit.Workflow.Report.Proof.Trace

/-! `fvdep diff`'s runs (contract `docs/contracts/U11-updates.md` D1–D3): a complete run =
`DiffRun` (the operands' usage stops, R1, both memberships before any resolution, each active
version through R3's resolution at its own module index, D2's write with T2's relation:
`classify_exact`), an interrupted run = a prefix of one; every effect = one `DiffAllowed` names,
every text write = lines. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (DiffArgs Side Member)
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Index.Command.Spec (Out)

theorem nodesOfIndex_eq (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) :
    FvdepCore.Lifecycle.nodesOfIndex i m = nodesIndexS i m := rfl

/-- D2's first line = the relation's line written apart. -/
theorem diffHead_iff (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (u v : Ids.EntryVersion)
    (l : String) : DiffHeadS i m u v l ↔ l = FvdepCore.Workflow.Report.diffHead i m u v := by
  unfold DiffHeadS FvdepCore.Workflow.Report.diffHead
  rw [nodesOfIndex_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [(FvdepAudit.Lifecycle.Classify.Proof.classify_exact _ u v r).mpr hr]
  · rintro rfl
    exact ⟨_, (FvdepAudit.Lifecycle.Classify.Proof.classify_exact _ u v _).mp rfl, rfl⟩

theorem runs_diffOut (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (u v : Ids.EntryVersion)
    (a b : Side) (evs : Evs) (code : UInt32) :
    Plan.Runs
        (.step
          (.out (FvdepCore.Index.Command.lines (FvdepCore.Workflow.Report.diffOut i m u v a b)))
          fun _ => .pure 0)
        evs (some code) ↔
      DiffOutS i m u v a b evs code := by
  rw [runs_out0]
  unfold DiffOutS FvdepCore.Workflow.Report.diffOut
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (diffHead_iff i m u v _).mpr rfl, rfl, rfl⟩
  · rintro ⟨l, hl, rfl, rfl⟩
    rw [(diffHead_iff i m u v l).mp hl]
    exact ⟨rfl, rfl⟩

/-- A side continuation whose runs are `K`. -/
abbrev SideOk (k : Side → Plan UInt32) (K : Side → Evs → UInt32 → Prop) : Prop :=
  ∀ x evs code, Plan.Runs (k x) evs (some code) ↔ K x evs code

theorem runs_side {k : Side → Plan UInt32} {K : Side → Evs → UInt32 → Prop} (hK : SideOk k K)
    (h : ByteArray → String) (lim : Limits) (n : Nat) (c : Ids.Commit)
    (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap) (mb : Member) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.side h lim n c i s k mb) evs (some code) ↔
      SideRun h lim n c i s K mb evs code := by
  cases mb with
  | active o =>
    exact
      runs_resolve runs_textStop (fun x evs2 code2 => hK (.active x) evs2 code2) h lim n c i s o evs
        code
  | removed r => exact hK (.removed r) evs code

theorem runs_diffServed (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId)
    (u v : Ids.EntryVersion) :
    ContOk (FvdepCore.Workflow.Report.diffServed h lim m u v) (DiffServedRun h lim m u v) := by
  intro c i s evs code
  unfold FvdepCore.Workflow.Report.diffServed DiffServedRun
  cases FvdepCore.Workflow.Report.member i m u with
  | none => exact runs_textStop _ evs code
  | some a =>
    cases FvdepCore.Workflow.Report.member i m v with
    | none => exact runs_textStop _ evs code
    | some b =>
      exact
        runs_side
          (fun x evs1 code1 =>
            runs_side (fun y evs2 code2 => runs_diffOut i m u v x y evs2 code2) h lim 1 c i s b evs1
              code1)
          h lim 0 c i s a evs code

/-- U11 D1: a completed run of `fvdep diff` = exactly `DiffRun`. -/
theorem diff_exact (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs (some code) ↔
      DiffRun h lim a evs code := by
  unfold FvdepCore.Workflow.Report.diffPlan DiffRun
  cases Ids.ModuleId.parse a.id with
  | none => exact runs_textStop _ evs code
  | some m =>
    cases Ids.EntryVersion.parse a.fromVer with
    | none => exact runs_textStop _ evs code
    | some u =>
      cases Ids.EntryVersion.parse a.toVer with
      | none => exact runs_textStop _ evs code
      | some v =>
        by_cases huv : u = v
        · subst huv
          simp only [beq_self_eq_true, ↓reduceIte]
          exact runs_textStop _ evs code
        · have hb : (u == v) = false := by simpa using huv
          simp only [hb, huv, Bool.false_eq_true, ↓reduceIte]
          exact runs_select runs_textStop (runs_diffServed h lim m u v) lim none evs code

/-- U11 D1: an interrupted run of `fvdep diff` = a prefix of a complete one. -/
theorem diff_prefix (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs none) :
    ∃ rest code, DiffRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (diff_exact h lim a _ code).mp hc⟩

/-! ### The trace -/

theorem diffR1 : R1Fits DiffAllowed where
  project _ := by simp [DiffAllowed]
  file _ _ := by simp [DiffAllowed]
  parse _ := by simp [DiffAllowed]
  snapshot _ _ := by simp [DiffAllowed]
  err _ := by simp [DiffAllowed]

theorem diffResolve (n : Nat) (hn : n ≤ 1) : ResolveFits DiffAllowed n where
  tools := by simp [DiffAllowed]
  closure t rs := by
    unfold DiffAllowed
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨n, t, rs, hn, rfl⟩)))))
  view t rs := by
    unfold DiffAllowed
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, t, rs, hn, rfl⟩))))))
  leanexport w im rs := by
    unfold DiffAllowed
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, w, im, rs, hn, rfl⟩)))))))
  err _ := by simp [DiffAllowed]

theorem diffOut_ev (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (u v : Ids.EntryVersion)
    (a b : Side) (evs : Evs) (code : UInt32) (hr : DiffOutS i m u v a b evs code) :
    ∀ y ∈ evs, LEv DiffAllowed y := by
  obtain ⟨l, -, rfl, -⟩ := hr
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  exact lev_out (fun _ => by simp [DiffAllowed]) _ _

theorem sideRun_ev {n : Nat} (hn : n ≤ 1) {K : Side → Evs → UInt32 → Prop}
    (hK : ∀ x evs code, K x evs code → ∀ y ∈ evs, LEv DiffAllowed y) (h : ByteArray → String)
    (lim : Limits) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (mb : Member) (L : Evs) (code : UInt32) (hr : SideRun h lim n c i s K mb L code) :
    ∀ y ∈ L, LEv DiffAllowed y := by
  cases mb with
  | active o =>
    exact
      resolveRunIn_ev (diffResolve n hn) (fun x evs2 code2 h2 => hK _ evs2 code2 h2) h lim c i s o L
        code hr
  | removed r => exact hK _ L code hr

theorem diffServed_ev (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId)
    (u v : Ids.EntryVersion) : ContFit DiffAllowed (DiffServedRun h lim m u v) := by
  intro c i s evs code hr
  unfold DiffServedRun at hr
  split at hr
  · exact textStoppedIn_ev diffR1.err _ _ _ hr
  · exact textStoppedIn_ev diffR1.err _ _ _ hr
  · exact
      sideRun_ev (Nat.zero_le 1)
        (fun x evs1 code1 h1 =>
          sideRun_ev (Nat.le_refl 1) (fun y evs2 code2 h2 => diffOut_ev i m u v x y evs2 code2 h2) h
            lim c i s _ evs1 code1 h1)
        h lim c i s _ evs code hr

theorem diff_covered (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs)
    (r : Option UInt32) (hr : Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs r) :
    ∃ rest code, DiffRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact diff_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (diff_exact h lim a evs code).mp hr⟩

theorem diffRun_ev (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (L : Evs) (code : UInt32)
    (hr : DiffRun h lim a L code) : ∀ x ∈ L, LEv DiffAllowed x := by
  unfold DiffRun at hr
  split at hr
  · exact textStoppedIn_ev diffR1.err _ _ _ hr
  · exact textStoppedIn_ev diffR1.err _ _ _ hr
  · exact textStoppedIn_ev diffR1.err _ _ _ hr
  · split at hr
    · exact textStoppedIn_ev diffR1.err _ _ _ hr
    · exact selectRun_ev diffR1 (textStoppedIn_ev diffR1.err) (diffServed_ev h lim _ _ _) hr

/-- U11 D3 `diffAllowed`: every effect of every run of `fvdep diff`, completed or interrupted, is
one `DiffAllowed` names. -/
theorem diff_allowed (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs r → ∀ x ∈ evs, DiffAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := diff_covered h lim a evs r hr
  exact (diffRun_ev h lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep diff`. -/
theorem diff_lines (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := diff_covered h lim a evs r hr
  exact lines_of_ev (diffRun_ev h lim a _ code hl x (List.mem_append_left _ hx)) s hs

end FvdepAudit.Workflow.Report.Proof
