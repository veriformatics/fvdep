import FvdepAudit.Workflow.Report.Proof.Trace
import FvdepAudit.Workflow.Scan.Proof.Run

/-! The trace claims over `fvdep scan` (contract `docs/contracts/U12-scan.md` A2, O): every effect
of every run is one `ScanAllowed` names, every text write = escaped lines (R1's part =
`selectRun_ev`, shared with `list`); every run reads at most one library snapshot + at most one
lifecycle record. Each from the run written apart (`scan_exact` + `scan_prefix`). -/

namespace FvdepAudit.Workflow.Scan.Proof

open FvdepCore FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits StatusHead)
open FvdepCore.Workflow.Scan (Args Format)
open FvdepAudit.Workflow.Scan.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepAudit.Workflow.Report.Spec (SelectRun FetchRun DirRun ServedRun AfterNotice)
open FvdepAudit.Workflow.Report.Proof (LEv R1Fits lev_err lev_out lev_quiet StopFit ContFit
  selectRun_ev lines_of_ev)

theorem mem_formats (f : Format) : f ∈ formatsS := by cases f <;> simp [formatsS]

theorem scanR1 : R1Fits ScanAllowed where
  project _ := by simp [ScanAllowed]
  file _ _ := by simp [ScanAllowed]
  parse _ := by simp [ScanAllowed]
  snapshot _ _ := by simp [ScanAllowed]
  err _ := by simp [ScanAllowed]

theorem stopped_ev (json : Bool) : StopFit ScanAllowed (Stopped json) := by
  intro st evs code h x hx
  obtain ⟨rfl, -⟩ := h
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_err scanR1.err _ _
  | true =>
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact lev_err scanR1.err _ _
    · exact lev_quiet _ (by simp [ScanAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

/-- Events all fit. -/
abbrev Fit (evs : Evs) : Prop := ∀ x ∈ evs, LEv ScanAllowed x

theorem finished_ev {json : Bool} {head : StatusHead}
    {files : List (String × List FvdepCore.Scan.Occurrence)} {rs : List FvdepCore.Scan.Row}
    {evs : Evs} {code : UInt32} (h : FinishedS json head files rs evs code) : Fit evs := by
  obtain ⟨rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_err scanR1.err _ _
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_out (fun _ => by simp [ScanAllowed]) _ _
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_quiet _ (by simp [ScanAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem afterReads_ev {json : Bool} {shown : String} {head : StatusHead} {ns : List Index.Notice}
    {i : Index.IndexFile} {files : List (String × List FvdepCore.Scan.Occurrence)} {evs : Evs}
    {code : UInt32} (h : AfterReadsS (Stopped json) json shown head ns i files evs code) :
    Fit evs := by
  unfold AfterReadsS at h
  split at h
  · exact stopped_ev json _ _ _ h
  · unfold ReportS at h
    split at h
    · exact stopped_ev json _ _ _ h
    · exact stopped_ev json _ _ _ h
    · exact stopped_ev json _ _ _ h
    · exact finished_ev h

theorem reads_ev {json : Bool} {dir : Option String} {d : String}
    {K : List (String × List FvdepCore.Scan.Occurrence) → Evs → UInt32 → Prop}
    (hK : ∀ files evs code, K files evs code → Fit evs) :
    ∀ (fs : List Format) (files : List (String × List FvdepCore.Scan.Occurrence)) (evs : Evs)
      (code : UInt32), ReadsS (Stopped json) dir d K fs files evs code → Fit evs
  | [], files, evs, code, h => hK files evs code h
  | f :: fs, files, evs, code, h => by
    obtain ⟨o, rest, rfl, h⟩ := h
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine lev_quiet _ ?_ (fun _ h => by cases h) (fun _ h => by cases h)
      simp only [ScanAllowed]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, f, mem_formats f, rfl⟩)))))))
    cases o with
    | absent => exact reads_ev hK fs files rest code h x hx
    | bytes b =>
      simp only at h
      split at h
      · exact reads_ev hK fs _ rest code h x hx
      · exact stopped_ev json _ _ _ h x hx
    | tooLarge => exact stopped_ev json _ _ _ h x hx
    | nonregular k => exact stopped_ev json _ _ _ h x hx
    | fault r => exact stopped_ev json _ _ _ h x hx

theorem status_ev {json : Bool} {K : Option Lifecycle.Record → Evs → UInt32 → Prop}
    (hK : ∀ r evs code, K r evs code → Fit evs) {evs : Evs} {code : UInt32}
    (h : StatusS (Stopped json) K evs code) : Fit evs := by
  obtain ⟨sid, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (by simp [ScanAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  cases sid with
  | error why => exact stopped_ev json _ _ _ h x hx
  | ok id =>
    obtain ⟨o, rest2, rfl, h⟩ := h
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lev_quiet _ (by simp [ScanAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    split at h
    · exact stopped_ev json _ _ _ h x hx
    · exact hK _ _ _ h x hx
    · exact hK _ _ _ h x hx

theorem place_ev {json : Bool} {K : Evs → UInt32 → Prop} (hK : ∀ evs code, K evs code → Fit evs)
    {p : Place} {evs : Evs} {code : UInt32} (h : PlaceS (Stopped json) K p evs code) : Fit evs := by
  rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · exact stopped_ev json _ _ _ h
  · exact stopped_ev json _ _ _ h
  · exact hK _ _ h

theorem scanRun_ev (lim : Limits) (a : Args) (L : Evs) (code : UInt32) (h : ScanRun lim a L code) :
    Fit L := by
  obtain ⟨r, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (by simp [ScanAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  cases r with
  | error f => exact stopped_ev a.json _ _ _ h x hx
  | ok p =>
    refine place_ev (fun evs code h => ?_) h x hx
    exact
      selectRun_ev scanR1 (stopped_ev a.json)
        (fun _ _ _ _ _ h =>
          status_ev (fun _ _ _ h => reads_ev (fun _ _ _ h => afterReads_ev h) _ _ _ _ h) h)
        h

theorem scan_covered (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs r) :
    ∃ rest code, ScanRun lim a (evs ++ rest) code := by
  cases r with
  | none => exact scan_prefix lim a evs hr
  | some code => exact ⟨[], code, by simpa using (scan_exact lim a evs code).mp hr⟩

/-- U12 A2 `scanAllowed`: every effect of every run of `fvdep scan`, completed or interrupted, is
one `ScanAllowed` names. -/
theorem scan_allowed (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs r → ∀ x ∈ evs, ScanAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := scan_covered lim a evs r hr
  exact (scanRun_ev lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep scan`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem scan_lines (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := scan_covered lim a evs r hr
  exact lines_of_ev (scanRun_ev lim a _ code hl x (List.mem_append_left _ hx)) s hs

/-! ## One snapshot + one status snapshot -/

/-- At most `m` snapshot reads + `n` record reads. -/
def Cnt (m n : Nat) (evs : Evs) : Prop := evs.countP snapshotEv ≤ m ∧ evs.countP recordEv ≤ n

theorem cnt_cons {m n : Nat} {x : FvdepCore.Eff × FvdepCore.Response} {evs : Evs}
    (hs : snapshotEv x = false) (hr : recordEv x = false) (h : Cnt m n evs) :
    Cnt m n (x :: evs) := by
  unfold Cnt at h ⊢
  simp only [List.countP_cons, hs, hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact h

theorem cnt_mono {m n m' n' : Nat} {evs : Evs} (hm : m ≤ m') (hn : n ≤ n') (h : Cnt m n evs) :
    Cnt m' n' evs := ⟨Nat.le_trans h.1 hm, Nat.le_trans h.2 hn⟩

theorem stopped_cnt {json : Bool} {st : Stop} {evs : Evs} {code : UInt32}
    (h : Stopped json st evs code) : Cnt 0 0 evs := by
  obtain ⟨rfl, -⟩ := h
  cases json <;> simp [Cnt, snapshotEv, recordEv]

theorem afterReads_cnt {json : Bool} {shown : String} {head : StatusHead} {ns : List Index.Notice}
    {i : Index.IndexFile} {files : List (String × List FvdepCore.Scan.Occurrence)} {evs : Evs}
    {code : UInt32} (h : AfterReadsS (Stopped json) json shown head ns i files evs code) :
    Cnt 0 0 evs := by
  unfold AfterReadsS at h
  split at h
  · exact stopped_cnt h
  · unfold ReportS at h
    split at h
    · exact stopped_cnt h
    · exact stopped_cnt h
    · exact stopped_cnt h
    · obtain ⟨rest, rfl, h⟩ := h
      refine cnt_cons rfl rfl ?_
      split at h
      · obtain ⟨rfl, -⟩ := h
        simp [Cnt, snapshotEv, recordEv]
      · obtain ⟨rfl, -⟩ := h
        simp [Cnt, snapshotEv, recordEv]

theorem name_ne (f : Format) : nameS f ≠ "lifecycle.json" := by cases f <;> decide

theorem reads_cnt {json : Bool} {dir : Option String} {d : String}
    {K : List (String × List FvdepCore.Scan.Occurrence) → Evs → UInt32 → Prop}
    (hK : ∀ files evs code, K files evs code → Cnt 0 0 evs) :
    ∀ (fs : List Format) (files : List (String × List FvdepCore.Scan.Occurrence)) (evs : Evs)
      (code : UInt32), ReadsS (Stopped json) dir d K fs files evs code → Cnt 0 0 evs
  | [], files, evs, code, h => hK files evs code h
  | f :: fs, files, evs, code, h => by
    obtain ⟨o, rest, rfl, h⟩ := h
    refine cnt_cons rfl (by simp [recordEv, name_ne f]) ?_
    cases o with
    | absent => exact reads_cnt hK fs files rest code h
    | bytes b =>
      simp only at h
      split at h
      · exact reads_cnt hK fs _ rest code h
      · exact stopped_cnt h
    | tooLarge => exact stopped_cnt h
    | nonregular k => exact stopped_cnt h
    | fault r => exact stopped_cnt h

theorem status_cnt {json : Bool} {K : Option Lifecycle.Record → Evs → UInt32 → Prop}
    (hK : ∀ r evs code, K r evs code → Cnt 0 0 evs) {evs : Evs} {code : UInt32}
    (h : StatusS (Stopped json) K evs code) : Cnt 0 1 evs := by
  obtain ⟨sid, rest, rfl, h⟩ := h
  refine cnt_cons rfl rfl ?_
  cases sid with
  | error why => exact cnt_mono (Nat.le_refl _) (Nat.zero_le _) (stopped_cnt h)
  | ok id =>
    obtain ⟨o, rest2, rfl, h⟩ := h
    have h0 : Cnt 0 0 rest2 := by
      split at h
      · exact stopped_cnt h
      · exact hK _ _ _ h
      · exact hK _ _ _ h
    unfold Cnt at h0 ⊢
    simp only [List.countP_cons, snapshotEv, recordEv, decide_true, ↓reduceIte, Bool.false_eq_true]
    omega

theorem afterNotice_cnt {S : StopRel} {K : FvdepAudit.Workflow.Report.Spec.ContRel}
    (hS : ∀ st evs code, S st evs code → Cnt 0 0 evs)
    (hK : ∀ c i s evs code, K c i s evs code → Cnt 0 1 evs) {s : FvdepCore.Oracle.Snap} {evs : Evs}
    {code : UInt32} (h : AfterNotice S K s evs code) : Cnt 0 1 evs := by
  unfold AfterNotice at h
  split at h
  · exact cnt_mono (Nat.le_refl _) (Nat.zero_le _) (hS _ _ _ h)
  · split at h
    · exact cnt_mono (Nat.le_refl _) (Nat.zero_le _) (hS _ _ _ h)
    · exact hK _ _ _ _ _ h

theorem fetch_cnt {S : StopRel} {K : FvdepAudit.Workflow.Report.Spec.ContRel}
    (hS : ∀ st evs code, S st evs code → Cnt 0 0 evs)
    (hK : ∀ c i s evs code, K c i s evs code → Cnt 0 1 evs) {lim : Limits} {pin : Option String}
    {evs : Evs} {code : UInt32} (h : FetchRun S K lim pin evs code) : Cnt 1 1 evs := by
  obtain ⟨r, rest, rfl, h⟩ := h
  have h0 : Cnt 0 1 rest := by
    cases r with
    | ok s =>
      simp only at h
      unfold ServedRun at h
      cases hn : s.notice with
      | some n =>
        simp only [hn] at h
        obtain ⟨rest2, rfl, h⟩ := h
        exact cnt_cons rfl rfl (afterNotice_cnt hS hK h)
      | none =>
        simp only [hn] at h
        exact afterNotice_cnt hS hK h
    | error x =>
      simp only at h
      exact cnt_mono (Nat.le_refl _) (Nat.zero_le _) (hS _ _ _ h)
  unfold Cnt at h0 ⊢
  simp only [List.countP_cons, snapshotEv, recordEv, ↓reduceIte, Bool.false_eq_true]
  omega

theorem select_cnt {S : StopRel} {K : FvdepAudit.Workflow.Report.Spec.ContRel}
    (hS : ∀ st evs code, S st evs code → Cnt 0 0 evs)
    (hK : ∀ c i s evs code, K c i s evs code → Cnt 0 1 evs) {lim : Limits} {p : Option String}
    {evs : Evs} {code : UInt32} (h : SelectRun S K lim p evs code) : Cnt 1 1 evs := by
  obtain ⟨seen, rest, rfl, h⟩ := h
  refine cnt_cons rfl rfl ?_
  split at h
  · exact fetch_cnt hS hK h
  · obtain ⟨o, rest2, rfl, h⟩ := h
    refine cnt_cons rfl (by simp [recordEv]) ?_
    split at h
    · exact cnt_mono (Nat.zero_le _) (Nat.zero_le _) (hS _ _ _ h)
    · obtain ⟨r, rest3, rfl, h⟩ := h
      refine cnt_cons rfl rfl ?_
      split at h
      · exact cnt_mono (Nat.zero_le _) (Nat.zero_le _) (hS _ _ _ h)
      · exact fetch_cnt hS hK h
  · split at h
    · exact cnt_mono (Nat.zero_le _) (Nat.zero_le _) (hS _ _ _ h)
    · exact cnt_mono (Nat.zero_le _) (Nat.zero_le _) (hS _ _ _ h)

theorem scanRun_cnt (lim : Limits) (a : Args) (L : Evs) (code : UInt32) (h : ScanRun lim a L code) :
    Cnt 1 1 L := by
  obtain ⟨r, rest, rfl, h⟩ := h
  refine cnt_cons rfl rfl ?_
  cases r with
  | error f => exact cnt_mono (Nat.zero_le _) (Nat.zero_le _) (stopped_cnt h)
  | ok p =>
    rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact cnt_mono (Nat.zero_le _) (Nat.zero_le _) (stopped_cnt h)
    · exact cnt_mono (Nat.zero_le _) (Nat.zero_le _) (stopped_cnt h)
    · exact
        select_cnt (fun _ _ _ h => stopped_cnt h)
          (fun _ _ _ _ _ h =>
            status_cnt (fun _ _ _ h => reads_cnt (fun _ _ _ h => afterReads_cnt h) _ _ _ _ h) h)
          h

/-- U12 T `scanSnapshot`: every run of `fvdep scan`, completed or interrupted, reads at most one
library snapshot (R1's) + at most one lifecycle record (E2's): every row's candidates + notices
come from that one `index.json` + that one status snapshot (`scanOrder` names how). -/
theorem scan_snapshot (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs r →
      evs.countP snapshotEv ≤ 1 ∧ evs.countP recordEv ≤ 1 := by
  intro hr
  obtain ⟨rest, code, hl⟩ := scan_covered lim a evs r hr
  have h := scanRun_cnt lim a _ code hl
  unfold Cnt at h
  rw [List.countP_append, List.countP_append] at h
  omega

end FvdepAudit.Workflow.Scan.Proof
