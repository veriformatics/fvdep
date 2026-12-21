import FvdepAudit.Grow.Budget.Proof
import FvdepAudit.Grow.Next.Proof
import FvdepAudit.Grow.Overview.Spec

/-! `fvdep-grow status` against its relations (contract `docs/contracts/U13-growth.md` C4, G4, F2,
F3, S1, S4–S6, B1, B6): the report = `reportS` (`judge_exact`), a completed run = `StatusRun`, an
interrupted run a prefix of one, every effect one `StatusAllowed` names, every text write escaped
lines. -/

namespace FvdepAudit.Grow.Overview.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Overview
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Next.Spec FvdepAudit.Grow.Overview.Spec
  FvdepAudit.Grow.Run.Proof
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends)

/-! ## The report -/

/-- C4 + G4 + F2 + F3 (`growStatusReport`): the shipped report = `reportS`. -/
theorem judge_exact (cfg : Config) (st : State) (snap : Option Snapshot) (s : Seen) :
    FvdepCore.Grow.Overview.judge cfg st snap s = reportS cfg st snap s := by
  unfold FvdepCore.Grow.Overview.judge reportS
  rw [FvdepAudit.Grow.Budget.Proof.used_eq]
  rfl

theorem render_code (root : String) (r : Report) :
    (render root r).code = if r.damaged = [] then 0 else 2 := by
  show code r = _
  unfold code
  by_cases h : r.damaged = []
  · simp [h]
  · simp [h]

theorem reported_iff (root : String) (r : Report) (res : Outcome) :
    Reported root r res ↔ res = render root r := by
  unfold Reported
  rw [← render_code]
  generalize render root r = o
  obtain ⟨a, b, c⟩ := res
  obtain ⟨a', b', c'⟩ := o
  simp only [Outcome.mk.injEq]

/-! ## The run -/

theorem fit_git (repo : String) (args : List String) (c s : Nat) (x : Grow.Response) :
    Grow.Fits (.git repo args c s) x ↔ ∃ o, x = .git o := by cases x <;> simp [Grow.Fits]

theorem fit_list (r : String) (rel : List String) (c : Nat) (x : Grow.Response) :
    Grow.Fits (.list r rel c) x ↔ ∃ l, x = .listed l := by cases x <;> simp [Grow.Fits]

theorem runs_out (o : Outcome) (rest : Evs) (res : Outcome) :
    Plan.Runs (Plan.pure o) rest (some res) ↔ rest = [] ∧ res = o :=
  FvdepAudit.Grow.Next.Proof.runs_out o rest res

theorem runs_gitRead (root : String) (sub : List String) (cap : Nat) (k : GitObs → Plan Outcome)
    (evs : Evs) (res : Outcome) (P : GitObs → Evs → Prop)
    (hk : ∀ o rest, Plan.Runs (k o) rest (some res) ↔ P o rest) :
    Plan.Runs (gitRead root sub cap k) evs (some res) ↔ GitS root sub cap evs P := by
  unfold gitRead GitS
  exact runs_ask _ _ Grow.Response.git (fit_git _ _ _ _) (fun _ => rfl) _ _ evs res _ hk

theorem runs_repoRead (root : String) (k : Repo → Plan Outcome) (evs : Evs) (res : Outcome)
    (P : Repo → Evs → Prop) (hk : ∀ r rest, Plan.Runs (k r) rest (some res) ↔ P r rest) :
    Plan.Runs (repoRead root k) evs (some res) ↔ RepoRun root evs res P := by
  unfold repoRead RepoRun
  refine
    runs_ask _ _ Grow.Response.examine (fit_examine _) (fun _ => rfl) _ _ evs res _ fun x rest => ?_
  have hgit :
    Plan.Runs
        (gitRead root Base.mainArgs Base.mainCap fun o =>
          match Base.mainSeen root o with
          | .error l => .pure (refusal [l])
          | .ok main =>
            gitRead root refsArgs refsCap fun o =>
              match refsSeen root o with
              | .error l => .pure (refusal [l])
              | .ok refs =>
                match main with
                | none => k (.read none refs [])
                | some h =>
                  gitRead root (mergedArgs h) refsCap fun o =>
                    match refsSeen root o with
                    | .error l => .pure (refusal [l])
                    | .ok ms => k (.read (some h) refs ms))
        rest (some res) ↔
      GitS root mainSubS 64 rest fun o rest2 =>
        match Base.mainSeen root o with
        | .error l => rest2 = [] ∧ res = refusal [l]
        | .ok main =>
          GitS root refsSubS 16777216 rest2 fun o rest3 =>
            match refsSeen root o with
            | .error l => rest3 = [] ∧ res = refusal [l]
            | .ok refs =>
              match main with
              | none => P (.read none refs []) rest3
              | some h =>
                GitS root (mergedSubS h) 16777216 rest3 fun o rest4 =>
                  match refsSeen root o with
                  | .error l => rest4 = [] ∧ res = refusal [l]
                  | .ok ms => P (.read (some h) refs ms) rest4 := by
    refine runs_gitRead _ _ _ _ rest res _ fun o rest2 => ?_
    cases Base.mainSeen root o with
    | error l => exact runs_out _ rest2 res
    | ok main =>
      refine runs_gitRead _ _ _ _ rest2 res _ fun o rest3 => ?_
      cases refsSeen root o with
      | error l => exact runs_out _ rest3 res
      | ok refs =>
        cases main with
        | none => exact hk _ rest3
        | some h =>
          refine runs_gitRead _ _ _ _ rest3 res _ fun o rest4 => ?_
          cases refsSeen root o with
          | error l => exact runs_out _ rest4 res
          | ok ms => exact hk _ rest4
  cases x with
  | absent =>
    simp only [ne_eq, not_true_eq_false, false_and, or_false, true_and]
    exact hk .absent rest
  | dir =>
    simp only [reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    exact hgit
  | other =>
    simp only [reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    exact hgit
  | fault
    why =>
    simp only [reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    exact hgit

theorem runs_listing (root : String) (rel : List String) (cap : Nat) (k : Dir → Plan Outcome)
    (evs : Evs) (res : Outcome) (P : Dir → Evs → Prop)
    (hk : ∀ d rest, Plan.Runs (k d) rest (some res) ↔ P d rest) :
    Plan.Runs (listing root rel cap k) evs (some res) ↔ ListRun root rel cap evs res P := by
  unfold listing ListRun
  refine
    runs_ask _ _ Grow.Response.listed (fit_list _ _ _) (fun _ => rfl) _ _ evs res _ fun l rest => ?_
  cases l with
  | absent => exact hk _ rest
  | notDir => exact hk _ rest
  | over => exact runs_out _ rest res
  | fault why => exact runs_out _ rest res
  | entries es => exact hk _ rest

theorem listRun_congr (root : String) (rel : List String) (cap : Nat) (evs : Evs) (res : Outcome)
    {P Q : Dir → Evs → Prop} (h : ∀ d rest, P d rest ↔ Q d rest) :
    ListRun root rel cap evs res P ↔ ListRun root rel cap evs res Q := by
  unfold ListRun Asked
  refine exists_congr fun l => exists_congr fun rest => and_congr_right fun _ => ?_
  cases l with
  | absent => exact h _ rest
  | notDir => exact h _ rest
  | over => exact Iff.rfl
  | fault why => exact Iff.rfl
  | entries es => exact h _ rest

theorem dirsRun_congr (root : String) (res : Outcome) :
    ∀ (as : List Attempt) (evs : Evs) {P Q : List Dirs → Evs → Prop},
      (∀ ds rest, P ds rest ↔ Q ds rest) → (DirsRun root res as P evs ↔ DirsRun root res as Q evs)
  | [], evs, _, _, h => h [] evs
  | a :: as, evs, P, Q, h => by
    simp only [DirsRun]
    exact
      listRun_congr _ _ _ evs res fun i rest =>
        listRun_congr _ _ _ rest res fun r rest2 =>
          listRun_congr _ _ _ rest2 res fun f rest3 =>
            dirsRun_congr root res as rest3 fun ds rest4 => h (⟨i, r, f⟩ :: ds) rest4

/-- F3: attempt `n`'s three listings, then `k` with them. -/
theorem runs_dirsOf (root : String) (n : Nat) (k : Dirs → Plan Outcome) (evs : Evs) (res : Outcome)
    (P : Dirs → Evs → Prop) (hk : ∀ d rest, Plan.Runs (k d) rest (some res) ↔ P d rest) :
    Plan.Runs (dirsOf root n k) evs (some res) ↔
      ListRun root ["attempts", toString n, "inputs"] 4096 evs res fun i rest =>
        ListRun root ["attempts", toString n, "record"] 4096 rest res fun r rest2 =>
          ListRun root ["attempts", toString n, "record", "files"] 4096 rest2 res fun f rest3 =>
            P ⟨i, r, f⟩ rest3 := by
  unfold dirsOf
  refine runs_listing _ _ _ _ evs res _ fun i rest => ?_
  refine runs_listing _ _ _ _ rest res _ fun r rest2 => ?_
  exact runs_listing _ _ _ _ rest2 res _ fun f rest3 => hk _ rest3

theorem runs_dirsGo (root : String) (k : List Dirs → Plan Outcome) (res : Outcome) :
    ∀ (as : List Attempt) (acc : List Dirs) (evs : Evs),
      Plan.Runs (dirsGo root k as acc) evs (some res) ↔
        DirsRun root res as (fun ds rest => Plan.Runs (k (acc.reverse ++ ds)) rest (some res)) evs
  | [], acc, evs => by simp only [dirsGo, DirsRun, List.append_nil]
  | a :: as, acc, evs => by
    simp only [dirsGo, dirsOf, DirsRun]
    refine runs_listing _ _ _ _ evs res _ fun i rest => ?_
    refine runs_listing _ _ _ _ rest res _ fun r rest2 => ?_
    refine runs_listing _ _ _ _ rest2 res _ fun f rest3 => ?_
    rw [runs_dirsGo root k res as (⟨i, r, f⟩ :: acc) rest3]
    refine dirsRun_congr root res as rest3 fun ds rest4 => ?_
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem runs_atNow (root : String) (cfg : Config) (st : State) (snap : Option Snapshot) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (atNow root cfg st snap) evs (some res) ↔ AtRun root cfg st snap evs res := by
  unfold atNow AtRun
  refine runs_ask _ _ Grow.Response.now fit_now (fun _ => rfl) _ _ evs res _ fun now rest => ?_
  cases clockStop st now with
  | some m => exact runs_out _ rest res
  | none =>
    refine
      runs_ask _ _ Grow.Response.free (fit_free _) (fun _ => rfl) _ _ rest res _ fun fr rest2 => ?_
    cases fr with
    | error why => exact runs_out _ rest2 res
    | ok f =>
      refine runs_repoRead _ _ rest2 res _ fun repo rest3 => ?_
      refine runs_listing _ _ _ _ rest3 res _ fun la rest4 => ?_
      rw [runs_dirsGo]
      refine dirsRun_congr root res st.attempts rest4 fun ds rest5 => ?_
      rw [List.reverse_nil, List.nil_append, runs_out, reported_iff]

theorem runs_run (sha : ByteArray → String) (root : String) (evs : Evs) (res : Outcome) :
    Plan.Runs (run sha root) evs (some res) ↔ ReportRun sha root evs res := by
  unfold run ReportRun
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  dsimp only
  cases readState o with
  | damaged why => exact runs_out _ rest res
  | absent =>
    exact
      runs_withConfig root _ _ rest res _ _ (fun o' rest2 => runs_out o' rest2 res) fun cfg rest2 =>
        FvdepAudit.Grow.Next.Proof.runs_withSnapshot sha root State.empty _ rest2 res _
          fun snap rest3 => runs_atNow root cfg State.empty snap rest3 res
  | valid st =>
    exact
      runs_withConfig root _ _ rest res _ _ (fun o' rest2 => runs_out o' rest2 res) fun cfg rest2 =>
        FvdepAudit.Grow.Next.Proof.runs_withSnapshot sha root st _ rest2 res _ fun snap rest3 =>
          runs_atNow root cfg st snap rest3 res

/-- C4 (`growStatusOrder`): a completed run of `status` = `StatusRun`. -/
theorem plan_exact (sha : ByteArray → String) (evs : Evs) (code : UInt32) :
    Plan.Runs (Overview.plan sha) evs (some code) ↔ StatusRun sha evs code := by
  unfold Overview.plan StatusRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted false evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ => and_congr (runs_run sha root evs₃ o) (runs_emit o evs₄ code)
  | absent root => exact runs_emit _ evs₂ code
  | stop o => exact runs_emit o evs₂ code

/-- C4 (`growStatusPrefix`): an interrupted run of `status` = a prefix of a completed one. -/
theorem plan_prefix (sha : ByteArray → String) (evs : Evs)
    (h : Plan.Runs (Overview.plan sha) evs none) :
    ∃ rest code, StatusRun sha (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := runs_extends h
  exact ⟨rest, code, (plan_exact sha _ code).mp hc⟩

/-! ## The effects -/

/-- An event fit for a `status` run: its effect allowed, a text write = escaped lines. -/
def StatusEv (e : FvdepCore.Eff) : Prop := StatusAllowed e ∧ LinesE e

theorem statusEv_quiet {e : FvdepCore.Eff} (ha : StatusAllowed e) (ho : ∀ s, e ≠ .out s)
    (he : ∀ s, e ≠ .err s) : StatusEv e := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem statusEv_grow {e : Grow.Eff} (ha : StatusAllowed (.grow e)) : StatusEv (.grow e) :=
  statusEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem statusEv_file {d n : String} {c : Nat} (ha : StatusAllowed (.file d n c)) :
    StatusEv (.file d n c) := statusEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem statusEv_out (ms : List String) : StatusEv (.out (Index.Command.lines ms)) := by
  refine ⟨by simp [StatusAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
    rfl
  · cases hs

theorem statusEv_err (ms : List String) : StatusEv (.err (Index.Command.lines ms)) := by
  refine ⟨by simp [StatusAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    rfl

theorem allowed_git (root : String) (sub : List String) (cap : Nat)
    (h :
      sub = Base.mainArgs ∧ cap = Base.mainCap ∨
        sub = refsArgs ∧ cap = refsCap ∨ (∃ x, sub = mergedArgs x) ∧ cap = refsCap) :
    StatusAllowed (.grow (.git (Base.repo root) (Base.args root sub) cap Base.secs)) := by
  have hg : StatusGitS (.grow (.git (Base.repo root) (Base.args root sub) cap Base.secs)) := by
    refine ⟨root, sub, cap, rfl, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨x, rfl⟩, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨x, rfl⟩, rfl⟩)
  unfold StatusAllowed
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg)))))))

theorem allowed_dirs (root n : String) :
    StatusAllowed (.grow (.list root ["attempts", n, "inputs"] dirCap)) ∧
      StatusAllowed (.grow (.list root ["attempts", n, "record"] dirCap)) ∧
      StatusAllowed (.grow (.list root ["attempts", n, "record", "files"] dirCap)) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold StatusAllowed <;>
    refine
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
  · exact ⟨root, n, Or.inl rfl⟩
  · exact ⟨root, n, Or.inr (Or.inl rfl)⟩
  · exact ⟨root, n, Or.inr (Or.inr rfl)⟩

theorem only_gitRead {P : FvdepCore.Eff → Prop} (root : String) (sub : List String) (cap : Nat)
    (k : GitObs → Plan Outcome)
    (hg : P (.grow (.git (Base.repo root) (Base.args root sub) cap Base.secs)))
    (hk : ∀ o, Only P (k o)) : Only P (gitRead root sub cap k) := by
  unfold gitRead
  exact only_ask _ _ _ _ hg (.pure _) hk

theorem only_repoRead {P : FvdepCore.Eff → Prop} (root : String) (k : Repo → Plan Outcome)
    (hex : P (.grow (.examine (Base.repo root))))
    (hg :
      ∀ sub cap,
        (sub = Base.mainArgs ∧ cap = Base.mainCap ∨
            sub = refsArgs ∧ cap = refsCap ∨ (∃ x, sub = mergedArgs x) ∧ cap = refsCap) →
          P (.grow (.git (Base.repo root) (Base.args root sub) cap Base.secs)))
    (hk : ∀ r, Only P (k r)) : Only P (repoRead root k) := by
  unfold repoRead
  refine only_ask _ _ _ _ hex (.pure _) fun x => ?_
  split
  · exact hk _
  · refine only_gitRead _ _ _ _ (hg _ _ (Or.inl ⟨rfl, rfl⟩)) fun o => ?_
    split
    · exact .pure _
    · refine only_gitRead _ _ _ _ (hg _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))) fun o => ?_
      split
      · exact .pure _
      · split
        · exact hk _
        · refine only_gitRead _ _ _ _ (hg _ _ (Or.inr (Or.inr ⟨⟨_, rfl⟩, rfl⟩))) fun o => ?_
          split
          · exact .pure _
          · exact hk _

theorem only_listing {P : FvdepCore.Eff → Prop} (root : String) (rel : List String) (cap : Nat)
    (k : Dir → Plan Outcome) (hl : P (.grow (.list root rel cap))) (hk : ∀ d, Only P (k d)) :
    Only P (listing root rel cap k) := by
  unfold listing
  refine only_ask _ _ _ _ hl (.pure _) fun l => ?_
  cases l with
  | absent => exact hk _
  | notDir => exact hk _
  | over => exact .pure _
  | fault _ => exact .pure _
  | entries _ => exact hk _

theorem only_dirsOf {P : FvdepCore.Eff → Prop} (root : String) (n : Nat) (k : Dirs → Plan Outcome)
    (hl :
      P (.grow (.list root ["attempts", toString n, "inputs"] dirCap)) ∧
        P (.grow (.list root ["attempts", toString n, "record"] dirCap)) ∧
        P (.grow (.list root ["attempts", toString n, "record", "files"] dirCap)))
    (hk : ∀ d, Only P (k d)) : Only P (dirsOf root n k) := by
  unfold dirsOf
  exact
    only_listing _ _ _ _ hl.1 fun _ =>
      only_listing _ _ _ _ hl.2.1 fun _ => only_listing _ _ _ _ hl.2.2 fun _ => hk _

theorem only_dirsGo {P : FvdepCore.Eff → Prop} (root : String) (k : List Dirs → Plan Outcome)
    (hl :
      ∀ n,
        P (.grow (.list root ["attempts", n, "inputs"] dirCap)) ∧
          P (.grow (.list root ["attempts", n, "record"] dirCap)) ∧
          P (.grow (.list root ["attempts", n, "record", "files"] dirCap)))
    (hk : ∀ ds, Only P (k ds)) :
    ∀ (as : List Attempt) (acc : List Dirs), Only P (dirsGo root k as acc)
  | [], _ => hk _
  | a :: as, acc => by
    simp only [dirsGo]
    exact only_dirsOf root a.n _ (hl _) fun _ => only_dirsGo root k hl hk as _

theorem only_atNow (root : String) (cfg : Config) (st : State) (snap : Option Snapshot) :
    Only StatusEv (atNow root cfg st snap) := by
  unfold atNow
  refine only_ask _ _ _ _ (statusEv_grow (by simp [StatusAllowed])) (.pure _) fun now => ?_
  split
  · exact .pure _
  · refine only_ask _ _ _ _ (statusEv_grow (by simp [StatusAllowed])) (.pure _) fun fr => ?_
    split
    · exact .pure _
    · refine
        only_repoRead _ _ (statusEv_grow (by simp [StatusAllowed]))
          (fun sub cap h => statusEv_grow (allowed_git root sub cap h)) fun _ => ?_
      refine only_listing _ _ _ _ (statusEv_grow (by simp [StatusAllowed, attemptsCap])) fun _ => ?_
      exact
        only_dirsGo _ _
          (fun n =>
            ⟨statusEv_grow (allowed_dirs root n).1, statusEv_grow (allowed_dirs root n).2.1,
              statusEv_grow (allowed_dirs root n).2.2⟩)
          (fun _ => .pure _) _ _

theorem only_run (sha : ByteArray → String) (root : String) : Only StatusEv (run sha root) := by
  unfold run
  refine .step _ _ (statusEv_file (by simp [StatusAllowed])) fun o _ => ?_
  split
  · split
    · exact .pure _
    · exact
        only_withConfig root _ _ (statusEv_file (by simp [StatusAllowed])) (fun _ => .pure _)
          fun _ =>
          FvdepAudit.Grow.Next.Proof.only_withSnapshot sha root _ _
            (fun d => statusEv_file (by simp [StatusAllowed])) fun _ => only_atNow _ _ _ _
    · exact
        only_withConfig root _ _ (statusEv_file (by simp [StatusAllowed])) (fun _ => .pure _)
          fun _ =>
          FvdepAudit.Grow.Next.Proof.only_withSnapshot sha root _ _
            (fun d => statusEv_file (by simp [StatusAllowed])) fun _ => only_atNow _ _ _ _
  · exact .pure _

/-- Every effect of `status` = one `StatusAllowed` names, every text write = escaped lines. -/
theorem only_plan (sha : ByteArray → String) : Only StatusEv (Overview.plan sha) := by
  unfold Overview.plan
  refine
    only_bind
      (FvdepAudit.Grow.Next.Proof.only_rooted_ro (statusEv_grow (by simp [StatusAllowed])) fun _ =>
        statusEv_grow (by simp [StatusAllowed]))
      fun r => ?_
  split
  · exact only_bind (only_run sha _) (only_emit statusEv_out statusEv_err)
  · exact only_emit statusEv_out statusEv_err _
  · exact only_emit statusEv_out statusEv_err _

/-- C4 + N2 (`growStatusAllowed`): every effect of every run of `status`, completed or interrupted,
= one `StatusAllowed` names. -/
theorem status_allowed (sha : ByteArray → String) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (Overview.plan sha) evs r → ∀ x ∈ evs, StatusAllowed x.1 := fun hr x hx =>
  (only_runs (only_plan sha) hr x hx).1

/-- Interface §1's line rule for `status` (`growStatusLines`): every text write = lines, each
ending in LF, with no Unicode `Cc` character inside a line. -/
theorem status_lines (sha : ByteArray → String) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (Overview.plan sha) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨ms, rfl⟩ := (only_runs (only_plan sha) hr x hx).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Grow.Overview.Proof
