import FvdepAudit.Grow.Finish.Proof.Run
import FvdepAudit.Grow.Judging.Proof.Bridge
import FvdepAudit.Grow.Start.Proof.Run

/-! `fvdep-grow admit` against its relation (contract `docs/contracts/U13-growth.md` A2, A4, A5,
A10, B6, C2, F1, F3, G1–G3, I3, R0–R4, S1, S3–S5): a completed run = `GrowAdmitRun`, an
interrupted run a prefix of one. -/

namespace FvdepAudit.Grow.Judging.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Ids (Commit)
open FvdepCore.Index (IndexFile)
open FvdepCore.Grow.Classify (Class)
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Judging.Spec FvdepAudit.Grow.Run.Proof
  FvdepAudit.Grow.Overview.Spec FvdepAudit.Grow.Drop.Spec
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends runs_then)
open FvdepAudit.Grow.Overview.Proof (runs_out)
open FvdepAudit.Grow.Rank.Spec (PlainS)
open FvdepAudit.Grow.Rank.Proof (plainName_iff)

theorem fit_admitDir (r : String) (n : Nat) (resp : Grow.Response) :
    Grow.Fits (.admitDir r n) resp ↔ ∃ x, resp = .staged x := by cases resp <;> simp [Grow.Fits]

theorem fit_reclaim (r : String) (n : Nat) (resp : Grow.Response) :
    Grow.Fits (.reclaim r n) resp ↔ ∃ x, resp = .written x := by cases resp <;> simp [Grow.Fits]

theorem fit_admitCache (d : String) (resp : Grow.Response) :
    Grow.Fits (.admitCache d) resp ↔ ∃ x, resp = .written x := by cases resp <;> simp [Grow.Fits]

/-- A growth effect answered `written`, its answer unread, then `k`. -/
theorem runs_written {α : Type} (e : Grow.Eff) (he : ∀ r, Grow.Fits e r ↔ ∃ x, r = .written x)
    (k : Plan α) (evs : Evs) (v : α) :
    Plan.Runs (.step (.grow e) fun _ => k) evs (some v) ↔
      ∃ w rest, evs = (.grow e, .grow (.written w)) :: rest ∧ Plan.Runs k rest (some v) := by
  refine runs_fit (C := fun w => .grow (.written w)) (fun resp => ?_) _ evs v
  rw [fits_grow]
  constructor
  · rintro ⟨r, rfl, hr⟩
    obtain ⟨y, rfl⟩ := (he r).mp hr
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl, (he _).mpr ⟨y, rfl⟩⟩

/-- C5: the lines at once (none = no write), then `k` = `ProgressS`. -/
theorem runs_progress (ls : List String) (k : Plan Outcome) (evs : Evs) (res : Outcome)
    (P : Evs → Prop) (hk : ∀ rest, Plan.Runs k rest (some res) ↔ P rest) :
    Plan.Runs (Judging.progress ls k) evs (some res) ↔ ProgressS ls evs P := by
  unfold Judging.progress ProgressS
  cases ls with
  | nil => simp [hk]
  | cons l
    ls =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, ne_eq,
      not_false_eq_true, true_and, false_or]
    rw [runs_then (fun resp => Plan.fits_err _ resp)]
    exact exists_congr fun rest => and_congr_right fun _ => hk rest

/-- A2 + C2: the commit over the class, then the exit = `CommittedS`. -/
theorem runs_committed (root : String) (cfg : Config) (n : Nat) (tip : Commit) (c : Class)
    (out : List String) (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.committed root cfg n tip c out record rh items d) evs (some res) ↔
      CommittedS root cfg n tip c out record rh items d evs res := by
  unfold Judging.committed CommittedS
  have hd :
    Judging.decide cfg n tip c out record rh items d = decideS cfg n tip c out record rh items d :=
    funext fun st => funext fun now => decide_eq cfg n tip c out record rh items d st now
  rw [hd, Plan.runs_bind_some]
  constructor
  · rintro ⟨evs₁, evs₂, o, rfl, h1, h2⟩
    obtain ⟨rfl, h⟩ := (Plan.runs_pure_iff _ _ _).mp h2
    refine ⟨o, ?_, ?_⟩
    · rw [List.append_nil]
      exact
        (runs_commitOn root _ (fun _ => true) _ _ evs₁ o
              (fun rest => rest = [] ∧ o = refusal [internalText "the state's read"]) fun rest =>
              runs_out _ rest o).mp
          h1
    · rw [← exitAs_eq]
      exact Option.some.inj h
  · rintro ⟨o, h1, rfl⟩
    refine
      ⟨evs, [], o, (List.append_nil evs).symm,
        (runs_commitOn root _ (fun _ => true) _ _ evs o
              (fun rest => rest = [] ∧ o = refusal [internalText "the state's read"]) fun rest =>
              runs_out _ rest o).mpr
          h1,
        ?_⟩
    rw [← exitAs_eq]
    exact .done _

/-- A5 past the admission = `JudgedS`. -/
theorem runs_judged (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item)
    (d : Dirs) (dir : String) (j : Admit.Bridge.Judged) (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.judged sha root cfg n a tip idx hex items d dir j) evs (some res) ↔
      JudgedS sha root cfg n a tip idx hex items d dir j evs res := by
  unfold Judging.judged JudgedS
  refine runs_progress _ _ evs res _ fun rest => ?_
  exact
    FvdepAudit.Grow.Start.Proof.runs_unstageThen dir _ rest res _ fun rest2 =>
      runs_committed root cfg n tip _ _ _ _ items d rest2 res

/-- G2 + A10 in the admission directory = `ClonedS`. -/
theorem runs_cloned (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item)
    (d : Dirs) (dir : String) (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.cloned sha root cfg n a tip idx hex items d dir) evs (some res) ↔
      ClonedS sha root cfg n a tip idx hex items d dir evs res := by
  unfold Judging.cloned ClonedS Judging.gitRun Judging.judgeOf Judging.treeOf Judging.cacheOf
    Judging.cloneArgs Judging.checkoutArgs
  refine
    runs_ask _ Grow.Response.git? Grow.Response.git (fit_gitRun _ _ _ _) (fun _ => rfl) _ _ evs res
      _ fun o rest => ?_
  rw [gitDone_eq]
  cases doneS o with
  | error why => exact FvdepAudit.Grow.Start.Proof.runs_unstage_out dir _ rest res
  | ok u =>
    dsimp only
    refine
      runs_ask _ Grow.Response.git? Grow.Response.git (fit_gitRun _ _ _ _) (fun _ => rfl) _ _ rest
        res _ fun o2 rest2 => ?_
    rw [gitDone_eq]
    cases doneS o2 with
    | error why => exact FvdepAudit.Grow.Start.Proof.runs_unstage_out dir _ rest2 res
    | ok u2 =>
      dsimp only
      refine
        runs_ask _ Grow.Response.written? Grow.Response.written (fit_admitCache _) (fun _ => rfl) _
          _ rest2 res _ fun w rest3 => ?_
      cases w with
      | error why => exact FvdepAudit.Grow.Start.Proof.runs_unstage_out dir _ rest3 res
      | ok u3 =>
        dsimp only
        rw [Plan.runs_bind_some]
        exact
          exists_congr fun evsJ =>
            exists_congr fun rest4 =>
              exists_congr fun j =>
                and_congr_right fun _ =>
                  and_congr_right fun _ =>
                    runs_judged sha root cfg n a tip idx hex items d dir j rest4 res

/-- A5: the admission directory's answer = `PreparedS`'s last step. -/
theorem runs_staged (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item)
    (d : Dirs) (s : Except String String) (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.staged sha root cfg n a tip idx hex items d s) evs (some res) ↔
      match s with
      | .error why => evs = [] ∧ res = refusal [Judging.admitDirText root why]
      | .ok u =>
        PlainS u ∧ ClonedS sha root cfg n a tip idx hex items d (root ++ "/admit/" ++ u) evs res ∨
          ¬PlainS u ∧ evs = [] ∧ res = refusal [internalText "the admission directory"] := by
  cases s with
  | error why => exact runs_out _ evs res
  | ok u =>
    unfold Judging.staged
    dsimp only
    split
    · rename_i h
      refine
        (runs_cloned sha root cfg n a tip idx hex items d (Judging.admitDir root u) evs res).trans
          ?_
      constructor
      · intro hc
        exact Or.inl ⟨(plainName_iff u).mp h, hc⟩
      · rintro (⟨_, hc⟩ | ⟨hf, _⟩)
        · exact hc
        · exact absurd ((plainName_iff u).mp h) hf
    · rename_i h
      refine (runs_out _ evs res).trans ?_
      constructor
      · rintro ⟨rfl, rfl⟩
        exact Or.inr ⟨fun hP => h ((plainName_iff u).mpr hP), rfl, rfl⟩
      · rintro (⟨ht, _⟩ | ⟨_, rfl, rfl⟩)
        · exact absurd ((plainName_iff u).mpr ht) h
        · exact ⟨rfl, rfl⟩

/-- A5 past the re-hash = `PreparedS`. -/
theorem runs_prepared (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.prepared sha root cfg n a tip idx hex) evs (some res) ↔
      PreparedS sha root cfg n a tip idx hex evs res := by
  unfold Judging.prepared PreparedS
  refine
    FvdepAudit.Grow.Overview.Proof.runs_dirsOf root n _ evs res
      (fun d rest =>
        DropS sha root n rest res fun items rest2 =>
          FloorRun root cfg.minFree rest2 (fun x rest3 => rest3 = [] ∧ res = x) fun rest3 =>
            Asked (.admitDir root n) Grow.Response.staged rest3 fun s rest4 =>
              match s with
              | .error why => rest4 = [] ∧ res = refusal [Judging.admitDirText root why]
              | .ok u =>
                PlainS u ∧
                    ClonedS sha root cfg n a tip idx hex items d (root ++ "/admit/" ++ u) rest4
                      res ∨
                  ¬PlainS u ∧ rest4 = [] ∧ res = refusal [internalText "the admission directory"])
      fun d rest => ?_
  refine FvdepAudit.Grow.Drop.Proof.runs_intake sha root n _ rest res _ fun items rest2 => ?_
  refine
    runs_floorThen root cfg.minFree Plan.pure _ rest2 res (fun x rest3 => rest3 = [] ∧ res = x) _
      (fun o rest3 => runs_out o rest3 res) fun rest3 => ?_
  exact
    runs_ask _ Grow.Response.staged? Grow.Response.staged (fit_admitDir _ _) (fun _ => rfl) _ _
      rest3 res _ fun s rest4 => runs_staged sha root cfg n a tip idx hex items d s rest4 res

/-- A5 + I3: a stored input's read = `InputS`. -/
theorem runs_readInput (sha : ByteArray → String) (root : String) (n : Nat) (a : Attempt)
    (name : String) (cap : Nat) (k : ByteArray → Plan Outcome) (evs : Evs) (res : Outcome)
    (P : ByteArray → Evs → Prop) (hk : ∀ b rest, Plan.Runs (k b) rest (some res) ↔ P b rest) :
    Plan.Runs (Judging.readInput sha root n a name cap k) evs (some res) ↔
      InputS sha root n a name cap evs res P := by
  unfold Judging.readInput InputS
  cases Judging.storedSha a name with
  | none => exact runs_out _ evs res
  | some h =>
    dsimp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
    cases o with
    | bytes b =>
      dsimp only
      by_cases hb : sha b = h
      · simp only [hb, beq_self_eq_true, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and,
          or_false]
        exact hk b rest
      · have hb' : (sha b == h) = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte, hb, false_and, false_or, ne_eq,
          not_false_eq_true, true_and]
        exact runs_out _ rest res
    | absent => exact runs_out _ rest res
    | nonregular k => exact runs_out _ rest res
    | tooLarge => exact runs_out _ rest res
    | fault why => exact runs_out _ rest res

/-- A5 + I2 + I3: the re-hash's package = the answer read for the target, at its version. -/
theorem grow_admit_package (t : String) (b : ByteArray) (e : Text.Eco) (h : String) :
    Judging.packageOf t b = some (e, h) →
      ∃ x v d,
        Text.Target.parse t = some x ∧
          x.ver = some v ∧
          Registry.answerOf ⟨x.eco, x.pkg, x.ver⟩ 200 b = .found v d ∧
          e = x.eco ∧ h = d.digest := by
  unfold Judging.packageOf
  intro hp
  split at hp
  · rename_i x hx
    split at hp
    · rename_i v d ha
      split at hp
      · rename_i hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        exact ⟨x, v, d, hx, by simpa using hv, ha, rfl, rfl⟩
      · exact absurd hp (by simp)
    · exact absurd hp (by simp)
  · exact absurd hp (by simp)

/-- A5 + I3: the re-hash = `RehashS`. -/
theorem runs_rehash (sha sha512 : ByteArray → String) (root : String) (n : Nat) (a : Attempt)
    (k : String → Plan Outcome) (evs : Evs) (res : Outcome) (P : String → Evs → Prop)
    (hk : ∀ hex rest, Plan.Runs (k hex) rest (some res) ↔ P hex rest) :
    Plan.Runs (Judging.rehash sha sha512 root n a k) evs (some res) ↔
      RehashS sha sha512 root n a evs res P := by
  unfold Judging.rehash RehashS
  refine runs_readInput sha root n a "registry.json" _ _ evs res _ fun r rest => ?_
  rcases Judging.packageOf a.target r with _ | ⟨e, want⟩
  · exact runs_out _ rest res
  · dsimp only
    refine runs_readInput sha root n a (Registry.file e) _ _ rest res _ fun t rest2 => ?_
    by_cases ht : Registry.identity sha sha512 e t = want
    · simp only [ht, beq_self_eq_true, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and,
        or_false]
      exact hk want rest2
    · have ht' : (Registry.identity sha sha512 e t == want) = false := by simpa using ht
      simp only [ht', Bool.false_eq_true, ↓reduceIte, ht, false_and, false_or, ne_eq,
        not_false_eq_true, true_and]
      exact runs_out _ rest2 res

/-- A5 past G3 = `CheckedS`. -/
theorem runs_checked (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.checked sha sha512 root cfg n a tip) evs (some res) ↔
      CheckedS sha sha512 root cfg n a tip evs res := by
  unfold Judging.checked CheckedS
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evsB =>
      exists_congr fun rest =>
        exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases r with
  | error o => exact runs_out o rest res
  | ok idx =>
    exact
      runs_rehash sha sha512 root n a _ rest res _ fun hex rest2 =>
        runs_prepared sha root cfg n a tip idx hex rest2 res

/-- A5 under the admit lock = `HeldS`. -/
theorem runs_held (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.held sha sha512 root cfg n a) evs (some res) ↔
      HeldS sha sha512 root cfg n a evs res := by
  unfold Judging.held HeldS Judging.gitRun
  rw [runs_written _ (fit_reclaim _ _)]
  refine exists_congr fun w => exists_congr fun rest => and_congr_right fun _ => ?_
  refine
    runs_ask _ Grow.Response.git? Grow.Response.git (fit_gitRun _ _ _ _) (fun _ => rfl) _ _ rest res
      _ fun o rest2 => ?_
  rw [tipOf_eq]
  cases tipS root n o with
  | error l => exact runs_out _ rest2 res
  | ok tip =>
    dsimp only
    refine
      runs_ask _ Grow.Response.git? Grow.Response.git (fit_gitRun _ _ _ _) (fun _ => rfl) _ _ rest2
        res _ fun o2 rest3 => ?_
    rw [descends_eq]
    cases descendsS root n (toString a.base) (toString tip) o2 with
    | error l => exact runs_out _ rest3 res
    | ok u =>
      dsimp only
      refine
        runs_ask _ Grow.Response.git? Grow.Response.git (fit_gitRun _ _ _ _) (fun _ => rfl) _ _
          rest3 res _ fun o3 rest4 => ?_
      rw [deltaOf_eq]
      cases deltaS root o3 with
      | error l => exact runs_out _ rest4 res
      | ok q =>
        cases q with
        | some p => exact runs_committed root cfg n tip _ _ _ _ _ _ rest4 res
        | none => exact runs_checked sha sha512 root cfg n a tip rest4 res

/-- S3 + A5: the admit lock + its release = `LockedS`. -/
theorem runs_locked (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.locked sha sha512 root cfg n a) evs (some res) ↔
      LockedS sha sha512 root cfg n a evs res := by
  unfold Judging.locked LockedS
  have hp : pathOf root (Judging.lockRel n) = admitLockS root n := rfl
  rw [hp]
  refine
    runs_ask _ Grow.Response.lock? Grow.Response.lock (fit_lock _) (fun _ => rfl) _ _ evs res _
      fun l rest => ?_
  cases l with
  | busy => exact runs_out _ rest res
  | fault why => exact runs_out _ rest res
  | held =>
    dsimp only
    rw [Plan.runs_bind_some]
    constructor
    · rintro ⟨evsH, evs₂, o, rfl, h1, h2⟩
      obtain ⟨u, rest', rfl, h3⟩ := (runs_written _ (fit_unlock _) _ evs₂ res).mp h2
      obtain ⟨rfl, h4⟩ := (Plan.runs_pure_iff _ _ _).mp h3
      obtain rfl := Option.some.inj h4
      exact ⟨evsH, u, rfl, (runs_held sha sha512 root cfg n a evsH res).mp h1⟩
    · rintro ⟨evsH, u, rfl, hH⟩
      exact
        ⟨evsH, _, res, rfl, (runs_held sha sha512 root cfg n a evsH res).mpr hH,
          (runs_written _ (fit_unlock _) _ _ res).mpr ⟨u, [], rfl, .done _⟩⟩

/-- The preflight = `FromS`. -/
theorem runs_fromState (sha sha512 : ByteArray → String) (root : String) (n : Nat) (st : State)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (Judging.fromState sha sha512 root n st) evs (some res) ↔
      FromS sha sha512 root n st evs res := by
  unfold Judging.fromState FromS
  refine runs_withConfig root _ _ evs res _ _ (fun o rest => runs_out o rest res) fun cfg rest => ?_
  refine
    runs_clockThen st _ _ rest res (fun x rest2 => rest2 = [] ∧ res = x) _
      (fun x rest2 => runs_out x rest2 res) fun now rest2 => ?_
  rw [FvdepAudit.Grow.Finish.Proof.exists_fence]
  cases fence false st.attempts n now with
  | error s => exact runs_out _ rest2 res
  | ok a => exact runs_locked sha sha512 root cfg n a rest2 res

/-- Over the root = `RunS`. -/
theorem runs_run (sha sha512 : ByteArray → String) (root : String) (n : Nat) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (Judging.run sha sha512 root n) evs (some res) ↔ RunS sha sha512 root n evs res := by
  unfold Judging.run RunS
  exact
    runs_withState root _ _ evs res (fun x rest => rest = [] ∧ res = x)
      (fun _ st rest => FromS sha sha512 root n st rest res) (fun x rest => runs_out x rest res)
      fun _ st rest => runs_fromState sha sha512 root n st rest res

/-- A5 (`growAdmitOrder`): a completed run of `admit <n>` = `GrowAdmitRun`. -/
theorem grow_admit_exact (sha sha512 : ByteArray → String) (n : Nat) (evs : Evs) (code : UInt32) :
    Plan.Runs (Judging.plan sha sha512 n) evs (some code) ↔ GrowAdmitRun sha sha512 n evs code := by
  unfold Judging.plan GrowAdmitRun
  exact
    runs_overRoot true _ _ evs code
      (fun _ rest => Emitted (refusal [internalText "the root"]) rest code)
      (fun root => RunS sha sha512 root n) (fun root rest => runs_noRoot root rest code)
      fun root rest o => runs_run sha sha512 root n rest o

/-- A5 (`growAdmitPrefix`): an interrupted run of `admit <n>` = a prefix of a completed one. -/
theorem grow_admit_prefix (sha sha512 : ByteArray → String) (n : Nat) (evs : Evs)
    (h : Plan.Runs (Judging.plan sha sha512 n) evs none) :
    ∃ rest code, GrowAdmitRun sha sha512 n (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := runs_extends h
  exact ⟨rest, code, (grow_admit_exact sha sha512 n _ code).mp hc⟩

end FvdepAudit.Grow.Judging.Proof
