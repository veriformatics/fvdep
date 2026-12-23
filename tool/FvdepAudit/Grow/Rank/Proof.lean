import FvdepAudit.Grow.Rank.Spec
import FvdepAudit.Grow.Run.Proof

/-! `fvdep-grow rank` against its relations (contract `docs/contracts/U13-growth.md` K1–K3, I7, F1,
F3, A2): the decision = `DecideS` (K3), a completed run = `RankRun`, an interrupted run a prefix
of one, every effect `RankAllowed` (the requests to K's two host prefixes alone, each into a
staging directory under a root) + every text write = escaped lines. -/

namespace FvdepAudit.Grow.Rank.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Rank
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Run.Proof
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends)

/-! ## The decision -/

/-- K3: a write decision of `rankDecide` = `DecideS`. -/
theorem rank_decide (sha : ByteArray → String) (root : String) (size : Nat) (source : String)
    (f : Fetched) (st : State) (now : Nat) (next : State) (pubs : List Publish) (out : List String)
    (h : rankDecide sha root size source f st now = .write next pubs out) :
    DecideS sha root st now next pubs := by
  unfold rankDecide at h
  split at h
  · cases h
  · rename_i b hb
    cases h
    exact ⟨_, b, rfl, hb, rfl, rfl⟩

/-- K3 (`rankWrites`): the commit's decision — a snapshot fetched at the commit's clock reading that
encodes = the write of exactly those bytes under their digest; one that does not = one line, exit
2. -/
theorem rank_writes (sha : ByteArray → String) (root : String) (size : Nat) (source : String)
    (f : Fetched) (st : State) (now : Nat) :
    (∃ b out,
        encodeSnapshot (snapshotOf size source f now) = .ok b ∧
          rankDecide sha root size source f st now =
            .write { st with ranking := some (sha b) }
              [.file (root ++ "/rankings") (sha b ++ ".json") b] out) ∨
      ∃ e l,
        encodeSnapshot (snapshotOf size source f now) = .error e ∧
          rankDecide sha root size source f st now = .stop [l] 2 := by
  unfold rankDecide
  cases h : encodeSnapshot (snapshotOf size source f now) with
  | error e => exact Or.inr ⟨e, _, rfl, rfl⟩
  | ok b => exact Or.inl ⟨b, _, rfl, rfl⟩

/-! ## One request (I3, I4, I7) -/

theorem digitOf_iff (x : UInt8) (n : Nat) : digitOf x = some n ↔ n ≤ 9 ∧ x.toNat = 48 + n := by
  unfold digitOf
  split
  · simp only [Option.some.injEq]
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

/-- I7: curl's written status, whatever its text. -/
theorem statusOf_iff (b : ByteArray) (code : Nat) :
    (∃ t, statusOf b = some (code, t)) ↔
      ∃ x y z : Nat,
        x ≤ 9 ∧
          y ≤ 9 ∧
          z ≤ 9 ∧
          b.data.toList.map UInt8.toNat = [48 + x, 48 + y, 48 + z] ∧
          code = 100 * x + 10 * y + z := by
  unfold statusOf
  generalize b.data.toList = l
  constructor
  · rintro ⟨t, h⟩
    split at h
    · split at h
      · rename_i x y z ha hb hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h1'⟩ := (digitOf_iff _ _).mp ha
        obtain ⟨h2, h2'⟩ := (digitOf_iff _ _).mp hb
        obtain ⟨h3, h3'⟩ := (digitOf_iff _ _).mp hc
        exact
          ⟨x, y, z, h1, h2, h3, by simp only [List.map_cons, List.map_nil, h1', h2', h3'], h.1.symm⟩
      · cases h
    · cases h
  · rintro ⟨x, y, z, h1, h2, h3, hl, rfl⟩
    rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false, and_true,
        List.nil_eq] at hl
    obtain ⟨hu, hv, hw⟩ := hl
    exact
      ⟨String.ofList ([u, v, w].map fun u => Char.ofNat u.toNat), by
        simp only [(digitOf_iff u x).mpr ⟨h1, hu⟩, (digitOf_iff v y).mpr ⟨h2, hv⟩,
          (digitOf_iff w z).mpr ⟨h3, hw⟩]⟩

theorem statusCause_ok (accepts : List Nat) (o : HttpObs) (code : Nat) :
    statusCause accepts o = .ok code ↔ StatusS accepts o code := by
  constructor
  · intro h
    unfold statusCause at h
    split at h
    · cases h
    · rename_i exit killed out err
      split at h
      · cases h
      · rename_i hk
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i c t hs
            split at h
            · rename_i hm
              cases h
              obtain ⟨x, y, z, h1, h2, h3, hl, hv⟩ := (statusOf_iff out code).mp ⟨t, hs⟩
              have hk' : killed = false := by simpa using hk
              exact ⟨out, err, x, y, z, by rw [hk'], h1, h2, h3, hl, hv, by simpa using hm⟩
            · cases h
        · split at h <;> cases h
  · rintro ⟨out, err, x, y, z, rfl, h1, h2, h3, hl, hv, hm⟩
    obtain ⟨t, ht⟩ := (statusOf_iff out code).mpr ⟨x, y, z, h1, h2, h3, hl, hv⟩
    simp [statusCause, ht, hm]

theorem bodyCause_ok (cap : Nat) (fo : FvdepCore.Project.FileObs) (b : ByteArray) :
    bodyCause cap fo = .ok b ↔ BodyS fo b := by
  unfold BodyS
  cases fo <;> simp [bodyCause, eq_comm]

/-- I3 + I4 + I7 (`requestShape`): a completed request = `RequestRun`. -/
theorem request_shape (cap secs : Nat) (accepts : List Nat) (dir url : String) (evs : Evs)
    (r : Except String ByteArray) :
    Plan.Runs (Rank.request cap secs accepts dir url) evs (some r) →
      RequestRun cap secs accepts dir url evs r := by
  intro h
  unfold request at h
  replace h :=
    (runs_ask _ Grow.Response.http? Grow.Response.http (fit_http _ _ _ _) (fun _ => rfl) _ _ evs r _
          fun _ _ => Iff.rfl).mp
      h
  obtain ⟨o, rest, rfl, h⟩ := h
  refine ⟨o, rest, rfl, ?_⟩
  split at h
  · rename_i c hc
    obtain ⟨rfl, hr⟩ := (Plan.runs_pure_iff _ _ _).mp h
    refine Or.inr ⟨?_, rfl, c, Option.some.inj hr⟩
    rintro ⟨code, hs⟩
    rw [(statusCause_ok accepts o code).mpr hs] at hc
    cases hc
  · rename_i code hc
    rw [runs_fit (fits_file _ _ _)] at h
    obtain ⟨fo, rest', rfl, h⟩ := h
    dsimp only at h
    obtain ⟨rfl, hr⟩ := (Plan.runs_pure_iff _ _ _).mp h
    have hr := Option.some.inj hr
    refine Or.inl ⟨code, fo, (statusCause_ok accepts o code).mp hc, rfl, ?_⟩
    cases hb : bodyCause cap fo with
    | ok b => exact Or.inl ⟨b, (bodyCause_ok cap fo b).mp hb, hr.trans hb⟩
    | error c =>
      refine Or.inr ⟨?_, c, hr.trans hb⟩
      rintro ⟨b, hb'⟩
      rw [(bodyCause_ok cap fo b).mpr hb'] at hb
      cases hb

/-- Every effect of one request: its curl run + the answer's read, both in the staging `dir`. -/
theorem only_request {P : FvdepCore.Eff → Prop} (cap secs : Nat) (accepts : List Nat)
    (dir url : String) (hh : P (.grow (.http url cap secs dir)))
    (hf : P (.file dir answerName cap)) : Only P (request cap secs accepts dir url) := by
  unfold request
  refine only_ask _ _ _ _ hh (.pure _) fun o => ?_
  split
  · exact .pure _
  · refine .step _ _ hf fun r _ => ?_
    split
    · exact .pure _
    · exact .pure _

/-! ## The staging's answer -/

theorem plainName_iff (u : String) : plainName u = true ↔ PlainS u := by
  have hc : u.toList.contains '/' = false ↔ '/' ∉ u.toList := by simp
  unfold plainName PlainS plainComp
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, hc.mp h4, h2, h3⟩
  · rintro ⟨h1, h4, h2, h3⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, hc.mpr h4⟩

/-! ## The runs -/

theorem runs_staged (sha : ByteArray → String) (root : String) (cfg : Config) (src : Cands)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (staged sha root cfg src) evs (some res) ↔ StagedRun sha root cfg src evs res := by
  unfold staged StagedRun
  refine
    runs_ask _ Grow.Response.staged? Grow.Response.staged (fit_stage _) (fun _ => rfl) _ _ evs res _
      fun s rest => ?_
  cases s with
  | error why => simp only [Plan.runs_pure_iff, Option.some.injEq]
  | ok u =>
    dsimp only
    by_cases hp : plainName u = true
    · have hP : PlainS u := (plainName_iff u).mp hp
      simp only [hp, ↓reduceIte, hP, not_true_eq_false, false_and, true_and, false_or]
      rw [Plan.runs_bind_some]
      constructor
      · rintro ⟨evsF, evs₂, r, rfl, hF, hS⟩
        unfold Rank.settle at hS
        rw [runs_fit (C := fun w => .grow (.written w))] at hS
        · obtain ⟨w, post, rfl, hS⟩ := hS
          refine ⟨evsF, w, post, r, rfl, hF, ?_⟩
          cases r with
          | error o => simpa only [Plan.runs_pure_iff, Option.some.injEq, eq_comm] using hS
          | ok f =>
            dsimp only at hS ⊢
            by_cases hk : f.kept = []
            · simp only [hk, List.isEmpty_nil, ↓reduceIte, Plan.runs_pure_iff,
                Option.some.injEq] at hS
              exact Or.inl ⟨hk, hS.1, hS.2⟩
            · have hk' : f.kept.isEmpty = false := by
                cases e : f.kept with
                | nil => exact absurd e hk
                | cons _ _ => rfl
              simp only [hk', Bool.false_eq_true, ↓reduceIte] at hS
              exact Or.inr ⟨hk, (runs_commit _ _ _ _ _).mp hS⟩
        · intro resp
          rw [fits_grow]
          constructor
          · rintro ⟨r, rfl, hr⟩
            obtain ⟨x, rfl⟩ := (fit_unstage _ r).mp hr
            exact ⟨x, rfl⟩
          · rintro ⟨x, rfl⟩
            exact ⟨_, rfl, (fit_unstage _ _).mpr ⟨x, rfl⟩⟩
      · rintro ⟨evsF, w, post, r, rfl, hF, hS⟩
        refine
          ⟨evsF, (.grow (.unstage (root ++ "/stage/" ++ u)), .grow (.written w)) :: post, r, rfl,
            hF, ?_⟩
        unfold Rank.settle
        refine
          Plan.Runs.step _ _ _ _ _ ((fits_grow _ _).mpr ⟨_, rfl, (fit_unstage _ _).mpr ⟨w, rfl⟩⟩) ?_
        cases r with
        | error o =>
          obtain ⟨rfl, rfl⟩ := hS
          exact .done _
        | ok f =>
          dsimp only at hS ⊢
          rcases hS with ⟨hk, rfl, rfl⟩ | ⟨hk, hc⟩
          · simp only [hk, List.isEmpty_nil, ↓reduceIte]
            exact .done _
          · have hk' : f.kept.isEmpty = false := by
              cases e : f.kept with
              | nil => exact absurd e hk
              | cons _ _ => rfl
            simp only [hk', Bool.false_eq_true, ↓reduceIte]
            exact (runs_commit _ _ _ _ _).mpr hc
    · have hP : ¬PlainS u := fun h => hp ((plainName_iff u).mpr h)
      have hf : plainName u = false := by simpa using hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hP, not_false_eq_true, true_and, false_and,
        or_false, Plan.runs_pure_iff, Option.some.injEq]

theorem runs_cand (sha : ByteArray → String) (file : Option String)
    (g : Except Outcome Cands → Plan Outcome) (evs : Evs) (res : Outcome) (P : Cands → Evs → Prop)
    (herr : ∀ o rest, Plan.Runs (g (.error o)) rest (some res) ↔ rest = [] ∧ res = o)
    (hok : ∀ src rest, Plan.Runs (g (.ok src)) rest (some res) ↔ P src rest) :
    Plan.Runs ((candidates sha file).bind g) evs (some res) ↔ CandRun sha file evs res P := by
  cases file with
  | none => exact hok .page evs
  | some f =>
    unfold CandRun
    show Plan.Runs (Plan.step _ fun r => Plan.bind _ g) evs (some res) ↔ _
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
    show Plan.Runs (g (fileSource sha f o)) rest (some res) ↔ _
    cases fileSource sha f o with
    | ok src => exact hok src rest
    | error o' => exact herr o' rest

theorem runs_pure_out (o res : Outcome) (rest : Evs) :
    Plan.Runs (Plan.pure o) rest (some res) ↔ rest = [] ∧ res = o := by
  simp only [Plan.runs_pure_iff, Option.some.injEq, eq_comm]

theorem runs_run (sha : ByteArray → String) (file : Option String) (root : String) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (run sha file root) evs (some res) ↔ BodyRun sha file root evs res := by
  unfold run BodyRun
  refine
    runs_withConfig root _ _ evs res _ _ (fun o rest => runs_pure_out o res rest) fun cfg rest => ?_
  refine
    runs_cand sha file _ rest res _ (fun o rest2 => runs_pure_out o res rest2) fun src rest2 => ?_
  exact
    runs_floorThen root cfg.minFree _ _ rest2 res _ _ (fun o rest3 => runs_pure_out o res rest3)
      fun rest3 => runs_staged sha root cfg src rest3 res

/-- K: a completed run of `rank` = `RankRun`. -/
theorem rank_exact (sha : ByteArray → String) (file : Option String) (evs : Evs) (code : UInt32) :
    Plan.Runs (Rank.plan sha file) evs (some code) ↔ RankRun sha file evs code := by
  unfold Rank.plan RankRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted true evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ =>
              and_congr (runs_run sha file root evs₃ o) (runs_emit o evs₄ code)
  | absent _ => exact runs_emit _ evs₂ code
  | stop o => exact runs_emit o evs₂ code

/-- An interrupted run of `rank` = a prefix of a completed one. -/
theorem rank_prefix (sha : ByteArray → String) (file : Option String) (evs : Evs)
    (h : Plan.Runs (Rank.plan sha file) evs none) :
    ∃ rest code, RankRun sha file (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := runs_extends h
  exact ⟨rest, code, (rank_exact sha file _ code).mp hc⟩

/-! ## Every effect -/

theorem only_get {α : Type} (dir : String) (t0 : Nat) (url : String) (cap : Nat) (accept : List Nat)
    (k : Nat → ByteArray → Plan (Except Outcome α)) (hu : HostS url cap)
    (hk : ∀ c b, Only (FetchS dir) (k c b)) : Only (FetchS dir) (get dir t0 url cap accept k) := by
  unfold Rank.get
  refine only_ask _ _ _ _ (Or.inl rfl) (.pure _) fun t => ?_
  split
  · exact .pure _
  · refine only_ask _ _ _ _ (Or.inr (Or.inl ⟨url, cap, rfl, hu⟩)) (.pure _) fun o => ?_
    split
    · exact .pure _
    · refine .step _ _ (Or.inr (Or.inr ⟨cap, rfl, ?_⟩)) fun r _ => ?_
      · rcases hu with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      split
      · split
        · exact .pure _
        · exact hk _ _
      · exact .pure _

theorem only_counts (dir : String) (t0 : Nat) (start stop : String) :
    ∀ (rs : List Req) (acc : List (String × Nat)),
      Only (FetchS dir) (counts dir t0 start stop rs acc)
  | [], _ => .pure _
  | r :: rs, acc => by
    rw [counts]
    refine only_get _ _ _ _ _ _ (Or.inr ⟨⟨_, rfl⟩, rfl⟩) fun c b => ?_
    split
    · exact .pure _
    · exact only_counts dir t0 start stop rs _

theorem only_window (dir : String) (t0 : Nat) (names : List String) :
    Only (FetchS dir) (window dir t0 names) := by
  unfold window
  refine only_get _ _ _ _ _ _ (Or.inr ⟨⟨_, rfl⟩, rfl⟩) fun _ b => ?_
  split
  · exact .pure _
  · refine only_bind (only_counts _ _ _ _ _ _) fun r => ?_
    split
    · exact .pure _
    · exact .pure _

theorem only_fetch (dir : String) (size : Nat) (src : Cands) :
    Only (FetchS dir) (fetch dir size src) := by
  unfold fetch
  refine only_ask _ _ _ _ (Or.inl rfl) (.pure _) fun t0 => ?_
  split
  · exact only_window _ _ _
  · refine only_get _ _ _ _ _ _ (Or.inl ⟨⟨_, rfl⟩, rfl⟩) fun _ b => ?_
    split
    · exact .pure _
    · exact only_window _ _ _

/-- K1 + K2 + I7 (`fetchAllowed`): every effect of every run of the fetch in `dir`, completed or
interrupted, = one `FetchS` names. -/
theorem fetch_allowed (dir : String) (size : Nat) (src : Cands) (evs : Evs)
    (r : Option (Except Outcome Fetched)) :
    Plan.Runs (Rank.fetch dir size src) evs r → ∀ x ∈ evs, FetchS dir x.1 := fun hr x hx =>
  only_runs (only_fetch dir size src) hr x hx

theorem allowed_lock (r : String) : RankAllowed (.grow (.lock (lockPath r))) := by
  unfold RankAllowed
  exact
    Or.inr
      (Or.inr
        (Or.inr
          (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))))))))))

theorem allowed_unlock (r : String) : RankAllowed (.grow (.unlock (lockPath r))) := by
  unfold RankAllowed
  exact
    Or.inr
      (Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))))))))))))

/-- An event fit for a `rank` run: its effect allowed, a text write = escaped lines. -/
def RankEv (e : FvdepCore.Eff) : Prop := RankAllowed e ∧ LinesE e

theorem rankEv_quiet {e : FvdepCore.Eff} (ha : RankAllowed e) (ho : ∀ s, e ≠ .out s)
    (he : ∀ s, e ≠ .err s) : RankEv e := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem rankEv_grow {e : Grow.Eff} (ha : RankAllowed (.grow e)) : RankEv (.grow e) :=
  rankEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem rankEv_file {d n : String} {c : Nat} (ha : RankAllowed (.file d n c)) :
    RankEv (.file d n c) := rankEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem rankEv_out (ms : List String) : RankEv (.out (Index.Command.lines ms)) := by
  refine ⟨by simp [RankAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
    rfl
  · cases hs

theorem rankEv_err (ms : List String) : RankEv (.err (Index.Command.lines ms)) := by
  refine ⟨by simp [RankAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    rfl

theorem only_emitR (o : Outcome) : Only RankEv (emit o) := only_emit rankEv_out rankEv_err o

theorem fetchS_rank {root u : String} (hP : PlainS u) (e : FvdepCore.Eff)
    (h : FetchS (root ++ "/stage/" ++ u) e) : RankEv e := by
  rcases h with rfl | ⟨url, cap, rfl, hu⟩ | ⟨cap, rfl, hc⟩
  · exact rankEv_grow (by simp [RankAllowed])
  · refine rankEv_grow ?_
    unfold RankAllowed
    exact
      Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨url, cap, root, u, rfl, hP, hu⟩)))))))))
  · refine rankEv_file ?_
    unfold RankAllowed
    exact
      Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root, u, cap, rfl, hP, hc⟩))))))))))

theorem only_staged (sha : ByteArray → String) (root : String) (cfg : Config) (src : Cands) :
    Only RankEv (staged sha root cfg src) := by
  unfold staged
  refine only_ask _ _ _ _ (rankEv_grow (by simp [RankAllowed])) (.pure _) fun s => ?_
  split
  · exact .pure _
  · rename_i u
    split
    · rename_i hp
      have hP : PlainS u := (plainName_iff u).mp hp
      refine only_bind (only_mono (only_fetch _ _ _) (fetchS_rank hP)) fun r => ?_
      unfold Rank.settle
      refine .step _ _ (rankEv_grow ?_) fun _ _ => ?_
      · unfold RankAllowed
        exact
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root, u, rfl, hP⟩)))))))
      split
      · exact .pure _
      · split
        · exact .pure _
        · refine
            only_commit root _ _ (rankEv_grow (allowed_lock root))
              (rankEv_grow (allowed_unlock root)) (rankEv_file (by simp [RankAllowed]))
              (rankEv_grow (by simp [RankAllowed])) (rankEv_grow (by simp [RankAllowed]))
              (fun b => rankEv_grow (by simp [RankAllowed])) (rankEv_grow (by simp [RankAllowed]))
              fun st now next pubs out hd d n b hm => ?_
          obtain ⟨snap, b', -, -, rfl, -⟩ := rank_decide _ _ _ _ _ _ _ _ _ _ hd
          rw [List.mem_singleton] at hm
          cases hm
          exact rankEv_grow (by simp [RankAllowed])
    · exact .pure _

theorem only_plan (sha : ByteArray → String) (file : Option String) :
    Only RankEv (Rank.plan sha file) := by
  unfold Rank.plan
  refine
    only_bind
      (only_rooted true (rankEv_grow (by simp [RankAllowed]))
        (fun _ => rankEv_grow (by simp [RankAllowed])) fun _ => rankEv_grow (by simp [RankAllowed]))
      fun r => ?_
  split
  · rename_i root
    refine only_bind ?_ only_emitR
    unfold run
    refine
      only_withConfig root _ _ (rankEv_file (by simp [RankAllowed])) (fun _ => .pure _) fun cfg =>
        ?_
    refine only_bind ?_ fun c => ?_
    · cases file with
      | none => exact .pure _
      | some f =>
        refine .step _ _ (rankEv_file ?_) fun r _ => ?_
        · unfold RankAllowed
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
        split
        · exact .pure _
        · exact .pure _
    · split
      · exact .pure _
      · exact
          only_floorThen root _ _ _ (rankEv_grow (by simp [RankAllowed])) (fun _ => .pure _)
            (only_staged sha root cfg _)
  · exact only_emitR _
  · exact only_emitR _

/-- Every effect of every run of `rank`, completed or interrupted, = one `RankAllowed` names. -/
theorem rank_allowed (sha : ByteArray → String) (file : Option String) (evs : Evs)
    (r : Option UInt32) : Plan.Runs (Rank.plan sha file) evs r → ∀ x ∈ evs, RankAllowed x.1 :=
  fun hr x hx => (only_runs (only_plan sha file) hr x hx).1

/-- Interface §1's line rule for `rank`: every text write = lines, each ending in LF, with no
Unicode `Cc` character inside a line. -/
theorem rank_lines (sha : ByteArray → String) (file : Option String) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Rank.plan sha file) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨ms, rfl⟩ := (only_runs (only_plan sha file) hr x hx).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Grow.Rank.Proof
