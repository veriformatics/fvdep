import FvdepAudit.Grow.Run.Spec
import FvdepAudit.Index.Command.Proof.Basic

/-! `fvdep-grow`'s shared plan pieces against their relations (contract
`docs/contracts/U13-growth.md` S1, S3, S5, S7, A2, B6, F1, F3): the deciders `rootOk`, `clockStop`,
`capacityStop` + `floorStop` = their rules (`RootS`, `ClockOkS`, `CapOkS`, `FloorOkS`), a
completed run of `emit`, `rooted`, `withConfig`, `floorThen` + `commit` = `Emitted`, `RootedRun`,
`ConfigRun`, `FloorRun`, `CommitRun`. -/

namespace FvdepAudit.Grow.Run.Proof

open FvdepCore FvdepCore.Grow
open FvdepAudit.Grow.Run.Spec
open FvdepAudit.Index.Command.Proof (runs_fit)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## One growth effect -/

theorem fits_grow (e : Grow.Eff) (resp : FvdepCore.Response) :
    FvdepCore.Fits (.grow e) resp ↔ ∃ r, resp = .grow r ∧ Grow.Fits e r := by
  cases resp <;> simp [FvdepCore.Fits]

theorem fits_file (d n : String) (c : Nat) (resp : FvdepCore.Response) :
    FvdepCore.Fits (.file d n c) resp ↔ ∃ r, resp = .file r := by
  cases resp <;> simp [FvdepCore.Fits]

theorem runs_ask {α β : Type} (e : Grow.Eff) (proj : Grow.Response → Option β)
    (inj : β → Grow.Response) (hfit : ∀ r, Grow.Fits e r ↔ ∃ x, r = inj x)
    (hproj : ∀ x, proj (inj x) = some x) (other : Plan α) (k : β → Plan α) (evs : Evs) (v : α)
    (P : β → Evs → Prop) (hk : ∀ x rest, Plan.Runs (k x) rest (some v) ↔ P x rest) :
    Plan.Runs (ask e proj other k) evs (some v) ↔ Asked e inj evs P := by
  unfold ask Asked
  rw [runs_fit (C := fun x => .grow (inj x))]
  · simp only [hproj, hk]
  · intro resp
    rw [fits_grow]
    constructor
    · rintro ⟨r, rfl, hr⟩
      obtain ⟨x, rfl⟩ := (hfit r).mp hr
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨inj x, rfl, (hfit _).mpr ⟨x, rfl⟩⟩

theorem fit_setting (r : Grow.Response) : Grow.Fits .setting r ↔ ∃ x, r = .setting x := by
  cases r <;> simp [Grow.Fits]

theorem fit_examine (p : String) (r : Grow.Response) :
    Grow.Fits (.examine p) r ↔ ∃ x, r = .examine x := by cases r <;> simp [Grow.Fits]

theorem fit_mkroot (p : String) (r : Grow.Response) :
    Grow.Fits (.mkroot p) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

theorem fit_now (r : Grow.Response) : Grow.Fits .now r ↔ ∃ x, r = .now x := by
  cases r <;> simp [Grow.Fits]

theorem fit_lock (p : String) (r : Grow.Response) : Grow.Fits (.lock p) r ↔ ∃ x, r = .lock x := by
  cases r <;> simp [Grow.Fits]

theorem fit_unlock (p : String) (r : Grow.Response) :
    Grow.Fits (.unlock p) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

theorem fit_putState (p : String) (b : ByteArray) (r : Grow.Response) :
    Grow.Fits (.putState p b) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

theorem fit_free (p : String) (r : Grow.Response) : Grow.Fits (.free p) r ↔ ∃ x, r = .free x := by
  cases r <;> simp [Grow.Fits]

theorem fit_stage (p : String) (r : Grow.Response) :
    Grow.Fits (.stage p) r ↔ ∃ x, r = .staged x := by cases r <;> simp [Grow.Fits]

theorem fit_unstage (p : String) (r : Grow.Response) :
    Grow.Fits (.unstage p) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

theorem fit_http (u : String) (c s : Nat) (d : String) (r : Grow.Response) :
    Grow.Fits (.http u c s d) r ↔ ∃ x, r = .http x := by cases r <;> simp [Grow.Fits]

theorem fit_mono (r : Grow.Response) : Grow.Fits .mono r ↔ ∃ x, r = .mono x := by
  cases r <;> simp [Grow.Fits]

theorem fit_publish (d n : String) (b : ByteArray) (r : Grow.Response) :
    Grow.Fits (.publish d n b) r ↔ ∃ x, r = .published x := by cases r <;> simp [Grow.Fits]

theorem fit_sweep (p : String) (r : Grow.Response) :
    Grow.Fits (.sweep p) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

/-! ## S1's root form -/

/-- A component as S1 judges it. -/
def PlainC (c : List Char) : Prop := c ≠ [] ∧ '/' ∉ c ∧ c ≠ ['.'] ∧ c ≠ ['.', '.']

theorem plainComp_iff (cur : List Char) (h : '/' ∉ cur) :
    plainComp cur = true ↔ PlainC cur.reverse := by
  unfold plainComp PlainC
  constructor
  · intro hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne,
      ne_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    refine ⟨by simpa using h1, by simpa using h, ?_, ?_⟩
    · intro e
      apply h2
      have := congrArg List.reverse e
      simpa using this
    · intro e
      apply h3
      have := congrArg List.reverse e
      simpa using this
  · rintro ⟨h1, -, h2, h3⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq]
    refine ⟨⟨by simpa using h1, ?_⟩, ?_⟩
    · intro e
      apply h2
      rw [e]
      rfl
    · intro e
      apply h3
      rw [e]
      rfl

theorem flatMap_slash_head {ps : List (List Char)} {c : Char} {cs : List Char}
    (h : ps.flatMap (fun q => '/' :: q) = c :: cs) : c = '/' := by
  cases ps with
  | nil => simp at h
  | cons q qs =>
    simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at h
    exact h.1.symm

/-- `plainFrom` read as components: `cur` (reversed) + the rest of its component, then `/` before
each later component, each plain. -/
theorem plainFrom_iff (cs cur : List Char) (hcur : '/' ∉ cur) :
    plainFrom cs cur = true ↔
      ∃ (p : List Char) (ps : List (List Char)),
        PlainC (cur.reverse ++ p) ∧
          (∀ q ∈ ps, PlainC q) ∧ cs = p ++ ps.flatMap fun q => '/' :: q := by
  induction cs generalizing cur with
  | nil =>
    simp only [plainFrom]
    rw [plainComp_iff cur hcur]
    constructor
    · intro h
      exact ⟨[], [], by simpa using h, by simp, by simp⟩
    · rintro ⟨p, ps, hp, -, he⟩
      have h1 : p = [] := (List.append_eq_nil_iff.mp he.symm).1
      subst h1
      simpa using hp
  | cons c cs ih =>
    by_cases hc : c = '/'
    · subst hc
      simp only [plainFrom, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
      rw [plainComp_iff cur hcur, ih [] (by simp)]
      constructor
      · rintro ⟨h0, p, ps, hp, hps, rfl⟩
        refine ⟨[], p :: ps, by simpa using h0, ?_, by simp⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa using hp
        · exact hps q hq
      · rintro ⟨p, ps, hp, hps, he⟩
        cases p with
        | cons d p' =>
          simp only [List.cons_append, List.cons.injEq] at he
          have hd : d = '/' := he.1.symm
          subst hd
          exact absurd (by simp) hp.2.1
        | nil =>
          cases ps with
          | nil => simp at he
          | cons q
            qs =>
            simp only [List.nil_append, List.flatMap_cons, List.cons_append, List.cons.injEq,
              true_and] at he
            refine ⟨by simpa using hp, q, qs, ?_, fun x hx => hps x (List.mem_cons_of_mem q hx), he⟩
            simpa using hps q (List.mem_cons_self ..)
    · have hb : (c == '/') = false := by simpa using hc
      simp only [plainFrom, hb, Bool.false_eq_true, ↓reduceIte]
      have hc' : '/' ∉ c :: cur := by
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hc h.symm, hcur⟩
      rw [ih (c :: cur) hc']
      constructor
      · rintro ⟨p, ps, hp, hps, rfl⟩
        exact ⟨c :: p, ps, by simpa using hp, hps, by simp⟩
      · rintro ⟨p, ps, hp, hps, he⟩
        cases p with
        | nil =>
          simp only [List.nil_append] at he
          exact absurd (flatMap_slash_head he.symm) hc
        | cons d p' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨p', ps, by simpa using hp, hps, rfl⟩

/-- S1: `rootOk` = `RootS`. -/
theorem rootOk_iff (s : String) : rootOk s = true ↔ RootS s := by
  unfold rootOk RootS
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  split
  · rename_i rest heq
    rw [heq, plainFrom_iff rest [] (by simp)]
    constructor
    · rintro ⟨p, ps, hp, hps, rfl⟩
      refine ⟨p :: ps, by simp, ?_, by simp⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simpa [PlainC] using hp
      · exact hps q hq
    · rintro ⟨cs, hne, hall, he⟩
      cases cs with
      | nil => exact absurd rfl hne
      | cons q
        qs =>
        simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at he
        exact
          ⟨q, qs, by simpa [PlainC] using hall q (List.mem_cons_self ..), fun x hx =>
            hall x (List.mem_cons_of_mem q hx), he⟩
  · rename_i hno
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro cs hne _ he
    cases cs with
    | nil => exact hne rfl
    | cons q qs =>
      simp only [List.flatMap_cons, List.cons_append] at he
      exact hno _ he

/-! ## B6's clock rule -/

theorem foldl_max_le (xs : List Nat) (a n : Nat) :
    xs.foldl max a ≤ n ↔ a ≤ n ∧ ∀ x ∈ xs, x ≤ n := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs
    ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem inputTime_eq (i : Input) : Input.time i = inputTimeS i := by cases i <;> rfl

theorem attempt_latest_le (a : Attempt) (n : Nat) :
    a.latest ≤ n ↔
      ∀
        t ∈
          a.started ::
            ((a.ended.map (·.time)).toList ++ a.stops.map (·.time) ++ a.inputs.map inputTimeS),
        t ≤ n := by
  unfold Attempt.latest
  rw [foldl_max_le]
  cases a.ended with
  | none =>
    simp only [Nat.max_le, Nat.zero_le, and_true, List.mem_append, List.mem_map, List.mem_cons,
      Option.map_none, Option.toList_none, List.not_mem_nil, false_or, forall_eq_or_imp,
      inputTime_eq]
  | some
    e =>
    simp only [Nat.max_le, List.mem_append, List.mem_map, List.mem_cons, Option.map_some,
      Option.toList_some, List.not_mem_nil, or_false, forall_eq_or_imp, inputTime_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun t ht => ?_⟩
      rcases ht with (rfl | ht) | ht
      · exact h2
      · exact h3 t (Or.inl ht)
      · exact h3 t (Or.inr ht)
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2 _ (Or.inl (Or.inl rfl))⟩, fun t ht => ?_⟩
      rcases ht with ht | ht
      · exact h2 t (Or.inl (Or.inr ht))
      · exact h2 t (Or.inr ht)

theorem latest_le (st : State) (n : Nat) : latest st ≤ n ↔ ∀ t ∈ timesS st, t ≤ n := by
  unfold latest timesS
  rw [foldl_max_le]
  simp only [Nat.zero_le, true_and, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · intro h t ht
    rcases ht with ⟨q, hq, rfl⟩ | ⟨a, ha, ht⟩
    · exact h _ (Or.inl ⟨q, hq, rfl⟩)
    · exact (attempt_latest_le a n).mp (h _ (Or.inr ⟨a, ha, rfl⟩)) t ht
  · intro h x hx
    rcases hx with ⟨q, hq, rfl⟩ | ⟨a, ha, rfl⟩
    · exact h _ (Or.inl ⟨q, hq, rfl⟩)
    · exact (attempt_latest_le a n).mpr fun t ht => h t (Or.inr ⟨a, ha, ht⟩)

/-- B6: `clockStop` refuses nothing iff `ClockOkS`. -/
theorem clockStop_none (st : State) (now : Nat) : clockStop st now = none ↔ ClockOkS st now := by
  unfold clockStop ClockOkS
  rw [← latest_le]
  by_cases h1 : now < latest st
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h
    omega
  · by_cases h2 : Text.maxTime < now
    · simp only [h1, h2, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _
      simp only [Text.maxTime] at h2
      omega
    · simp only [h1, h2, ↓reduceIte, true_iff]
      simp only [Text.maxTime] at h2
      omega

/-! ## S7's capacity rule -/

/-- S7: `capacityStop` refuses nothing iff `CapOkS`. -/
theorem capacityStop_none (next : State) (size : Nat) :
    capacityStop next size = none ↔ CapOkS next size := by
  unfold capacityStop CapOkS
  by_cases h1 : stateCap < size
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h
    simp only [stateCap] at h1
    omega
  · simp only [h1, ↓reduceIte]
    have hc : size ≤ 16777216 := by
      simp only [stateCap] at h1
      omega
    simp only [hc, true_and]
    cases hf : next.attempts.find? (·.ended.isNone) with
    | none =>
      simp only [true_iff]
      intro a ha hn
      have := List.find?_eq_none.mp hf a ha
      simp [hn] at this
    | some a =>
      simp only
      have hmem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      by_cases h2 : stateCap - headroom < size
      · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff, Classical.not_forall]
        refine ⟨a, hmem, by simpa using hp, ?_⟩
        simp only [stateCap, headroom] at h2
        omega
      · simp only [h2, ↓reduceIte, true_iff]
        intro _ _ _
        simp only [stateCap, headroom] at h2
        omega

/-! ## The relations -/

theorem runs_stopE (ms : List String) (c : UInt32) (evs : Evs) (code : UInt32) :
    Plan.Runs (Index.Command.stop ms c) evs (some code) ↔
      evs = (if ms = [] then [] else [(.err (Out ms), .done)]) ∧ code = c := by
  unfold Index.Command.stop
  cases ms with
  | nil => simp only [List.isEmpty_nil, ↓reduceIte, Plan.runs_pure_iff, Option.some.injEq]
  | cons m ms =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    rw [Plan.runs_step_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨resp, rest, rfl, hf, hr⟩)
      · cases h
      · rw [Plan.fits_err] at hf
        subst hf
        obtain ⟨rfl, h⟩ := (Plan.runs_pure_iff _ _ _).mp hr
        exact ⟨rfl, Option.some.inj h⟩
    · rintro ⟨rfl, rfl⟩
      exact .inr ⟨.done, [], rfl, (Plan.fits_err _ _).mpr rfl, .done _⟩

theorem runs_emit (o : Outcome) (evs : Evs) (code : UInt32) :
    Plan.Runs (emit o) evs (some code) ↔ Emitted o evs code := by
  obtain ⟨out, err, c⟩ := o
  unfold emit Emitted
  cases out with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
    exact runs_stopE err c evs code
  | cons l
    ls =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      List.singleton_append]
    rw [Plan.runs_step_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨resp, rest, rfl, hf, hr⟩)
      · cases h
      · rw [Plan.fits_out] at hf
        subst hf
        obtain ⟨h1, h2⟩ := (runs_stopE err c rest code).mp hr
        exact
          ⟨by
            rw [h1]; rfl, h2⟩
    · rintro ⟨rfl, rfl⟩
      exact
        .inr ⟨.done, _, rfl, (Plan.fits_out _ _).mpr rfl, (runs_stopE err code _ _).mpr ⟨rfl, rfl⟩⟩

theorem runs_release (root : String) (o res : Outcome) (evs : Evs) :
    Plan.Runs (release root o) evs (some res) ↔ Unlocked root evs res o := by
  unfold release Unlocked
  rw [Plan.runs_step_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨resp, rest, rfl, hf, hr⟩)
    · cases h
    · obtain ⟨w, rfl, hw⟩ := (fits_grow _ resp).mp hf
      obtain ⟨u, rfl⟩ := (fit_unlock _ w).mp hw
      obtain ⟨rfl, h⟩ := (Plan.runs_pure_iff _ rest _).mp hr
      exact ⟨u, rfl, Option.some.inj h⟩
  · rintro ⟨u, rfl, rfl⟩
    exact
      .inr
        ⟨.grow (.written u), [], rfl, (fits_grow _ _).mpr ⟨_, rfl, (fit_unlock _ _).mpr ⟨u, rfl⟩⟩,
          .done _⟩

theorem runs_rooted (writing : Bool) (evs : Evs) (r : Rooted) :
    Plan.Runs (rooted writing) evs (some r) ↔ RootedRun writing evs r := by
  unfold rooted RootedRun
  refine
    runs_ask _ Grow.Response.setting? Grow.Response.setting fit_setting (fun _ => rfl) _ _ evs r _
      fun v rest => ?_
  dsimp only
  by_cases hr : rootOk (v.getD defaultRoot) = true
  · have hR : RootS (v.getD defaultRoot) := (rootOk_iff _).mp hr
    simp only [hr, ↓reduceIte, hR, not_true_eq_false, false_and, true_and, false_or]
    refine
      runs_ask _ Grow.Response.examine? Grow.Response.examine (fit_examine _) (fun _ => rfl) _ _
        rest r _ fun k rest2 => ?_
    cases k with
    | dir => simp only [Plan.runs_pure_iff, Option.some.injEq]
    | other => simp only [Plan.runs_pure_iff, Option.some.injEq]
    | fault why => simp only [Plan.runs_pure_iff, Option.some.injEq]
    | absent =>
      cases writing with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Plan.runs_pure_iff, Option.some.injEq]
      | true =>
        simp only [↓reduceIte]
        refine
          runs_ask _ Grow.Response.written? Grow.Response.written (fit_mkroot _) (fun _ => rfl) _ _
            rest2 r _ fun w rest3 => ?_
        cases w with
        | ok u =>
          cases u
          simp only [Plan.runs_pure_iff, Option.some.injEq]
        | error why => simp only [Plan.runs_pure_iff, Option.some.injEq]
  · have hR : ¬RootS (v.getD defaultRoot) := fun h => hr ((rootOk_iff _).mpr h)
    have hf : rootOk (v.getD defaultRoot) = false := by simpa using hr
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hR, not_false_eq_true, true_and, false_and,
      or_false, Plan.runs_pure_iff, Option.some.injEq]

theorem runs_withConfig {α : Type} (root : String) (stop : Outcome → Plan α) (k : Config → Plan α)
    (evs : Evs) (v : α) (S : Outcome → Evs → Prop) (Q : Config → Evs → Prop)
    (hs : ∀ o rest, Plan.Runs (stop o) rest (some v) ↔ S o rest)
    (hk : ∀ c rest, Plan.Runs (k c) rest (some v) ↔ Q c rest) :
    Plan.Runs (withConfig root stop k) evs (some v) ↔ ConfigRun root evs S Q := by
  unfold withConfig ConfigRun
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  dsimp only
  cases readConfig (root ++ "/config.toml") o with
  | ok c => exact hk c rest
  | io d => exact hs _ rest
  | refused d => exact hs _ rest

theorem floorStop_none (root : String) (m f : Nat) :
    floorStop root m (.ok f) = none ↔ FloorOkS m f := by
  unfold floorStop FloorOkS
  by_cases h : f < m * mib
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, Nat.not_le]
    simpa [mib] using h
  · simp only [h, ↓reduceIte, true_iff]
    simp only [mib] at h
    omega

theorem runs_floorThen {α : Type} (root : String) (m : Nat) (stop : Outcome → Plan α) (k : Plan α)
    (evs : Evs) (v : α) (S : Outcome → Evs → Prop) (Q : Evs → Prop)
    (hs : ∀ o rest, Plan.Runs (stop o) rest (some v) ↔ S o rest)
    (hk : ∀ rest, Plan.Runs k rest (some v) ↔ Q rest) :
    Plan.Runs (floorThen root m stop k) evs (some v) ↔ FloorRun root m evs S Q := by
  unfold floorThen FloorRun
  refine
    runs_ask _ Grow.Response.free? Grow.Response.free (fit_free _) (fun _ => rfl) _ _ evs v _
      fun r rest => ?_
  cases r with
  | error why => exact hs _ rest
  | ok f =>
    dsimp only
    by_cases h : FloorOkS m f
    · have he : floorStop root m (.ok f) = none := (floorStop_none root m f).mpr h
      rw [he]
      dsimp only
      simp only [h, true_and, not_true_eq_false, false_and, or_false]
      exact hk rest
    · have he : floorStop root m (.ok f) = some (floorText root (f / 1048576) m) := by
        have h' : f < m * 1048576 := by
          unfold FloorOkS at h
          omega
        unfold floorStop
        simp only [mib, h', ↓reduceIte]
      rw [he]
      dsimp only
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
      exact hs _ rest

theorem samePublished_iff (o : FvdepCore.Project.FileObs) (b : ByteArray) :
    samePublished o b = true ↔ o = .bytes b := by
  unfold samePublished
  cases o with
  | bytes b' =>
    simp only [beq_iff_eq, FvdepCore.Project.FileObs.bytes.injEq]
    constructor
    · intro h
      cases b'
      cases b
      simp_all
    · rintro rfl
      rfl
  | absent => simp
  | nonregular k => simp
  | tooLarge => simp
  | fault why => simp

theorem runs_publishThen (root : String) (pubs : List Publish) (k : Plan Outcome) (evs : Evs)
    (res : Outcome) (Q : Evs → Prop) (hk : ∀ rest, Plan.Runs k rest (some res) ↔ Q rest) :
    Plan.Runs (publishThen root pubs k) evs (some res) ↔ PublishRun root res Q pubs evs := by
  induction pubs generalizing evs with
  | nil => exact hk evs
  | cons p ps ih =>
    obtain ⟨d, n, b⟩ := p
    unfold publishThen PublishRun
    refine
      runs_ask _ Grow.Response.published? Grow.Response.published (fit_publish _ _ _) (fun _ => rfl)
        _ _ evs res _ fun y rest => ?_
    cases y with
    | created => exact ih rest
    | present fo =>
      dsimp only
      by_cases h : fo = .bytes b
      · subst h
        have hs : samePublished (.bytes b) b = true := (samePublished_iff _ b).mpr rfl
        simp only [hs, ↓reduceIte, ne_eq, not_true_eq_false, true_and, false_and, or_false]
        exact ih rest
      · have hs : samePublished fo b = false := by
          cases e : samePublished fo b with
          | true => exact absurd ((samePublished_iff fo b).mp e) h
          | false => rfl
        simp only [hs, Bool.false_eq_true, ↓reduceIte, h, ne_eq, not_false_eq_true, true_and,
          false_and, false_or]
        exact runs_release root _ res rest
    | fault why => exact runs_release root _ res rest

theorem runs_sweepThen (root : String) (sweep : Bool) (o : Outcome) (evs : Evs) (res : Outcome) :
    Plan.Runs (sweepThen root sweep (release root o)) evs (some res) ↔
      SweptRun root sweep evs res o := by
  unfold sweepThen SweptRun
  cases sweep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact runs_release root o res evs
  | true =>
    simp only [↓reduceIte]
    rw [runs_fit (C := fun w => .grow (.written w))]
    · exact
        exists_congr fun w =>
          exists_congr fun rest => and_congr_right fun _ => runs_release root o res rest
    · intro resp
      rw [fits_grow]
      constructor
      · rintro ⟨r, rfl, hr⟩
        obtain ⟨x, rfl⟩ := (fit_sweep _ r).mp hr
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨_, rfl, (fit_sweep _ _).mpr ⟨x, rfl⟩⟩

theorem runs_putPhase (root : String) (sweep : Bool) (next : State) (pubs : List Publish)
    (out : List String) (evs : Evs) (res : Outcome) :
    Plan.Runs (putPhase root sweep next pubs out) evs (some res) ↔
      PutRun root sweep next pubs out evs res := by
  unfold putPhase PutRun
  cases encodeState next with
  | error e => exact runs_release root _ res evs
  | ok b =>
    dsimp only
    cases capacityStop next b.size with
    | some m => exact runs_release root _ res evs
    | none =>
      dsimp only
      refine runs_publishThen root pubs _ evs res _ fun rest => ?_
      refine
        runs_ask _ Grow.Response.written? Grow.Response.written (fit_putState root b) (fun _ => rfl)
          _ _ rest res _ fun w rest2 => ?_
      cases w with
      | ok u =>
        cases u
        exact runs_sweepThen root sweep _ rest2 res
      | error why => exact runs_release root _ res rest2

theorem runs_writeState (root : String) (g : Guard) (next : State) (pubs : List Publish)
    (out : List String) (evs : Evs) (res : Outcome) :
    Plan.Runs (writeState root g next pubs out) evs (some res) ↔
      WriteRun root g next pubs out evs res := by
  unfold writeState WriteRun
  cases g.floor with
  | none => exact runs_putPhase root g.sweep next pubs out evs res
  | some m =>
    exact
      runs_floorThen root m _ _ evs res _ _ (fun o rest => runs_release root o res rest) fun rest =>
        runs_putPhase root g.sweep next pubs out rest res

theorem runs_decideAt (root : String) (g : Guard) (decide : State → Nat → Decision) (st : State)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (decideAt root g decide st) evs (some res) ↔ DecideRun root g decide st evs res := by
  unfold decideAt DecideRun
  refine
    runs_ask _ Grow.Response.now? Grow.Response.now fit_now (fun _ => rfl) _ _ evs res _
      fun now rest => ?_
  cases clockStop st now with
  | some m => exact runs_release root _ res rest
  | none =>
    dsimp only
    cases decide st now with
    | stop ls code => exact runs_release root _ res rest
    | keep out => exact runs_release root _ res rest
    | write next pubs out => exact runs_writeState root g next pubs out rest res

/-- A2: a completed run of `commit` = `CommitRun`. -/
theorem runs_commit (root : String) (g : Guard) (decide : State → Nat → Decision) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (commit root g decide) evs (some res) ↔ CommitRun root g decide evs res := by
  unfold commit CommitRun
  refine
    runs_ask _ Grow.Response.lock? Grow.Response.lock (fit_lock _) (fun _ => rfl) _ _ evs res _
      fun l rest => ?_
  cases l with
  | busy => simp only [Plan.runs_pure_iff, Option.some.injEq]
  | fault why => simp only [Plan.runs_pure_iff, Option.some.injEq]
  | held =>
    dsimp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
    dsimp only
    cases readState o with
    | damaged why => exact runs_release root _ res rest2
    | absent => exact runs_decideAt root g decide _ rest2 res
    | valid st => exact runs_decideAt root g decide st rest2 res

/-! ## Every effect of a plan -/

/-- Every effect of a plan, along every path, satisfies `P`. -/
inductive Only (P : FvdepCore.Eff → Prop) {α : Type} : Plan α → Prop where
  | pure (a : α) : Only P (.pure a)
  |
  step (e : FvdepCore.Eff) (k : FvdepCore.Response → Plan α) :
    P e → (∀ r, FvdepCore.Fits e r → Only P (k r)) → Only P (.step e k)

theorem only_runs {P : FvdepCore.Eff → Prop} {α : Type} {p : Plan α} (h : Only P p) {evs : Evs}
    {r : Option α} (hr : Plan.Runs p evs r) : ∀ x ∈ evs, P x.1 := by
  induction hr with
  | done a =>
    intro x hx
    cases hx
  | stop e k =>
    intro x hx
    cases hx
  | step e k resp evs r hf _ ih =>
    cases h with
    | step _ _ he hk =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact ih (hk resp hf) x hx

theorem only_bind {P : FvdepCore.Eff → Prop} {α β : Type} {p : Plan α} {f : α → Plan β}
    (hp : Only P p) (hf : ∀ a, Only P (f a)) : Only P (p.bind f) := by
  induction hp with
  | pure a => exact hf a
  | step e k he _ ih => exact .step e (fun r => (k r).bind f) he fun r hr => ih r hr

theorem only_mono {P Q : FvdepCore.Eff → Prop} {α : Type} {p : Plan α} (h : Only P p)
    (hpq : ∀ e, P e → Q e) : Only Q p := by
  induction h with
  | pure a => exact .pure a
  | step e k he _ ih => exact .step e k (hpq e he) ih

theorem only_ask {P : FvdepCore.Eff → Prop} {α β : Type} (e : Grow.Eff)
    (proj : Grow.Response → Option β) (other : Plan α) (k : β → Plan α) (he : P (.grow e))
    (ho : Only P other) (hk : ∀ x, Only P (k x)) : Only P (ask e proj other k) := by
  unfold ask
  refine .step _ _ he fun r _ => ?_
  split
  · split
    · exact hk _
    · exact ho
  · exact ho

/-- Interface §1's line rule as an event property: a text write = escaped lines. -/
def LinesE (e : FvdepCore.Eff) : Prop :=
  ∀ s, e = .out s ∨ e = .err s → ∃ ms, s = Index.Command.lines ms

theorem only_emit {P : FvdepCore.Eff → Prop} (hout : ∀ ms, P (.out (Index.Command.lines ms)))
    (herr : ∀ ms, P (.err (Index.Command.lines ms))) (o : Outcome) : Only P (emit o) := by
  unfold emit Index.Command.stop
  split
  · split
    · exact .pure _
    · exact .step _ _ (herr _) fun _ _ => .pure _
  · refine .step _ _ (hout _) fun _ _ => ?_
    split
    · exact .pure _
    · exact .step _ _ (herr _) fun _ _ => .pure _

/-! ## Every effect of the shared pieces -/

theorem only_rooted {P : FvdepCore.Eff → Prop} (w : Bool) (hs : P (.grow .setting))
    (he : ∀ r, P (.grow (.examine r))) (hm : ∀ r, P (.grow (.mkroot r))) : Only P (rooted w) := by
  unfold rooted
  refine only_ask _ _ _ _ hs (.pure _) fun v => ?_
  dsimp only
  split
  · refine only_ask _ _ _ _ (he _) (.pure _) fun k => ?_
    split
    · exact .pure _
    · exact .pure _
    · exact .pure _
    · split
      · refine only_ask _ _ _ _ (hm _) (.pure _) fun x => ?_
        split
        · exact .pure _
        · exact .pure _
      · exact .pure _
  · exact .pure _

theorem only_withConfig {P : FvdepCore.Eff → Prop} {α : Type} (root : String)
    (stop : Outcome → Plan α) (k : Config → Plan α) (hr : P (.file root "config.toml" configCap))
    (hs : ∀ o, Only P (stop o)) (hk : ∀ c, Only P (k c)) : Only P (withConfig root stop k) := by
  unfold withConfig
  refine .step _ _ hr fun r _ => ?_
  split
  · split
    · exact hk _
    · exact hs _
    · exact hs _
  · exact hs _

theorem only_floorThen {P : FvdepCore.Eff → Prop} {α : Type} (root : String) (m : Nat)
    (stop : Outcome → Plan α) (k : Plan α) (hf : P (.grow (.free root))) (hs : ∀ o, Only P (stop o))
    (hk : Only P k) : Only P (floorThen root m stop k) := by
  unfold floorThen
  refine only_ask _ _ _ _ hf (hs _) fun r => ?_
  split
  · exact hs _
  · exact hk

theorem only_release {P : FvdepCore.Eff → Prop} (root : String) (o : Outcome)
    (hu : P (.grow (.unlock (lockPath root)))) : Only P (release root o) :=
  .step _ _ hu fun _ _ => .pure _

theorem only_publishThen {P : FvdepCore.Eff → Prop} (root : String) (k : Plan Outcome)
    (hu : P (.grow (.unlock (lockPath root)))) (hk : Only P k) :
    ∀ pubs : List Publish,
      (∀ d n b, Publish.file d n b ∈ pubs → P (.grow (.publish d n b))) →
        Only P (publishThen root pubs k)
  | [], _ => hk
  | .file d n b :: ps, hp => by
    rw [publishThen]
    refine only_ask _ _ _ _ (hp d n b (List.mem_cons_self ..)) (only_release root _ hu) fun y => ?_
    have hps : ∀ d n b, Publish.file d n b ∈ ps → P (.grow (.publish d n b)) := fun d n b h =>
      hp d n b (List.mem_cons_of_mem _ h)
    split
    · exact only_publishThen root k hu hk ps hps
    · split
      · exact only_publishThen root k hu hk ps hps
      · exact only_release root _ hu
    · exact only_release root _ hu

/-- Every effect of A2's commit step is one of its own: the state lock + its release, the state's
read + replace, the clock, F1's `statvfs`, F3's sweep, + each publish a write decision names. -/
theorem only_commit {P : FvdepCore.Eff → Prop} (root : String) (g : Guard)
    (decide : State → Nat → Decision) (hl : P (.grow (.lock (lockPath root))))
    (hu : P (.grow (.unlock (lockPath root)))) (hr : P (.file root "state.json" stateCap))
    (hn : P (.grow .now)) (hf : P (.grow (.free root))) (hp : ∀ b, P (.grow (.putState root b)))
    (hw : P (.grow (.sweep root)))
    (hpub :
      ∀ st now next pubs out,
        decide st now = .write next pubs out →
          ∀ d n b, Publish.file d n b ∈ pubs → P (.grow (.publish d n b))) :
    Only P (commit root g decide) := by
  have hdec : ∀ st, Only P (decideAt root g decide st) := by
    intro st
    unfold decideAt
    refine only_ask _ _ _ _ hn (only_release root _ hu) fun now => ?_
    split
    · exact only_release root _ hu
    · split
      · exact only_release root _ hu
      · exact only_release root _ hu
      · rename_i next pubs out hd
        have hput : Only P (putPhase root g.sweep next pubs out) := by
          unfold putPhase
          split
          · exact only_release root _ hu
          · split
            · exact only_release root _ hu
            · refine only_publishThen root _ hu ?_ pubs (hpub st now next pubs out hd)
              refine only_ask _ _ _ _ (hp _) (only_release root _ hu) fun x => ?_
              split
              · unfold sweepThen
                split
                · exact .step _ _ hw fun _ _ => only_release root _ hu
                · exact only_release root _ hu
              · exact only_release root _ hu
        unfold writeState
        split
        · exact hput
        · exact only_floorThen root _ _ _ hf (fun o => only_release root o hu) hput
  unfold commit
  refine only_ask _ _ _ _ hl (.pure _) fun l => ?_
  split
  · exact .pure _
  · exact .pure _
  · refine .step _ _ hr fun r _ => ?_
    split
    · split
      · exact only_release root _ hu
      · exact hdec _
      · exact hdec _
    · exact only_release root _ hu

end FvdepAudit.Grow.Run.Proof
