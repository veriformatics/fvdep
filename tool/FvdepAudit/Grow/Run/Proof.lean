import FvdepAudit.Doc.Answer.Proof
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

theorem fit_remove (p : String) (rel : List String) (r : Grow.Response) :
    Grow.Fits (.remove p rel) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

theorem fit_mkdir (p : String) (rel : List String) (r : Grow.Response) :
    Grow.Fits (.mkdir p rel) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

theorem fit_put (p : String) (rel : List String) (n : String) (b : ByteArray) (r : Grow.Response) :
    Grow.Fits (.put p rel n b) r ↔ ∃ x, r = .written x := by cases r <;> simp [Grow.Fits]

theorem fit_gitRun (repo : String) (args : List String) (c s : Nat) (r : Grow.Response) :
    Grow.Fits (.git repo args c s) r ↔ ∃ x, r = .git x := by cases r <;> simp [Grow.Fits]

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
  obtain ⟨out, err, c, _⟩ := o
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

/-- C2 + interface §6: the shipped code of a stop line = `stopCodeS`. -/
theorem stopCode_eq (l : String) : stopCode l = stopCodeS l := by
  unfold stopCode stopCodeS classesS
  simp only [List.find?_cons, List.find?_nil]
  cases l.startsWith "config: " <;> cases l.startsWith "fetch: " <;> cases l.startsWith "busy: " <;>
    cases l.startsWith "internal: " <;>
    cases l.startsWith "Usage: " <;>
    rfl

theorem envelope_eq (j : JsonAs) (o : Outcome) :
    j.envelope o = FvdepCore.Doc.Answer.sealed j.empty (envelopeS j o) := by
  obtain ⟨out, err, c, fs⟩ := o
  unfold JsonAs.envelope envelopeS
  simp only [stopCode_eq]
  cases fs <;> cases err <;> rfl

theorem runs_emitAs (json : Option JsonAs) (o : Outcome) (evs : Evs) (code : UInt32) :
    Plan.Runs (emitAs json o) evs (some code) ↔ EmittedAs json o evs code := by
  cases json with
  | none => exact runs_emit o evs code
  | some j =>
    simp only [emitAs, EmittedAs, envelope_eq]
    exact FvdepAudit.Doc.Answer.Proof.runs_document _ _ evs code

theorem runs_release (root : String) (o res : Outcome) (evs : Evs) :
    Plan.Runs (release root o) evs (some res) ↔ Unlocked root evs res o := by
  unfold release releaseThen Unlocked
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

theorem runs_noRoot (root : String) (evs : Evs) (code : UInt32) :
    Plan.Runs ((noRoot root).bind emit) evs (some code) ↔
      Emitted (refusal [internalText "the root"]) evs code :=
  runs_emit (refusal [internalText "the root"]) evs code

/-- A command's shell: S1's root, `run` (`Q`) or `absent` (`N`, its writes included), the writes. -/
theorem runs_overRootAs (writing : Bool) (absent run : String → Plan Outcome) (json : Option JsonAs)
    (evs : Evs) (code : UInt32) (N : String → Evs → Prop) (Q : String → Evs → Outcome → Prop)
    (hn : ∀ root rest, Plan.Runs ((absent root).bind (emitAs json)) rest (some code) ↔ N root rest)
    (hq : ∀ root rest o, Plan.Runs (run root) rest (some o) ↔ Q root rest o) :
    Plan.Runs (overRoot writing absent run json) evs (some code) ↔
      ∃ evs₁ evs₂ r,
        evs = evs₁ ++ evs₂ ∧
          RootedRun writing evs₁ r ∧
          match r with
          | .dir root =>
            ∃ evs₃ evs₄ o, evs₂ = evs₃ ++ evs₄ ∧ Q root evs₃ o ∧ EmittedAs json o evs₄ code
          | .absent root => N root evs₂
          | .stop o => EmittedAs json o evs₂ code := by
  unfold overRoot
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted writing evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ => and_congr (hq root evs₃ o) (runs_emitAs json o evs₄ code)
  | absent root => exact hn root evs₂
  | stop o => exact runs_emitAs json o evs₂ code

/-- A text command's shell (`runs_overRootAs` without `--json`). -/
theorem runs_overRoot (writing : Bool) (absent run : String → Plan Outcome) (evs : Evs)
    (code : UInt32) (N : String → Evs → Prop) (Q : String → Evs → Outcome → Prop)
    (hn : ∀ root rest, Plan.Runs ((absent root).bind emit) rest (some code) ↔ N root rest)
    (hq : ∀ root rest o, Plan.Runs (run root) rest (some o) ↔ Q root rest o) :
    Plan.Runs (overRoot writing absent run) evs (some code) ↔
      ∃ evs₁ evs₂ r,
        evs = evs₁ ++ evs₂ ∧
          RootedRun writing evs₁ r ∧
          match r with
          | .dir root => ∃ evs₃ evs₄ o, evs₂ = evs₃ ++ evs₄ ∧ Q root evs₃ o ∧ Emitted o evs₄ code
          | .absent root => N root evs₂
          | .stop o => Emitted o evs₂ code :=
  runs_overRootAs writing absent run none evs code N Q hn hq

theorem runs_withState {α : Type} (root : String) (stop : Outcome → Plan α)
    (k : FvdepCore.Project.FileObs → State → Plan α) (evs : Evs) (v : α) (S : Outcome → Evs → Prop)
    (Q : FvdepCore.Project.FileObs → State → Evs → Prop)
    (hs : ∀ o rest, Plan.Runs (stop o) rest (some v) ↔ S o rest)
    (hk : ∀ o st rest, Plan.Runs (k o st) rest (some v) ↔ Q o st rest) :
    Plan.Runs (withState root stop k) evs (some v) ↔
      ∃ o rest,
        evs = (.file root "state.json" stateCap, .file o) :: rest ∧
          match readState o with
          | .damaged why => S (refusal [damagedText root why]) rest
          | .absent => Q o State.empty rest
          | .valid st => Q o st rest := by
  unfold withState
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  dsimp only
  cases readState o with
  | damaged why => exact hs _ rest
  | absent => exact hk o _ rest
  | valid st => exact hk o st rest

theorem runs_clockThen {α : Type} (st : State) (stop : Outcome → Plan α) (k : Nat → Plan α)
    (evs : Evs) (v : α) (S : Outcome → Evs → Prop) (Q : Nat → Evs → Prop)
    (hs : ∀ o rest, Plan.Runs (stop o) rest (some v) ↔ S o rest)
    (hk : ∀ now rest, Plan.Runs (k now) rest (some v) ↔ Q now rest) :
    Plan.Runs (clockThen st stop k) evs (some v) ↔
      Asked .now Grow.Response.now evs fun now rest =>
        match clockStop st now with
        | some m => S (refusal [m]) rest
        | none => Q now rest := by
  unfold clockThen
  refine
    runs_ask _ Grow.Response.now? Grow.Response.now fit_now (fun _ => rfl) _ _ evs v _
      fun now rest => ?_
  cases clockStop st now with
  | some m => exact hs _ rest
  | none => exact hk now rest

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

theorem runs_opsThen (root : String) (ops : List Op) (k : Plan Outcome) (evs : Evs) (res : Outcome)
    (Q : Evs → Prop) (hk : ∀ rest, Plan.Runs k rest (some res) ↔ Q rest) :
    Plan.Runs (opsThen root ops k) evs (some res) ↔ OpsRun root res Q ops evs := by
  induction ops generalizing evs with
  | nil => exact hk evs
  | cons op ops ih =>
    cases op with
    | pub p =>
      obtain ⟨d, n, b⟩ := p
      unfold opsThen OpsRun
      refine
        runs_ask _ Grow.Response.published? Grow.Response.published (fit_publish _ _ _)
          (fun _ => rfl) _ _ evs res _ fun y rest => ?_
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
    | remove rel =>
      unfold opsThen OpsRun
      refine
        runs_ask _ Grow.Response.written? Grow.Response.written (fit_remove root rel) (fun _ => rfl)
          _ _ evs res _ fun w rest => ?_
      cases w with
      | ok u =>
        cases u
        exact ih rest
      | error why => exact runs_release root _ res rest
    | mkdir rel =>
      unfold opsThen OpsRun
      refine
        runs_ask _ Grow.Response.written? Grow.Response.written (fit_mkdir root rel) (fun _ => rfl)
          _ _ evs res _ fun w rest => ?_
      cases w with
      | ok u =>
        cases u
        exact ih rest
      | error why => exact runs_release root _ res rest
    | put rel n b =>
      unfold opsThen OpsRun
      refine
        runs_ask _ Grow.Response.written? Grow.Response.written (fit_put root rel n b)
          (fun _ => rfl) _ _ evs res _ fun w rest => ?_
      cases w with
      | ok u =>
        cases u
        exact ih rest
      | error why => exact runs_release root _ res rest

theorem runs_gitThen (root : String) (sub : List String) (cap : Nat)
    (k : Grow.GitObs → Plan Outcome) (evs : Evs) (res : Outcome) (Q : Grow.GitObs → Evs → Prop)
    (hk : ∀ o rest, Plan.Runs (k o) rest (some res) ↔ Q o rest) :
    Plan.Runs (gitThen root sub cap k) evs (some res) ↔ GitAsked root sub cap evs Q := by
  unfold gitThen GitAsked
  exact
    runs_ask _ Grow.Response.git? Grow.Response.git (fit_gitRun _ _ _ _) (fun _ => rfl) _ _ evs res
      _ hk

theorem runs_gitOk (root : String) (text : String → String) (o : Grow.GitObs)
    (k : ByteArray → Plan Outcome) (evs : Evs) (res : Outcome) (Q : ByteArray → Evs → Prop)
    (hk : ∀ out rest, Plan.Runs (k out) rest (some res) ↔ Q out rest) :
    Plan.Runs (gitOk root text o k) evs (some res) ↔ GitOkRun root text o res evs Q := by
  unfold gitOk GitOkRun
  cases Base.ended o with
  | error why => exact runs_release root _ res evs
  | ok r =>
    obtain ⟨n, out, err⟩ := r
    cases n with
    | zero => exact hk out evs
    | succ m => exact runs_release root _ res evs

theorem runs_refsThen (root : String) (rs : List RefOp) (k : Plan Outcome) (evs : Evs)
    (res : Outcome) (Q : Evs → Prop) (hk : ∀ rest, Plan.Runs k rest (some res) ↔ Q rest) :
    Plan.Runs (refsThen root rs k) evs (some res) ↔ RefsRun root res Q rs evs := by
  induction rs generalizing evs with
  | nil => exact hk evs
  | cons r rs ih =>
    obtain ⟨name, oid⟩ := r
    have hc :
      ∀ rest,
        Plan.Runs
            (gitThen root (refCreateArgs name oid) updateCap fun o =>
              gitOk root (Base.writeText root) o fun _ => refsThen root rs k)
            rest (some res) ↔
          GitAsked root (refCreateArgs name oid) updateCap rest fun o rest =>
            GitOkRun root (Base.writeText root) o res rest fun _ rest2 =>
              RefsRun root res Q rs rest2 :=
      fun rest =>
      runs_gitThen root _ _ _ rest res _ fun o rest2 =>
        runs_gitOk root _ o _ rest2 res _ fun _ rest3 => ih rest3
    unfold refsThen RefsRun
    refine runs_gitThen root _ _ _ evs res _ fun o rest => ?_
    refine runs_gitOk root _ o _ rest res _ fun out rest2 => ?_
    cases Refs.read out with
    | none => exact runs_release root _ res rest2
    | some listed =>
      dsimp only
      cases listed.find? (·.name == name.toUTF8.data.toList) with
      | none => exact hc rest2
      | some x =>
        exact
          runs_gitThen root _ _ _ rest2 res _ fun o3 rest3 =>
            runs_gitOk root _ o3 _ rest3 res _ fun _ rest4 => hc rest4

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

theorem runs_putOn (root : String) (sweep : Bool) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String) (evs : Evs) (res : Outcome) :
    Plan.Runs (putOn root sweep next ops refs out) evs (some res) ↔
      PutOnRun root sweep next ops refs out evs res := by
  unfold putOn PutOnRun
  cases encodeState next with
  | error e => exact runs_release root _ res evs
  | ok b =>
    dsimp only
    cases capacityStop next b.size with
    | some m => exact runs_release root _ res evs
    | none =>
      dsimp only
      refine runs_opsThen root ops _ evs res _ fun rest => ?_
      refine runs_refsThen root refs _ rest res _ fun rest1 => ?_
      refine
        runs_ask _ Grow.Response.written? Grow.Response.written (fit_putState root b) (fun _ => rfl)
          _ _ rest1 res _ fun w rest2 => ?_
      cases w with
      | ok u =>
        cases u
        exact runs_sweepThen root sweep _ rest2 res
      | error why => exact runs_release root _ res rest2

theorem runs_writeOn (root : String) (g : Guard) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String) (evs : Evs) (res : Outcome) :
    Plan.Runs (writeOn root g next ops refs out) evs (some res) ↔
      WriteOnRun root g next ops refs out evs res := by
  unfold writeOn WriteOnRun
  cases g.floor with
  | none => exact runs_putOn root g.sweep next ops refs out evs res
  | some m =>
    exact
      runs_floorThen root m _ _ evs res _ _ (fun o rest => runs_release root o res rest) fun rest =>
        runs_putOn root g.sweep next ops refs out rest res

theorem runs_decideOn (root : String) (g : Guard) (decide : State → Nat → Choice) (st : State)
    (evs : Evs) (res : Outcome) :
    Plan.Runs (decideOn root g decide st) evs (some res) ↔
      DecideOnRun root g decide st evs res := by
  unfold decideOn DecideOnRun
  refine
    runs_clockThen st _ _ evs res (fun o rest => Unlocked root rest res o) _
      (fun o rest => runs_release root o res rest) fun now rest => ?_
  cases decide st now with
  | stop ls code => exact runs_release root _ res rest
  | keep out => exact runs_release root _ res rest
  | write next ops refs out => exact runs_writeOn root g next ops refs out rest res

/-- A2: a completed run of `commitOn` = `CommitOnRun`, the changed state's continuation `changed`
run by `Changed`. -/
theorem runs_commitOn (root : String) (g : Guard) (same : FvdepCore.Project.FileObs → Bool)
    (changed : Plan Outcome) (decide : State → Nat → Choice) (evs : Evs) (res : Outcome)
    (Changed : Evs → Prop) (hc : ∀ rest, Plan.Runs changed rest (some res) ↔ Changed rest) :
    Plan.Runs (commitOn root g same changed decide) evs (some res) ↔
      CommitOnRun root g same Changed decide evs res := by
  unfold commitOn CommitOnRun
  refine
    runs_ask _ Grow.Response.lock? Grow.Response.lock (fit_lock _) (fun _ => rfl) _ _ evs res _
      fun l rest => ?_
  cases l with
  | busy => simp only [Plan.runs_pure_iff, Option.some.injEq]
  | fault why => simp only [Plan.runs_pure_iff, Option.some.injEq]
  | held =>
    dsimp only
    rw [runs_withState root _ _ rest res (fun o rest2 => Unlocked root rest2 res o)
        (fun o st rest2 =>
          Plan.Runs (if same o then decideOn root g decide st else releaseThen root changed) rest2
            (some res))
        (fun o rest2 => runs_release root o res rest2) fun _ _ _ => Iff.rfl]
    refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
    cases hs : same o with
    | true =>
      simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
      cases readState o with
      | damaged why => exact Iff.rfl
      | absent => exact runs_decideOn root g decide _ rest2 res
      | valid st => exact runs_decideOn root g decide st rest2 res
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
      have hch :
        Plan.Runs (releaseThen root changed) rest2 (some res) ↔
          ∃ u rest3,
            rest2 = (.grow (.unlock (lockPath root)), .grow (.written u)) :: rest3 ∧
              Changed rest3 := by
        unfold releaseThen
        rw [Plan.runs_step_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨resp, rest3, rfl, hf, hr⟩)
          · cases h
          · obtain ⟨w, rfl, hw⟩ := (fits_grow _ resp).mp hf
            obtain ⟨u, rfl⟩ := (fit_unlock _ w).mp hw
            exact ⟨u, rest3, rfl, (hc rest3).mp hr⟩
        · rintro ⟨u, rest3, rfl, h⟩
          exact
            .inr
              ⟨.grow (.written u), rest3, rfl,
                (fits_grow _ _).mpr ⟨_, rfl, (fit_unlock _ _).mpr ⟨u, rfl⟩⟩, (hc rest3).mpr h⟩
      cases readState o with
      | damaged why => exact Iff.rfl
      | absent => exact hch
      | valid st => exact hch

/-! ## `commit` = `commitOn` with its premise every read -/

theorem opsRun_pub (root : String) (res : Outcome) (P : Evs → Prop) (pubs : List Publish)
    (evs : Evs) : OpsRun root res P (pubs.map .pub) evs ↔ PublishRun root res P pubs evs := by
  induction pubs generalizing evs with
  | nil => exact Iff.rfl
  | cons p ps ih =>
    obtain ⟨d, n, b⟩ := p
    simp only [List.map_cons, OpsRun, PublishRun]
    refine exists_congr fun y => exists_congr fun rest => and_congr_right fun _ => ?_
    cases y with
    | created => exact ih rest
    | present fo => exact or_congr (and_congr_right fun _ => ih rest) Iff.rfl
    | fault why => exact Iff.rfl

theorem commitOn_choice (root : String) (g : Guard) (decide : State → Nat → Decision)
    (Changed : Evs → Prop) (evs : Evs) (res : Outcome) :
    CommitOnRun root g (fun _ => true) Changed (fun st now => (decide st now).choice) evs res ↔
      CommitRun root g decide evs res := by
  have hdec :
    ∀ st evs,
      DecideOnRun root g (fun st now => (decide st now).choice) st evs res ↔
        DecideRun root g decide st evs res := by
    intro st evs
    unfold DecideOnRun DecideRun
    refine exists_congr fun now => exists_congr fun rest => and_congr_right fun _ => ?_
    dsimp only
    cases clockStop st now with
    | some m => exact Iff.rfl
    | none =>
      dsimp only
      cases decide st now with
      | stop ls code => exact Iff.rfl
      | keep out => exact Iff.rfl
      | write next pubs out =>
        simp only [Decision.choice]
        unfold WriteOnRun WriteRun PutOnRun PutRun
        have hput :
          ∀ evs,
            (match encodeState next with
              | .error e => Unlocked root evs res (refusal [encodeText e])
              | .ok b =>
                match capacityStop next b.size with
                | some m => Unlocked root evs res (refusal [m])
                | none =>
                  OpsRun root res
                    (RefsRun root res
                      (fun rest =>
                        Asked (.putState root b) Grow.Response.written rest fun w rest2 =>
                          match w with
                          | .ok () => SweptRun root g.sweep rest2 res ⟨out, [], 0, []⟩
                          | .error why => Unlocked root rest2 res (refusal [writeText root why]))
                      [])
                    (pubs.map .pub) evs) ↔
              match encodeState next with
              | .error e => Unlocked root evs res (refusal [encodeText e])
              | .ok b =>
                match capacityStop next b.size with
                | some m => Unlocked root evs res (refusal [m])
                | none =>
                  PublishRun root res
                    (fun rest =>
                      Asked (.putState root b) Grow.Response.written rest fun w rest2 =>
                        match w with
                        | .ok () => SweptRun root g.sweep rest2 res ⟨out, [], 0, []⟩
                        | .error why => Unlocked root rest2 res (refusal [writeText root why]))
                    pubs evs := by
          intro evs
          cases encodeState next with
          | error e => exact Iff.rfl
          | ok b =>
            dsimp only
            cases capacityStop next b.size with
            | some m => exact Iff.rfl
            | none => exact opsRun_pub root res _ pubs evs
        cases g.floor with
        | none => exact hput rest
        | some m =>
          unfold FloorRun
          refine exists_congr fun r => exists_congr fun rest2 => and_congr_right fun _ => ?_
          cases r with
          | error why => exact Iff.rfl
          | ok f => exact or_congr (and_congr_right fun _ => hput rest2) Iff.rfl
  unfold CommitOnRun CommitRun
  refine exists_congr fun l => exists_congr fun rest => and_congr_right fun _ => ?_
  cases l with
  | busy => exact Iff.rfl
  | fault why => exact Iff.rfl
  | held =>
    refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
    simp only [true_and, Bool.true_eq_false, false_and, or_false]
    cases readState o with
    | damaged why => exact Iff.rfl
    | absent => exact hdec _ rest2
    | valid st => exact hdec st rest2

/-- A2: a completed run of `commit` = `CommitRun`. -/
theorem runs_commit (root : String) (g : Guard) (decide : State → Nat → Decision) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (commit root g decide) evs (some res) ↔ CommitRun root g decide evs res := by
  unfold commit
  rw [runs_commitOn root g _ _ _ evs res _ fun rest => Iff.rfl]
  exact commitOn_choice root g decide _ evs res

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

/-- An event fit for a command's run: an effect `A` names, a text write = escaped lines. -/
def EvOf (A : FvdepCore.Eff → Prop) (e : FvdepCore.Eff) : Prop := A e ∧ LinesE e

theorem evOf_quiet {A : FvdepCore.Eff → Prop} {e : FvdepCore.Eff} (ha : A e) (ho : ∀ s, e ≠ .out s)
    (he : ∀ s, e ≠ .err s) : EvOf A e :=
  ⟨ha, fun s hs => hs.elim (fun h => absurd h (ho s)) fun h => absurd h (he s)⟩

theorem evOf_grow {A : FvdepCore.Eff → Prop} {e : Grow.Eff} (ha : A (.grow e)) :
    EvOf A (.grow e) := evOf_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem evOf_file {A : FvdepCore.Eff → Prop} {d n : String} {c : Nat} (ha : A (.file d n c)) :
    EvOf A (.file d n c) := evOf_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem evOf_outBytes {A : FvdepCore.Eff → Prop} {b : ByteArray} (ha : A (.outBytes b)) :
    EvOf A (.outBytes b) := evOf_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem evOf_out {A : FvdepCore.Eff → Prop} (h : ∀ s, A (.out s)) (ms : List String) :
    EvOf A (.out (Index.Command.lines ms)) := by
  refine ⟨h _, fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
    rfl
  · cases hs

theorem evOf_err {A : FvdepCore.Eff → Prop} (h : ∀ s, A (.err s)) (ms : List String) :
    EvOf A (.err (Index.Command.lines ms)) := by
  refine ⟨h _, fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    rfl

/-- Every effect of a run of such a plan, completed or interrupted, = one `A` names. -/
theorem only_allowed {A : FvdepCore.Eff → Prop} {α : Type} {p : Plan α} (h : Only (EvOf A) p)
    {evs : Evs} {r : Option α} (hr : Plan.Runs p evs r) : ∀ x ∈ evs, A x.1 := fun x hx =>
  (only_runs h hr x hx).1

/-- Interface §1's line rule over such a plan's runs: every text write = lines, each ending in LF,
with no Unicode `Cc` character inside a line. -/
theorem only_lines {A : FvdepCore.Eff → Prop} {α : Type} {p : Plan α} (h : Only (EvOf A) p)
    {evs : Evs} {r : Option α} (hr : Plan.Runs p evs r) :
    ∀ x ∈ evs,
      ∀ s,
        (x.1 = .out s ∨ x.1 = .err s) →
          ∃ ls : List String,
            s = String.join (ls.map (· ++ "\n")) ∧
              ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro x hx s hs
  obtain ⟨ms, rfl⟩ := (only_runs h hr x hx).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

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
    (he : ∀ r, P (.grow (.examine r))) (hm : w = true → ∀ r, P (.grow (.mkroot r))) :
    Only P (rooted w) := by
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
      · rename_i hw
        refine only_ask _ _ _ _ (hm hw _) (.pure _) fun x => ?_
        split
        · exact .pure _
        · exact .pure _
      · exact .pure _
  · exact .pure _

theorem only_emitAs {P : FvdepCore.Eff → Prop} (json : Option JsonAs)
    (hb : json ≠ none → ∀ b, P (.outBytes b)) (hout : ∀ ms, P (.out (Index.Command.lines ms)))
    (herr : ∀ ms, P (.err (Index.Command.lines ms))) (o : Outcome) : Only P (emitAs json o) := by
  cases json with
  | none => exact only_emit hout herr o
  | some j =>
    have hd := hb (by simp)
    simp only [emitAs, FvdepCore.Doc.Answer.document]
    split
    · exact .step _ _ (hd _) fun _ _ => .pure _
    · exact .step _ _ (herr _) fun _ _ => .step _ _ (hd _) fun _ _ => .pure _

theorem only_overRootAs {P : FvdepCore.Eff → Prop} (w : Bool) (absent run : String → Plan Outcome)
    (json : Option JsonAs) (hb : json ≠ none → ∀ b, P (.outBytes b)) (hs : P (.grow .setting))
    (he : ∀ r, P (.grow (.examine r))) (hm : w = true → ∀ r, P (.grow (.mkroot r)))
    (hout : ∀ ms, P (.out (Index.Command.lines ms)))
    (herr : ∀ ms, P (.err (Index.Command.lines ms))) (hn : ∀ root, Only P (absent root))
    (hr : ∀ root, Only P (run root)) : Only P (overRoot w absent run json) := by
  unfold overRoot
  refine only_bind (only_rooted w hs he hm) fun r => ?_
  split
  · exact only_bind (hr _) (only_emitAs json hb hout herr)
  · exact only_bind (hn _) (only_emitAs json hb hout herr)
  · exact only_emitAs json hb hout herr _

theorem only_overRoot {P : FvdepCore.Eff → Prop} (w : Bool) (absent run : String → Plan Outcome)
    (hs : P (.grow .setting)) (he : ∀ r, P (.grow (.examine r)))
    (hm : w = true → ∀ r, P (.grow (.mkroot r))) (hout : ∀ ms, P (.out (Index.Command.lines ms)))
    (herr : ∀ ms, P (.err (Index.Command.lines ms))) (hn : ∀ root, Only P (absent root))
    (hr : ∀ root, Only P (run root)) : Only P (overRoot w absent run) :=
  only_overRootAs w absent run none (fun h => absurd rfl h) hs he hm hout herr hn hr

theorem only_withState {P : FvdepCore.Eff → Prop} {α : Type} (root : String)
    (stop : Outcome → Plan α) (k : FvdepCore.Project.FileObs → State → Plan α)
    (hr : P (.file root "state.json" stateCap)) (hs : ∀ o, Only P (stop o))
    (hk : ∀ o st, Only P (k o st)) : Only P (withState root stop k) := by
  unfold withState
  refine .step _ _ hr fun r _ => ?_
  split
  · split
    · exact hs _
    · exact hk _ _
    · exact hk _ _
  · exact hs _

theorem only_clockThen {P : FvdepCore.Eff → Prop} {α : Type} (st : State) (stop : Outcome → Plan α)
    (k : Nat → Plan α) (hn : P (.grow .now)) (hs : ∀ o, Only P (stop o))
    (hk : ∀ now, Only P (k now)) : Only P (clockThen st stop k) := by
  unfold clockThen
  refine only_ask _ _ _ _ hn (hs _) fun now => ?_
  split
  · exact hs _
  · exact hk _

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

/-- A2's publish phase as effects: each op's own. -/
def opEff (root : String) : Op → Grow.Eff
  | .pub (.file d n b) => .publish d n b
  | .remove rel => .remove root rel
  | .mkdir rel => .mkdir root rel
  | .put rel n b => .put root rel n b

theorem only_opsThen {P : FvdepCore.Eff → Prop} (root : String) (k : Plan Outcome)
    (hu : P (.grow (.unlock (lockPath root)))) (hk : Only P k) :
    ∀ ops : List Op, (∀ op ∈ ops, P (.grow (opEff root op))) → Only P (opsThen root ops k)
  | [], _ => hk
  | .pub (.file d n b) :: ops, hp => by
    have hops : ∀ op ∈ ops, P (.grow (opEff root op)) := fun op h =>
      hp op (List.mem_cons_of_mem _ h)
    rw [opsThen]
    refine only_ask _ _ _ _ (hp _ (List.mem_cons_self ..)) (only_release root _ hu) fun y => ?_
    split
    · exact only_opsThen root k hu hk ops hops
    · split
      · exact only_opsThen root k hu hk ops hops
      · exact only_release root _ hu
    · exact only_release root _ hu
  | .remove rel :: ops, hp => by
    have hops : ∀ op ∈ ops, P (.grow (opEff root op)) := fun op h =>
      hp op (List.mem_cons_of_mem _ h)
    rw [opsThen]
    refine only_ask _ _ _ _ (hp _ (List.mem_cons_self ..)) (only_release root _ hu) fun y => ?_
    split
    · exact only_opsThen root k hu hk ops hops
    · exact only_release root _ hu
  | .mkdir rel :: ops, hp => by
    have hops : ∀ op ∈ ops, P (.grow (opEff root op)) := fun op h =>
      hp op (List.mem_cons_of_mem _ h)
    rw [opsThen]
    refine only_ask _ _ _ _ (hp _ (List.mem_cons_self ..)) (only_release root _ hu) fun y => ?_
    split
    · exact only_opsThen root k hu hk ops hops
    · exact only_release root _ hu
  | .put rel n b :: ops, hp => by
    have hops : ∀ op ∈ ops, P (.grow (opEff root op)) := fun op h =>
      hp op (List.mem_cons_of_mem _ h)
    rw [opsThen]
    refine only_ask _ _ _ _ (hp _ (List.mem_cons_self ..)) (only_release root _ hu) fun y => ?_
    split
    · exact only_opsThen root k hu hk ops hops
    · exact only_release root _ hu

/-- A refs-phase git run as an effect (G1's argv + time). -/
def refEff (root : String) (sub : List String) (cap : Nat) : FvdepCore.Eff :=
  .grow (.git (Base.repo root) (Base.args root sub) cap Base.secs)

/-- A ref's effects: its listing, a deletion at any listed value, its creation. -/
def RefEffs (P : FvdepCore.Eff → Prop) (root name oid : String) : Prop :=
  P (refEff root (refListArgs name) refCap) ∧
    (∀ o, P (refEff root (refDeleteArgs name o) updateCap)) ∧
    P (refEff root (refCreateArgs name oid) updateCap)

theorem only_gitOk {P : FvdepCore.Eff → Prop} (root : String) (text : String → String)
    (o : Grow.GitObs) (k : ByteArray → Plan Outcome) (hu : P (.grow (.unlock (lockPath root))))
    (hk : ∀ out, Only P (k out)) : Only P (gitOk root text o k) := by
  unfold gitOk
  split
  · exact only_release root _ hu
  · exact hk _
  · exact only_release root _ hu

theorem only_refsThen {P : FvdepCore.Eff → Prop} (root : String) (k : Plan Outcome)
    (hu : P (.grow (.unlock (lockPath root)))) (hk : Only P k) :
    ∀ rs : List RefOp,
      (∀ name oid, RefOp.create name oid ∈ rs → RefEffs P root name oid) →
        Only P (refsThen root rs k)
  | [], _ => hk
  | .create name oid :: rs, hr => by
    obtain ⟨hl, hd, hc⟩ := hr name oid (List.mem_cons_self ..)
    have hrs : ∀ name oid, RefOp.create name oid ∈ rs → RefEffs P root name oid := fun n o h =>
      hr n o (List.mem_cons_of_mem _ h)
    have hcreate :
      Only P
        (gitThen root (refCreateArgs name oid) updateCap fun o =>
          gitOk root (Base.writeText root) o fun _ => refsThen root rs k) :=
      only_ask _ _ _ _ hc (only_release root _ hu) fun o =>
        only_gitOk root _ o _ hu fun _ => only_refsThen root k hu hk rs hrs
    rw [refsThen]
    refine
      only_ask _ _ _ _ hl (only_release root _ hu) fun o => only_gitOk root _ o _ hu fun out => ?_
    split
    · exact only_release root _ hu
    · split
      · exact
          only_ask _ _ _ _ (hd _) (only_release root _ hu) fun o3 =>
            only_gitOk root _ o3 _ hu fun _ => hcreate
      · exact hcreate

/-- Every effect of A2's commit step is one of its own: the state lock + its release, the state's
read + replace, the clock, F1's `statvfs`, F3's sweep, each op + each ref's git runs a write
choice names, + the changed state's continuation's. -/
theorem only_commitOn {P : FvdepCore.Eff → Prop} (root : String) (g : Guard)
    (same : FvdepCore.Project.FileObs → Bool) (changed : Plan Outcome)
    (decide : State → Nat → Choice) (hl : P (.grow (.lock (lockPath root))))
    (hu : P (.grow (.unlock (lockPath root)))) (hr : P (.file root "state.json" stateCap))
    (hn : P (.grow .now)) (hf : g.floor ≠ none → P (.grow (.free root)))
    (hp : ∀ b, P (.grow (.putState root b))) (hw : g.sweep = true → P (.grow (.sweep root)))
    (hc : Only P changed)
    (hops :
      ∀ st now next ops refs out,
        decide st now = .write next ops refs out → ∀ op ∈ ops, P (.grow (opEff root op)))
    (hrefs :
      ∀ st now next ops refs out,
        decide st now = .write next ops refs out →
          ∀ name oid, RefOp.create name oid ∈ refs → RefEffs P root name oid) :
    Only P (commitOn root g same changed decide) := by
  have hdec : ∀ st, Only P (decideOn root g decide st) := by
    intro st
    unfold decideOn
    refine only_clockThen st _ _ hn (fun o => only_release root o hu) fun now => ?_
    split
    · exact only_release root _ hu
    · exact only_release root _ hu
    · rename_i next ops refs out hd
      have hput : Only P (putOn root g.sweep next ops refs out) := by
        unfold putOn
        split
        · exact only_release root _ hu
        · split
          · exact only_release root _ hu
          · refine only_opsThen root _ hu ?_ ops (hops st now next ops refs out hd)
            refine only_refsThen root _ hu ?_ refs (hrefs st now next ops refs out hd)
            refine only_ask _ _ _ _ (hp _) (only_release root _ hu) fun x => ?_
            split
            · unfold sweepThen
              split
              · rename_i hsw
                exact .step _ _ (hw hsw) fun _ _ => only_release root _ hu
              · exact only_release root _ hu
            · exact only_release root _ hu
      unfold writeOn
      split
      · exact hput
      · rename_i m hm
        exact only_floorThen root _ _ _ (hf (by simp [hm])) (fun o => only_release root o hu) hput
  unfold commitOn
  refine only_ask _ _ _ _ hl (.pure _) fun l => ?_
  split
  · exact .pure _
  · exact .pure _
  · refine only_withState root _ _ hr (fun o => only_release root o hu) fun o st => ?_
    split
    · exact hdec st
    · exact .step _ _ hu fun _ _ => hc

/-- Every effect of A2's commit step is one of its own: the state lock + its release, the state's
read + replace, the clock, F1's `statvfs`, F3's sweep, + each publish a write decision names. -/
theorem only_commit {P : FvdepCore.Eff → Prop} (root : String) (g : Guard)
    (decide : State → Nat → Decision) (hl : P (.grow (.lock (lockPath root))))
    (hu : P (.grow (.unlock (lockPath root)))) (hr : P (.file root "state.json" stateCap))
    (hn : P (.grow .now)) (hf : g.floor ≠ none → P (.grow (.free root)))
    (hp : ∀ b, P (.grow (.putState root b))) (hw : g.sweep = true → P (.grow (.sweep root)))
    (hpub :
      ∀ st now next pubs out,
        decide st now = .write next pubs out →
          ∀ d n b, Publish.file d n b ∈ pubs → P (.grow (.publish d n b))) :
    Only P (commit root g decide) := by
  unfold commit
  refine only_commitOn root g _ _ _ hl hu hr hn hf hp hw (.pure _) ?_ ?_
  · intro st now next ops refs out hd op hop
    cases h : decide st now with
    | stop ls code =>
      rw [h] at hd
      cases hd
    | keep o =>
      rw [h] at hd
      cases hd
    | write next' pubs out' =>
      rw [h] at hd
      simp only [Decision.choice, Choice.write.injEq] at hd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hop
      obtain ⟨d, n, b⟩ := p
      exact hpub st now next' pubs out' h d n b hpm
  · intro st now next ops refs out hd name oid hm
    cases h : decide st now with
    | stop ls code =>
      rw [h] at hd
      cases hd
    | keep o =>
      rw [h] at hd
      cases hd
    | write next' pubs out' =>
      rw [h] at hd
      simp only [Decision.choice, Choice.write.injEq] at hd
      obtain ⟨_, _, rfl, _⟩ := hd
      cases hm

end FvdepAudit.Grow.Run.Proof
