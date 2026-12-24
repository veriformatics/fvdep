import FvdepAudit.Index.Assemble.Proof.Basic
import FvdepAudit.Index.Command.Spec

/-! The index plan's stages against the run written apart: each effect's fitting responses, a
message = its lines on one stream, the toolchain reading + trim, the certificate's first refusal,
each stage relation as the function the plan computes; every plan extends to a completed run; the
effects every run of the plan may perform. -/

namespace FvdepAudit.Index.Command.Proof

open Lean FvdepCore FvdepCore.Doc FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepCore.Index.Assemble FvdepCore.Index.Command
open FvdepAudit.Index.Assemble.Spec FvdepAudit.Index.Assemble.Proof FvdepAudit.Index.Command.Spec

/-! ## Effects + their responses -/

/-- A step whose effect fits exactly the responses `C x`: a completed run = one such response, then
a completed run of the continuation. -/
theorem runs_fit {α β : Type} {e : Eff} {C : β → Response}
    (hC : ∀ resp, Fits e resp ↔ ∃ x, resp = C x) (k : Response → Plan α)
    (evs : List (Eff × Response)) (a : α) :
    Plan.Runs (.step e k) evs (some a) ↔
      ∃ x rest, evs = (e, C x) :: rest ∧ Plan.Runs (k (C x)) rest (some a) := by
  rw [Plan.runs_step_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨resp, rest, rfl, hf, hr⟩)
    · cases h
    · obtain ⟨x, rfl⟩ := (hC resp).mp hf
      exact ⟨x, rest, rfl, hr⟩
  · rintro ⟨x, rest, rfl, hr⟩
    exact .inr ⟨C x, rest, rfl, (hC _).mpr ⟨x, rfl⟩, hr⟩

theorem fits_probe (resp : Response) : Fits .probe resp ↔ ∃ r, resp = .probe r := by
  cases resp <;> simp [Fits]

theorem fits_facts (resp : Response) : Fits .libraryFacts resp ↔ ∃ r, resp = .facts r := by
  cases resp <;> simp [Fits]

theorem fits_replay (resp : Response) : Fits .replay resp ↔ ∃ r, resp = .replay r := by
  cases resp <;> simp [Fits]

theorem fits_read (f : ProjectFile) (resp : Response) :
    Fits (.read f) resp ↔ ∃ r, resp = .read r := by cases resp <;> simp [Fits]

theorem fits_replace (f : ProjectFile) (b : ByteArray) (resp : Response) :
    Fits (.replace f b) resp ↔ ∃ r, resp = .replace r := by cases resp <;> simp [Fits]

/-- An output write (response `done`), then a continuation. -/
theorem runs_then {α : Type} {e : Eff} (he : ∀ resp, Fits e resp ↔ resp = .done) (p : Plan α)
    (evs : List (Eff × Response)) (a : α) :
    Plan.Runs (.step e fun _ => p) evs (some a) ↔
      ∃ rest, evs = (e, .done) :: rest ∧ Plan.Runs p rest (some a) := by
  rw [Plan.runs_step_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨resp, rest, rfl, hf, hr⟩)
    · cases h
    · obtain rfl := (he resp).mp hf
      exact ⟨rest, rfl, hr⟩
  · rintro ⟨rest, rfl, hr⟩
    exact .inr ⟨.done, rest, rfl, (he _).mpr rfl, hr⟩

/-- An output write, then the exit code. -/
theorem runs_last {α : Type} {e : Eff} (he : ∀ resp, Fits e resp ↔ resp = .done) (c : α)
    (evs : List (Eff × Response)) (a : α) :
    Plan.Runs (.step e fun _ => .pure c) evs (some a) ↔ evs = [(e, .done)] ∧ a = c := by
  rw [runs_then he]
  constructor
  · rintro ⟨rest, rfl, hr⟩
    obtain ⟨rfl, h⟩ := (Plan.runs_pure_iff c rest (some a)).mp hr
    exact ⟨rfl, Option.some.inj h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl, .done _⟩

/-! ## The messages -/

/-- A refusal = its messages, one line each, on stderr + exit 2. -/
theorem runs_stop (ms : List String) (hm : ms ≠ []) (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (stop ms 2) evs (some code) ↔ Refused ms evs code := by
  have he : ms.isEmpty = false := List.isEmpty_eq_false_iff.mpr hm
  simp only [stop, he, Bool.false_eq_true, ↓reduceIte]
  exact runs_last (Plan.fits_err _) 2 evs code

theorem runs_say (m : String) (c : UInt32) (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (say m c) evs (some code) ↔ Said m c evs code :=
  runs_last (Plan.fits_out _) c evs code

/-! ## The toolchain -/

theorem textOf_iff (b : ByteArray) (s : String) : TextOf b s ↔ s = textOfBytes b := by
  unfold TextOf textOfBytes
  cases String.fromUTF8? b with
  | some s' =>
    simp only [Option.some.injEq, reduceCtorEq, false_and, or_false]
    exact eq_comm
  | none =>
    simp only [reduceCtorEq, true_and, false_or]
    rw [← String.toList_inj, String.toList_ofList]

/-- The text + its trim are functions of the bytes. -/
theorem text_trim (b : ByteArray) (P : String → String → Prop) :
    (∃ raw t, TextOf b raw ∧ Trimmed raw t ∧ P raw t) ↔
      P (textOfBytes b) (trimText (textOfBytes b)) := by
  constructor
  · rintro ⟨raw, t, hr, ht, hp⟩
    obtain rfl := (textOf_iff b raw).mp hr
    obtain rfl := trimmed_eq ht
    exact hp
  · intro hp
    exact ⟨_, _, (textOf_iff b _).mpr rfl, trimText_trimmed _, hp⟩

/-! ## The certificate + the registry's judgment -/

theorem certifiedList_iff (o : Observed) (c : Name) : certifiedList o c = true ↔ Certified o c := by
  unfold certifiedList listType Certified FieldsOk
  simp only [modulesName, profilesName, previewProfilesName, noticesName, removedName, moduleFields,
    profileFields, operationFields, deviationFields, noticeFields, removedFields]
  by_cases h1 : c = `Fvdep.Registry.modules
  · subst h1
    simp
  · by_cases h2 : c = `Fvdep.Registry.profiles
    · subst h2
      simp
    · by_cases h2' : c = `FvdepPreview.Registry.profiles
      · subst h2'
        simp
      · by_cases h3 : c = `Fvdep.Registry.notices
        · subst h3
          simp
        · by_cases h4 : c = `Fvdep.Registry.removed
          · subst h4
            simp
          · simp [h1, h2, h2', h3, h4]

theorem certifiedList_false (o : Observed) (c : Name) :
    certifiedList o c = false ↔ ¬Certified o c := by
  rw [← certifiedList_iff]
  cases certifiedList o c <;> simp

/-- The first list `certificate` holds that the observations do not certify. -/
theorem uncertified_first {o : Observed} {r : RawLists} {pre post : List (Name × Form × List Val)}
    {x : Name × Form × List Val} (e : certificate r = pre ++ x :: post) (hx : ¬Certified o x.1)
    (hpre : ∀ y ∈ pre, Certified o y.1) : uncertified o r = some x.1 := by
  unfold uncertified
  rw [List.find?_eq_some_iff_append.mpr
      ⟨by simpa [certifiedList_false] using hx, pre, post, e, fun y hy => by
        simpa [certifiedList_iff] using hpre y hy⟩]
  rfl

theorem find_overBudget (k : Nat) (F : Facts) (cs : List (Name × Name)) :
    ((cs.find? fun x => (defValue? F x.1).any fun v => (withinF F x.2 k v [] [x.1]).isNone).map
        (·.1)) =
      overBudget k F cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨c, reg⟩ := c
    simp only [List.find?_cons, overBudget]
    cases hv : defValue? F c with
    | none => simp [ih]
    | some v =>
      cases hw : withinF F reg k v [] [c] with
      | none => simp [hw]
      | some n => simp [hw, ih]

/-- The first registry list past the budget = the spec's. -/
theorem largeList_eq (k : Nat) (F : Facts) : largeList k F = overBudget k F (listsS F) :=
  find_overBudget k F (listsS F)

theorem judged_iff (o : Observed) (j : Except String Lists) :
    Judged o j ↔ j = Index.Command.judge o := by
  unfold Judged Index.Command.judge
  rw [largeList_eq, show indexNodes = 1000000 from rfl]
  cases overBudget 1000000 o.facts (listsS o.facts) with
  | some c => exact Iff.rfl
  | none =>
    simp only
    cases readRaw o.facts with
    | error c => exact Iff.rfl
    | ok r =>
      simp only
      cases hu : uncertified o r with
      | some c =>
        have hf := hu
        unfold uncertified at hf
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hf
        obtain ⟨hpx, pre, post, e, hpre⟩ := List.find?_eq_some_iff_append.mp hx
        have hnx : ¬Certified o x.1 := by
          rw [← certifiedList_iff]
          simpa using hpx
        have hpre' : ∀ y ∈ pre, Certified o y.1 := fun y hy => by
          rw [← certifiedList_iff]
          simpa using hpre y hy
        constructor
        · rintro (⟨pre', x', post', e', hx', hpre'', rfl⟩ | ⟨hall, _⟩)
          · rw [uncertified_first e' hx' hpre''] at hu
            have hx1 : x'.1 = x.1 := Option.some.inj hu
            show Except.error (formMsg x'.1) = Except.error (formLine x.1)
            rw [hx1]
            rfl
          · exact absurd (hall x (by simp [e])) hnx
        · rintro rfl
          exact .inl ⟨pre, x, post, e, hnx, hpre', rfl⟩
      | none =>
        have hall : ∀ y ∈ certificate r, Certified o y.1 := by
          unfold uncertified at hu
          simp only [Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true',
            Bool.not_eq_false] at hu
          exact fun y hy => (certifiedList_iff o y.1).mp (hu y hy)
        constructor
        · rintro (⟨pre, x, post, e, hx, _, _⟩ | ⟨_, hv⟩)
          · exact absurd (hall x (by simp [e])) hx
          · cases hval : validate o.facts (Lists.ofRaw r) <;> simp_all
        · intro hj
          refine .inr ⟨hall, ?_⟩
          cases hval : validate o.facts (Lists.ofRaw r) <;> simp_all

theorem fed_iff (o : Observed) (l : Lists) (i : IndexFile) (j : Except String ByteArray) :
    Fed o l i j ↔ j = feedStage o l i := by
  unfold Fed feedStage
  cases statuses o.facts o.axioms l with
  | error f => exact Iff.rfl
  | ok rs =>
    simp only
    cases Lifecycle.encodeLifecycle (Lifecycle.lifecycleOf i (locator rs)) with
    | error e => exact Iff.rfl
    | ok fb =>
      by_cases hc : fb.size ≤ 1048576
      · simp only [feedCap, hc, ↓reduceIte]
      · simp only [feedCap, hc, ↓reduceIte]
        rfl

theorem indexed_iff (h : ByteArray → String) (raw : String) (o : Observed) (l : Lists)
    (j : Except (List String × String) (List String × ByteArray × ByteArray × Nat)) :
    Indexed h raw o l j ↔ j = indexStage h raw o l := by
  unfold Indexed indexStage
  cases assemble o.facts o.axioms l raw h with
  | error f => exact Iff.rfl
  | ok p =>
    obtain ⟨v, ws⟩ := p
    simp only
    cases IndexFile.ofJson v with
    | error e => exact Iff.rfl
    | ok i =>
      simp only
      cases encodeIndex i with
      | error e => exact Iff.rfl
      | ok b =>
        by_cases hc : b.size ≤ 1048576
        · simp only [indexCap, hc, ↓reduceIte, fed_iff, exists_eq_left]
          cases feedStage o l i with
          | error m => exact Iff.rfl
          | ok fb => exact Iff.rfl
        · simp only [indexCap, hc, ↓reduceIte]
          rfl

/-! ## The stages -/

theorem runs_compareFeed (fb : ByteArray) (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (.step (.read .lifecycle) (compareFeed fb)) evs (some code) ↔
      ∃ rr post, evs = (.read .lifecycle, .read rr) :: post ∧ ComparedFeed fb rr post code := by
  rw [runs_fit (fits_read .lifecycle)]
  refine exists_congr fun rr => exists_congr fun post => and_congr_right fun _ => ?_
  cases rr with
  | error r => exact runs_stop _ (List.cons_ne_nil _ _) post code
  | ok x =>
    cases x with
    | none => exact runs_say _ _ post code
    | some
      c =>
      show
        Plan.Runs (if c.data = fb.data then say current 0 else say feedDiffers 1) post (some code) ↔
          if c.data = fb.data then Said "index.json is current" 0 post code
          else Said "lifecycle-v1.json differs from the library" 1 post code
      by_cases hc : c.data = fb.data
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact runs_say _ _ post code
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact runs_say _ _ post code

theorem runs_compare (b fb : ByteArray) (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (.step (.read .index) (Index.Command.compare b fb)) evs (some code) ↔
      ∃ rr post, evs = (.read .index, .read rr) :: post ∧ Compared b fb rr post code := by
  rw [runs_fit (fits_read .index)]
  refine exists_congr fun rr => exists_congr fun post => and_congr_right fun _ => ?_
  cases rr with
  | error r => exact runs_stop _ (List.cons_ne_nil _ _) post code
  | ok x =>
    cases x with
    | none => exact runs_say _ _ post code
    | some
      c =>
      show
        Plan.Runs
            (if c.data = b.data then Plan.step (.read .lifecycle) (compareFeed fb)
            else say differs 1)
            post (some code) ↔
          if c.data = b.data then
            ∃ rr' post',
              post = (.read .lifecycle, .read rr') :: post' ∧ ComparedFeed fb rr' post' code
          else Said "index.json differs from the library" 1 post code
      by_cases hc : c.data = b.data
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact runs_compareFeed fb post code
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact runs_say _ _ post code

theorem runs_writtenFeed (fb : ByteArray) (n : Nat) (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (.step (.replace .lifecycle fb) (writtenFeed n)) evs (some code) ↔
      ∃ rr post,
        evs = (.replace .lifecycle fb, .replace rr) :: post ∧ WroteFeed n rr post code := by
  rw [runs_fit (fits_replace .lifecycle fb)]
  refine exists_congr fun rr => exists_congr fun post => and_congr_right fun _ => ?_
  cases rr with
  | error r => exact runs_stop _ (List.cons_ne_nil _ _) post code
  | ok u => exact runs_say _ _ post code

theorem runs_written (b fb : ByteArray) (n : Nat) (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (.step (.replace .index b) (written fb n)) evs (some code) ↔
      ∃ rr post, evs = (.replace .index b, .replace rr) :: post ∧ Wrote fb n rr post code := by
  rw [runs_fit (fits_replace .index b)]
  refine exists_congr fun rr => exists_congr fun post => and_congr_right fun _ => ?_
  cases rr with
  | error r => exact runs_stop _ (List.cons_ne_nil _ _) post code
  | ok u => exact runs_writtenFeed fb n post code

theorem runs_finish (check : Bool) (ws : List String) (b fb : ByteArray) (n : Nat)
    (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (finish check ws b fb n) evs (some code) ↔ Decided check ws b fb n evs code := by
  have hact :
    ∀ rest,
      Plan.Runs
          (if check then .step (.read .index) (Index.Command.compare b fb)
          else .step (.replace .index b) (written fb n))
          rest (some code) ↔
        if check then
          ∃ rr post, rest = (.read .index, .read rr) :: post ∧ Compared b fb rr post code
        else
          ∃ rr post, rest = (.replace .index b, .replace rr) :: post ∧ Wrote fb n rr post code := by
    intro rest
    cases check
    · exact runs_written b fb n rest code
    · exact runs_compare b fb rest code
  unfold finish Decided
  cases ws with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append, exists_eq_left']
    exact hact evs
  | cons w
    ws =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, List.cons_append,
      List.nil_append]
    rw [runs_then (Plan.fits_err _)]
    exact exists_congr fun rest => and_congr_right fun _ => hact rest

theorem unchecked_none (ds : List Decl) (ns : List Name) :
    unchecked ds ns = none ↔ Checked ds ns := by
  unfold unchecked Checked
  simp only [Option.map_eq_none_iff, List.find?_eq_none]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  cases d.safety <;> simp

theorem unchecked_some (ds : List Decl) (ns : List Name) (c : Name) :
    unchecked ds ns = some c ↔ LeftOut ds ns c := by
  constructor
  · intro h
    unfold unchecked at h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hp, pre, post, e, hpre⟩ := List.find?_eq_some_iff_append.mp hd
    refine ⟨pre, d, post, e, ?_, ?_, (unchecked_none pre ns).mp ?_, rfl⟩
    · cases hs : d.safety <;> simp_all
    · cases hs : d.safety <;> simp_all
    · unfold unchecked
      simp only [Option.map_eq_none_iff, List.find?_eq_none]
      exact fun y hy => by simpa using hpre y hy
  · rintro ⟨pre, d, post, rfl, hs, hn, hpre, rfl⟩
    have h0 := (unchecked_none pre ns).mpr hpre
    unfold unchecked at h0 ⊢
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at h0
    refine
      Option.map_eq_some_iff.mpr
        ⟨d,
          List.find?_eq_some_iff_append.mpr
            ⟨by simp [hs, hn], pre, post, rfl, fun y hy => by simpa using h0 y hy⟩,
          rfl⟩

theorem runs_onReplay (h : ByteArray → String) (check : Bool) (tc : String) (o : Observed)
    (l : Lists) (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (.step .replay (onReplay h check tc o l)) evs (some code) ↔
      Replayed h check tc o l evs code := by
  rw [runs_fit fits_replay]
  unfold Replayed
  refine exists_congr fun rr => exists_congr fun rest => and_congr_right fun _ => ?_
  cases rr with
  | error r => exact runs_stop _ (List.cons_ne_nil _ _) rest code
  | ok x =>
    cases x with
    | rejected m k => exact runs_stop _ (List.cons_ne_nil _ _) rest code
    | accepted ns =>
      unfold onReplay
      simp only [replayStage]
      cases hu : unchecked o.facts.decls ns with
      | some c =>
        simp only [Option.map_some]
        refine (runs_stop _ (List.cons_ne_nil _ _) rest code).trans ⟨fun hr => ?_, ?_⟩
        · exact .inl ⟨c, (unchecked_some _ _ _).mp hu, hr⟩
        · rintro (⟨c', hl, hr⟩ | ⟨hc, _⟩)
          · have e := (unchecked_some _ _ _).mpr hl
            rw [hu] at e
            cases e
            exact hr
          · rw [(unchecked_none _ _).mpr hc] at hu
            cases hu
      | none =>
        have hc := (unchecked_none _ _).mp hu
        simp only [Option.map_none, indexed_iff, exists_eq_left]
        have hl :
          ¬∃ c,
              LeftOut o.facts.decls ns c ∧
                Refused [s!"Could not run the kernel replay: {c} was not checked."] rest code := by
          rintro ⟨c, hl, _⟩
          rw [(unchecked_some _ _ _).mpr hl] at hu
          cases hu
        rw [or_iff_right hl, and_iff_right hc]
        cases indexStage h tc o l with
        | error p =>
          obtain ⟨ws, m⟩ := p
          exact runs_stop _ (by simp) rest code
        | ok p =>
          obtain ⟨ws, b, fb, n⟩ := p
          exact runs_finish check ws b fb n rest code

theorem runs_onFacts (h : ByteArray → String) (check : Bool) (tc : String)
    (evs : List (Eff × Response)) (code : UInt32) :
    Plan.Runs (.step .libraryFacts (onFacts h check tc)) evs (some code) ↔
      Built h check tc evs code := by
  rw [runs_fit fits_facts]
  unfold Built
  refine exists_congr fun rf => exists_congr fun rest => and_congr_right fun _ => ?_
  cases rf with
  | error f =>
    cases f with
    | build l => exact runs_stop _ (List.cons_ne_nil _ _) rest code
    | load r => exact runs_stop _ (List.cons_ne_nil _ _) rest code
  | ok o =>
    simp only [judged_iff, exists_eq_left]
    unfold onFacts
    simp only [factsStage]
    cases Index.Command.judge o with
    | error m => exact runs_stop _ (List.cons_ne_nil _ _) rest code
    | ok l => exact runs_onReplay h check tc o l rest code

/-! ## Every plan completes; an interrupted run extends to a completed one -/

theorem fits_any (e : Eff) : ∃ r, Fits e r := by
  cases e with
  | out => exact ⟨.done, trivial⟩
  | err => exact ⟨.done, trivial⟩
  | read => exact ⟨.read (.ok none), trivial⟩
  | replace => exact ⟨.replace (.ok ()), trivial⟩
  | probe => exact ⟨.probe (.ok none), trivial⟩
  | libraryFacts => exact ⟨.facts (.error (.build "")), trivial⟩
  | replay => exact ⟨.replay (.ok (.accepted [])), trivial⟩
  | project => exact ⟨.project (.ancestors []), trivial⟩
  | file => exact ⟨.file .absent, trivial⟩
  | parse => exact ⟨.parse (.error (.key .anonymous)), trivial⟩
  | snapshot => exact ⟨.snapshot (.error (.store "")), trivial⟩
  | closure => exact ⟨.closure (.error ""), trivial⟩
  | view => exact ⟨.view (.error ⟨.io, ""⟩), trivial⟩
  | leanexport => exact ⟨.leanexport (.error ⟨.io, ""⟩), trivial⟩
  | stdin => exact ⟨.stdin .absent, trivial⟩
  | evaluate => exact ⟨.evaluate (.error ⟨.io, ""⟩), trivial⟩
  | outBytes => exact ⟨.done, trivial⟩
  | admit e =>
    cases e with
    | dest => exact ⟨.admit (.dest (.error "")), trivial⟩
    | base => exact ⟨.admit (.base (.error (.usage ""))), trivial⟩
    | tools => exact ⟨.admit (.tools (.error ⟨.io, ""⟩)), trivial⟩
    | capture => exact ⟨.admit (.capture (.error ⟨.io, ""⟩)), trivial⟩
    | barrier => exact ⟨.admit (.barrier (.error (.io, ""))), trivial⟩
    | fill => exact ⟨.admit (.fill (.error ⟨.io, ""⟩)), trivial⟩
    | roots => exact ⟨.admit (.roots (.ok none)), trivial⟩
    | leanexport => exact ⟨.admit (.leanexport (.error ⟨.io, ""⟩)), trivial⟩
    | observe => exact ⟨.admit (.observe (.error ⟨.io, ""⟩)), trivial⟩
    | compile => exact ⟨.admit (.compile (.error ⟨.io, ""⟩)), trivial⟩
    | kernels => exact ⟨.admit (.kernels (.error (.io, ""))), trivial⟩
  | workflow e =>
    cases e with
    | dest => exact ⟨.workflow (.dest (.error "")), trivial⟩
    | capture => exact ⟨.workflow (.capture (.error "")), trivial⟩
    | tools => exact ⟨.workflow (.tools (.error ⟨.io, ""⟩)), trivial⟩
    | rows => exact ⟨.workflow (.rows (.error "")), trivial⟩
    | closure => exact ⟨.workflow (.closure (.error "")), trivial⟩
    | view => exact ⟨.workflow (.view (.error ⟨.io, ""⟩)), trivial⟩
    | leanexport => exact ⟨.workflow (.leanexport (.error ⟨.io, ""⟩)), trivial⟩
    | barrier => exact ⟨.workflow (.barrier (.error (.io, ""))), trivial⟩
    | phases => exact ⟨.workflow (.phases (.error ⟨.io, ""⟩)), trivial⟩
    | kernels => exact ⟨.workflow (.kernels (.error (.io, ""))), trivial⟩
    | clock => exact ⟨.workflow (.clock ""), trivial⟩
    | guard => exact ⟨.workflow (.guard .busy), trivial⟩
    | diffView => exact ⟨.workflow (.view (.error ⟨.io, ""⟩)), trivial⟩
    | diffExport => exact ⟨.workflow (.leanexport (.error ⟨.io, ""⟩)), trivial⟩
    | evaluate => exact ⟨.workflow (.evaluate (.error ⟨.io, ""⟩)), trivial⟩
    | adapter => exact ⟨.workflow (.adapter (.error ⟨.io, ""⟩)), trivial⟩
    | frame => exact ⟨.workflow (.frame (.error ⟨.io, ""⟩)), trivial⟩
    | outDir => exact ⟨.workflow (.outDir (.error (.cache ""))), trivial⟩
    | natives => exact ⟨.workflow (.natives (.error ⟨.io, ""⟩)), trivial⟩
    | sysview => exact ⟨.workflow (.sysview (.toolchain "")), trivial⟩
    | phase1 => exact ⟨.workflow (.phase1 (.error ⟨.io, ""⟩)), trivial⟩
    | cbuild => exact ⟨.workflow (.cbuild (.error ⟨.io, ""⟩)), trivial⟩
    | outMake => exact ⟨.workflow (.written (.error "")), trivial⟩
    | outGuard => exact ⟨.workflow (.guard .busy), trivial⟩
    | outRemove => exact ⟨.workflow (.written (.error "")), trivial⟩
    | outPut => exact ⟨.workflow (.written (.error "")), trivial⟩
    | store => exact ⟨.workflow (.store (.error "")), trivial⟩
    | storeLock => exact ⟨.workflow (.storeLock .held), trivial⟩
    | storeUnlock => exact ⟨.workflow (.written (.error "")), trivial⟩
    | feed => exact ⟨.workflow (.feed (.error "")), trivial⟩
    | recordPut => exact ⟨.workflow (.written (.error "")), trivial⟩
    | place => exact ⟨.workflow (.place (.error .absent)), trivial⟩
  | grow e =>
    cases e with
    | setting => exact ⟨.grow (.setting none), trivial⟩
    | examine => exact ⟨.grow (.examine .absent), trivial⟩
    | mkroot => exact ⟨.grow (.written (.error "")), trivial⟩
    | now => exact ⟨.grow (.now 0), trivial⟩
    | lock => exact ⟨.grow (.lock .busy), trivial⟩
    | unlock => exact ⟨.grow (.written (.error "")), trivial⟩
    | putState => exact ⟨.grow (.written (.error "")), trivial⟩
    | free => exact ⟨.grow (.free (.error "")), trivial⟩
    | stage => exact ⟨.grow (.staged (.error "")), trivial⟩
    | unstage => exact ⟨.grow (.written (.error "")), trivial⟩
    | http => exact ⟨.grow (.http (.unstarted "")), trivial⟩
    | mono => exact ⟨.grow (.mono 0), trivial⟩
    | publish => exact ⟨.grow (.published .created), trivial⟩
    | sweep => exact ⟨.grow (.written (.error "")), trivial⟩
    | git => exact ⟨.grow (.git (.unstarted "")), trivial⟩
    | list => exact ⟨.grow (.listed .absent), trivial⟩
    | remove => exact ⟨.grow (.written (.error "")), trivial⟩
    | mkdir => exact ⟨.grow (.written (.error "")), trivial⟩
    | put => exact ⟨.grow (.written (.error "")), trivial⟩
    | admitDir => exact ⟨.grow (.staged (.error "")), trivial⟩
    | reclaim => exact ⟨.grow (.written (.error "")), trivial⟩
    | admitCache => exact ⟨.grow (.written (.error "")), trivial⟩

theorem runs_completes {α : Type} (p : Plan α) : ∃ evs a, Plan.Runs p evs (some a) := by
  induction p with
  | pure a => exact ⟨[], a, .done a⟩
  | step e k ih =>
    obtain ⟨r, hr⟩ := fits_any e
    obtain ⟨evs, a, h⟩ := ih r
    exact ⟨(e, r) :: evs, a, .step e k r evs (some a) hr h⟩

theorem runs_extends {α : Type} {p : Plan α} {evs : List (Eff × Response)}
    (h : Plan.Runs p evs none) : ∃ rest a, Plan.Runs p (evs ++ rest) (some a) := by
  generalize hn : (none : Option α) = r at h
  revert hn
  induction h with
  | done a => exact fun hn => by cases hn
  | stop e k => exact fun _ => runs_completes (.step e k)
  | step e k resp evs r hf _ ih =>
    intro hn
    obtain ⟨rest, a, h⟩ := ih hn
    exact ⟨rest, a, .step e k resp (evs ++ rest) (some a) hf h⟩

/-! ## The effects every run may perform -/

/-- Every effect a plan may perform, whatever the responses, satisfies `P`. -/
def Every {α : Type} (P : Eff → Prop) : Plan α → Prop
  | .pure _ => True
  | .step e k => P e ∧ ∀ r, Every P (k r)

theorem every_step {α : Type} {P : Eff → Prop} {e : Eff} {k : Response → Plan α} :
    Every P (.step e k) ↔ P e ∧ ∀ r, Every P (k r) := Iff.rfl

theorem every_runs {α : Type} {P : Eff → Prop} {p : Plan α} {evs : List (Eff × Response)}
    {r : Option α} (h : Plan.Runs p evs r) (hp : Every P p) : ∀ x ∈ evs, P x.1 := by
  revert hp
  induction h with
  | done => exact fun _ x hx => by cases hx
  | stop => exact fun _ x hx => by cases hx
  | step e k resp evs r _ _ ih =>
    intro hp x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp.1
    · exact ih (hp.2 resp) x hx

/-- What every effect of `fvdep index` meets: `index.json` + `lifecycle-v1.json` alone are read
(with `--check`) or replaced (without it); each output write = one or more messages, each on its own
line. -/
def Safe (check : Bool) (e : Eff) : Prop :=
  (∀ f, e = .read f → (f = .index ∨ f = .lifecycle) ∧ check = true) ∧
    (∀ f b, e = .replace f b → (f = .index ∨ f = .lifecycle) ∧ check = false) ∧
    ∀ s, (e = .out s ∨ e = .err s) → ∃ ms, ms ≠ [] ∧ s = lines ms

theorem safe_read (f : ProjectFile) (hf : f = .index ∨ f = .lifecycle) : Safe true (.read f) :=
  ⟨fun _ h => by
    cases h
    exact ⟨hf, rfl⟩, (fun _ _ h => by cases h), fun _ hs => by rcases hs with h | h <;> cases h⟩

theorem safe_replace (f : ProjectFile) (b : ByteArray) (hf : f = .index ∨ f = .lifecycle) :
    Safe false (.replace f b) :=
  ⟨(fun _ h => by cases h), fun _ _ h => by
    cases h
    exact ⟨hf, rfl⟩, fun _ hs => by rcases hs with h | h <;> cases h⟩

theorem safe_observe (check : Bool) (e : Eff) (he : e = .probe ∨ e = .libraryFacts ∨ e = .replay) :
    Safe check e := by
  rcases he with rfl | rfl | rfl <;>
    exact
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), fun _ hs => by
        rcases hs with h | h <;> cases h⟩

theorem safe_err (check : Bool) (ms : List String) (hm : ms ≠ []) : Safe check (.err (lines ms)) :=
  ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), fun s hs => by
    rcases hs with h | h
    · cases h
    · cases h
      exact ⟨ms, hm, rfl⟩⟩

theorem every_stop (check : Bool) (ms : List String) (hm : ms ≠ []) (c : UInt32) :
    Every (Safe check) (stop ms c) := by
  have he : ms.isEmpty = false := List.isEmpty_eq_false_iff.mpr hm
  simp only [stop, he, Bool.false_eq_true, ↓reduceIte]
  exact every_step.mpr ⟨safe_err check ms hm, fun _ => trivial⟩

theorem every_say (check : Bool) (m : String) (c : UInt32) : Every (Safe check) (say m c) :=
  every_step.mpr
    ⟨⟨(fun _ h => by cases h), (fun _ _ h => by cases h), fun s hs => by
        rcases hs with h | h
        · cases h
          exact ⟨[m], List.cons_ne_nil _ _, rfl⟩
        · cases h⟩,
      fun _ => trivial⟩

theorem every_compareFeed (fb : ByteArray) (r : Response) :
    Every (Safe true) (compareFeed fb r) := by
  unfold compareFeed
  split <;> (try split) <;>
    first
    | exact every_say true _ _
    | exact every_stop true _ (List.cons_ne_nil _ _) 2

theorem every_compare (b fb : ByteArray) (r : Response) :
    Every (Safe true) (Index.Command.compare b fb r) := by
  unfold Index.Command.compare
  split
  · split
    · exact every_step.mpr ⟨safe_read .lifecycle (.inr rfl), fun r => every_compareFeed fb r⟩
    · exact every_say true _ _
  · exact every_say true _ _
  · exact every_stop true _ (List.cons_ne_nil _ _) 2
  · exact every_stop true _ (List.cons_ne_nil _ _) 2

theorem every_writtenFeed (n : Nat) (r : Response) : Every (Safe false) (writtenFeed n r) := by
  unfold writtenFeed
  split <;>
    first
    | exact every_say false _ _
    | exact every_stop false _ (List.cons_ne_nil _ _) 2

theorem every_written (fb : ByteArray) (n : Nat) (r : Response) :
    Every (Safe false) (written fb n r) := by
  unfold written
  split
  · exact every_step.mpr ⟨safe_replace .lifecycle fb (.inr rfl), fun r => every_writtenFeed n r⟩
  · exact every_stop false _ (List.cons_ne_nil _ _) 2
  · exact every_stop false _ (List.cons_ne_nil _ _) 2

theorem every_finish (check : Bool) (ws : List String) (b fb : ByteArray) (n : Nat) :
    Every (Safe check) (finish check ws b fb n) := by
  have hact :
    Every (Safe check)
      (if check then Plan.step (.read .index) (Index.Command.compare b fb)
      else .step (.replace .index b) (written fb n)) := by
    cases check
    · exact every_step.mpr ⟨safe_replace .index b (.inl rfl), fun r => every_written fb n r⟩
    · exact every_step.mpr ⟨safe_read .index (.inl rfl), fun r => every_compare b fb r⟩
  unfold finish
  cases ws with
  | nil => exact hact
  | cons w ws => exact every_step.mpr ⟨safe_err check _ (List.cons_ne_nil _ _), fun _ => hact⟩

theorem every_onReplay (h : ByteArray → String) (check : Bool) (tc : String) (o : Observed)
    (l : Lists) (r : Response) : Every (Safe check) (onReplay h check tc o l r) := by
  unfold onReplay
  split
  · exact every_stop check _ (List.cons_ne_nil _ _) 2
  · split
    · exact every_stop check _ (by simp) 2
    · exact every_finish check _ _ _ _

theorem every_onFacts (h : ByteArray → String) (check : Bool) (tc : String) (r : Response) :
    Every (Safe check) (onFacts h check tc r) := by
  unfold onFacts
  split
  · exact every_stop check _ (List.cons_ne_nil _ _) 2
  · split
    · exact every_stop check _ (List.cons_ne_nil _ _) 2
    · exact
        every_step.mpr
          ⟨safe_observe check _ (.inr (.inr rfl)), fun r => every_onReplay h check tc _ _ r⟩

theorem every_onProbe (h : ByteArray → String) (check : Bool) (r : Response) :
    Every (Safe check) (onProbe h check r) := by
  unfold onProbe
  split
  · exact every_stop check _ (List.cons_ne_nil _ _) 2
  · exact
      every_step.mpr ⟨safe_observe check _ (.inr (.inl rfl)), fun r => every_onFacts h check _ r⟩

theorem every_plan (h : ByteArray → String) (check : Bool) :
    Every (Safe check) (Index.Command.plan h check) :=
  every_step.mpr ⟨safe_observe check _ (.inl rfl), fun r => every_onProbe h check r⟩

/-! ## The line rule -/

theorem isControl_false {c : Char} :
    isControl c = false ↔ ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  simp only [isControl, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> intro h <;> omega

theorem hexUpper_clean : ∀ k, k < 16 → isControl (hexUpper k) = false := by decide

/-- An escaped message holds no control character (interface §1's line rule). -/
theorem escapeControls_clean (m : String) (c : Char) (hc : c ∈ (escapeControls m).toList) :
    isControl c = false := by
  simp only [escapeControls, String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨d, _, hd⟩ := hc
  have hctl : isControl d = true → d.toNat ≤ 159 := by
    intro h
    simp only [isControl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    omega
  generalize hn : d.toNat = n at hd
  split at hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  · split at hd
    · have h159 := hctl ‹_›
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · exact hexUpper_clean _ (by omega)
      · exact hexUpper_clean _ (Nat.mod_lt _ (by decide))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [hd]
      simpa using ‹¬isControl d = true›

end FvdepAudit.Index.Command.Proof
