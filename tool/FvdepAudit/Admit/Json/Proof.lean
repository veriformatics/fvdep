import FvdepAudit.Admit.Json.Spec
import FvdepAudit.Doc.Answer.Proof
import FvdepAudit.Grow.Admission.Proof
import FvdepAudit.Workflow.Check.Proof.Report

/-! `fvdep admit … --json` = its statements (`FvdepAudit.Admit.Json.Spec`): the runs, their judging
part = a run of the text plan, the envelope's layout + exit, the command line. -/

namespace FvdepAudit.Admit.Json.Proof

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Bridge FvdepAudit.Admit.Json.Spec
open FvdepAudit.Admit.Run.Spec (Evs infraS refusedS)
open FvdepAudit.Doc.Answer.Proof (runs_document sealed_exact takeJson_sound takeJson_taken)
open FvdepAudit.Doc.Answer.Spec (Document SealedS answerS stopS)
open FvdepAudit.Grow.Admission.Proof (bridge judge_exact)

/-! ## The runs -/

/-- A completed run of `fvdep admit … --json` = exactly `AdmitJsonRun`. -/
theorem json_exact (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (code : UInt32) :
    Plan.Runs (jsonPlan h lim p dir rev) evs (some code) ↔
      AdmitJsonRun h lim p dir rev evs code := by
  unfold jsonPlan AdmitJsonRun
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun j => ?_
  rw [judge_exact, runs_document]

/-- An interrupted run = a prefix of a complete one. -/
theorem json_prefix (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (hr : Plan.Runs (jsonPlan h lim p dir rev) evs none) :
    ∃ rest code, AdmitJsonRun h lim p dir rev (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (json_exact h lim p dir rev _ code).mp hc⟩

/-- A run cut before its first effect. -/
theorem runs_cut {α : Type} (p : Plan α) : Plan.Runs p [] none ∨ ∃ a, p = .pure a := by
  cases p with
  | pure a => exact .inr ⟨a, rfl⟩
  | step e k => exact .inl (.stop e k)

/-- Every write of a result = a step (no result writes nothing). -/
theorem writeJudged_cut (j : Judged) : Plan.Runs (writeJudged j) [] none := by
  cases j with
  | global g => cases g <;> exact .stop _ _
  | empty => exact .stop _ _
  | build st => exact .stop _ _
  | results c pid rs => exact .stop _ _

theorem document_writes {err : List String} {e : FvdepCore.Doc.Envelope} {evs : Evs}
    {r : Option UInt32} (hr : Plan.Runs (FvdepCore.Doc.Answer.document err e) evs r) :
    ∀ x ∈ evs, JsonWriteS x.1 := by
  have full :
    ∀ (evs : Evs) (code : UInt32), Document err e evs code → ∀ x ∈ evs, JsonWriteS x.1 := by
    intro evs code h x hx
    obtain ⟨rfl, -⟩ := h
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · cases hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact .inl ⟨_, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact .inr ⟨_, rfl⟩
  cases r with
  | some code => exact full evs code ((runs_document err e evs code).mp hr)
  | none =>
    obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
    exact fun x hx => full _ code ((runs_document err e _ code).mp hc) x (List.mem_append_left _ hx)

/-- `--json` judges as the text does: every run, completed or interrupted = a run of the text plan
cut before a write, then output writes (escaped stderr lines, the envelope). -/
theorem json_shared (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (jsonPlan h lim p dir rev) evs r) :
    ∃ evs₁ evs₂,
      evs = evs₁ ++ evs₂ ∧
        Plan.Runs (Plan.plan h lim p dir rev) evs₁ none ∧ ∀ x ∈ evs₂, JsonWriteS x.1 := by
  rw [bridge]
  have done :
    ∀ (evs₁ evs₂ : Evs) (j : Judged),
      Plan.Runs (judge h lim p dir rev) evs₁ (some j) →
        Plan.Runs ((judge h lim p dir rev).bind writeJudged) evs₁ none :=
    fun evs₁ _ j hj =>
    (Plan.runs_bind_none _ _ _).mpr (.inr ⟨evs₁, [], j, by simp, hj, writeJudged_cut j⟩)
  cases r with
  | some code =>
    obtain ⟨evs₁, evs₂, j, rfl, hj, hd⟩ := (Plan.runs_bind_some _ _ _ _).mp hr
    exact ⟨evs₁, evs₂, rfl, done evs₁ evs₂ j hj, document_writes hd⟩
  | none =>
    rcases (Plan.runs_bind_none _ _ _).mp hr with hj | ⟨evs₁, evs₂, j, rfl, hj, hd⟩
    · exact ⟨evs, [], by simp, (Plan.runs_bind_none _ _ _).mpr (.inl hj), by simp⟩
    · exact ⟨evs₁, evs₂, rfl, done evs₁ evs₂ j hj, document_writes hd⟩

/-! ## The envelope -/

theorem entryJson_eq (s v : String) (r : Option String) (ds : List String)
    (c : Option FvdepCore.Json.Value) : entryJson s v r ds c = entryS s v r ds (c.getD .null) := by
  unfold entryJson entryS
  cases r <;> rfl

theorem outcomeJson_eq (o : Admit.Outcome) : outcomeJson o = outcomeS o := by
  cases o <;> simp only [outcomeJson, outcomeS, entryJson_eq] <;> rfl

theorem resultOf_eq (pid : String) (s : Option String) (es : List FvdepCore.Json.Value) :
    resultOf pid s es = resultS pid s es := by
  unfold resultOf resultS
  cases s <;> rfl

theorem isInfra_eq (o : Admit.Outcome) : o.isInfra = infraS o := by cases o <;> rfl

theorem infraStop_find (rs : List (Admit.Outcome × List String)) :
    infraStopOf rs =
      match rs.find? fun r => infraS r.1 with
      | some (.infra s k _, _) =>
        some
          ⟨FvdepAudit.Workflow.Check.Spec.codeS k.code, s ++ ": " ++ k.detail,
            Plan.infraLine k.code (s ++ ": " ++ k.detail)⟩
      | _ => none := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨o, ws⟩ := x
    unfold infraStopOf at ih ⊢
    rw [List.findSome?_cons]
    cases o with
    | infra s k
      ds =>
      simp only [List.find?_cons, infraS, FvdepAudit.Workflow.Check.Proof.publicCode_eq]
      rfl
    | _ => simpa [infraS] using ih

theorem envelopeOf_eq (pid : String) (j : Judged) : envelopeOf pid j = envelopeS pid j := by
  have ho : outcomeJson = outcomeS := funext outcomeJson_eq
  cases j with
  | global g =>
    cases g with
    | refused ss =>
      simp only [envelopeOf, envelopeS, entryJson_eq, resultOf_eq]
      rfl
    | fail st =>
      simp only [envelopeOf, envelopeS, resultOf_eq]
      rfl
  | empty =>
    simp only [envelopeOf, envelopeS, resultOf_eq]
    rfl
  | build st =>
    simp only [envelopeOf, envelopeS, resultOf_eq]
    rfl
  | results c id rs =>
    simp only [envelopeOf, envelopeS, resultOf_eq, infraStop_find, ho]
    have hr : (rs.any fun r => r.1.isRefused) = rs.any fun r => refusedS r.1 := by congr 1
    rw [hr]
    generalize rs.find? (fun r => infraS r.1) = f
    cases f with
    | none => rfl
    | some x =>
      obtain ⟨o, ws⟩ := x
      cases o <;> rfl

theorem empty_fits {pid : String} (hp : pid.utf8ByteSize ≤ FvdepCore.Json.maxStringBytes) :
    FvdepCore.Doc.fits 31 (.obj (resultS pid none [])) = true := by
  have h1 : "entries".utf8ByteSize ≤ FvdepCore.Json.maxStringBytes := by decide
  have h2 : "snapshot".utf8ByteSize ≤ FvdepCore.Json.maxStringBytes := by decide
  have h3 : "verification_profile".utf8ByteSize ≤ FvdepCore.Json.maxStringBytes := by decide
  simp [resultS, FvdepCore.Doc.fits, FvdepCore.Doc.fitsMembers, FvdepCore.Doc.fitsList,
    FvdepCore.Doc.keysAscending, hp, h1, h2, h3]

/-- J2 under `admit`: for a profile id within J's string cap, the printed envelope is well-formed
always + = J2's layout whenever that layout is, else fvdep's `internal` fault. -/
theorem json_results (pid : String) (hp : pid.utf8ByteSize ≤ FvdepCore.Json.maxStringBytes)
    (j : Judged) : SealedS (resultS pid none []) (envelopeS pid j) (envelope pid j) := by
  unfold envelope
  rw [envelopeOf_eq, resultOf_eq]
  exact sealed_exact _ (empty_fits hp) _

/-- The envelope's exit before the layout check = the text's (B8: 2 > 1 > 0). -/
theorem layout_exit (pid : String) (j : Judged) : (envelopeS pid j).exit.code = j.text.2.2 := by
  rw [← envelopeOf_eq]
  cases j with
  | global g => cases g <;> rfl
  | empty => rfl
  | build st => rfl
  | results c id
    rs =>
    have hi : (infraStopOf rs).isSome = (Plan.infraLineOf rs).isSome := by
      unfold infraStopOf Plan.infraLineOf
      induction rs with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨o, ws⟩ := x
        rw [List.findSome?_cons, List.findSome?_cons]
        cases o <;>
          first
          | rfl
          | exact ih
    simp only [envelopeOf, Judged.text, Plan.render]
    cases h : infraStopOf rs with
    | some st =>
      rw [h] at hi
      simp [← hi, FvdepCore.Doc.Answer.stopOf, FvdepCore.Status.Exit.code]
    | none =>
      rw [h] at hi
      simp only [← hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases rs.any fun r => r.1.isRefused <;> rfl

/-! ## The command line -/

theorem admitToks_eq (rest : List String) (d : String) (r : Option String) :
    Cli.admitToks rest = some (d, r) ↔
      d.startsWith "-" = false ∧
        (rest = [d] ∧ r = none ∨
          ∃ b,
            r = some b ∧
              b.startsWith "-" = false ∧ (rest = [d, "--base", b] ∨ rest = ["--base", b, d])) := by
  constructor
  · intro h
    unfold Cli.admitToks at h
    split at h
    · rename_i x
      cases hx : x.startsWith "-"
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hx, .inl ⟨rfl, rfl⟩⟩
      · simp [hx] at h
    · rename_i x y
      cases hx : x.startsWith "-" <;> cases hy : y.startsWith "-"
      · simp only [hx, hy, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hx, .inr ⟨y, rfl, hy, .inl rfl⟩⟩
      all_goals simp [hx, hy] at h
    · rename_i y x _
      cases hx : x.startsWith "-" <;> cases hy : y.startsWith "-"
      · simp only [hx, hy, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hx, .inr ⟨y, rfl, hy, .inr rfl⟩⟩
      all_goals simp [hx, hy] at h
    · simp at h
  · rintro ⟨hd, ⟨rfl, rfl⟩ | ⟨b, rfl, hb, rfl | rfl⟩⟩
    · simp [Cli.admitToks, hd]
    · simp [Cli.admitToks, hd, hb]
    · by_cases e : b = "--base"
      · subst e
        simp at hb
      · simp [Cli.admitToks, hd, hb]

/-- U7 B1's grammar: `admitArgs` = `AdmitLine`. -/
theorem admit_args_eq (args : List String) (d : String) (r : Option String) (j : Bool) :
    Cli.admitArgs args = some (d, r, j) ↔ AdmitLine args d r j := by
  unfold AdmitLine
  constructor
  · intro h
    unfold Cli.admitArgs at h
    split at h
    · rename_i rest
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := h
      exact ⟨rest, (Cli.takeJson rest).2, rfl, takeJson_taken rest, (admitToks_eq _ _ _).mp hx⟩
    · cases h
  · rintro ⟨ts, rest, rfl, hj, hr⟩
    simp [Cli.admitArgs, takeJson_sound hj, (admitToks_eq rest d r).mpr hr]

/-- The printed envelope's exit = the text's while the layout is well-formed, else 2 (the layout
check's stop). -/
theorem json_exit (pid : String) (j : Judged) :
    (envelopeS pid j).exit.code = j.text.2.2 ∧
      (pid.utf8ByteSize ≤ FvdepCore.Json.maxStringBytes →
        (envelope pid j).exit.code = if (envelopeS pid j).wellFormed then j.text.2.2 else 2) := by
  refine ⟨layout_exit pid j, fun hp => ?_⟩
  obtain ⟨-, h1, h2⟩ := json_results pid hp j
  cases h : (envelopeS pid j).wellFormed with
  | true =>
    exact
      (congrArg (fun e : FvdepCore.Doc.Envelope => e.exit.code) (h1 h)).trans (layout_exit pid j)
  | false => exact congrArg FvdepCore.Status.Exit.code (h2 h).2.1

end FvdepAudit.Admit.Json.Proof
