import FvdepAudit.Admit.Run.Proof.Pure
import FvdepAudit.Doc.Answer.Spec
import FvdepAudit.Index.Command.Proof.Basic
import FvdepCore.Cli

/-! `--json`'s option, writes + layout check = their statements (`FvdepAudit.Doc.Answer.Spec`). -/

namespace FvdepAudit.Doc.Answer.Proof

open FvdepCore FvdepCore.Doc FvdepAudit.Doc.Answer.Spec
open FvdepCore.Doc.Answer (answerOf jsonLine sealed stopOf)
open FvdepAudit.Admit.Run.Proof (lines_eq)
open FvdepAudit.Index.Command.Proof (runs_then runs_stop)

/-! ## The option -/

theorem takeJson_other {x : String} (rest : List String) (h1 : x ≠ "--") (h2 : x ≠ "--json")
    (h3 : ¬Valued x) :
    Cli.takeJson (x :: rest) = ((Cli.takeJson rest).1, x :: (Cli.takeJson rest).2) := by
  have hp : x ≠ "--project" := fun h => h3 (.inl h)
  have hb : x ≠ "--base" := fun h => h3 (.inr h)
  rw [Cli.takeJson.eq_def]
  split <;> simp_all

theorem takeJson_sound {ts r : List String} {j : Bool} (h : JsonTaken ts j r) :
    Cli.takeJson ts = (j, r) := by
  induction h with
  | done => simp [Cli.takeJson]
  | sep => simp [Cli.takeJson]
  | json => simp [Cli.takeJson]
  | valued o d rest j r hv _ ih => rcases hv with rfl | rfl <;> simp [Cli.takeJson, ih]
  | last o hv => rcases hv with rfl | rfl <;> simp [Cli.takeJson]
  | other x rest j r h1 h2 h3 _ ih => rw [takeJson_other rest h1 h2 h3, ih]

theorem takeJson_taken : ∀ ts : List String, JsonTaken ts (Cli.takeJson ts).1 (Cli.takeJson ts).2
  | [] => by simpa [Cli.takeJson] using JsonTaken.done
  | x :: rest => by
    by_cases h1 : x = "--"
    · subst h1
      simpa [Cli.takeJson] using JsonTaken.sep rest
    · by_cases h2 : x = "--json"
      · subst h2
        simpa [Cli.takeJson] using JsonTaken.json rest
      · by_cases h3 : Valued x
        · match rest with
          | [] =>
            have hl := JsonTaken.last x h3
            rcases h3 with rfl | rfl <;> simpa [Cli.takeJson] using hl
          |
          d :: rest' =>
            have hv := JsonTaken.valued x d rest' _ _ h3 (takeJson_taken rest')
            rcases h3 with rfl | rfl <;> simpa [Cli.takeJson] using hv
        · rw [takeJson_other rest h1 h2 h3]
          exact .other x rest _ _ h1 h2 h3 (takeJson_taken rest)
termination_by ts => ts.length
decreasing_by all_goals (simp_all; try omega)

/-- Interface §1: `takeJson` = the option written apart. -/
theorem takeJson_exact (ts r : List String) (j : Bool) :
    Cli.takeJson ts = (j, r) ↔ JsonTaken ts j r := by
  constructor
  · intro h
    have ht := takeJson_taken ts
    rw [h] at ht
    exact ht
  · exact takeJson_sound

/-! ## The writes -/

theorem runs_document (err : List String) (e : Envelope) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Doc.Answer.document err e) evs (some code) ↔ Document err e evs code := by
  have hd :
    ∀ (evs : Evs) (code : UInt32),
      Plan.Runs (.step (.outBytes (jsonLine e)) fun _ => .pure e.exit.code) evs (some code) ↔
        evs = [(.outBytes (jsonLine e), .done)] ∧ code = e.exit.code := by
    intro evs code
    rw [runs_then (Plan.fits_outBytes _)]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Plan.Runs.done _⟩
  unfold FvdepCore.Doc.Answer.document Document
  cases err with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
    exact hd evs code
  | cons l
    ls =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, List.cons_append,
      List.nil_append]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq, hd]
    constructor
    · rintro ⟨rest, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl, rfl⟩

theorem runs_write (json : Bool) (e : Envelope) (ls : List String) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Doc.Answer.write json e ls) evs (some code) ↔
      Written json e ls evs code := by
  unfold FvdepCore.Doc.Answer.write Written
  cases json with
  | true => exact runs_document [] e evs code
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_out _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Plan.Runs.done _⟩

theorem runs_stopAs (json : Bool) (e : Envelope) (line : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Doc.Answer.stop json e line) evs (some code) ↔
      Stopped json e line evs code := by
  unfold FvdepCore.Doc.Answer.stop Stopped
  cases json with
  | true => exact runs_document [line] e evs code
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_stop _ (List.cons_ne_nil _ _)]
    rfl

/-! ## The layout check -/

theorem sealed_exact (empty : List (String × FvdepCore.Json.Value))
    (he : FvdepCore.Doc.fits 31 (.obj empty) = true) (e : Envelope) :
    SealedS empty e (sealed empty e) := by
  refine ⟨?_, fun hw => ?_, fun hn => ?_⟩
  · unfold sealed
    split
    · assumption
    · simp [Envelope.wellFormed, he]
  · simp only [sealed, hw, ↓reduceIte]
  · simp [sealed, hn]

theorem stopOf_wellFormed {cmd : Command} {result : List (String × FvdepCore.Json.Value)}
    (hr : FvdepCore.Doc.fits 31 (.obj result) = true) (code : PublicCode) (detail : String) :
    (stopOf cmd result code detail).wellFormed = true := by simp [stopOf, Envelope.wellFormed, hr]

end FvdepAudit.Doc.Answer.Proof
