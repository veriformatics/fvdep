import FvdepAudit.Grow.State.Proof.Nodes

/-! S4 `state.json` (contract `docs/contracts/U13-growth.md` S4, N2 `GrowCodecClaims`): the JSON =
the layout, extraction inverts it, the layout of a well-formed node tree is a J1-valid value, the
document claims (the walk + the relations) + the byte claims + the typed read. -/

namespace FvdepAudit.Grow.State.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Grow FvdepAudit.Doc.Spec
  FvdepAudit.Doc.Proof FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
open FvdepCore.Index (IndexError dropFinalLF arrAt)
open FvdepAudit.Index.Spec (withoutFinalLF)
open FvdepAudit.Index.Proof (first_none_iff dropFinalLF_eq dropFinalLF_push)
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

/-! ## The JSON = the layout -/

theorem result_text : Result.text = resultTextS := by
  funext r
  cases r <;> rfl

theorem kind_text : StopKind.text = kindTextS := by
  funext k
  cases k <;> rfl

theorem source_text : Source.text = sourceTextS := by
  funext s
  cases s <;> rfl

theorem end_toJson : End.toJson = endLayout := by
  funext e
  simp only [End.toJson, endLayout, optJson_eq, optV, rec_toJson, result_text]

theorem input_toJson : Input.toJson = inputLayout := by
  funext i
  cases i <;> simp only [Input.toJson, inputLayout, optJson_eq, optV]

theorem stop_toJson : Stop.toJson = stopLayout := by
  funext s
  simp only [Stop.toJson, stopLayout, kind_text]

theorem attempt_toJson : Attempt.toJson = attemptLayout := by
  funext a
  simp only [Attempt.toJson, attemptLayout, optJson_eq, end_toJson, rec_toJson, input_toJson,
    stop_toJson, source_text]

theorem qentry_toJson : QEntry.toJson = qentryLayout := by
  funext q
  rfl

theorem state_encode (s : State) : s.toJson = stateLayout s := by
  simp only [State.toJson, stateLayout, optJson_eq, attempt_toJson, qentry_toJson]

/-! ## Extraction inverts the layout -/

theorem natAt_int (n : Nat) : natAt (some (.int (n : Int))) = n := by simp [natAt]

theorem rec_extract (r : Rec) : recOfValue (recLayout r) = r := by
  rcases r with ⟨b, n, d⟩
  simp [recOfValue, recLayout, membersOf, member?, textOf, natAt]

theorem result_extract (r : Result) : Result.ofText (resultTextS r) = some r := by cases r <;> rfl

theorem end_extract (e : End) : endOfValue (endLayout e) = e := by
  rcases e with ⟨adm, t, c, reason, res, tip⟩
  rcases adm with _ | ⟨b, n, d⟩ <;> cases reason <;> cases tip <;>
    simp [endOfValue, endLayout, membersOf, member?, textOf, natAt, textOpt, recOfValue,
      result_extract, Commit.parse_toString, recLayout]

/-- `end_extract` over `endLayout`'s unfolded body (the form a simp unfolding it meets). -/
theorem end_extract' (e : End) :
    endOfValue
        (.obj
          [("admission", (e.admission.map recLayout).getD .null), ("at", .int e.time),
            ("charged", .int e.charged), ("reason", (e.reason.map .str).getD .null),
            ("result", .str (resultTextS e.result)),
            ("tip", (e.tip.map fun c => .str (toString c)).getD .null)]) =
      e := end_extract e

theorem input_extract (i : Input) : inputOfValue (inputLayout i) = i := by
  cases i with
  | stored t b n d u => simp [inputOfValue, inputLayout, membersOf, member?, textOf, natAt]
  | absent a t n u =>
    cases u <;> simp [inputOfValue, inputLayout, membersOf, member?, textOf, natAt, textOpt]

theorem stop_extract (s : Stop) : stopOfValue (stopLayout s) = s := by
  rcases s with ⟨t, d, k, c⟩
  cases k <;>
    simp [stopOfValue, stopLayout, membersOf, member?, textOf, natAt, kindTextS,
      Commit.parse_toString]

theorem attempt_extract (a : Attempt) : attemptOfValue (attemptLayout a) = a := by
  rcases a with
    ⟨base, ended, files, inputs, lease, n, queued, ranking, reserved, source, started, stops,
      target⟩
  have hf : (files.map recLayout).map recOfValue = files := by
    simp [List.map_map, Function.comp_def, rec_extract]
  have hi : (inputs.map inputLayout).map inputOfValue = inputs := by
    simp [List.map_map, Function.comp_def, input_extract]
  have hs : (stops.map stopLayout).map stopOfValue = stops := by
    simp [List.map_map, Function.comp_def, stop_extract]
  cases ended <;> cases queued <;> cases ranking <;> cases source <;>
    simp [attemptOfValue, attemptLayout, membersOf, member?, textOf, natAt, textOpt, arrAt, optV,
      Commit.parse_toString, end_extract', sourceTextS, hf, hi, hs, endLayout]

theorem qentry_extract (q : QEntry) : qentryOfValue (qentryLayout q) = q := by
  rcases q with ⟨a, i, t⟩
  simp [qentryOfValue, qentryLayout, membersOf, member?, textOf, natAt]

theorem state_extract (s : State) : stateOfValue (stateLayout s) = s := by
  rcases s with ⟨attempts, next, qnext, queue, ranking⟩
  have ha : (attempts.map attemptLayout).map attemptOfValue = attempts := by
    simp [List.map_map, Function.comp_def, attempt_extract]
  have hq : (queue.map qentryLayout).map qentryOfValue = queue := by
    simp [List.map_map, Function.comp_def, qentry_extract]
  cases ranking <;>
    simp [stateOfValue, stateLayout, membersOf, member?, natAt, textOpt, arrAt, optV, ha, hq]

theorem state_layout_injective {s s' : State} (h : stateLayout s = stateLayout s') : s = s' := by
  rw [← state_extract s, h, state_extract s']

/-! ## Keys ascend -/

theorem rec_keys (r : Rec) : keysAscend (recLayout r) = true := by
  simp [recLayout, keysAscend, keysAscendMembers]

theorem end_keys (e : End) : keysAscend (endLayout e) = true := by
  rcases e with ⟨adm, t, c, reason, res, tip⟩
  cases adm <;> cases reason <;> cases tip <;>
    simp [endLayout, keysAscend, keysAscendMembers, recLayout]

theorem input_keys (i : Input) : keysAscend (inputLayout i) = true := by
  cases i with
  | stored => simp [inputLayout, keysAscend, keysAscendMembers]
  | absent a t n u => cases u <;> simp [inputLayout, keysAscend, keysAscendMembers]

theorem stop_keys (s : Stop) : keysAscend (stopLayout s) = true := by
  simp [stopLayout, keysAscend, keysAscendMembers]

theorem attempt_keys (a : Attempt) : keysAscend (attemptLayout a) = true := by
  have hend : keysAscend (optV endLayout a.ended) = true := by
    cases a.ended <;> simp [optV, end_keys, keysAscend]
  have hq : keysAscend (optV (fun (q : Nat) => Value.int q) a.queued) = true := by
    cases a.queued <;> simp [optV, keysAscend]
  have hr : keysAscend (optV .str a.ranking) = true := by
    cases a.ranking <;> simp [optV, keysAscend]
  simp [attemptLayout, keysAscend, keysAscendMembers, hend, hq, hr,
    FvdepAudit.Index.Proof.keys_map recLayout rec_keys,
    FvdepAudit.Index.Proof.keys_map inputLayout input_keys,
    FvdepAudit.Index.Proof.keys_map stopLayout stop_keys]

theorem qentry_keys (q : QEntry) : keysAscend (qentryLayout q) = true := by
  simp [qentryLayout, keysAscend, keysAscendMembers]

theorem state_keys (s : State) : keysAscend (stateLayout s) = true := by
  have hr : keysAscend (optV .str s.ranking) = true := by
    cases s.ranking <;> simp [optV, keysAscend]
  simp [stateLayout, keysAscend, keysAscendMembers, hr,
    FvdepAudit.Index.Proof.keys_map attemptLayout attempt_keys,
    FvdepAudit.Index.Proof.keys_map qentryLayout qentry_keys]

/-! ## J1 validity -/

section Valid

theorem jmax : FvdepAudit.Json.Spec.maxInt = 9007199254740991 := rfl

theorem ints_on {α : Type} (f : α → Value) (P : α → Prop)
    (h : ∀ x, P x → FvdepAudit.Json.Spec.intsFit (f x) = true) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → FvdepAudit.Json.Spec.intsFitList (xs.map f) = true
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.map_cons, FvdepAudit.Json.Spec.intsFitList, h x (hx x (by simp)), Bool.true_and]
    exact ints_on f P h xs fun y hy => hx y (by simp [hy])

theorem if_obj (ms : List (String × Value)) :
    FvdepAudit.Json.Spec.intsFit (.obj ms) = FvdepAudit.Json.Spec.intsFitMembers ms := rfl

theorem if_arr (xs : List Value) :
    FvdepAudit.Json.Spec.intsFit (.arr xs) = FvdepAudit.Json.Spec.intsFitList xs := rfl

theorem if_str (s : String) : FvdepAudit.Json.Spec.intsFit (.str s) = true := rfl

theorem if_null : FvdepAudit.Json.Spec.intsFit .null = true := rfl

theorem if_int {n : Nat} (h : n ≤ 9007199254740991) :
    FvdepAudit.Json.Spec.intsFit (.int (n : Int)) = true := by
  simp only [FvdepAudit.Json.Spec.intsFit, jmax, Int.natAbs_natCast]
  exact decide_eq_true h

theorem if_mem_cons (k : String) (v : Value) (ms : List (String × Value)) :
    FvdepAudit.Json.Spec.intsFitMembers ((k, v) :: ms) =
      (FvdepAudit.Json.Spec.intsFit v && FvdepAudit.Json.Spec.intsFitMembers ms) := rfl

theorem if_mem_nil : FvdepAudit.Json.Spec.intsFitMembers [] = true := rfl

theorem rec_ints (r : Rec) (h : RecNodeWF r) :
    FvdepAudit.Json.Spec.intsFit (recLayout r) = true := by
  simp only [recLayout, if_obj, if_mem_cons, if_mem_nil, if_int h.1, if_str, Bool.and_self]

theorem end_ints (e : End) (h : EndNodeWF e) :
    FvdepAudit.Json.Spec.intsFit (endLayout e) = true := by
  rcases e with ⟨adm, t, c, reason, res, tip⟩
  obtain ⟨hadm, ht, hc, -⟩ := h
  simp only at hadm ht hc
  have ha : FvdepAudit.Json.Spec.intsFit ((adm.map recLayout).getD .null) = true := by
    cases adm with
    | none => rfl
    | some r => exact rec_ints r (hadm r rfl)
  have hr : FvdepAudit.Json.Spec.intsFit ((reason.map .str).getD .null) = true := by
    cases reason <;> rfl
  have htip :
    FvdepAudit.Json.Spec.intsFit ((tip.map fun c => Value.str (toString c)).getD .null) = true := by
    cases tip <;> rfl
  simp only [endLayout, if_obj, if_mem_cons, if_mem_nil, ha, hr, htip, if_str,
    if_int (show t ≤ 9007199254740991 by omega), if_int (show c ≤ 9007199254740991 by omega),
    Bool.and_self]

theorem input_ints (i : Input) (h : InputNodeWF i) :
    FvdepAudit.Json.Spec.intsFit (inputLayout i) = true := by
  cases i with
  | stored t b n d u =>
    obtain ⟨ht, hb, -⟩ := h
    simp only [inputLayout, if_obj, if_mem_cons, if_mem_nil, if_str, if_int hb,
      if_int (show t ≤ 9007199254740991 by omega), Bool.and_self]
  | absent a t n u =>
    obtain ⟨-, ht, -⟩ := h
    have hu : FvdepAudit.Json.Spec.intsFit ((u.map .str).getD .null) = true := by cases u <;> rfl
    simp only [inputLayout, if_obj, if_mem_cons, if_mem_nil, if_str, hu,
      if_int (show t ≤ 9007199254740991 by omega), Bool.and_self]

theorem stop_ints (s : Stop) (h : StopNodeWF s) :
    FvdepAudit.Json.Spec.intsFit (stopLayout s) = true := by
  have : s.time ≤ 253402300799 := h.1
  simp only [stopLayout, if_obj, if_mem_cons, if_mem_nil, if_str,
    if_int (show s.time ≤ 9007199254740991 by omega), Bool.and_self]

theorem attempt_ints (a : Attempt) (h : AttemptNodeWF a) :
    FvdepAudit.Json.Spec.intsFit (attemptLayout a) = true := by
  obtain ⟨hend, hfiles, hinputs, hlease, hn, hq, -, hres, hstarted, hstops, -⟩ := h
  have he : FvdepAudit.Json.Spec.intsFit (optV endLayout a.ended) = true := by
    cases he : a.ended with
    | none => rfl
    | some e => exact end_ints e (hend e he)
  have hqq :
    FvdepAudit.Json.Spec.intsFit (optV (fun (q : Nat) => Value.int q) a.queued) = true := by
    cases hq' : a.queued with
    | none => rfl
    | some q =>
      have := (hq q hq').2
      exact if_int (show q ≤ 9007199254740991 by omega)
  have hr : FvdepAudit.Json.Spec.intsFit (optV .str a.ranking) = true := by cases a.ranking <;> rfl
  have hf := ints_on recLayout RecNodeWF rec_ints a.files hfiles
  have hi := ints_on inputLayout InputNodeWF input_ints a.inputs hinputs
  have hs := ints_on stopLayout StopNodeWF stop_ints a.stops hstops
  have hl : a.lease ≤ 253402300799 := hlease
  have hn' : a.n ≤ 2147483647 := hn.2
  have hst : a.started ≤ 253402300799 := hstarted
  simp only [attemptLayout, if_obj, if_arr, if_mem_cons, if_mem_nil, if_str, he, hqq, hr, hf, hi,
    hs, if_int (show a.lease ≤ 9007199254740991 by omega),
    if_int (show a.n ≤ 9007199254740991 by omega),
    if_int (show a.reserved ≤ 9007199254740991 by omega),
    if_int (show a.started ≤ 9007199254740991 by omega), Bool.and_self]

theorem qentry_ints (q : QEntry) (h : QEntryNodeWF q) :
    FvdepAudit.Json.Spec.intsFit (qentryLayout q) = true := by
  have ha : q.added ≤ 253402300799 := h.1
  have hi : q.id ≤ 2147483647 := h.2.1.2
  simp only [qentryLayout, if_obj, if_mem_cons, if_mem_nil, if_str,
    if_int (show q.added ≤ 9007199254740991 by omega),
    if_int (show q.id ≤ 9007199254740991 by omega), Bool.and_self]

theorem state_ints (s : State) (h : StateNodeWF s) :
    FvdepAudit.Json.Spec.intsFit (stateLayout s) = true := by
  obtain ⟨hatt, -, hn2, -, hq2, hqueue, -⟩ := h
  have ha := ints_on attemptLayout AttemptNodeWF attempt_ints s.attempts hatt
  have hq := ints_on qentryLayout QEntryNodeWF qentry_ints s.queue hqueue
  have hr : FvdepAudit.Json.Spec.intsFit (optV .str s.ranking) = true := by cases s.ranking <;> rfl
  have h1 : FvdepAudit.Json.Spec.intsFit (.int 1) = true := by decide
  simp only [stateLayout, if_obj, if_arr, if_mem_cons, if_mem_nil, ha, hq, hr, h1,
    if_int (show s.next ≤ 9007199254740991 by omega),
    if_int (show s.qnext ≤ 9007199254740991 by omega), Bool.and_self]

theorem name_size {s : String} (h : GrowNameText s) :
    s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
  have := h.1
  simp only [FvdepAudit.Json.Spec.maxStringBytes]
  omega

theorem url_size {s : String} (h : UrlText s) :
    s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
  have := h.1
  simp only [FvdepAudit.Json.Spec.maxStringBytes]
  omega

theorem text_size {s : String} (h : TextFits 1024 s) :
    s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
  have := h.2.1
  simp only [FvdepAudit.Json.Spec.maxStringBytes]
  omega

theorem target_size {s : String} (h : TargetText s) :
    s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
  obtain ⟨t, ht, rfl⟩ := h
  have := ht.2.2.2.1
  simp only [FvdepAudit.Json.Spec.maxStringBytes]
  omega

theorem pid_size {s : String} (h : PidText s) :
    s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
  obtain ⟨t, ht, -, rfl⟩ := h
  have := ht.2.2.2.1
  simp only [FvdepAudit.Json.Spec.maxStringBytes]
  omega

theorem rec_strings (r : Rec) (h : RecNodeWF r) :
    FvdepAudit.Json.Spec.stringsFit (recLayout r) = true := by
  simp +decide [recLayout, FvdepAudit.Json.Spec.stringsFit, FvdepAudit.Json.Spec.stringsFitMembers,
    name_size h.2.1, digest_size h.2.2]

theorem end_strings (e : End) (h : EndNodeWF e) :
    FvdepAudit.Json.Spec.stringsFit (endLayout e) = true := by
  rcases e with ⟨adm, t, c, reason, res, tip⟩
  obtain ⟨hadm, -, -, hreason⟩ := h
  simp only at hadm hreason
  have ha : FvdepAudit.Json.Spec.stringsFit ((adm.map recLayout).getD .null) = true := by
    cases adm with
    | none => rfl
    | some r => exact rec_strings r (hadm r rfl)
  have hr : FvdepAudit.Json.Spec.stringsFit ((reason.map .str).getD .null) = true := by
    cases reason with
    | none => rfl
    | some x => simpa [FvdepAudit.Json.Spec.stringsFit] using text_size (hreason x rfl)
  have htip :
    FvdepAudit.Json.Spec.stringsFit ((tip.map fun c => Value.str (toString c)).getD .null) =
      true := by
    cases tip with
    | none => rfl
    | some c => simpa [FvdepAudit.Json.Spec.stringsFit] using commit_size c
  have hres : (resultTextS res).utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
    cases res <;> simp +decide
  simp +decide [endLayout, FvdepAudit.Json.Spec.stringsFit, FvdepAudit.Json.Spec.stringsFitMembers,
    ha, hr, htip, hres]

theorem input_strings (i : Input) (h : InputNodeWF i) :
    FvdepAudit.Json.Spec.stringsFit (inputLayout i) = true := by
  cases i with
  | stored t b n d u =>
    obtain ⟨-, -, hn, hd, hu⟩ := h
    simp +decide [inputLayout, FvdepAudit.Json.Spec.stringsFit,
      FvdepAudit.Json.Spec.stringsFitMembers, name_size hn, digest_size hd, url_size hu]
  | absent a t n u =>
    obtain ⟨ha, -, hn, hu⟩ := h
    have hu' : FvdepAudit.Json.Spec.stringsFit ((u.map .str).getD .null) = true := by
      cases u with
      | none => rfl
      | some x => simpa [FvdepAudit.Json.Spec.stringsFit] using url_size (hu x rfl)
    simp +decide [inputLayout, FvdepAudit.Json.Spec.stringsFitMembers,
      FvdepAudit.Json.Spec.stringsFit, text_size ha, name_size hn, hu']

theorem strings_on {α : Type} (f : α → Value) (P : α → Prop)
    (h : ∀ x, P x → FvdepAudit.Json.Spec.stringsFit (f x) = true) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → FvdepAudit.Json.Spec.stringsFitList (xs.map f) = true :=
  FvdepAudit.Index.Proof.strings_map f P h

theorem stop_strings (s : Stop) (h : StopNodeWF s) :
    FvdepAudit.Json.Spec.stringsFit (stopLayout s) = true := by
  have hk : (kindTextS s.kind).utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
    cases s.kind <;> simp +decide
  simp +decide [stopLayout, FvdepAudit.Json.Spec.stringsFit, FvdepAudit.Json.Spec.stringsFitMembers,
    text_size h.2, commit_size, hk]

theorem attempt_strings (a : Attempt) (h : AttemptNodeWF a) :
    FvdepAudit.Json.Spec.stringsFit (attemptLayout a) = true := by
  obtain ⟨hend, hfiles, hinputs, -, -, -, hr, -, -, hstops, htarget⟩ := h
  have he : FvdepAudit.Json.Spec.stringsFit (optV endLayout a.ended) = true := by
    cases he : a.ended with
    | none => rfl
    | some e => exact end_strings e (hend e he)
  have hqq :
    FvdepAudit.Json.Spec.stringsFit (optV (fun (q : Nat) => Value.int q) a.queued) = true := by
    cases a.queued <;> rfl
  have hrr : FvdepAudit.Json.Spec.stringsFit (optV .str a.ranking) = true := by
    cases hr' : a.ranking with
    | none => rfl
    | some x => simpa [optV, FvdepAudit.Json.Spec.stringsFit] using digest_size (hr x hr')
  have hsrc : (sourceTextS a.source).utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes := by
    cases a.source <;> simp +decide
  have hf := strings_on recLayout RecNodeWF rec_strings a.files hfiles
  have hi := strings_on inputLayout InputNodeWF input_strings a.inputs hinputs
  have hs := strings_on stopLayout StopNodeWF stop_strings a.stops hstops
  simp +decide [attemptLayout, FvdepAudit.Json.Spec.stringsFit,
    FvdepAudit.Json.Spec.stringsFitMembers, he, hqq, hrr, hsrc, hf, hi, hs, commit_size,
    pid_size htarget]

theorem qentry_strings (q : QEntry) (h : QEntryNodeWF q) :
    FvdepAudit.Json.Spec.stringsFit (qentryLayout q) = true := by
  simp +decide [qentryLayout, FvdepAudit.Json.Spec.stringsFit,
    FvdepAudit.Json.Spec.stringsFitMembers, target_size h.2.2]

theorem state_strings (s : State) (h : StateNodeWF s) :
    FvdepAudit.Json.Spec.stringsFit (stateLayout s) = true := by
  obtain ⟨hatt, -, -, -, -, hqueue, hr⟩ := h
  have ha := strings_on attemptLayout AttemptNodeWF attempt_strings s.attempts hatt
  have hq := strings_on qentryLayout QEntryNodeWF qentry_strings s.queue hqueue
  have hrr : FvdepAudit.Json.Spec.stringsFit (optV .str s.ranking) = true := by
    cases hr' : s.ranking with
    | none => rfl
    | some x => simpa [optV, FvdepAudit.Json.Spec.stringsFit] using digest_size (hr x hr')
  simp +decide [stateLayout, FvdepAudit.Json.Spec.stringsFit,
    FvdepAudit.Json.Spec.stringsFitMembers, ha, hq, hrr]

theorem rec_depth (r : Rec) : FvdepAudit.Json.Spec.depth (recLayout r) ≤ 1 := by
  simp [recLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers]

theorem end_depth (e : End) : FvdepAudit.Json.Spec.depth (endLayout e) ≤ 2 := by
  rcases e with ⟨adm, t, c, reason, res, tip⟩
  have ha : FvdepAudit.Json.Spec.depth ((adm.map recLayout).getD .null) ≤ 1 := by
    cases adm with
    | none => simp [FvdepAudit.Json.Spec.depth]
    | some r => exact rec_depth r
  have hr : FvdepAudit.Json.Spec.depth ((reason.map .str).getD .null) = 0 := by cases reason <;> rfl
  have ht :
    FvdepAudit.Json.Spec.depth ((tip.map fun c => Value.str (toString c)).getD .null) = 0 := by
    cases tip <;> rfl
  simp only [endLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers, hr, ht]
  omega

theorem input_depth (i : Input) : FvdepAudit.Json.Spec.depth (inputLayout i) ≤ 1 := by
  cases i with
  | stored => simp [inputLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers]
  | absent a t n u =>
    cases u <;> simp [inputLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers]

theorem stop_depth (s : Stop) : FvdepAudit.Json.Spec.depth (stopLayout s) ≤ 1 := by
  simp [stopLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers]

theorem attempt_depth (a : Attempt) : FvdepAudit.Json.Spec.depth (attemptLayout a) ≤ 3 := by
  have he : FvdepAudit.Json.Spec.depth (optV endLayout a.ended) ≤ 2 := by
    cases a.ended with
    | none => simp [optV, FvdepAudit.Json.Spec.depth]
    | some e => exact end_depth e
  have hq : FvdepAudit.Json.Spec.depth (optV (fun (q : Nat) => Value.int q) a.queued) = 0 := by
    cases a.queued <;> rfl
  have hr : FvdepAudit.Json.Spec.depth (optV .str a.ranking) = 0 := by cases a.ranking <;> rfl
  have hf := FvdepAudit.Index.Proof.depth_map recLayout 1 rec_depth a.files
  have hi := FvdepAudit.Index.Proof.depth_map inputLayout 1 input_depth a.inputs
  have hs := FvdepAudit.Index.Proof.depth_map stopLayout 1 stop_depth a.stops
  simp only [attemptLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers, hq, hr]
  omega

theorem qentry_depth (q : QEntry) : FvdepAudit.Json.Spec.depth (qentryLayout q) ≤ 1 := by
  simp [qentryLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers]

theorem state_depth (s : State) : FvdepAudit.Json.Spec.depth (stateLayout s) ≤ 5 := by
  have hr : FvdepAudit.Json.Spec.depth (optV .str s.ranking) = 0 := by cases s.ranking <;> rfl
  have ha := FvdepAudit.Index.Proof.depth_map attemptLayout 3 attempt_depth s.attempts
  have hq := FvdepAudit.Index.Proof.depth_map qentryLayout 1 qentry_depth s.queue
  simp only [stateLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers, hr]
  omega

/-- S4: a well-formed node tree's layout is a J1-valid value. -/
theorem state_valid_layout (s : State) (h : StateNodeWF s) :
    FvdepAudit.Json.Spec.Valid (stateLayout s) := by
  refine ⟨state_ints s h, state_strings s h, ?_, state_keys s⟩
  have := state_depth s
  simp only [FvdepAudit.Json.Spec.maxDepth]
  omega

end Valid

/-! ## The document claims (S4) -/

theorem stateRel_eq (s : State) : stateRel s = (stateViolationsS s).head? := by
  rw [stateRel, stateViolations_eq]

/-- S4: on a J1-valid value the walk finds no violation exactly when the value is the layout of a
state whose every node is well formed. -/
theorem state_schema_exact (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) :
    firstViolation stateTy v = none ↔ ∃ s, StateNodeWF s ∧ v = stateLayout s := by
  rw [first_none_iff]
  constructor
  · exact state_of_ok hv.2.2.2
  · rintro ⟨s, hs, rfl⟩
    exact state_layout_ok s hs

/-- S4: `State.ofJson` accepts exactly the layouts of well-formed states, returning that state. -/
theorem state_ok (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (s : State) :
    State.ofJson v = .ok s ↔ StateWF s ∧ v = stateLayout s := by
  unfold State.ofJson
  rw [walk_eq]
  cases hvi : violations "" stateTy [] v with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    rintro hwf rfl
    rw [state_layout_ok s ((stateWF_iff s).mp hwf).1] at hvi
    exact absurd hvi (by simp)
  | nil =>
    obtain ⟨s0, hs0, rfl⟩ := state_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, state_extract, stateRel_eq]
    cases hr : (stateViolationsS s0).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf he
      obtain rfl := state_layout_injective he
      rw [((stateWF_iff _).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : stateViolationsS s0 = [] := List.head?_eq_none_iff.mp hr
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨(stateWF_iff s0).mpr ⟨hs0, hnil⟩, rfl⟩
      · rintro ⟨-, he⟩
        exact state_layout_injective he

/-- S4: `State.ofJson` refuses with the walk's first violation, else (the value then the layout of
a well-formed node tree) the first relational violation. -/
theorem state_error (v : Value) (hv : FvdepAudit.Json.Spec.Valid v) (e : DocError) :
    State.ofJson v = .error e ↔
      firstViolation stateTy v = some e ∨
        ∃ s,
          StateNodeWF s ∧
            firstViolation stateTy v = none ∧
            v = stateLayout s ∧ (stateViolationsS s).head? = some e := by
  unfold State.ofJson firstViolation
  rw [walk_eq]
  cases hvi : violations "" stateTy [] v with
  | cons e' es =>
    simp only [List.head?_cons, Except.error.injEq, Option.some.injEq, reduceCtorEq, false_and,
      and_false, exists_false, or_false]
  | nil =>
    obtain ⟨s0, hs0, rfl⟩ := state_of_ok hv.2.2.2 hvi
    simp only [List.head?_nil, state_extract, stateRel_eq, reduceCtorEq, false_or, true_and]
    constructor
    · intro h
      refine ⟨s0, hs0, rfl, ?_⟩
      cases hr : (stateViolationsS s0).head? with
      | none => simp [hr] at h
      | some e' =>
        simp only [hr, Except.error.injEq] at h
        rw [h]
    · rintro ⟨s, -, he, hrv⟩
      obtain rfl := state_layout_injective he
      simp [hrv]

/-- S4: a well-formed state's JSON is a J1-valid value. -/
theorem state_valid (s : State) (h : StateWF s) : FvdepAudit.Json.Spec.Valid s.toJson := by
  rw [state_encode]
  exact state_valid_layout s ((stateWF_iff s).mp h).1

set_option maxRecDepth 8192 in
/-- S4: each field's general type in `stateTy` = S4's, written apart. -/
theorem state_kinds : kindTable "" [] stateTy = stateKinds := by rfl

/-! ## Bytes -/

/-- S4: encoding refuses a state outside schema 1, else gives its canonical text + LF. -/
theorem encode_state_iff (s : State) (b : ByteArray) :
    encodeState s = .ok b ↔ StateWF s ∧ b = stateBytes s := by
  unfold encodeState stateBytes
  rw [state_encode, walk_eq, stateRel_eq]
  cases hw : violations "" stateTy [] (stateLayout s) with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    intro hwf
    rw [state_layout_ok s ((stateWF_iff s).mp hwf).1] at hw
    exact absurd hw (by simp)
  | nil =>
    simp only [List.head?_nil]
    cases hr : (stateViolationsS s).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf
      rw [((stateWF_iff s).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : stateViolationsS s = [] := List.head?_eq_none_iff.mp hr
      obtain ⟨s', hs', he⟩ := state_of_ok (state_keys s) hw
      obtain rfl := state_layout_injective he
      have hwf : StateWF s := (stateWF_iff s).mpr ⟨hs', hnil⟩
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨hwf, rfl⟩
      · rintro ⟨-, rfl⟩
        rfl

/-- S4: encoding refuses with the first violation of the state's layout: the walk's, else the first
relational one. -/
theorem encode_state_error (s : State) (e : DocError) :
    encodeState s = .error e ↔
      firstViolation stateTy (stateLayout s) = some e ∨
        firstViolation stateTy (stateLayout s) = none ∧ (stateViolationsS s).head? = some e := by
  unfold encodeState firstViolation
  rw [state_encode, walk_eq, stateRel_eq]
  cases (violations "" stateTy [] (stateLayout s)).head? with
  | some e' => simp
  | none => cases (stateViolationsS s).head? <;> simp

/-- S4: decode ∘ encode = id on well-formed states. -/
theorem state_bytes_encode (s : State) (h : StateWF s) : decodeState (stateBytes s) = .ok s := by
  have hv := state_valid_layout s ((stateWF_iff s).mp h).1
  unfold decodeState stateBytes
  rw [dropFinalLF_push, FvdepAudit.Json.Proof.print_decode _ hv]
  simp only
  rw [(state_ok _ hv s).mpr ⟨h, rfl⟩]

/-- S4: `decodeState` accepts exactly the bytes whose text (one final LF removed) J decodes to the
layout of a well-formed state, returning that state. -/
theorem state_bytes_ok (b : ByteArray) (s : State) :
    decodeState b = .ok s ↔ decode (withoutFinalLF b) = .ok (stateLayout s) ∧ StateWF s := by
  unfold decodeState
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    have hok := state_ok v (FvdepAudit.Json.Proof.decode_valid _ v hd) s
    simp only [Except.ok.injEq]
    cases ho : State.ofJson v with
    | ok s' =>
      rw [ho, Except.ok.injEq] at hok
      simp only [Except.ok.injEq, hok, and_comm]
    | error d =>
      rw [ho] at hok
      simp only [reduceCtorEq, false_iff] at hok ⊢
      exact fun ⟨h1, h2⟩ => hok ⟨h2, h1⟩

/-- S4: a document refusal of `decodeState` = the first violation of the value J decodes from the
bytes (one final LF removed): the walk's, else the first relational one. -/
theorem state_bytes_doc (b : ByteArray) (e : DocError) :
    decodeState b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation stateTy v = some e ∨
            ∃ s,
              StateNodeWF s ∧
                firstViolation stateTy v = none ∧
                v = stateLayout s ∧ (stateViolationsS s).head? = some e) := by
  unfold decodeState
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    simp only [Except.ok.injEq, exists_eq_left']
    exact
      Iff.trans (by cases State.ofJson v <;> simp)
        (state_error v (FvdepAudit.Json.Proof.decode_valid _ v hd) e)

/-- S4: a text refusal of `decodeState` = J's refusal of the bytes (one final LF removed). -/
theorem state_bytes_text (b : ByteArray) (j : DecodeError) :
    decodeState b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j := by
  unfold decodeState
  rw [dropFinalLF_eq]
  cases decode (withoutFinalLF b) with
  | error j' => simp
  | ok v =>
    simp only [reduceCtorEq, iff_false]
    split <;> simp

/-! ## The typed read -/

/-- S4: a valid state exactly when the observation is the canonical bytes of a well-formed state. -/
theorem read_state_valid (o : FvdepCore.Project.FileObs) (s : State) :
    readState o = .valid s ↔ o = .bytes (stateBytes s) ∧ StateWF s := by
  cases o with
  | absent => simp [readState]
  | nonregular k => simp only [readState, reduceCtorEq, false_and]
  | tooLarge => simp [readState]
  | fault why => simp [readState]
  | bytes b =>
    simp only [readState, FvdepCore.Project.FileObs.bytes.injEq]
    cases hd : decodeState b with
    | error e =>
      simp only [reduceCtorEq, false_iff, not_and]
      rintro rfl hwf
      rw [state_bytes_encode s hwf] at hd
      exact absurd hd (by simp)
    | ok s0 =>
      simp only
      have h0 := (state_bytes_ok b s0).mp hd
      constructor
      · intro h
        split at h
        · rename_i hc
          simp only [StateRead.valid.injEq] at h
          subst h
          simp only [beq_iff_eq] at hc
          refine ⟨?_, h0.2⟩
          rw [stateBytes, ← state_encode]
          exact (ByteArray.ext hc).symm
        · simp at h
      · rintro ⟨rfl, hwf⟩
        rw [state_bytes_encode s hwf] at hd
        simp only [Except.ok.injEq] at hd
        subst hd
        simp [stateBytes, state_encode]

/-- S4: absent (the empty state) exactly when the observation is absent (`ENOENT` alone). -/
theorem read_state_absent (o : FvdepCore.Project.FileObs) :
    readState o = .absent ↔ o = .absent := by
  cases o with
  | absent => simp [readState]
  | nonregular k => simp only [readState, reduceCtorEq]
  | tooLarge => simp [readState]
  | fault why => simp [readState]
  | bytes b =>
    simp only [readState, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> simp

end FvdepAudit.Grow.State.Proof
