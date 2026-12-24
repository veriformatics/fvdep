import FvdepAudit.Grow.State.Spec
import FvdepAudit.Grow.Text.Proof

/-! S4's relations (contract `docs/contracts/U13-growth.md` S4 (1)–(4)): the shipped violation
lists = the spec's (`stateViolations_eq`), and the spec's list is empty exactly when the relations
hold (`stateWF_iff`). -/

namespace FvdepAudit.Grow.State.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Grow FvdepAudit.Doc.Spec
open FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec

/-! ## Clauses -/

theorem clause_eq {b : Bool} {P : Prop} (h : b = true ↔ P) (e : DocError) :
    clause b e = clauseS P e := by
  unfold clause clauseS
  by_cases hp : P
  · simp [h.mpr hp, hp]
  · have hb : b = false := by
      cases hb : b
      · rfl
      · exact absurd (h.mp hb) hp
    simp [hb, hp]

theorem clauseS_nil {P : Prop} {e : DocError} : clauseS P e = [] ↔ P := by
  unfold clauseS
  by_cases h : P <;> simp [h]

/-! ## Repeats -/

theorem dups_eq {α : Type} (key : α → String) (err : Nat → α → DocError) :
    ∀ (seen : Std.HashSet String) (earlier : List String) (i : Nat) (xs : List α),
      (∀ s, seen.contains s = true ↔ s ∈ earlier) →
        dups key err seen i xs = dupsS key err earlier i xs
  | _, _, _, [], _ => rfl
  | seen, earlier, i, x :: xs, h => by
    simp only [dups, dupsS]
    have hc : (!seen.contains (key x)) = true ↔ key x ∉ earlier := by
      rw [← h]
      simp
    rw [clause_eq hc]
    congr 1
    apply dups_eq key err (seen.insert (key x)) (earlier ++ [key x]) (i + 1) xs
    intro s
    rw [Std.HashSet.contains_insert]
    simp only [Bool.or_eq_true, beq_iff_eq, h, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h1 | h1)
      · exact .inr h1.symm
      · exact .inl h1
    · rintro (h1 | h1)
      · exact .inr h1
      · exact .inl h1.symm

theorem dups_empty {α : Type} (key : α → String) (err : Nat → α → DocError) (i : Nat)
    (xs : List α) : dups key err {} i xs = dupsS key err [] i xs :=
  dups_eq key err {} [] i xs fun s => by simp

theorem dupsS_nil {α : Type} (key : α → String) (err : Nat → α → DocError) :
    ∀ (earlier : List String) (i : Nat) (xs : List α),
      dupsS key err earlier i xs = [] ↔ (xs.map key).Nodup ∧ ∀ x ∈ xs, key x ∉ earlier
  | _, _, [] => by simp [dupsS]
  | earlier, i, x :: xs => by
    simp only [dupsS, List.append_eq_nil_iff, clauseS_nil,
      dupsS_nil key err (earlier ++ [key x]) (i + 1) xs, List.map_cons, List.nodup_cons,
      List.forall_mem_cons, List.mem_append, List.mem_singleton, not_or, List.mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun ⟨y, hy, hk⟩ => (h3 y hy).2 hk, h2⟩, h1, fun y hy => (h3 y hy).1⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h2, fun y hy => ⟨h4 y hy, fun hk => h1 ⟨y, hy, hk⟩⟩⟩

/-! ## Ascents -/

theorem prevAll_iff (prev : Option Nat) (n : Nat) :
    prev.all (· < n) = true ↔ ∀ p, prev = some p → p < n := by cases prev <;> simp

theorem ascents_eq (at' : Nat → List PathSeg) (bound : Nat) :
    ∀ (i : Nat) (prev : Option Nat) (ns : List Nat),
      ascents at' bound i prev ns = ascentsS at' bound i prev ns
  | _, _, [] => rfl
  | i, prev, n :: ns => by
    simp only [ascents, ascentsS]
    have hc :
      (prev.all (· < n) && n < bound) = true ↔ (∀ p, prev = some p → p < n) ∧ n < bound := by
      rw [Bool.and_eq_true, prevAll_iff, decide_eq_true_eq]
    rw [clause_eq hc, ascents_eq at' bound (i + 1) (some n) ns]

theorem ascending_cons (n : Nat) (ns : List Nat) :
    Ascending (n :: ns) ↔ (∀ m, ns.head? = some m → n < m) ∧ Ascending ns := by
  cases ns with
  | nil => simp [Ascending]
  | cons m rest =>
    simp only [Ascending, List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun k hk => hk ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1 m rfl, h2⟩

theorem ascentsS_nil (at' : Nat → List PathSeg) (bound : Nat) :
    ∀ (i : Nat) (prev : Option Nat) (ns : List Nat),
      ascentsS at' bound i prev ns = [] ↔
        (∀ p, prev = some p → ∀ m, ns.head? = some m → p < m) ∧ Ascending ns ∧ ∀ m ∈ ns, m < bound
  | _, _, [] => by simp [ascentsS, Ascending]
  | i, prev, n :: ns => by
    simp only [ascentsS, List.append_eq_nil_iff, clauseS_nil,
      ascentsS_nil at' bound (i + 1) (some n) ns, ascending_cons, List.head?_cons,
      Option.some.injEq, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨fun p hp m hm => hm ▸ h1 p hp, ⟨fun m hm => h3 n rfl m hm, h4⟩, h2, h5⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨⟨fun p hp => h1 p hp n rfl, h4⟩, fun p hp m hm => hp ▸ h2 m hm, h3, h5⟩

/-! ## Open attempts -/

theorem opens_eq :
    ∀ (i : Nat) (seen : Bool) (as : List Attempt), opens i seen as = opensS i (seen = true) as
  | _, _, [] => rfl
  | i, seen, a :: as => by
    simp only [opens, opensS]
    have hc : (!(seen && a.ended.isNone)) = true ↔ ¬(seen = true ∧ a.ended = none) := by
      cases seen <;> cases a.ended <;> simp
    rw [clause_eq hc, opens_eq (i + 1) (seen || a.ended.isNone) as]
    have hp : ((seen || a.ended.isNone) = true) = (seen = true ∨ a.ended = none) := by
      cases seen <;> cases a.ended <;> simp
    rw [hp]

theorem opensS_nil :
    ∀ (i : Nat) (seen : Prop) (as : List Attempt),
      opensS i seen as = [] ↔
        (seen → ∀ a ∈ as, a.ended ≠ none) ∧ (as.filter fun a => a.ended = none).length ≤ 1
  | _, seen, [] => by simp [opensS]
  | i, seen, a :: as => by
    simp only [opensS, List.append_eq_nil_iff, clauseS_nil, opensS_nil (i + 1) _ as,
      List.forall_mem_cons, List.filter_cons]
    by_cases ho : a.ended = none
    · simp only [ho, and_true, or_true, true_implies, decide_true, ↓reduceIte, List.length_cons,
        ne_eq, not_true_eq_false, false_and, imp_false]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_⟩
        have : (as.filter fun a => decide (a.ended = none)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro b hb
          simpa using h2 b hb
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun b hb hbo => ?_, ?_⟩
        · have hpos : 0 < (as.filter fun a => decide (a.ended = none)).length := by
            rw [List.length_pos_iff_exists_mem]
            exact ⟨b, List.mem_filter.mpr ⟨hb, by simpa using hbo⟩⟩
          omega
        · omega
    · simp only [ho, and_false, not_false_eq_true, or_false, true_and, decide_false,
        Bool.false_eq_true, ↓reduceIte, ne_eq]

/-! ## Attempt clauses -/

theorem optJson_eq {α : Type} (f : α → Value) (o : Option α) : optJson f o = optV f o := by
  cases o <;> rfl

theorem rec_toJson : Rec.toJson = recLayout := by
  funext r
  rfl

theorem name_eq : Input.name = inputNameS := by
  funext i
  cases i <;> rfl

theorem judged_iff (r : Result) : r.judged = true ↔ JudgedS r := by
  cases r <;> simp [Result.judged, JudgedS]

theorem reasoned_iff (r : Result) : r.reasoned = true ↔ ReasonedS r := by
  cases r <;> simp [Result.reasoned, ReasonedS]

theorem isSome_beq_iff {α : Type} (o : Option α) (b : Bool) (P : Prop) (h : b = true ↔ P) :
    (o.isSome == b) = true ↔ (o ≠ none ↔ P) := by
  rw [← h]
  cases o <;> cases b <;> simp

theorem endTimes_eq (p : List PathSeg) (a : Attempt) (e : End) :
    endTimes p a e = endTimesS p a e := by
  unfold endTimes endTimesS
  have h1 :
    (if e.result == .superseded then e.time == a.lease
        else a.started ≤ e.time && e.time < a.lease) =
        true ↔
      (e.result = .superseded → e.time = a.lease) ∧
        (e.result ≠ .superseded → a.started ≤ e.time ∧ e.time < a.lease) := by
    by_cases hs : e.result = .superseded <;> simp [hs]
  have h2 :
    (e.result != .superseded || e.charged == a.reserved) = true ↔
      (e.result = .superseded → e.charged = a.reserved) := by
    by_cases hs : e.result = .superseded <;> simp [hs]
  have h3 : decide (e.charged ≤ a.reserved) = true ↔ e.charged ≤ a.reserved := decide_eq_true_iff
  rw [clause_eq h1, clause_eq h2, clause_eq h3]

theorem endFields_eq (p : List PathSeg) (e : End) : endFields p e = endFieldsS p e := by
  unfold endFields endFieldsS
  have h1 := isSome_beq_iff e.tip e.result.judged (JudgedS e.result) (judged_iff _)
  have h2 := isSome_beq_iff e.admission e.result.judged (JudgedS e.result) (judged_iff _)
  have h3 := isSome_beq_iff e.reason e.result.reasoned (ReasonedS e.result) (reasoned_iff _)
  rw [clause_eq h1, clause_eq h2, clause_eq h3, optJson_eq, optJson_eq, optJson_eq, rec_toJson]

theorem attemptClauses_eq (i : Nat) (a : Attempt) : attemptClauses i a = attemptClausesS i a := by
  unfold attemptClauses attemptClausesS
  have h1 :
    (a.lease == a.started + a.reserved * 60) = true ↔ a.lease = a.started + a.reserved * 60 :=
    beq_iff_eq
  have h2 := isSome_beq_iff a.queued (a.source == .queue) (a.source = .queue) beq_iff_eq
  have h3 := isSome_beq_iff a.ranking (a.source == .ranking) (a.source = .ranking) beq_iff_eq
  have h4 : decide (a.inputs.length ≤ 16) = true ↔ a.inputs.length ≤ 16 := decide_eq_true_iff
  have h5 : decide (a.files.length ≤ 64) = true ↔ a.files.length ≤ 64 := decide_eq_true_iff
  have h6 : decide (a.stops.length ≤ 64) = true ↔ a.stops.length ≤ 64 := decide_eq_true_iff
  simp only
  rw [clause_eq h1, clause_eq h2, clause_eq h3, clause_eq h4, clause_eq h5, clause_eq h6,
    dups_empty, dups_empty, optJson_eq, optJson_eq, name_eq]
  cases a.ended with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.getD_some, endTimes_eq, endFields_eq, List.cons_append,
      List.nil_append]

theorem attemptsClauses_eq :
    ∀ (i : Nat) (as : List Attempt), attemptsClauses i as = attemptsClausesS i as
  | _, [] => rfl
  | i, a :: as => by
    simp only [attemptsClauses, attemptsClausesS, attemptClauses_eq, attemptsClauses_eq (i + 1) as]

/-! ## The queue -/

open FvdepAudit.Grow.Text.Proof in
theorem entryMatches_iff (entry pid : String) :
    entryMatches entry pid = true ↔ QueueMatchS entry pid := by
  unfold entryMatches QueueMatchS
  constructor
  · intro h
    rcases ht : Text.Target.parse entry with _ | t
    · simp [ht] at h
    · rcases hu : Text.Target.parse pid with _ | u
      · simp [ht, hu] at h
      · simp only [ht, hu, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
        obtain ⟨tw, te⟩ := (parse_iff entry t).mp ht
        obtain ⟨uw, ue⟩ := (parse_iff pid u).mp hu
        refine ⟨t, u, tw, te, uw, ue, h0, h1, h2, fun v hv => ?_⟩
        rw [hv] at h3
        simpa using h3
  · rintro ⟨t, u, tw, te, uw, ue, h0, h1, h2, h3⟩
    rw [(parse_iff entry t).mpr ⟨tw, te⟩, (parse_iff pid u).mpr ⟨uw, ue⟩]
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨h0, h1⟩, h2⟩, ?_⟩
    cases hv : t.ver with
    | none => rfl
    | some v => simpa using h3 v hv

theorem mismatches_eq (pid : String) (q : Nat) :
    ∀ (j : Nat) (xs : List QEntry), mismatches pid q j xs = mismatchesS pid q j xs
  | _, [] => rfl
  | j, x :: xs => by
    simp only [mismatches, mismatchesS]
    have h :
      (x.id != q || entryMatches x.target pid) = true ↔ (x.id = q → QueueMatchS x.target pid) := by
      rw [Bool.or_eq_true, bne_iff_ne, entryMatches_iff]
      by_cases hq : x.id = q <;> simp [hq]
    rw [clause_eq h, mismatches_eq pid q (j + 1) xs]

theorem queuedBelow_eq (qnext : Nat) :
    ∀ (i : Nat) (as : List Attempt), queuedBelow qnext i as = queuedBelowS qnext i as
  | _, [] => rfl
  | i, a :: as => by
    simp only [queuedBelow, queuedBelowS, optJson_eq]
    have h : a.queued.all (· < qnext) = true ↔ ∀ q, a.queued = some q → q < qnext := by
      cases a.queued <;> simp
    rw [clause_eq h, queuedBelow_eq qnext (i + 1) as]

theorem openEntries_eq (queue : List QEntry) :
    ∀ as : List Attempt, openEntries queue as = openEntriesS queue as
  | [] => rfl
  | a :: as => by
    simp only [openEntries, openEntriesS, openEntries_eq queue as]
    cases a.ended <;> cases a.queued <;> simp [mismatches_eq]

/-- S4: the shipped relational violations = the spec's, in order. -/
theorem stateViolations_eq (s : State) : stateViolations s = stateViolationsS s := by
  simp only [stateViolations, stateViolationsS, ascents_eq, opens_eq, attemptsClauses_eq,
    dups_empty, queuedBelow_eq, openEntries_eq, Bool.false_eq_true]

/-! ## Empty violation lists = the relations -/

theorem opt_nil {α : Type} (o : Option α) (f : α → List DocError) :
    (o.map f).getD [] = [] ↔ ∀ x, o = some x → f x = [] := by cases o <;> simp

theorem endTimesS_nil (p : List PathSeg) (a : Attempt) (e : End) :
    endTimesS p a e = [] ↔ EndTimesS a e := by
  simp only [endTimesS, List.append_eq_nil_iff, clauseS_nil, EndTimesS, and_assoc]

theorem endFieldsS_nil (p : List PathSeg) (e : End) : endFieldsS p e = [] ↔ EndFieldsS e := by
  simp only [endFieldsS, List.append_eq_nil_iff, clauseS_nil, EndFieldsS, and_assoc]

theorem attemptClausesS_nil (i : Nat) (a : Attempt) : attemptClausesS i a = [] ↔ AttemptRelS a := by
  simp only [attemptClausesS, List.append_eq_nil_iff, clauseS_nil, opt_nil, endTimesS_nil,
    endFieldsS_nil, dupsS_nil, List.not_mem_nil, not_false_eq_true, implies_true, and_true,
    AttemptRelS, and_assoc]

theorem attemptsClausesS_nil :
    ∀ (i : Nat) (as : List Attempt), attemptsClausesS i as = [] ↔ ∀ a ∈ as, AttemptRelS a
  | _, [] => by simp [attemptsClausesS]
  | i, a :: as => by
    simp only [attemptsClausesS, List.append_eq_nil_iff, attemptClausesS_nil,
      attemptsClausesS_nil (i + 1) as, List.forall_mem_cons]

theorem mismatchesS_nil (pid : String) (q : Nat) :
    ∀ (j : Nat) (xs : List QEntry),
      mismatchesS pid q j xs = [] ↔ ∀ x ∈ xs, x.id = q → QueueMatchS x.target pid
  | _, [] => by simp [mismatchesS]
  | j, x :: xs => by
    simp only [mismatchesS, List.append_eq_nil_iff, clauseS_nil, mismatchesS_nil pid q (j + 1) xs,
      List.forall_mem_cons]

theorem queuedBelowS_nil (qnext : Nat) :
    ∀ (i : Nat) (as : List Attempt),
      queuedBelowS qnext i as = [] ↔ ∀ a ∈ as, ∀ q, a.queued = some q → q < qnext
  | _, [] => by simp [queuedBelowS]
  | i, a :: as => by
    simp only [queuedBelowS, List.append_eq_nil_iff, clauseS_nil, queuedBelowS_nil qnext (i + 1) as,
      List.forall_mem_cons]

theorem openEntriesS_nil (queue : List QEntry) :
    ∀ as : List Attempt,
      openEntriesS queue as = [] ↔
        ∀ a ∈ as,
          a.ended = none →
            ∀ q, a.queued = some q → ∀ e ∈ queue, e.id = q → QueueMatchS e.target a.target
  | [] => by simp [openEntriesS]
  | a :: as => by
    simp only [openEntriesS, List.append_eq_nil_iff, openEntriesS_nil queue as,
      List.forall_mem_cons]
    apply and_congr_left
    intro _
    by_cases he : a.ended = none
    · simp only [he, ↓reduceIte, opt_nil, mismatchesS_nil, true_implies]
    · simp [he]

/-- S4: a state is well formed exactly when its nodes are + its spec violation list is empty. -/
theorem stateWF_iff (s : State) : StateWF s ↔ StateNodeWF s ∧ stateViolationsS s = [] := by
  simp only [StateWF, stateViolationsS, List.append_eq_nil_iff, ascentsS_nil, opensS_nil,
    attemptsClausesS_nil, dupsS_nil, queuedBelowS_nil, openEntriesS_nil, List.forall_mem_map,
    reduceCtorEq, false_implies, implies_true, true_and, List.not_mem_nil, not_false_eq_true,
    and_true, false_implies, and_assoc]

end FvdepAudit.Grow.State.Proof
