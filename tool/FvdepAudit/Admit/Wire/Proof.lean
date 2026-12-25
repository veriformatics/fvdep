import FvdepAudit.Json.Proof.Corollaries
import FvdepAudit.Profile.Proof
import FvdepCore.Admit.Wire

/-! Proofs: U7 Part B B4a's documents read back exactly (canonical texts of well-formed values
alone) + a certificate literal's table denotes the literal. -/

namespace FvdepAudit.Admit.Wire.Proof

open Lean FvdepCore.Admit FvdepCore.Index.Rules
open FvdepAudit.Json.Spec (Valid intsFit intsFitList intsFitMembers stringsFit stringsFitList
  stringsFitMembers depth depthList depthMembers keysAscend keysAscendList keysAscendMembers
  maxStringBytes maxDepth maxInt)
open FvdepCore.Json (Value print decode)
open FvdepAudit.Profile.Proof (Bounds mapM_map)

/-! ## List predicates = every element's -/

theorem intsFitList_iff : ∀ xs : List Value, intsFitList xs = true ↔ ∀ x ∈ xs, intsFit x = true
  | [] => by simp [intsFitList]
  | x :: xs => by simp [intsFitList, intsFitList_iff xs]

theorem stringsFitList_iff :
    ∀ xs : List Value, stringsFitList xs = true ↔ ∀ x ∈ xs, stringsFit x = true
  | [] => by simp [stringsFitList]
  | x :: xs => by simp [stringsFitList, stringsFitList_iff xs]

theorem keysAscendList_iff :
    ∀ xs : List Value, keysAscendList xs = true ↔ ∀ x ∈ xs, keysAscend x = true
  | [] => by simp [keysAscendList]
  | x :: xs => by simp [keysAscendList, keysAscendList_iff xs]

theorem depthList_le (k : Nat) : ∀ xs : List Value, (∀ x ∈ xs, depth x ≤ k) → depthList xs ≤ k
  | [] => fun _ => by simp [depthList]
  | x :: xs => fun h => by
    simp only [depthList]
    have := depthList_le k xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

/-- A list of values each within `Bounds _ k`: the list's four predicates. -/
theorem all_bounds (k : Nat) (xs : List Value) (h : ∀ x ∈ xs, Bounds x k) :
    intsFitList xs = true ∧
      stringsFitList xs = true ∧ depthList xs ≤ k ∧ keysAscendList xs = true :=
  ⟨(intsFitList_iff xs).2 fun x hx => (h x hx).1,
    (stringsFitList_iff xs).2 fun x hx => (h x hx).2.1,
    depthList_le k xs fun x hx => (h x hx).2.2.1,
    (keysAscendList_iff xs).2 fun x hx => (h x hx).2.2.2⟩

/-- An array of values each within `Bounds _ k` is within `Bounds _ (k + 1)`. -/
theorem arr_bounds (k : Nat) (xs : List Value) (h : ∀ x ∈ xs, Bounds x k) :
    Bounds (.arr xs) (k + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := all_bounds k xs h
  refine
    ⟨by simpa [intsFit] using h1, by simpa [stringsFit] using h2, ?_, by
      simpa [keysAscend] using h4⟩
  simp only [depth]
  omega

theorem bounds_mono {v : Value} {k k' : Nat} (h : Bounds v k) (hk : k ≤ k') : Bounds v k' :=
  ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 hk, h.2.2.2⟩

theorem str_bounds {s : String} (h : s.utf8ByteSize ≤ 65536) : Bounds (.str s) 0 := by
  refine ⟨rfl, ?_, by simp [depth], rfl⟩
  simp [stringsFit, maxStringBytes, h]

theorem int_bounds {n : Int} (h : n.natAbs ≤ maxInt) : Bounds (.int n) 0 :=
  ⟨by simp [intsFit, h], rfl, by simp [depth], rfl⟩

theorem bool_bounds (b : Bool) : Bounds (.bool b) 0 := ⟨rfl, rfl, by simp [depth], rfl⟩

theorem null_bounds : Bounds .null 0 := ⟨rfl, rfl, by simp [depth], rfl⟩

theorem maxInt_eq : FvdepCore.Json.maxInt = maxInt := rfl

/-! ## Names -/

/-- `n`'s components appended to `acc`. -/
def graft (acc : Name) : Name → Name
  | .anonymous => acc
  | .str p s => .str (graft acc p) s
  | .num p k => .num (graft acc p) k

theorem nameGo_comps (n : Name) :
    ∀ (acc : Name) (rest : List Value),
      nameGo acc (comps n ++ rest) = nameGo (graft acc n) rest := by
  induction n with
  | anonymous =>
    intro acc rest
    simp [comps, graft]
  | str p s ih =>
    intro acc rest
    simp only [comps, List.append_assoc, List.singleton_append]
    rw [ih]
    simp [nameGo, graft]
  | num p k ih =>
    intro acc rest
    simp only [comps, List.append_assoc, List.singleton_append]
    rw [ih]
    simp [nameGo, graft]

theorem graft_anonymous (n : Name) : graft .anonymous n = n := by
  induction n with
  | anonymous => rfl
  | str p s ih => simp [graft, ih]
  | num p k ih => simp [graft, ih]

theorem name_roundtrip (n : Name) : nameOf (nameJson n) = some n := by
  have h := nameGo_comps n .anonymous []
  simp only [List.append_nil] at h
  simp [nameOf, nameJson, h, nameGo, graft_anonymous]

theorem comps_bounds (n : Name) (h : nameOk n = true) : ∀ x ∈ comps n, Bounds x 0 := by
  induction n with
  | anonymous => simp [comps]
  | str p s ih =>
    simp only [nameOk, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    simp only [comps, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih h.1 x hx
    · exact str_bounds h.2
  | num p k ih =>
    simp only [nameOk, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    simp only [comps, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih h.1 x hx
    · exact int_bounds (by simpa [maxInt_eq] using h.2)

theorem name_bounds (n : Name) (h : nameOk n = true) : Bounds (nameJson n) 1 :=
  arr_bounds 0 _ (comps_bounds n h)

/-! ## Certificate literals -/

theorem node_roundtrip (n : Node) : Node.ofJson n.toJson = some n := by
  cases n with
  | app f a => simp [Node.ofJson, Node.toJson]
  | const c k => simp [Node.ofJson, Node.toJson, name_roundtrip]
  | str s => simp [Node.ofJson, Node.toJson]

theorem node_bounds (n : Node) (h : n.ok = true) : Bounds n.toJson 2 := by
  cases n with
  | app f a =>
    simp only [Node.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    refine bounds_mono (arr_bounds 0 _ ?_) (by omega)
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact str_bounds (by decide)
    · exact int_bounds (by simpa [maxInt_eq] using h.1)
    · exact int_bounds (by simpa [maxInt_eq] using h.2)
  | const c k =>
    simp only [Node.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    refine arr_bounds 1 _ ?_
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact bounds_mono (str_bounds (by decide)) (by omega)
    · exact name_bounds c h.1
    · exact bounds_mono (int_bounds (by simpa [maxInt_eq] using h.2)) (by omega)
  | str s =>
    simp only [Node.ok, decide_eq_true_eq] at h
    refine bounds_mono (arr_bounds 0 _ ?_) (by omega)
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact str_bounds (by decide)
    · exact str_bounds h

/-! ## Objects -/

theorem members_bounds (k : Nat) :
    ∀ ms : List (String × Value),
      (∀ m ∈ ms, Bounds m.2 k ∧ m.1.utf8ByteSize ≤ 65536) →
        intsFitMembers ms = true ∧
          stringsFitMembers ms = true ∧ depthMembers ms ≤ k ∧ keysAscendMembers ms = true
  | [] => fun _ => by simp [intsFitMembers, stringsFitMembers, depthMembers, keysAscendMembers]
  | (key, v) :: ms => fun h => by
    obtain ⟨⟨b1, b2, b3, b4⟩, hk⟩ := h (key, v) List.mem_cons_self
    simp only at b1 b2 b3 b4 hk
    obtain ⟨r1, r2, r3, r4⟩ := members_bounds k ms fun m hm => h m (List.mem_cons_of_mem _ hm)
    refine ⟨by simp [intsFitMembers, b1, r1], ?_, ?_, by simp [keysAscendMembers, b4, r4]⟩
    · simp [stringsFitMembers, b2, r2, maxStringBytes, hk]
    · simp only [depthMembers]
      omega

theorem obj_bounds (k : Nat) (ms : List (String × Value))
    (h : ∀ m ∈ ms, Bounds m.2 k ∧ m.1.utf8ByteSize ≤ 65536)
    (hkeys : (ms.map (·.1)).Pairwise (· < ·)) : Bounds (.obj ms) (k + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := members_bounds k ms h
  refine ⟨by simpa [intsFit] using h1, by simpa [stringsFit] using h2, ?_, ?_⟩
  · simp only [depth]
    omega
  · simp [keysAscend, hkeys, h4]

theorem valid_of_bounds {v : Value} {k : Nat} (h : Bounds v k) (hk : k ≤ 32) : Valid v :=
  ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 (by simpa [maxDepth] using hk), h.2.2.2⟩

theorem arr_map_bounds {α : Type} (f : α → Value) (k : Nat) (xs : List α)
    (h : ∀ x ∈ xs, Bounds (f x) k) : Bounds (.arr (xs.map f)) (k + 1) :=
  arr_bounds k _ fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx

/-! ## The questions -/

theorem pair_bounds (p : Name × Name) (h : nameOk p.1 = true ∧ nameOk p.2 = true) :
    Bounds (pairJson p) 2 := by
  refine arr_bounds 1 _ ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact name_bounds _ h.1
  · exact name_bounds _ h.2

theorem cert_bounds (x : Name × List Node) (h : nameOk x.1 = true ∧ ∀ n ∈ x.2, n.ok = true) :
    Bounds (certJson x) 4 := by
  refine arr_bounds 3 _ ?_
  intro y hy
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl
  · exact bounds_mono (name_bounds _ h.1) (by omega)
  · exact arr_map_bounds Node.toJson 2 x.2 fun n hn => node_bounds n (h.2 n hn)

theorem questions_bounds (q : Questions) (h : q.ok = true) : Bounds q.toJson 6 := by
  simp only [Questions.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, ha⟩, hc⟩, hce⟩, hr⟩ := h
  refine
    obj_bounds 5 _ ?_
      (by
        simp only [List.map]; decide)
  intro m hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact
      ⟨bounds_mono (arr_map_bounds pairJson 2 q.abi fun p hp => pair_bounds p (ha p hp)) (by omega),
        by decide⟩
  · exact ⟨arr_map_bounds certJson 4 q.certificate fun x hx => cert_bounds x (hce x hx), by decide⟩
  · exact
      ⟨bounds_mono (arr_map_bounds pairJson 2 q.compat fun p hp => pair_bounds p (hc p hp))
          (by omega),
        by decide⟩
  · exact ⟨bounds_mono (str_bounds (by decide)) (by omega), by decide⟩
  · exact
      ⟨bounds_mono (arr_map_bounds nameJson 1 q.names fun n hm => name_bounds n (hn n hm))
          (by omega),
        by decide⟩
  · exact
      ⟨bounds_mono (arr_map_bounds nameJson 1 q.records fun n hn => name_bounds n (hr n hn))
          (by omega),
        by decide⟩

theorem pair_roundtrip (p : Name × Name) : pairOf (pairJson p) = some p := by
  simp [pairOf, pairJson, name_roundtrip]

theorem cert_roundtrip (x : Name × List Node) : certOf (certJson x) = some x := by
  simp [certOf, certJson, name_roundtrip, mapM_map _ _ node_roundtrip]

theorem questions_roundtrip (q : Questions) : Questions.ofJson q.toJson = some q := by
  obtain ⟨ns, ab, co, ce, rs⟩ := q
  simp [Questions.ofJson, Questions.toJson, mapM_map _ _ pair_roundtrip,
    mapM_map _ _ cert_roundtrip, mapM_map _ _ name_roundtrip]

/-- B4a `questionsRead`: a well-formed request's canonical text reads back exactly. -/
theorem questions_read (q : Questions) (h : q.ok = true) :
    readQuestions (print q.toJson) = some q := by
  simp [readQuestions,
    FvdepAudit.Json.Proof.print_decode _ (valid_of_bounds (questions_bounds q h) (by decide)),
    Except.toOption, questions_roundtrip, h]

/-- B4a `questionsExact`: whatever `readQuestions` accepts is the canonical text of a well-formed
request. -/
theorem questions_exact (b : ByteArray) (q : Questions) (h : readQuestions b = some q) :
    q.ok = true ∧ print q.toJson = b := by
  simp only [readQuestions, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, q', _, h⟩ := h
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨hb.1, (ByteArray.ext hb.2).symm⟩
  · simp at h

/-! ## The answers -/

theorem kind_roundtrip (k : DKind) : DKind.ofText k.text = some k := by cases k <;> rfl

theorem safety_roundtrip (s : DSafety) : DSafety.ofText s.text = some s := by cases s <;> rfl

theorem abi_roundtrip (x : AbiType) : abiOf (abiJson x) = some x := by cases x <;> rfl

theorem kind_fits (k : DKind) : k.text.utf8ByteSize ≤ 65536 := by cases k <;> decide

theorem safety_fits (s : DSafety) : s.text.utf8ByteSize ≤ 65536 := by cases s <;> decide

theorem abi_fits (x : AbiType) : (abiText x).utf8ByteSize ≤ 65536 := by cases x <;> decide

theorem companion_roundtrip (c : Option (Name × DKind × DSafety)) :
    companionOf (companionJson c) = some c := by
  cases c with
  | none => rfl
  | some c =>
    obtain ⟨m, k, sf⟩ := c
    simp [companionOf, companionJson, name_roundtrip, kind_roundtrip, safety_roundtrip]

theorem companion_bounds (c : Option (Name × DKind × DSafety))
    (h : c.all (fun c => nameOk c.1) = true) : Bounds (companionJson c) 2 := by
  cases c with
  | none => exact bounds_mono null_bounds (by omega)
  | some c =>
    obtain ⟨m, k, sf⟩ := c
    simp only [Option.all_some] at h
    refine
      obj_bounds 1 _ ?_
        (by
          simp only [List.map]; decide)
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp only
    · exact ⟨bounds_mono (str_bounds (kind_fits k)) (by omega), by decide⟩
    · exact ⟨name_bounds m h, by decide⟩
    · exact ⟨bounds_mono (str_bounds (safety_fits sf)) (by omega), by decide⟩

theorem nameAnswer_roundtrip (a : NameAnswer) : NameAnswer.ofJson a.toJson = some a := by
  obtain ⟨m, k, sf, i, e, n, c⟩ := a
  simp [NameAnswer.ofJson, NameAnswer.toJson, companion_roundtrip, kind_roundtrip, name_roundtrip,
    safety_roundtrip]

theorem nameAnswer_bounds (a : NameAnswer) (h : a.ok = true) : Bounds a.toJson 3 := by
  simp only [NameAnswer.ok, Bool.and_eq_true] at h
  refine
    obj_bounds 2 _ ?_
      (by
        simp only [List.map]; decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact ⟨companion_bounds a.companion h.2, by decide⟩
  · exact ⟨bounds_mono (bool_bounds _) (by omega), by decide⟩
  · exact ⟨bounds_mono (bool_bounds _) (by omega), by decide⟩
  · exact ⟨bounds_mono (str_bounds (kind_fits _)) (by omega), by decide⟩
  · exact ⟨bounds_mono (name_bounds _ h.1) (by omega), by decide⟩
  · exact ⟨bounds_mono (bool_bounds _) (by omega), by decide⟩
  · exact ⟨bounds_mono (str_bounds (safety_fits _)) (by omega), by decide⟩

theorem nameAnswerOf_roundtrip (x : Option NameAnswer) :
    nameAnswerOf (nameAnswerJson x) = some x := by
  cases x with
  | none => rfl
  | some a =>
    simp only [nameAnswerJson]
    have : nameAnswerOf a.toJson = (NameAnswer.ofJson a.toJson).map some := by
      simp [nameAnswerOf, NameAnswer.toJson]
    rw [this, nameAnswer_roundtrip]
    rfl

theorem nameAnswerJson_bounds (x : Option NameAnswer) (h : x.all NameAnswer.ok = true) :
    Bounds (nameAnswerJson x) 3 := by
  cases x with
  | none => exact bounds_mono null_bounds (by omega)
  | some a => exact nameAnswer_bounds a (by simpa using h)

theorem fields_roundtrip (x : Option (List String)) : fieldsOf (fieldsJson x) = some x := by
  cases x with
  | none => rfl
  | some fs =>
    simp only [fieldsJson, fieldsOf]
    rw [mapM_map strOf Value.str (fun _ => rfl)]
    rfl

theorem fields_bounds (x : Option (List String))
    (h : x.all (fun fs => fs.all fun f => decide (f.utf8ByteSize ≤ 65536)) = true) :
    Bounds (fieldsJson x) 1 := by
  cases x with
  | none => exact bounds_mono null_bounds (by omega)
  | some fs =>
    simp only [Option.all_some, List.all_eq_true, decide_eq_true_eq] at h
    exact arr_map_bounds Value.str 0 fs fun f hf => str_bounds (h f hf)

theorem optBool_roundtrip (x : Option Bool) : optBoolOf (optBoolJson x) = some x := by
  cases x <;> rfl

theorem optBool_bounds (x : Option Bool) : Bounds (optBoolJson x) 0 := by
  cases x with
  | none => exact null_bounds
  | some b => exact bool_bounds b

theorem answers_roundtrip (a : Answers) : Answers.ofJson a.toJson = some a := by
  obtain ⟨rq, ns, ab, co, ce, rs⟩ := a
  simp [Answers.ofJson, Answers.toJson, mapM_map _ _ abi_roundtrip,
    mapM_map _ _ nameAnswerOf_roundtrip, mapM_map _ _ fields_roundtrip,
    mapM_map boolOf Value.bool (fun _ => rfl), mapM_map optBoolOf optBoolJson optBool_roundtrip]

theorem answers_bounds (a : Answers) (h : a.ok = true) : Bounds a.toJson 5 := by
  simp only [Answers.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hn⟩, hrs⟩ := h
  refine
    obj_bounds 4 _ ?_
      (by
        simp only [List.map]; decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact
      ⟨bounds_mono (arr_map_bounds abiJson 0 a.abi fun x _ => str_bounds (abi_fits x)) (by omega),
        by decide⟩
  · exact
      ⟨bounds_mono (arr_map_bounds Value.bool 0 a.certificate fun b _ => bool_bounds b) (by omega),
        by decide⟩
  · exact
      ⟨bounds_mono (arr_map_bounds optBoolJson 0 a.compat fun b _ => optBool_bounds b) (by omega),
        by decide⟩
  · exact ⟨bounds_mono (str_bounds (by decide)) (by omega), by decide⟩
  · exact
      ⟨arr_map_bounds nameAnswerJson 3 a.names fun x hx => nameAnswerJson_bounds x (hn x hx), by
        decide⟩
  · exact
      ⟨bounds_mono
          (arr_map_bounds fieldsJson 1 a.records fun x hx =>
            fields_bounds x (by simpa using hrs x hx))
          (by omega),
        by decide⟩
  · exact ⟨bounds_mono (str_bounds hr) (by omega), by decide⟩

/-- B4a `answersRead`: well-formed answers' canonical text reads back exactly (the driver's printed
document, as the supervisor reads it). -/
theorem answers_read (a : Answers) (h : a.ok = true) : readAnswers (print a.toJson) = some a := by
  simp [readAnswers,
    FvdepAudit.Json.Proof.print_decode _ (valid_of_bounds (answers_bounds a h) (by decide)),
    Except.toOption, answers_roundtrip, h]

/-- B4a `answersExact`: whatever `readAnswers` accepts is the canonical text of well-formed answers
(another spelling of the same value is refused). -/
theorem answers_exact (b : ByteArray) (a : Answers) (h : readAnswers b = some a) :
    a.ok = true ∧ print a.toJson = b := by
  simp only [readAnswers, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, a', _, h⟩ := h
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨hb.1, (ByteArray.ext hb.2).symm⟩
  · simp at h

/-! ## A certificate literal's table denotes the literal -/

theorem back_of_size {ys : Array Expr} {i : Nat} (hi : i + 1 = ys.size) : ys.back? = ys[i]? := by
  simp [Array.back?, ← hi]

/-- `tableGo` extends the table: the nodes' expressions keep the earlier ones + end with `e`. -/
theorem tableGo_spec (e : Expr) :
    ∀ (acc ns : Array Node) (xs : Array Expr),
      tableGo acc e = some ns →
        acc.toList.foldlM nodeStep #[] = some xs →
        xs.size = acc.size →
        ∃ ys,
          ns.toList.foldlM nodeStep #[] = some ys ∧
            ys.size = ns.size ∧
            ys.back? = some e ∧ xs.size < ys.size ∧ ∀ i < xs.size, ys[i]? = xs[i]? := by
  induction e with
  | app f a ihf iha =>
    intro acc ns xs ht hx hs
    simp only [tableGo, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨acc1, h1, acc2, h2, h3⟩ := ht
    simp only [Option.some.injEq] at h3
    subst h3
    obtain ⟨ys1, f1, s1, b1, g1, p1⟩ := ihf acc acc1 xs h1 hx hs
    obtain ⟨ys2, f2, s2, b2, g2, p2⟩ := iha acc1 acc2 ys1 h2 f1 s1
    have hne1 : 0 < ys1.size := by
      cases hy : ys1.size with
      | zero =>
        have : ys1.back? = none := by simp [Array.back?, hy]
        rw [this] at b1
        cases b1
      | succ n => omega
    have hne2 : 0 < ys2.size := by
      cases hy : ys2.size with
      | zero =>
        have : ys2.back? = none := by simp [Array.back?, hy]
        rw [this] at b2
        cases b2
      | succ n => omega
    have gi : ys2[acc1.size - 1]? = some f := by rw [p2 _ (by omega), ← back_of_size (by omega), b1]
    have gj : ys2[acc2.size - 1]? = some a := by rw [← back_of_size (by omega), b2]
    refine ⟨ys2.push (.app f a), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Array.toList_push, List.foldlM_append, f2]
      simp [nodeStep, gi, gj]
    · simp [s2]
    · simp
    · simp only [Array.size_push]
      omega
    · intro i hi
      rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega),
        p2 i (by omega), p1 i hi]
  | const c us =>
    intro acc ns xs ht hx hs
    simp only [tableGo] at ht
    split at ht
    · rename_i hz
      simp only [Option.some.injEq] at ht
      subst ht
      have hus : List.replicate us.length Level.zero = us := by
        simp only [List.all_eq_true] at hz
        refine (List.eq_replicate_iff.2 ⟨rfl, fun u hu => ?_⟩).symm
        have := hz u hu
        cases u <;> simp_all [isZero]
      refine ⟨xs.push (.const c us), ?_, ?_, ?_, ?_, ?_⟩
      · rw [Array.toList_push, List.foldlM_append, hx]
        simp [nodeStep, hus]
      · simp [hs]
      · simp
      · simp
      · intro i hi
        rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
    · cases ht
  | lit l =>
    intro acc ns xs ht hx hs
    cases l with
    | strVal s =>
      simp only [tableGo, Option.some.injEq] at ht
      subst ht
      refine ⟨xs.push (.lit (.strVal s)), ?_, ?_, ?_, ?_, ?_⟩
      · rw [Array.toList_push, List.foldlM_append, hx]
        simp [nodeStep]
      · simp [hs]
      · simp
      · simp
      · intro i hi
        rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
    | natVal n => simp [tableGo] at ht
  | bvar
  | fvar
  | mvar
  | sort
  | lam
  | forallE
  | letE
  | mdata
  | proj =>
    intro acc ns xs ht
    simp [tableGo] at ht

/-- B4a `literalTable`: a literal's table (C2's `listLiteral` subset) denotes that very literal —
the driver checks the literal fvdep decoded, never another. -/
theorem literal_table (e : Expr) (ns : List Node) (h : table e = some ns) :
    literal ns = some e := by
  obtain ⟨as, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ys, hy, _, hb, _, _⟩ := tableGo_spec e #[] as #[] ha rfl rfl
  simp [literal, nodeExprs, hy, hb]

end FvdepAudit.Admit.Wire.Proof
