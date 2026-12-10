import FvdepAudit.Oracle.Parts.Spec

/-! The oracle's partitions against their spec (contract `docs/contracts/U10-profiles.md` C4): the
dispatch = `decodeRequest` at the first signature the line names (a line naming none: its refusal
under any signature of another name); the merged replies = `Interleaved` exactly, once each
partition holds one reply per request of it. Headers = the ledger statements. -/

namespace FvdepAudit.Oracle.Parts.Proof

open FvdepCore FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Parts.Spec

/-! ## The dispatch -/

/-- `decodeRequest` = its first stages (`requestShape`), the name check, then `requestArgs`. -/
theorem decodeRequest_shape (sig : Sig) (l : ByteArray) :
    decodeRequest sig l =
      match requestShape l with
      | .error r => .error r
      | .ok (op, args) => if op != sig.op then .error "unknown op" else requestArgs sig args := by
  unfold decodeRequest requestShape requestArgs
  split <;> simp only []

/-- A line names `op` exactly when its first stages read it as `op` + some arguments. -/
theorem names_iff (l : ByteArray) (op : String) :
    Names l op ↔ ∃ args, requestShape l = .ok (op, args) := by
  unfold Names requestShape
  constructor
  · rintro ⟨args, h⟩
    exact ⟨args, by simp only [h]⟩
  · rintro ⟨args, h⟩
    split at h
    · cases h
    · cases h
    · cases h
    · rename_i args' op' heq
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨args', heq⟩
    · cases h

/-- `findOp` from index `n` finds the first signature named `op`, at `n` + its index. -/
theorem findOp_first (op : String) :
    ∀ (sigs : List Sig) (n k : Nat) (s : Sig),
      FirstOp sigs k s → s.op = op → findOp op sigs n = some (n + k, s)
  | [], _, _, _, h, _ => by simp [FirstOp] at h
  | t :: ts, n, k, s, ⟨hk, hb⟩, hs => by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [findOp, hs]
    | succ k =>
      have ht : t.op ≠ s.op := hb 0 t (Nat.zero_lt_succ k) rfl
      have hts : ts[k]? = some s := by simpa using hk
      have hb' : ∀ j u, j < k → ts[j]? = some u → u.op ≠ s.op := fun j u hj hu =>
        hb (j + 1) u (Nat.succ_lt_succ hj) (by simpa using hu)
      have hne : (t.op == op) = false := by
        rw [← hs]
        simpa using ht
      simp only [findOp, hne, Bool.false_eq_true, ↓reduceIte]
      rw [findOp_first op ts (n + 1) k s ⟨hts, hb'⟩ hs]
      congr 2
      omega

/-- `findOp` finds none exactly when no signature is named `op`. -/
theorem findOp_none (op : String) :
    ∀ (sigs : List Sig) (n : Nat), (∀ t ∈ sigs, t.op ≠ op) → findOp op sigs n = none
  | [], _, _ => rfl
  | t :: ts, n, h => by
    have hne : (t.op == op) = false := by simpa using h t (by simp)
    simp only [findOp, hne, Bool.false_eq_true, ↓reduceIte]
    exact findOp_none op ts (n + 1) fun u hu => h u (by simp [hu])

/-- `findOp` from index `n` finds only an index of the list. -/
theorem findOp_lt (op : String) :
    ∀ (sigs : List Sig) (n j : Nat) (s : Sig), findOp op sigs n = some (j, s) → j < n + sigs.length
  | [], _, _, _, h => by simp [findOp] at h
  | t :: ts, n, j, s, h => by
    simp only [findOp] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · have := findOp_lt op ts (n + 1) j s h
      simp only [List.length_cons]
      omega

/-- A valid line's partition is one of the signatures'. -/
theorem decodeAmong_lt (sigs : List Sig) (l : ByteArray) (k : Nat) (xs : List Val)
    (h : decodeAmong sigs l = .ok (k, xs)) : k < sigs.length := by
  unfold decodeAmong at h
  cases hs : requestShape l with
  | error r =>
    rw [hs] at h
    cases h
  | ok p =>
    obtain ⟨op, args⟩ := p
    rw [hs] at h
    dsimp only at h
    cases hf : findOp op sigs 0 with
    | none =>
      rw [hf] at h
      cases h
    | some q =>
      obtain ⟨k', s⟩ := q
      rw [hf] at h
      dsimp only at h
      cases ha : requestArgs s args with
      | error r =>
        rw [ha] at h
        cases h
      | ok ys =>
        rw [ha] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := findOp_lt op sigs 0 k' s hf
        omega

/-- A line naming the first signature `s` of its name (index `k`) = `decodeRequest s`, at `k`. -/
theorem dispatch_named (sigs : List Sig) (l : ByteArray) (k : Nat) (s : Sig) (hf : FirstOp sigs k s)
    (hn : Names l s.op) : decodeAmong sigs l = (decodeRequest s l).map fun x => (k, x) := by
  obtain ⟨args, hs⟩ := (names_iff l s.op).mp hn
  have hfo := findOp_first s.op sigs 0 k s hf rfl
  rw [Nat.zero_add] at hfo
  rw [decodeRequest_shape]
  unfold decodeAmong
  simp only [hs, hfo, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases requestArgs s args <;> rfl

/-- A line naming no listed signature = `decodeRequest`'s refusal under a signature of another
name. -/
theorem dispatch_unnamed (sigs : List Sig) (l : ByteArray) (s : Sig)
    (hall : ∀ t ∈ sigs, ¬Names l t.op) (hs : ¬Names l s.op) :
    decodeAmong sigs l = (decodeRequest s l).map fun x => (0, x) := by
  rw [decodeRequest_shape]
  unfold decodeAmong
  cases h : requestShape l with
  | error r => rfl
  | ok p =>
    obtain ⟨op, args⟩ := p
    have hnone : findOp op sigs 0 = none :=
      findOp_none op sigs 0 fun t ht heq =>
        hall t ht
          ((names_iff l t.op).mpr
            ⟨args, by
              rw [heq]; exact h⟩)
    have hne : (op != s.op) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      exact
        hs
          ((names_iff l s.op).mpr
            ⟨args, by
              rw [← heq]; exact h⟩)
    simp only [hnone, hne, ↓reduceIte]
    rfl

/-- U10 C4: the dispatch decides a line naming the first listed signature `s` of its name (index
`k`) as `decodeRequest s` decides it, at `k`; a line naming no listed signature is refused as
`decodeRequest` refuses it under any signature of another name. -/
theorem dispatch_exact (sigs : List Sig) (l : ByteArray) :
    (∀ (k : Nat) (s : Sig),
        FirstOp sigs k s →
          Names l s.op → decodeAmong sigs l = (decodeRequest s l).map fun x => (k, x)) ∧
      ∀ s : Sig,
        (∀ t ∈ sigs, ¬Names l t.op) →
          ¬Names l s.op → decodeAmong sigs l = (decodeRequest s l).map fun x => (0, x) :=
  ⟨fun k s hf hn => dispatch_named sigs l k s hf hn, fun s hall hs =>
    dispatch_unnamed sigs l s hall hs⟩

/-- U10 C4: over one signature, the dispatch = `decodeRequest` (its reasons included), at index
0. -/
theorem dispatch_single (sig : Sig) (l : ByteArray) :
    decodeAmong [sig] l = (decodeRequest sig l).map fun x => (0, x) := by
  by_cases hn : Names l sig.op
  · exact dispatch_named [sig] l 0 sig ⟨rfl, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩ hn
  · refine dispatch_unnamed [sig] l sig (fun t ht => ?_) hn
    simp only [List.mem_singleton] at ht
    subst ht
    exact hn

/-! ## The merge -/

/-- A merge's replies = one per request. -/
theorem mergeFrom_length (rt : RTy) (b : ByteArray) :
    ∀ (reqs : List Req) (k i : Nat) (out : List Reply),
      mergeFrom rt b k i reqs = .ok out → out.length = reqs.length
  | [], k, i, out, h => by
    simp only [mergeFrom] at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      rfl
    · cases h
  | .invalid r :: rs, k, i, out, h => by
    simp only [mergeFrom] at h
    cases hm : mergeFrom rt b k i rs with
    | error e =>
      rw [hm] at h
      cases h
    | ok o =>
      rw [hm] at h
      have ho : out = .invalid r :: o := by
        simp only [Functor.map, Except.map, Except.ok.injEq] at h
        exact h.symm
      subst ho
      simp [mergeFrom_length rt b rs k i o hm]
  | .valid :: rs, k, i, out, h => by
    simp only [mergeFrom] at h
    split at h
    · split at h
      · rename_i x _
        cases hm : mergeFrom rt b (k + 1) (Export.lineEnd b i + 1) rs with
        | error e =>
          rw [hm] at h
          cases h
        | ok o =>
          rw [hm] at h
          have ho : out = x :: o := by
            simp only [Functor.map, Except.map, Except.ok.injEq] at h
            exact h.symm
          subst ho
          simp [mergeFrom_length rt b rs _ _ o hm]
      · cases h
    · cases h

/-- One partition's merge (every request valid): exactly one reply per request. -/
theorem merge_length (rt : RTy) (n : Nat) (b : ByteArray) (rs : List Reply)
    (h : merge rt (List.replicate n .valid) b = .ok rs) : rs.length = n := by
  have := mergeFrom_length rt b _ 1 0 rs h
  simpa using this

theorem count_invalid (ss : List Slot) (r : String) (k : Nat) :
    (Slot.invalid r :: ss).count (.valid k) = ss.count (.valid k) := by simp

theorem count_valid_self (ss : List Slot) (k : Nat) :
    (Slot.valid k :: ss).count (.valid k) = ss.count (.valid k) + 1 := by simp

theorem count_valid_ne (ss : List Slot) (k j : Nat) (h : k ≠ j) :
    (Slot.valid k :: ss).count (.valid j) = ss.count (.valid j) := by simp [h]

theorem getD_set_self (qs : List (List Reply)) (k : Nat) (x : Reply) (rest : List Reply)
    (hq : qs[k]? = some (x :: rest)) : (qs.set k rest)[k]?.getD [] = rest := by
  have hk : k < qs.length := by
    rcases Nat.lt_or_ge k qs.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hq
  simp [hk]

theorem getD_set_ne (qs : List (List Reply)) (k j : Nat) (rest : List Reply) (h : k ≠ j) :
    (qs.set k rest)[j]?.getD [] = qs[j]?.getD [] := by simp [h]

/-- The merge meets `Interleaved` once each partition holds one reply per request of it. -/
theorem interleave_spec (ss : List Slot) :
    ∀ qs : List (List Reply),
      (∀ k, (qs[k]?.getD []).length = ss.count (.valid k)) →
        Interleaved ss qs (interleave ss qs) := by
  induction ss with
  | nil =>
    intro qs hc
    refine ⟨rfl, fun j r h => by simp at h, fun k => ?_⟩
    have := hc k
    simp only [List.count_nil, List.length_eq_zero_iff] at this
    simp [interleave, this]
  | cons sl ss ih =>
    intro qs hc
    cases sl with
    | invalid
      r =>
      have hc' : ∀ k, (qs[k]?.getD []).length = ss.count (.valid k) := fun k => by
        rw [hc k, count_invalid]
      obtain ⟨h1, h2, h3⟩ := ih qs hc'
      refine ⟨by simp [interleave, h1], fun j r' hj => ?_, fun k => ?_⟩
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Slot.invalid.injEq] at hj
          subst hj
          simp [interleave]
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          simp only [interleave, List.getElem?_cons_succ]
          exact h2 j r' hj
      · simp only [interleave, List.zip_cons_cons, List.filter_cons]
        simp [h3 k]
    | valid
      k0 =>
      have hpos : 0 < (qs[k0]?.getD []).length := by
        rw [hc k0, count_valid_self]
        omega
      obtain ⟨x, rest, hq⟩ : ∃ x rest, qs[k0]? = some (x :: rest) := by
        cases h : qs[k0]? with
        | none => simp [h] at hpos
        | some q =>
          cases q with
          | nil => simp [h] at hpos
          | cons x rest => exact ⟨x, rest, rfl⟩
      have hc' : ∀ k, ((qs.set k0 rest)[k]?.getD []).length = ss.count (.valid k) := fun k => by
        by_cases hk : k0 = k
        · subst hk
          rw [getD_set_self qs k0 x rest hq]
          have := hc k0
          rw [hq, count_valid_self] at this
          simpa using this
        · rw [getD_set_ne qs k0 k rest hk, hc k, count_valid_ne ss k0 k hk]
      obtain ⟨h1, h2, h3⟩ := ih (qs.set k0 rest) hc'
      have hi : interleave (.valid k0 :: ss) qs = x :: interleave ss (qs.set k0 rest) := by
        simp [interleave, hq]
      rw [hi]
      refine ⟨by simp [h1], fun j r' hj => ?_, fun k => ?_⟩
      · cases j with
        | zero => simp at hj
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj ⊢
          exact h2 j r' hj
      · by_cases hk : k0 = k
        · subst hk
          simp only [List.zip_cons_cons, List.filter_cons, beq_self_eq_true, ↓reduceIte,
            List.map_cons]
          rw [h3 k0, getD_set_self qs k0 x rest hq, hq]
          rfl
        · have hne : (Slot.valid k0 == Slot.valid k) = false := by simpa using hk
          simp only [List.zip_cons_cons, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          rw [h3 k, getD_set_ne qs k0 k rest hk]

/-- `Interleaved` determines the merge. -/
theorem interleave_of (ss : List Slot) :
    ∀ (qs : List (List Reply)) (out : List Reply),
      Interleaved ss qs out → interleave ss qs = out := by
  induction ss with
  | nil =>
    intro qs out ⟨h1, _, _⟩
    simp only [List.length_nil, List.length_eq_zero_iff] at h1
    simp [interleave, h1]
  | cons sl ss ih =>
    intro qs out ⟨h1, h2, h3⟩
    cases out with
    | nil => simp at h1
    | cons o out =>
      have hl : out.length = ss.length := by simpa using h1
      have h2' :
        ∀ (j : Nat) (r : String),
          ss[j]? = some (Slot.invalid r) → out[j]? = some (Reply.invalid r) :=
        fun j r hj => by simpa using h2 (j + 1) r (by simpa using hj)
      cases sl with
      | invalid r =>
        have ho : o = .invalid r := by simpa using h2 0 r rfl
        subst ho
        have h3' :
          ∀ k, ((ss.zip out).filter fun p => p.1 == .valid k).map (fun p => p.2) = qs[k]?.getD [] :=
          fun k => by
          have := h3 k
          simpa [List.zip_cons_cons, List.filter_cons] using this
        simp [interleave, ih qs out ⟨hl, h2', h3'⟩]
      | valid k0 =>
        have hk0 := h3 k0
        simp only [List.zip_cons_cons, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.map_cons] at hk0
        have hq :
          qs[k0]? =
            some (o :: ((ss.zip out).filter fun p => p.1 == .valid k0).map fun p => p.2) := by
          cases h : qs[k0]? with
          | none => simp [h] at hk0
          | some q =>
            simp only [h, Option.getD_some] at hk0
            rw [hk0]
        have h3' :
          ∀ k,
            ((ss.zip out).filter fun p => p.1 == .valid k).map (fun p => p.2) =
              (qs.set k0
                      (((ss.zip out).filter fun p => p.1 == .valid k0).map fun p => p.2))[k]?.getD
                [] :=
          fun k => by
          by_cases hk : k0 = k
          · subst hk
            rw [getD_set_self qs k0 o _ hq]
          · have hne : (Slot.valid k0 == Slot.valid k) = false := by simpa using hk
            have := h3 k
            simp only [List.zip_cons_cons, List.filter_cons, hne, Bool.false_eq_true,
              ↓reduceIte] at this
            rw [getD_set_ne qs k0 k _ hk, this]
        have hi := ih _ out ⟨hl, h2', h3'⟩
        simp [interleave, hq, hi]

/-- U10 C4: once each partition holds one reply per request of it, the merge = the replies
`Interleaved` places: one per request, a refused request's `invalid` reply where it stands, each
partition's replies at its requests' positions in order. -/
theorem interleave_exact (ss : List Slot) (qs : List (List Reply)) (out : List Reply)
    (hc : ∀ k, (qs[k]?.getD []).length = ss.count (.valid k)) :
    interleave ss qs = out ↔ Interleaved ss qs out := by
  constructor
  · rintro rfl
    exact interleave_spec ss qs hc
  · exact interleave_of ss qs out

end FvdepAudit.Oracle.Parts.Proof
