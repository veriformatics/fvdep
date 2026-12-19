import FvdepAudit.Grow.Delta.Proof
import FvdepAudit.Grow.Refs.Spec
import FvdepAudit.Library.Proof.Record

/-! Proofs: G4's ref listing (contract `docs/contracts/U13-growth.md` G4): `read` accepts exactly
git's measured layouts of well-formed refs + returns them in order (`read_exact`). -/

namespace FvdepAudit.Grow.Refs.Proof

open FvdepCore.Library FvdepCore.Grow.Refs FvdepAudit.Grow.Refs.Spec FvdepAudit.Library.Spec

/-! ## Lines -/

/-- Lines, each LF-ended, joined. -/
def joined (ls : List (List UInt8)) : List UInt8 := (ls.map fun l => l ++ [10]).flatten

theorem joined_cons (l : List UInt8) (ls : List (List UInt8)) :
    joined (l :: ls) = l ++ 10 :: joined ls := by simp [joined]

/-- An LF-free line before an LF is fixed by the bytes. -/
theorem lf_unique :
    ∀ a b r s : List UInt8, 10 ∉ a → 10 ∉ b → a ++ 10 :: r = b ++ 10 :: s → a = b ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], _ :: _, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, -⟩ := h
    subst h1
    simp at hb
  | _ :: _, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, -⟩ := h
    subst h1
    simp at ha
  | x :: a, y :: b, r, s, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h⟩ := h
    subst h1
    have hu := lf_unique a b r s (fun m => ha (by simp [m])) (fun m => hb (by simp [m])) h
    exact ⟨by rw [hu.1], hu.2⟩

/-- `linesGo` from a line's start (`cur` its bytes so far, reversed) = the LF-ended lines from
there. -/
theorem linesGo_exact :
    ∀ (bs cur : List UInt8) (acc ls : List (List UInt8)),
      10 ∉ cur →
        (linesGo bs cur acc = some ls ↔
          ∃ ls', ls = acc.reverse ++ ls' ∧ cur.reverse ++ bs = joined ls' ∧ ∀ l ∈ ls', 10 ∉ l)
  | [], [], acc, ls, _ => by
    simp only [linesGo, Option.some.injEq, List.reverse_nil, List.nil_append]
    constructor
    · rintro rfl
      exact ⟨[], by simp, rfl, by simp⟩
    · rintro ⟨ls', rfl, hj, -⟩
      cases ls' with
      | nil => simp
      | cons l ls'' => simp [joined_cons] at hj
  | [], c :: cs, acc, ls, hc => by
    simp only [linesGo, reduceCtorEq, false_iff, List.append_nil]
    rintro ⟨ls', -, hj, -⟩
    cases ls' with
    | nil => simp [joined] at hj
    | cons l ls'' =>
      rw [joined_cons] at hj
      have h10 : (10 : UInt8) ∈ (c :: cs).reverse := by
        rw [hj]
        simp
      exact hc (List.mem_reverse.1 h10)
  | b :: bs, cur, acc, ls, hc => by
    simp only [linesGo]
    by_cases hb : b = 10
    · subst hb
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [linesGo_exact bs [] (cur.reverse :: acc) ls (by simp)]
      constructor
      · rintro ⟨ls', rfl, hj, hw⟩
        simp only [List.reverse_nil, List.nil_append] at hj
        refine ⟨cur.reverse :: ls', by simp, ?_, ?_⟩
        · rw [joined_cons, hj]
        · intro l hl
          rcases List.mem_cons.1 hl with rfl | hl
          · simpa using hc
          · exact hw l hl
      · rintro ⟨ls', rfl, hj, hw⟩
        cases ls' with
        | nil => simp [joined] at hj
        | cons l ls'' =>
          rw [joined_cons] at hj
          have hu := lf_unique _ _ _ _ (by simpa using hc) (hw l (by simp)) hj
          refine ⟨ls'', ?_, ?_, fun x hx => hw x (by simp [hx])⟩
          · rw [← hu.1]
            simp
          · simpa using hu.2
    · have hb' : (b == 10) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      have hc' : 10 ∉ b :: cur := by
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hb h.symm, hc⟩
      rw [linesGo_exact bs (b :: cur) acc ls hc']
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## One line -/

/-- A ref's line before its LF. -/
def body (r : Ref) : List UInt8 := r.oid ++ 32 :: r.name

theorem heads_eq : heads = ascii "refs/heads/" := by decide

theorem nameByte_iff (b : UInt8) : nameByte b = true ↔ 32 < b ∧ b ≠ 127 := by simp [nameByte]

theorem line_layout (r : Ref) (hw : RefWF r) : line (body r) = some r := by
  obtain ⟨hl, hh, ⟨rest, hn⟩, hb⟩ := hw
  have c1 := (FvdepAudit.Grow.Delta.Proof.hex_iff r.oid).2 hh
  have c2 : heads.isPrefixOf r.name = true := by
    rw [hn, heads_eq]
    exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)
  have c3 : r.name.all nameByte = true := List.all_eq_true.2 fun b m => (nameByte_iff b).2 (hb b m)
  unfold line body
  simp only [List.drop_left' hl, List.take_left' hl, c1, c2, c3, Bool.and_self, ↓reduceIte]

theorem line_some {l : List UInt8} {r : Ref} (h : line l = some r) : l = body r ∧ RefWF r := by
  unfold line at h
  split at h
  next name hd =>
    split at h
    next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have hl := FvdepAudit.Grow.Delta.Proof.take_len hd (List.cons_ne_nil _ _)
      refine ⟨?_, hl, (FvdepAudit.Grow.Delta.Proof.hex_iff _).1 c1, ?_, ?_⟩
      · have e := List.take_append_drop 40 l
        rw [hd] at e
        exact e.symm
      · obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 c2
        exact ⟨t, by rw [← ht, heads_eq]⟩
      · intro b m
        exact (nameByte_iff b).1 (List.all_eq_true.1 c3 b m)
    next => cases h
  next => cases h

/-! ## Refs -/

theorem refsOf_exact :
    ∀ (ls : List (List UInt8)) (acc rs : List Ref),
      refsOf ls acc = some rs ↔
        ∃ rs', rs = acc.reverse ++ rs' ∧ ls = rs'.map body ∧ ∀ r ∈ rs', RefWF r
  | [], acc, rs => by
    simp only [refsOf, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨[], by simp, rfl, by simp⟩
    · rintro ⟨rs', rfl, hs, -⟩
      cases rs' with
      | nil => simp
      | cons r rs => simp at hs
  | l :: ls, acc, rs => by
    simp only [refsOf]
    cases hr : line l with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨rs', -, hs, hw⟩
      cases rs' with
      | nil => simp at hs
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at hs
        have hy := line_layout y (hw y (by simp))
        rw [← hs.1, hr] at hy
        cases hy
    | some x =>
      simp only
      rw [refsOf_exact ls (x :: acc) rs]
      obtain ⟨hx1, hx2⟩ := line_some hr
      constructor
      · rintro ⟨rs', rfl, hs, hw⟩
        refine ⟨x :: rs', by simp, ?_, ?_⟩
        · rw [List.map_cons, ← hx1, ← hs]
        · intro r hr'
          rcases List.mem_cons.1 hr' with rfl | hr'
          · exact hx2
          · exact hw r hr'
      · rintro ⟨rs', rfl, hs, hw⟩
        cases rs' with
        | nil => simp at hs
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hs
          have hy := line_layout y (hw y (by simp))
          rw [← hs.1, hr] at hy
          have e := Option.some.inj hy
          subst e
          exact ⟨ys, by simp, hs.2, fun r hr' => hw r (by simp [hr'])⟩

theorem ascii_marks : ascii " " = [32] ∧ ascii "\n" = [10] := by decide

theorem joined_body (rs : List Ref) : joined (rs.map body) = layoutS rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, joined_cons, ih]
    simp [layoutS, lineS, body, ascii_marks.1, ascii_marks.2]

theorem body_no_lf (r : Ref) (hw : RefWF r) : 10 ∉ body r := by
  obtain ⟨-, hh, -, hb⟩ := hw
  intro m
  simp only [body, List.mem_append, List.mem_cons] at m
  rcases m with m | m | m
  · rcases hh 10 m with h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · exact absurd m (by decide)
  · exact absurd (hb 10 m).1 (by decide)

/-- G4 `refsReadExact`: `read` accepts exactly the layouts of well-formed refs + returns them in
order. -/
theorem read_exact (b : ByteArray) (rs : List Ref) :
    FvdepCore.Grow.Refs.read b = some rs ↔ b.data.toList = layoutS rs ∧ ∀ r ∈ rs, RefWF r := by
  unfold FvdepCore.Grow.Refs.read
  constructor
  · intro h
    split at h
    next ls hl =>
      obtain ⟨ls', hls, hj, -⟩ := (linesGo_exact _ [] [] ls (by simp)).1 hl
      simp only [List.reverse_nil, List.nil_append] at hls hj
      rw [hls] at h
      obtain ⟨rs', hrs, hs, hwf⟩ := (refsOf_exact ls' [] rs).1 h
      simp only [List.reverse_nil, List.nil_append] at hrs
      subst hrs
      refine ⟨?_, hwf⟩
      rw [hj, hs, joined_body]
    next => cases h
  · rintro ⟨hb, hw⟩
    have hl : linesGo b.data.toList [] [] = some (rs.map body) :=
      (linesGo_exact _ [] [] _ (by simp)).2
        ⟨rs.map body, by simp, by simp [hb, joined_body], fun l hl => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
          exact body_no_lf r (hw r hr)⟩
    rw [hl]
    exact (refsOf_exact (rs.map body) [] rs).2 ⟨rs, by simp, rfl, hw⟩

/-! ## Growth's names -/

/-- F3 + G4 `refsDecimalExact`: `decimal` accepts exactly the canonical digits of a number ≥ 1. -/
theorem decimal_exact (s : List UInt8) (n : Nat) :
    FvdepCore.Grow.Refs.decimal s = some n ↔ s = digits n ∧ 0 < n := by
  unfold FvdepCore.Grow.Refs.decimal
  constructor
  · intro h
    split at h
    · rename_i hd
      cases hp : FvdepCore.Ids.parseNat (s.map charOf) with
      | none =>
        rw [hp] at h
        cases h
      | some m =>
        rw [hp, Option.filter_some] at h
        split at h
        · rename_i hm
          have e := Option.some.inj h
          subst e
          have hc := FvdepCore.Ids.canon_print hp
          rw [FvdepCore.Ids.decimalFast_eq] at hc
          refine ⟨?_, by simpa using hm⟩
          rw [digits, hc,
            FvdepAudit.Library.Proof.digits_of_bytes fun b hb => List.all_eq_true.1 hd b hb]
        · cases h
    · cases h
  · rintro ⟨rfl, hn⟩
    have hd : (digits n).all isDigitByte = true :=
      List.all_eq_true.2 (FvdepAudit.Library.Proof.digits_isDigit n)
    simp only [hd, ↓reduceIte, FvdepAudit.Library.Proof.charOf_digits,
      FvdepCore.Ids.parseNat_decimal, Option.filter_some, hn, decide_true]

theorem family_bytes :
    attemptPre = familyS .attempt ∧
      admittedPre = familyS .admitted ∧
      familyS .attempt =
        [114, 101, 102, 115, 47, 104, 101, 97, 100, 115, 47, 97, 116, 116, 101, 109, 112, 116, 47] ∧
      familyS .admitted =
        [114, 101, 102, 115, 47, 104, 101, 97, 100, 115, 47, 97, 100, 109, 105, 116, 116, 101, 100,
          47] := by
  decide

theorem families_ne (x y : List UInt8) : familyS .attempt ++ x ≠ familyS .admitted ++ y := by
  obtain ⟨-, -, ha, hd⟩ := family_bytes
  rw [ha, hd]
  simp

theorem prefix_iff (a p : List UInt8) : a.isPrefixOf p = true ↔ ∃ rest, p = a ++ rest :=
  FvdepAudit.Grow.Delta.Proof.prefix_iff a p

/-- F3 + G4 `refsOursExact`: `ours` reads exactly growth's names `refs/heads/attempt/<n>` +
`refs/heads/admitted/<n>`, `<n>` canonical ≥ 1. -/
theorem ours_exact (name : List UInt8) (k : Kind) (n : Nat) :
    ours name = some (k, n) ↔ name = familyS k ++ digits n ∧ 0 < n := by
  obtain ⟨ha, hd, -, -⟩ := family_bytes
  unfold ours
  by_cases h1 : attemptPre.isPrefixOf name = true
  · obtain ⟨rest, rfl⟩ := (prefix_iff _ _).1 h1
    simp only [h1, ↓reduceIte, List.drop_left, Option.map_eq_some_iff, Prod.mk.injEq]
    rw [ha]
    cases k with
    | attempt =>
      simp only [true_and, List.append_cancel_left_eq]
      constructor
      · rintro ⟨a, h, rfl⟩
        exact (decimal_exact rest a).1 h
      · intro h
        exact ⟨n, (decimal_exact rest n).2 h, rfl⟩
    | admitted =>
      simp only [reduceCtorEq, false_and, and_false, exists_false, false_iff, not_and]
      intro h
      exact absurd h (families_ne _ _)
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : admittedPre.isPrefixOf name = true
    · obtain ⟨rest, rfl⟩ := (prefix_iff _ _).1 h2
      simp only [h2, ↓reduceIte, List.drop_left, Option.map_eq_some_iff, Prod.mk.injEq]
      rw [hd]
      cases k with
      | admitted =>
        simp only [true_and, List.append_cancel_left_eq]
        constructor
        · rintro ⟨a, h, rfl⟩
          exact (decimal_exact rest a).1 h
        · intro h
          exact ⟨n, (decimal_exact rest n).2 h, rfl⟩
      | attempt =>
        simp only [reduceCtorEq, false_and, and_false, exists_false, false_iff, not_and]
        intro h
        exact absurd h.symm (families_ne _ _)
    · simp only [Bool.not_eq_true] at h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro h _
      cases k with
      | attempt =>
        rw [← ha] at h
        rw [h, (prefix_iff _ _).2 ⟨_, rfl⟩] at h1
        cases h1
      | admitted =>
        rw [← hd] at h
        rw [h, (prefix_iff _ _).2 ⟨_, rfl⟩] at h2
        cases h2

end FvdepAudit.Grow.Refs.Proof
