import FvdepAudit.Grow.Delta.Spec
import FvdepAudit.Library.Proof.Plan
import FvdepAudit.Library.Proof.Tree

/-! Proofs: G3's delta check (contract `docs/contracts/U13-growth.md` G3, M1): `read` accepts
exactly git's measured layouts of well-formed records, in order (`read_exact`); `first` =
`DeltaS` (`first_exact`). -/

namespace FvdepAudit.Grow.Delta.Proof

open FvdepCore.Library FvdepCore.Grow.Delta FvdepAudit.Grow.Delta.Spec FvdepAudit.Library.Spec
  FvdepAudit.Hash.Spec

/-! ## Segments -/

/-- Segments, each NUL-terminated, joined. -/
def joined (ss : List (List UInt8)) : List UInt8 := (ss.map fun s => s ++ [0]).flatten

theorem joined_cons (s : List UInt8) (ss : List (List UInt8)) :
    joined (s :: ss) = s ++ 0 :: joined ss := by simp [joined]

/-- `segmentsFrom` from a segment's start = the NUL-terminated segments from there. -/
theorem segmentsFrom_exact (b : ByteArray) (i : Nat) (acc ss : List (List UInt8)) :
    segmentsFrom b i acc = some ss ↔
      ∃ ss', ss = acc.reverse ++ ss' ∧ b.data.toList.drop i = joined ss' ∧ ∀ s ∈ ss', 0 ∉ s := by
  rw [segmentsFrom]
  by_cases hi : i < b.size
  · have hle := le_nulEnd b i (Nat.le_of_lt hi)
    obtain ⟨hno, hsome, hnone⟩ := FvdepAudit.Library.Proof.nul_split b i hi
    simp only [hi, ↓reduceDIte]
    by_cases he : nulEnd b i < b.size
    · simp only [he, ↓reduceIte]
      have hd := hsome he
      rw [segmentsFrom_exact b (nulEnd b i + 1)]
      constructor
      · rintro ⟨ss', rfl, hl, hw⟩
        refine ⟨(b.extract i (nulEnd b i)).data.toList :: ss', by simp, ?_, ?_⟩
        · rw [hd, joined_cons, hl]
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact hno
          · exact hw s hs
      · rintro ⟨ss', rfl, hl, hw⟩
        cases ss' with
        | nil =>
          rw [hd] at hl
          simp [joined] at hl
        | cons y ys =>
          rw [hd, joined_cons] at hl
          have hu := FvdepAudit.Library.Proof.nul_unique hno (hw y (by simp)) hl
          refine ⟨ys, ?_, hu.2, fun s hs => hw s (by simp [hs])⟩
          rw [hu.1]
          simp
    · simp only [he, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨ss', -, hl, -⟩
      cases ss' with
      | nil =>
        have : b.data.toList.drop i ≠ [] := by
          simp [List.drop_eq_nil_iff]
          exact hi
        exact this (by simpa [joined] using hl)
      | cons x xs =>
        apply hnone he
        rw [hl, joined_cons]
        simp
  · simp only [hi, ↓reduceDIte, Option.some.injEq]
    have hd : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hi)
    rw [hd]
    constructor
    · rintro rfl
      exact ⟨[], by simp, by simp [joined], by simp⟩
    · rintro ⟨ss', rfl, hl, -⟩
      cases ss' with
      | nil => simp
      | cons x xs => simp [joined_cons] at hl
termination_by b.size - i

/-! ## One record -/

theorem ascii_marks :
    ascii ":" = [58] ∧
      ascii " " = [32] ∧
      ascii "A" = [65] ∧ ascii "D" = [68] ∧ ascii "M" = [77] ∧ ascii "T" = [84] := by
  decide

theorem headS_eq (r : Rec) :
    headS r =
      58 :: (r.src ++ 32 :: (r.dst ++ 32 :: (r.srcOid ++ 32 :: (r.dstOid ++ [32, r.status])))) := by
  simp [headS, ascii_marks.1, ascii_marks.2.1]

theorem letters_iff (s : UInt8) :
    letters.contains s = true ↔ [s] ∈ [ascii "A", ascii "D", ascii "M", ascii "T"] := by
  obtain ⟨-, -, hA, hD, hM, hT⟩ := ascii_marks
  rw [hA, hD, hM, hT]
  simp [letters]

theorem octal_iff (m : List UInt8) : m.all isOctal = true ↔ ∀ b ∈ m, 48 ≤ b ∧ b ≤ 55 := by
  simp [isOctal, List.all_eq_true]

theorem hex_iff (o : List UInt8) :
    o.all isHexByte = true ↔ ∀ b ∈ o, 48 ≤ b ∧ b ≤ 57 ∨ 97 ≤ b ∧ b ≤ 102 := by
  simp [isHexByte, List.all_eq_true]

/-- A field cut before a separator the parser matched has the field's length. -/
theorem take_len {r rest : List UInt8} {n : Nat} (h : r.drop n = rest) (hne : rest ≠ []) :
    (r.take n).length = n := by
  have := congrArg List.length h
  have hpos : 0 < rest.length := List.length_pos_iff.2 hne
  simp only [List.length_drop] at this
  rw [List.length_take, Nat.min_eq_left (by omega)]

theorem record_layout (r : Rec) (hw : RecWF r) : record (headS r) r.path = some r := by
  obtain ⟨hs, hso, hd, hdo, ho, hoh, hp, hph, hst, hne, -⟩ := hw
  have c1 := (octal_iff r.src).2 hso
  have c2 := (octal_iff r.dst).2 hdo
  have c3 := (hex_iff r.srcOid).2 hoh
  have c4 := (hex_iff r.dstOid).2 hph
  have c5 := (letters_iff r.status).2 hst
  have c6 : (r.path != []) = true := by simpa using hne
  rw [headS_eq]
  unfold record
  simp only [List.drop_left' hs, List.take_left' hs, List.drop_left' hd, List.take_left' hd,
    List.drop_left' ho, List.take_left' ho, List.drop_left' hp, List.take_left' hp, c1, c2, c3, c4,
    c5, c6, Bool.and_self, ↓reduceIte]

theorem record_some {h p : List UInt8} {r : Rec} (hr : record h p = some r) (h0 : 0 ∉ p) :
    h = headS r ∧ p = r.path ∧ RecWF r := by
  unfold record at hr
  split at hr
  next r1 =>
    split at hr
    next r2 h2 =>
      split at hr
      next r3 h3 =>
        split at hr
        next r4 h4 =>
          split at hr
          next s h5 =>
            split at hr
            next hc =>
              simp only [Option.some.injEq] at hr
              subst hr
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
              obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
              have ho1 := (octal_iff _).1 c1
              have ho2 := (octal_iff _).1 c2
              have hh3 := (hex_iff _).1 c3
              have hh4 := (hex_iff _).1 c4
              have hl1 := take_len h2 (List.cons_ne_nil _ _)
              have hl2 := take_len h3 (List.cons_ne_nil _ _)
              have hl3 := take_len h4 (List.cons_ne_nil _ _)
              have hl4 := take_len h5 (List.cons_ne_nil _ _)
              have e1 := List.take_append_drop 6 r1
              rw [h2] at e1
              have e2 := List.take_append_drop 6 r2
              rw [h3] at e2
              have e3 := List.take_append_drop 40 r3
              rw [h4] at e3
              have e4 := List.take_append_drop 40 r4
              rw [h5] at e4
              refine ⟨?_, rfl, hl1, ho1, hl2, ho2, hl3, hh3, hl4, hh4, (letters_iff s).1 c5, c6, h0⟩
              rw [headS_eq]
              simp only
              generalize List.take 6 r1 = m1 at e1 ⊢
              generalize List.take 6 r2 = m2 at e2 ⊢
              generalize List.take 40 r3 = o1 at e3 ⊢
              generalize List.take 40 r4 = o2 at e4 ⊢
              subst e4
              subst e3
              subst e2
              subst e1
              rfl
            next => cases hr
          next => cases hr
        next => cases hr
      next => cases hr
    next => cases hr
  next => cases hr

/-- G3: one record from its two segments = exactly a well-formed record's header + path. -/
theorem record_exact (h p : List UInt8) (r : Rec) (h0 : 0 ∉ p) :
    record h p = some r ↔ h = headS r ∧ p = r.path ∧ RecWF r :=
  ⟨fun hr => record_some hr h0, fun ⟨hh, hp, hw⟩ => hh ▸ hp ▸ record_layout r hw⟩

/-! ## Records -/

/-- Every record's two segments: its header, then its path. -/
def segs (rs : List Rec) : List (List UInt8) := rs.flatMap fun r => [headS r, r.path]

theorem segs_cons (r : Rec) (rs : List Rec) : segs (r :: rs) = headS r :: r.path :: segs rs := by
  simp [segs]

theorem records_exact :
    ∀ (ss : List (List UInt8)) (acc rs : List Rec),
      (∀ s ∈ ss, 0 ∉ s) →
        (records ss acc = some rs ↔
          ∃ rs', rs = acc.reverse ++ rs' ∧ ss = segs rs' ∧ ∀ r ∈ rs', RecWF r)
  | [], acc, rs, _ => by
    simp only [records, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨[], by simp, by simp [segs], by simp⟩
    · rintro ⟨rs', rfl, hs, -⟩
      cases rs' with
      | nil => simp
      | cons r rs => simp [segs_cons] at hs
  | [s], acc, rs, _ => by
    simp only [records, reduceCtorEq, false_iff]
    rintro ⟨rs', -, hs, -⟩
    cases rs' with
    | nil => simp [segs] at hs
    | cons r rs => simp [segs_cons] at hs
  | h :: p :: rest, acc, rs, h0 => by
    have hp0 : 0 ∉ p := h0 p (by simp)
    have hrest : ∀ s ∈ rest, 0 ∉ s := fun s hs => h0 s (by simp [hs])
    simp only [records]
    cases hr : record h p with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨rs', -, hs, hw⟩
      cases rs' with
      | nil => simp [segs] at hs
      | cons y ys =>
        rw [segs_cons] at hs
        simp only [List.cons.injEq] at hs
        obtain ⟨hy1, hy2, -⟩ := hs
        have hy := record_layout y (hw y (by simp))
        rw [← hy1, ← hy2, hr] at hy
        cases hy
    | some x =>
      simp only
      rw [records_exact rest (x :: acc) rs hrest]
      obtain ⟨hx1, hx2, hx3⟩ := record_some hr hp0
      constructor
      · rintro ⟨rs', rfl, hs, hw⟩
        refine ⟨x :: rs', by simp, ?_, ?_⟩
        · rw [segs_cons, ← hx1, ← hx2, hs]
        · intro r hr'
          rcases List.mem_cons.1 hr' with rfl | hr'
          · exact hx3
          · exact hw r hr'
      · rintro ⟨rs', rfl, hs, hw⟩
        cases rs' with
        | nil => simp [segs] at hs
        | cons y ys =>
          rw [segs_cons] at hs
          simp only [List.cons.injEq] at hs
          obtain ⟨hy1, hy2, hy3⟩ := hs
          have hy := record_layout y (hw y (by simp))
          rw [← hy1, ← hy2, hr] at hy
          have e := Option.some.inj hy
          subst e
          exact ⟨ys, by simp, hy3, fun r hr' => hw r (by simp [hr'])⟩

theorem joined_segs (rs : List Rec) : joined (segs rs) = layoutS rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [segs_cons, joined_cons, joined_cons, ih]
    simp [layoutS, recordS]

theorem head_no_nul (r : Rec) (hw : RecWF r) : 0 ∉ headS r := by
  obtain ⟨-, hso, -, hdo, -, hoh, -, hph, hst, -, -⟩ := hw
  have h1 : 0 ∉ r.src := fun h => absurd (hso 0 h).1 (by decide)
  have h2 : 0 ∉ r.dst := fun h => absurd (hdo 0 h).1 (by decide)
  have h3 : 0 ∉ r.srcOid := fun h => by
    rcases hoh 0 h with h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  have h4 : 0 ∉ r.dstOid := fun h => by
    rcases hph 0 h with h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  have h5 : ¬(0 : UInt8) = r.status := by
    obtain ⟨-, -, hA, hD, hM, hT⟩ := ascii_marks
    rw [hA, hD, hM, hT] at hst
    simp only [List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at hst
    rcases hst with e | e | e | e <;> (rw [e]; decide)
  simp [headS_eq, h1, h2, h3, h4, h5]

/-- G3 `deltaReadExact`: `read` accepts exactly the layouts of well-formed records + returns
them in order. -/
theorem read_exact (b : ByteArray) (rs : List Rec) :
    FvdepCore.Grow.Delta.read b = some rs ↔ b.data.toList = layoutS rs ∧ ∀ r ∈ rs, RecWF r := by
  unfold FvdepCore.Grow.Delta.read
  constructor
  · intro h
    split at h
    next ss hs =>
      obtain ⟨ss', hss, hl, hw⟩ := (segmentsFrom_exact b 0 [] ss).1 hs
      simp only [List.reverse_nil, List.nil_append] at hss
      rw [hss] at h
      obtain ⟨rs', hrs, hseg, hwf⟩ := (records_exact ss' [] rs hw).1 h
      simp only [List.reverse_nil, List.nil_append] at hrs
      subst hrs
      refine ⟨?_, hwf⟩
      rw [← joined_segs, ← hseg, ← hl]
      simp
    next => cases h
  · rintro ⟨hb, hw⟩
    have hno : ∀ s ∈ segs rs, 0 ∉ s := by
      intro s hs
      obtain ⟨r, hr, hs⟩ := List.mem_flatMap.1 hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hp0⟩ := hw r hr
      rcases hs with rfl | rfl
      · exact head_no_nul r (hw r hr)
      · exact hp0
    have hseg : segmentsFrom b 0 [] = some (segs rs) :=
      (segmentsFrom_exact b 0 [] _).2 ⟨segs rs, by simp, by simp [hb, joined_segs], hno⟩
    rw [hseg]
    exact (records_exact (segs rs) [] rs hno).2 ⟨rs, by simp, rfl, hw⟩

/-! ## The rule -/

theorem bytes_ascii : bytes = ascii := rfl

theorem files_eq : files = FilesS := rfl

theorem dirs_eq : dirs = DirsS := rfl

theorem slash : ascii "/" = [47] := by decide

theorem modes :
    modeNone = ascii "000000" ∧ modeFile = ascii "100644" ∧ modeExec = ascii "100755" := by decide

theorem prefix_iff (a p : List UInt8) : a.isPrefixOf p = true ↔ ∃ rest, p = a ++ rest := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, ht.symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, ht.symm⟩

/-- The shipped default caps = the spec's spelled ones (4,096 bytes, 32 components). -/
theorem plain_bridge (s : String) : PathOk {} s ↔ PlainS s := Iff.rfl

theorem inside_iff (p : List UInt8) : inside p = true ↔ InsideS p := by
  unfold inside InsideS
  rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.any_eq_true, files_eq, dirs_eq,
    bytes_ascii, slash]
  have hl : (∃ f ∈ FilesS, (ascii f == p) = true) ↔ ∃ f ∈ FilesS, p = ascii f := by
    simp only [beq_iff_eq]
    constructor <;> rintro ⟨f, hf, e⟩ <;> exact ⟨f, hf, e.symm⟩
  have hd :
    (∃ d ∈ DirsS, (ascii d ++ [47]).isPrefixOf p = true) ↔
      ∃ d ∈ DirsS, ∃ rest, p = ascii d ++ [47] ++ rest := by
    simp only [prefix_iff]
  rw [hl, hd]
  cases ht : FvdepCore.Hash.text p with
  | none =>
    simp only [Bool.false_eq_true, false_and, false_iff, not_and]
    rintro ⟨s, hs, -⟩
    rw [← hs, FvdepAudit.Hash.Proof.text_utf8] at ht
    cases ht
  | some s =>
    simp only [FvdepAudit.Library.Proof.pathOk_iff, plain_bridge]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨s, FvdepAudit.Hash.Proof.text_some ht, h1⟩, h2⟩
    · rintro ⟨⟨s', hs', h1⟩, h2⟩
      rw [← hs', FvdepAudit.Hash.Proof.text_utf8] at ht
      have e := Option.some.inj ht
      subst e
      exact ⟨h1, h2⟩

theorem allowed_iff (r : Rec) : allowed r = true ↔ AllowedS r := by
  unfold allowed AllowedS
  obtain ⟨-, -, hA, -, hM, -⟩ := ascii_marks
  obtain ⟨h0, hf, hx⟩ := modes
  rw [Bool.and_eq_true, inside_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hA, hM, h0, hf, hx, List.cons.injEq,
    and_true, and_assoc]

/-- G3 + M1 `deltaExact`: `first` = `DeltaS`. -/
theorem first_exact (rs : List Rec) (o : Option (List UInt8)) : first rs = o ↔ DeltaS rs o := by
  unfold first DeltaS
  cases o with
  | none =>
    constructor
    · intro h
      refine Or.inl ⟨rfl, fun r hr => (allowed_iff r).1 ?_⟩
      have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) r hr
      simpa using this
    · rintro (⟨-, h⟩ | ⟨pre, r, post, -, -, -, e⟩)
      · apply Option.map_eq_none_iff.2
        apply List.find?_eq_none.2
        intro r hr
        simpa using (allowed_iff r).2 (h r hr)
      · cases e
  | some p =>
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hn, pre, post, hrs, hpre⟩ := List.find?_eq_some_iff_append.1 hr
      refine Or.inr ⟨pre, r, post, hrs, fun x hx => (allowed_iff x).1 ?_, fun ha => ?_, rfl⟩
      · have := hpre x hx
        simpa using this
      · have := (allowed_iff r).2 ha
        simp [this] at hn
    · rintro (⟨e, -⟩ | ⟨pre, r, post, hrs, hpre, hr, e⟩)
      · cases e
      · have e' := Option.some.inj e
        subst e' hrs
        apply Option.map_eq_some_iff.2
        refine ⟨r, ?_, rfl⟩
        have hn : List.find? (fun r => !allowed r) pre = none :=
          List.find?_eq_none.2 fun x hx => by simpa using (allowed_iff x).2 (hpre x hx)
        have hr' : (!allowed r) = true := by
          cases ha : allowed r
          · rfl
          · exact absurd ((allowed_iff r).1 ha) hr
        rw [List.find?_append, hn, Option.none_or]
        exact List.find?_cons_of_pos (p := fun r => !allowed r) hr'

end FvdepAudit.Grow.Delta.Proof
