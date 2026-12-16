import FvdepAudit.Scan.Yaml.Spec

/-! Y5's token tables: the shipped matcher (`FvdepCore.Scan.Regex`) against `Spec.Matches`, the
shipped tables against the spec's, `typed` against `Typed`. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepAudit.Scan.Yaml.Spec

/-- A shipped expression as the spec's. -/
def toSpec : FvdepCore.Scan.Regex.Re → RE
  | .eps => .eps
  | .chr k => .chr k
  | .many k => .many k
  | .seq a b => .seq (toSpec a) (toSpec b)
  | .alt a b => .alt (toSpec a) (toSpec b)

theorem inCls_iff (k : List (Char × Char)) (c : Char) :
    FvdepCore.Scan.Regex.inCls k c = true ↔ InCls k c := by simp [FvdepCore.Scan.Regex.inCls, InCls]

theorem manyRests_iff (k : List (Char × Char)) :
    ∀ (cs : List Char) (acc : List (List Char)) (rest : List Char),
      rest ∈ FvdepCore.Scan.Regex.manyRests k cs acc ↔
        rest ∈ acc ∨ ∃ p, cs = p ++ rest ∧ ∀ c ∈ p, InCls k c
  | [], acc, rest => by
    simp only [FvdepCore.Scan.Regex.manyRests, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact .inr ⟨[], rfl, by simp⟩
      · exact .inl h
    · rintro (h | ⟨p, hp, _⟩)
      · exact .inr h
      · exact .inl (List.append_eq_nil_iff.1 hp.symm).2
  | c :: r, acc, rest => by
    by_cases h : FvdepCore.Scan.Regex.inCls k c = true
    · simp only [FvdepCore.Scan.Regex.manyRests, h, ↓reduceIte]
      rw [manyRests_iff k r, List.mem_cons]
      constructor
      · rintro ((rfl | h1) | ⟨p, rfl, hp⟩)
        · exact .inr ⟨[], rfl, by simp⟩
        · exact .inl h1
        · refine .inr ⟨c :: p, rfl, ?_⟩
          intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact (inCls_iff k x).1 h
          · exact hp x hx
      · rintro (h1 | ⟨p, hp, hc⟩)
        · exact .inl (.inr h1)
        · cases p with
          | nil =>
            simp only [List.nil_append] at hp
            exact .inl (.inl hp.symm)
          | cons x p' =>
            simp only [List.cons_append, List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            exact .inr ⟨p', rfl, fun y hy => hc y (List.mem_cons_of_mem _ hy)⟩
    · simp only [Bool.not_eq_true] at h
      simp only [FvdepCore.Scan.Regex.manyRests, h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (rfl | h1)
        · exact .inr ⟨[], rfl, by simp⟩
        · exact .inl h1
      · rintro (h1 | ⟨p, hp, hc⟩)
        · exact .inr h1
        · cases p with
          | nil =>
            simp only [List.nil_append] at hp
            exact .inl hp.symm
          | cons x p' =>
            simp only [List.cons_append, List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            have := (inCls_iff k c).2 (hc c (by simp))
            rw [h] at this
            exact absurd this Bool.false_ne_true

theorem rests_iff :
    ∀ (e : FvdepCore.Scan.Regex.Re) (cs rest : List Char),
      rest ∈ FvdepCore.Scan.Regex.rests e cs ↔ ∃ p, cs = p ++ rest ∧ Matches (toSpec e) p
  | .eps, cs, rest => by
    simp only [FvdepCore.Scan.Regex.rests, List.mem_singleton, toSpec]
    constructor
    · rintro rfl
      exact ⟨[], rfl, .eps⟩
    · rintro ⟨p, rfl, hm⟩
      cases hm
      rfl
  | .chr k, cs, rest => by
    simp only [toSpec]
    cases cs with
    | nil =>
      simp only [FvdepCore.Scan.Regex.rests, List.not_mem_nil, false_iff]
      rintro ⟨p, hp, hm⟩
      cases hm
      simp at hp
    | cons c r =>
      by_cases h : FvdepCore.Scan.Regex.inCls k c = true
      · simp only [FvdepCore.Scan.Regex.rests, h, ↓reduceIte, List.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨[c], rfl, .chr ((inCls_iff k c).1 h)⟩
        · rintro ⟨p, hp, hm⟩
          cases hm
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
          exact hp.2.symm
      · simp only [Bool.not_eq_true] at h
        simp only [FvdepCore.Scan.Regex.rests, h, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
          false_iff]
        rintro ⟨p, hp, hm⟩
        cases hm with
        | chr hc =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
          obtain ⟨rfl, _⟩ := hp
          have := (inCls_iff k _).2 hc
          rw [h] at this
          exact absurd this Bool.false_ne_true
  | .many k, cs, rest => by
    simp only [FvdepCore.Scan.Regex.rests, toSpec]
    rw [manyRests_iff k cs [] rest]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨p, hp, .many hc⟩
    · rintro ⟨p, hp, hm⟩
      cases hm with
      | many hc => exact ⟨p, hp, hc⟩
  | .seq a b, cs, rest => by
    simp only [FvdepCore.Scan.Regex.rests, toSpec, List.mem_flatMap]
    constructor
    · rintro ⟨m, hm, hr⟩
      obtain ⟨p, rfl, hp⟩ := (rests_iff a cs m).1 hm
      obtain ⟨q, rfl, hq⟩ := (rests_iff b _ rest).1 hr
      exact ⟨p ++ q, by simp, .seq hp hq⟩
    · rintro ⟨pq, rfl, hm⟩
      cases hm with
      | @seq _ _ p q hp hq =>
        refine ⟨q ++ rest, (rests_iff a _ _).2 ⟨p, by simp, hp⟩, (rests_iff b _ _).2 ⟨q, rfl, hq⟩⟩
  | .alt a b, cs, rest => by
    simp only [FvdepCore.Scan.Regex.rests, toSpec, List.mem_append, rests_iff a, rests_iff b]
    constructor
    · rintro (⟨p, hp, hm⟩ | ⟨p, hp, hm⟩)
      · exact ⟨p, hp, .altL hm⟩
      · exact ⟨p, hp, .altR hm⟩
    · rintro ⟨p, hp, hm⟩
      cases hm with
      | altL hm => exact .inl ⟨p, hp, hm⟩
      | altR hm => exact .inr ⟨p, hp, hm⟩

theorem fullMatch_iff (e : FvdepCore.Scan.Regex.Re) (cs : List Char) :
    FvdepCore.Scan.Regex.fullMatch e cs = true ↔ Matches (toSpec e) cs := by
  simp only [FvdepCore.Scan.Regex.fullMatch, List.any_eq_true, List.isEmpty_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨p, rfl, hp⟩ := (rests_iff e cs []).1 hr
    simpa using hp
  · intro h
    exact ⟨[], (rests_iff e cs []).2 ⟨cs, by simp, h⟩, rfl⟩

theorem coreInt_eq : toSpec FvdepCore.Scan.Yaml.coreInt = coreInt := rfl

theorem coreFloat_eq : toSpec FvdepCore.Scan.Yaml.coreFloat = coreFloat := rfl

theorem jsInt_eq : toSpec FvdepCore.Scan.Yaml.jsInt = jsInt := rfl

theorem jsFloat_eq : toSpec FvdepCore.Scan.Yaml.jsFloat = jsFloat := rfl

theorem date_eq : toSpec FvdepCore.Scan.Yaml.date = date := rfl

theorem timestamp_eq : toSpec FvdepCore.Scan.Yaml.timestamp = timestamp := rfl

theorem literals_eq : FvdepCore.Scan.Yaml.literals = literals := rfl

theorem typed_iff (t : List Char) : FvdepCore.Scan.Yaml.typed t = true ↔ Typed t := by
  simp only [FvdepCore.Scan.Yaml.typed, Typed, Bool.or_eq_true, Bool.and_eq_true, fullMatch_iff,
    coreInt_eq, coreFloat_eq, jsInt_eq, jsFloat_eq, date_eq, timestamp_eq, literals_eq,
    List.contains_iff_mem, bne_iff_ne, ne_eq]
  simp only [or_assoc]

end FvdepAudit.Scan.Yaml.Proof
