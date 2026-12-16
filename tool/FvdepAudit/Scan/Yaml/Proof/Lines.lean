import FvdepAudit.Scan.Yaml.Proof.Lex

/-! Y1's lines + Y2's stream: the shipped line splitter (`linesGo`) against `LinesP` + the document
splitter (`partGo`) against `StreamP`, each `.ok` exactly when its relation holds (the line splitter
given fuel past the text's length); Y3's line helpers (`isBlank`, `indent`, `content`, `skip`,
`checkLine`) against `blank`, `indent`, `skipB`, `Struct` + `Ends`. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

/-! ## Characters → lines (Y1) -/

theorem printable_ne {c : Char} (h : Printable c) : c ≠ '\n' ∧ c ≠ '\r' := by
  have hp := (printable_iff c).mpr h
  constructor
  · rintro rfl
    exact absurd hp (by decide)
  · rintro rfl
    exact absurd hp (by decide)

theorem findIdx_none {p : Char → Bool} :
    ∀ {l : List Char} {i : Nat}, findIdx p l i = none ↔ ∀ c ∈ l, p c = false
  | [], _ => by simp [findIdx]
  | c :: r, i => by
    have ih := @findIdx_none p r (i + 1)
    cases hc : p c with
    | true => simp [findIdx, hc]
    | false => simp [findIdx, hc, ih]

theorem lineFault_none {l : List Char} : lineFault l = none ↔ ∀ c ∈ l, Printable c := by
  constructor
  · intro h c hc
    cases h1 : findIdx (· == '\r') l 0 with
    | some i => simp [lineFault, h1] at h
    | none =>
      cases h2 : findIdx (fun c => !printable c) l 0 with
      | some i => simp [lineFault, h1, h2] at h
      | none => exact (printable_iff c).mp (by simpa using findIdx_none.mp h2 c hc)
  · intro h
    have h1 : findIdx (· == '\r') l 0 = none :=
      findIdx_none.mpr fun c hc => beq_eq_false_iff_ne.mpr (printable_ne (h c hc)).2
    have h2 : findIdx (fun c => !printable c) l 0 = none :=
      findIdx_none.mpr fun c hc => by simp [(printable_iff c).mpr (h c hc)]
    simp [lineFault, h1, h2]

theorem takeLine_none :
    ∀ {cs : List Char} (acc : List Char), '\n' ∉ cs → takeLine cs acc = (cs.reverse ++ acc, none)
  | [], _, _ => rfl
  | c :: cs, acc, h => by
    have h' := h
    simp only [List.mem_cons, not_or] at h'
    simp only [takeLine, beq_iff_eq, Ne.symm h'.1, ↓reduceIte, takeLine_none (c :: acc) h'.2]
    simp

theorem takeLine_some :
    ∀ {l : List Char} (r acc : List Char),
      '\n' ∉ l → takeLine (l ++ '\n' :: r) acc = (l.reverse ++ acc, some r)
  | [], r, acc, _ => by simp [takeLine]
  | c :: l, r, acc, h => by
    have h' := h
    simp only [List.mem_cons, not_or] at h'
    simp only [List.cons_append, takeLine, beq_iff_eq, Ne.symm h'.1, ↓reduceIte,
      takeLine_some r (c :: acc) h'.2]
    simp

theorem takeLine_eq :
    ∀ (cs acc : List Char),
      ('\n' ∉ cs ∧ takeLine cs acc = (cs.reverse ++ acc, none)) ∨
        ∃ l r, cs = l ++ '\n' :: r ∧ '\n' ∉ l ∧ takeLine cs acc = (l.reverse ++ acc, some r)
  | [], acc => .inl ⟨by simp, rfl⟩
  | c :: cs, acc => by
    by_cases hc : c = '\n'
    · subst hc
      exact .inr ⟨[], cs, rfl, by simp, by simp [takeLine]⟩
    · rcases takeLine_eq cs (c :: acc) with ⟨hn, _⟩ | ⟨l, r, rfl, hl, _⟩
      · have hn' : '\n' ∉ c :: cs := by simp [hn, Ne.symm hc]
        exact .inl ⟨hn', takeLine_none acc hn'⟩
      · have hl' : '\n' ∉ c :: l := by simp [hl, Ne.symm hc]
        exact .inr ⟨c :: l, r, rfl, hl', takeLine_some r acc hl'⟩

/-- A line's characters before its line feed: a final carriage return goes with the line end. -/
theorem cr_split (l : List Char) :
    (∃ l', l = l' ++ ['\r'] ∧ (l.reverse.head? == some '\r') = true ∧ l.reverse.tail.reverse = l') ∨
      (l.reverse.head? == some '\r') = false := by
  cases hlr : l.reverse with
  | nil => exact .inr rfl
  | cons x t =>
    have hl : l = t.reverse ++ [x] := by simpa using congrArg List.reverse hlr
    by_cases hx : x = '\r'
    · subst hx
      exact .inl ⟨t.reverse, hl, by simp, by simp⟩
    · exact .inr (by simp [hx])

theorem cr_free {l : List Char} (hp : ∀ c ∈ l, Printable c) :
    (l.reverse.head? == some '\r') = false := by
  rcases cr_split l with ⟨l', rfl, -, -⟩ | h
  · exact absurd rfl (printable_ne (hp '\r' (by simp))).2
  · exact h

theorem linesGo_sound :
    ∀ {f k : Nat} {cs : List Char} {acc out : List Line},
      linesGo f k cs acc = .ok out → ∃ ls, LinesP k cs ls ∧ out = acc.reverse ++ ls
  | 0, _, _, _, _, h => by simp [linesGo] at h
  | _ + 1, _, [], acc, out, h => by
    simp only [linesGo, Except.ok.injEq] at h
    subst h
    exact ⟨[], .nil, by simp⟩
  | f + 1, k, c :: cs, acc, out, h => by
    rcases takeLine_eq (c :: cs) [] with ⟨_, he⟩ | ⟨l, r, hcs, _, he⟩
    · simp only [linesGo, he, List.append_nil, List.reverse_reverse] at h
      cases hf : lineFault (c :: cs) with
      | some x =>
        obtain ⟨col, cause⟩ := x
        simp [hf] at h
      | none =>
        simp only [hf, Except.ok.injEq] at h
        subst h
        exact ⟨[⟨k, c :: cs, false⟩], .last (by simp) (lineFault_none.mp hf), by simp⟩
    · simp only [linesGo, he, List.append_nil] at h
      rcases cr_split l with ⟨l', rfl, h1, h2⟩ | h1
      · simp only [h1, ↓reduceIte, h2] at h
        cases hf : lineFault l' with
        | some x =>
          obtain ⟨col, cause⟩ := x
          simp [hf] at h
        | none =>
          simp only [hf] at h
          obtain ⟨ls, hls, rfl⟩ := linesGo_sound h
          refine ⟨⟨k, l', true⟩ :: ls, ?_, by simp⟩
          rw [hcs, List.append_assoc]
          exact .crlf (lineFault_none.mp hf) hls
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.reverse_reverse] at h
        cases hf : lineFault l with
        | some x =>
          obtain ⟨col, cause⟩ := x
          simp [hf] at h
        | none =>
          simp only [hf] at h
          obtain ⟨ls, hls, rfl⟩ := linesGo_sound h
          refine ⟨⟨k, l, true⟩ :: ls, ?_, by simp⟩
          rw [hcs]
          exact .lf (lineFault_none.mp hf) hls

theorem linesGo_complete {k : Nat} {cs : List Char} {ls : List Line} (h : LinesP k cs ls) :
    ∀ {f : Nat} (acc : List Line),
      cs.length + 1 ≤ f → linesGo f k cs acc = .ok (acc.reverse ++ ls) := by
  induction h with
  | nil =>
    intro f acc hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [linesGo]
  | @last k l hne hp =>
    intro f acc hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hn : '\n' ∉ c :: t := fun hm => (printable_ne (hp _ hm)).1 rfl
    simp only [linesGo, takeLine_none [] hn, List.append_nil, List.reverse_reverse,
      lineFault_none.mpr hp]
    simp
  | @lf k l rest ls hp _ ih =>
    intro f acc hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hn : '\n' ∉ l := fun hm => (printable_ne (hp _ hm)).1 rfl
    have he := takeLine_some rest [] hn
    obtain ⟨c, t, hct⟩ : ∃ c t, l ++ '\n' :: rest = c :: t := by cases l <;> simp
    rw [hct] at he ⊢
    simp only [linesGo, he, List.append_nil, cr_free hp, Bool.false_eq_true, ↓reduceIte,
      List.reverse_reverse, lineFault_none.mpr hp]
    rw [ih _
        (by
          simp at hf; omega)]
    simp
  | @crlf k l rest ls hp _ ih =>
    intro f acc hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hn : '\n' ∉ l ++ ['\r'] := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact (printable_ne (hp _ hm)).1 rfl
      · simp at hm
    have he := takeLine_some rest [] hn
    have hrev : (l ++ ['\r']).reverse ++ [] = '\r' :: l.reverse := by simp
    rw [hrev, List.append_assoc, List.singleton_append] at he
    obtain ⟨c, t, hct⟩ : ∃ c t, l ++ '\r' :: '\n' :: rest = c :: t := by cases l <;> simp
    rw [hct] at he ⊢
    simp only [linesGo, he, List.head?_cons, beq_self_eq_true, ↓reduceIte, List.tail_cons,
      List.reverse_reverse, lineFault_none.mpr hp]
    rw [ih _
        (by
          simp at hf; omega)]
    simp

/-! ## The stream (Y2) -/

theorem isBlank_blank (l : Line) : isBlank l = blank l := rfl

theorem isMarker_iff (l : Line) : isMarker l = true ↔ Marker l := by simp [isMarker, Marker]

theorem badMarker_none_iff (l : Line) : badMarker l = none ↔ ¬BadMarker l := by
  constructor
  · intro h hB
    rcases hB with ⟨c, r, hc, hc'⟩ | hc | ⟨c, r, hc, hc'⟩
    · rcases hc' with rfl | rfl <;> simp [badMarker, hc] at h
    · simp [badMarker, hc] at h
    · rcases hc' with rfl | rfl <;> simp [badMarker, hc] at h
  · intro hB
    obtain ⟨num, cs, brk⟩ := l
    rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, r⟩⟩⟩⟩
    · simp [badMarker]
    · simp [badMarker]
    · simp [badMarker]
    · simp only [badMarker]
      split
      · rename_i h1
        simp at h1
      · split
        · rename_i h2
          simp at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          exact (hB (Or.inr (Or.inl rfl))).elim
        · rfl
    · simp only [badMarker]
      split
      · rename_i h1
        simp at h1
        obtain ⟨⟨rfl, rfl, rfl⟩, he⟩ := h1
        exact (hB (Or.inl ⟨e, r, rfl, he⟩)).elim
      · split
        · rename_i h2
          simp at h2
          obtain ⟨⟨rfl, rfl, rfl⟩, he⟩ := h2
          exact (hB (Or.inr (Or.inr ⟨e, r, rfl, he⟩))).elim
        · rfl

theorem noMarker_cons {l : Line} {ls : List Line} :
    NoMarker (l :: ls) ↔ (¬Marker l ∧ ¬BadMarker l) ∧ NoMarker ls := by
  simp only [NoMarker, List.forall_mem_cons]

theorem noMarker_append {a b : List Line} : NoMarker (a ++ b) ↔ NoMarker a ∧ NoMarker b := by
  simp only [NoMarker, List.forall_mem_append]

theorem noMarker_reverse {a : List Line} : NoMarker a.reverse ↔ NoMarker a := by
  simp only [NoMarker, List.mem_reverse]

theorem blank_noMarker {l : Line} (h : blank l = true) : ¬Marker l ∧ ¬BadMarker l := by
  simp only [blank, List.all_eq_true] at h
  constructor
  · intro hm
    unfold Marker at hm
    have := h '-' (by simp [hm])
    simp at this
  · rintro (⟨c, r, hc, -⟩ | hc | ⟨c, r, hc, -⟩)
    · have := h '-' (by simp [hc])
      simp at this
    · have := h '.' (by simp [hc])
      simp at this
    · have := h '.' (by simp [hc])
      simp at this

theorem noMarker_blank {b : List Line} (h : ∀ l ∈ b, blank l = true) : NoMarker b := fun l hl =>
  blank_noMarker (h l hl)

theorem plain_line {l : Line} (hm : isMarker l = false) (hb : badMarker l = none) :
    ¬Marker l ∧ ¬BadMarker l :=
  ⟨fun h => by simp [(isMarker_iff l).mpr h] at hm, (badMarker_none_iff l).mp hb⟩

theorem partGo_line {l : Line} {ls cur : List Line} {lead : Bool} {docs : List (List Line)}
    (h : ¬Marker l ∧ ¬BadMarker l) :
    partGo (l :: ls) lead cur docs = partGo ls (lead || !isBlank l) (l :: cur) docs := by
  have h1 : isMarker l = false := by
    cases hm : isMarker l
    · rfl
    · exact absurd ((isMarker_iff l).mp hm) h.1
  simp only [partGo, h1, Bool.false_eq_true, ↓reduceIte, (badMarker_none_iff l).mpr h.2]

theorem partGo_append {rest : List Line} :
    ∀ {pre cur : List Line} {lead : Bool} {docs : List (List Line)},
      NoMarker pre →
        partGo (pre ++ rest) lead cur docs =
          partGo rest (lead || pre.any fun l => !isBlank l) (pre.reverse ++ cur) docs
  | [], _, _, _, _ => by simp
  | l :: pre, cur, lead, docs, h => by
    rw [noMarker_cons] at h
    rw [List.cons_append, partGo_line h.1, partGo_append h.2]
    simp [Bool.or_assoc]

theorem partGo_all {pre cur : List Line} {lead : Bool} {docs : List (List Line)}
    (h : NoMarker pre) :
    partGo pre lead cur docs = .ok ((pre.reverse ++ cur).reverse :: docs).reverse := by
  have := partGo_append (rest := []) (cur := cur) (lead := lead) (docs := docs) h
  rw [List.append_nil] at this
  rw [this]
  simp only [partGo]

theorem any_blank {b : List Line} (h : ∀ l ∈ b, blank l = true) :
    (b.any fun l => !isBlank l) = false :=
  List.any_eq_false.mpr fun l hl => by simp [isBlank_blank, h l hl]

theorem partGo_two :
    ∀ {ls cur d1 : List Line} {out : List (List Line)},
      partGo ls true cur [d1] = .ok out → NoMarker ls ∧ out = [d1, cur.reverse ++ ls]
  | [], cur, d1, out, h => by
    simp only [partGo, Except.ok.injEq] at h
    subst h
    exact ⟨by simp [NoMarker], by simp⟩
  | l :: ls, cur, d1, out, h => by
    cases hm : isMarker l
    · cases hb : badMarker l with
      | some x =>
        obtain ⟨col, cause⟩ := x
        simp [partGo, hm, hb] at h
      | none =>
        simp [partGo, hm, hb] at h
        obtain ⟨h1, rfl⟩ := partGo_two h
        exact ⟨noMarker_cons.mpr ⟨plain_line hm hb, h1⟩, by simp⟩
    · simp [partGo, hm] at h

theorem partGo_one :
    ∀ {ls cur : List Line} {out : List (List Line)},
      partGo ls true cur [] = .ok out →
        (NoMarker ls ∧ out = [cur.reverse ++ ls]) ∨
          ∃ d1 m d2,
            ls = d1 ++ m :: d2 ∧
              NoMarker d1 ∧ Marker m ∧ NoMarker d2 ∧ out = [cur.reverse ++ d1, d2]
  | [], cur, out, h => by
    simp only [partGo, Except.ok.injEq] at h
    subst h
    exact .inl ⟨by simp [NoMarker], by simp⟩
  | l :: ls, cur, out, h => by
    cases hm : isMarker l
    · cases hb : badMarker l with
      | some x =>
        obtain ⟨col, cause⟩ := x
        simp [partGo, hm, hb] at h
      | none =>
        simp [partGo, hm, hb] at h
        have hl := plain_line hm hb
        rcases partGo_one h with ⟨h1, rfl⟩ | ⟨d1, m, d2, rfl, h1, h2, h3, rfl⟩
        · exact .inl ⟨noMarker_cons.mpr ⟨hl, h1⟩, by simp⟩
        · exact .inr ⟨l :: d1, m, d2, rfl, noMarker_cons.mpr ⟨hl, h1⟩, h2, h3, by simp⟩
    · simp [partGo, hm] at h
      obtain ⟨h1, rfl⟩ := partGo_two h
      exact .inr ⟨[], l, ls, rfl, by simp [NoMarker], (isMarker_iff l).mp hm, h1, by simp⟩

theorem partGo_zero :
    ∀ {ls cur : List Line} {out : List (List Line)},
      (∀ l ∈ cur, blank l = true) →
        NoMarker cur → partGo ls false cur [] = .ok out → StreamP (cur.reverse ++ ls) out
  | [], cur, out, _, hn, h => by
    simp only [partGo, Except.ok.injEq] at h
    subst h
    simpa using StreamP.one (noMarker_reverse.mpr hn)
  | l :: ls, cur, out, hc, hn, h => by
    cases hm : isMarker l
    · cases hb : badMarker l with
      | some x =>
        obtain ⟨col, cause⟩ := x
        simp [partGo, hm, hb] at h
      | none =>
        have hl := plain_line hm hb
        cases hbl : isBlank l
        · simp [partGo, hm, hb, hbl] at h
          have hd := noMarker_reverse.mpr hn
          rcases partGo_one h with ⟨h1, rfl⟩ | ⟨d1, m, d2, rfl, h1, h2, h3, rfl⟩
          · have := StreamP.one (noMarker_append.mpr ⟨hd, noMarker_cons.mpr ⟨hl, h1⟩⟩)
            simpa using this
          · have :=
              StreamP.two (noMarker_append.mpr ⟨hd, noMarker_cons.mpr ⟨hl, h1⟩⟩) ⟨l, by simp, hbl⟩
                h2 h3
            simpa using this
        · simp [partGo, hm, hb, hbl] at h
          have := partGo_zero (List.forall_mem_cons.mpr ⟨hbl, hc⟩) (noMarker_cons.mpr ⟨hl, hn⟩) h
          simpa using this
    · simp [partGo, hm] at h
      rcases partGo_one h with ⟨h1, rfl⟩ | ⟨d1, m, d2, rfl, h1, h2, h3, rfl⟩
      · exact .lead (by simpa using hc) ((isMarker_iff l).mp hm) h1
      · exact .leadTwo (by simpa using hc) ((isMarker_iff l).mp hm) h1 h2 h3

theorem partGo_sound {ls : List Line} {out : List (List Line)}
    (h : partGo ls false [] [] = .ok out) : StreamP ls out := by
  simpa using partGo_zero (cur := []) (by simp) (by simp [NoMarker]) h

theorem partGo_complete {ls : List Line} {dls : List (List Line)} (h : StreamP ls dls) :
    partGo ls false [] [] = .ok dls := by
  cases h with
  | one hd => simp [partGo_all hd]
  | @lead b d m hb hm hd =>
    rw [partGo_append (noMarker_blank hb), any_blank hb]
    simp only [Bool.or_false, List.append_nil, partGo, (isMarker_iff m).mpr hm, ↓reduceIte,
      Bool.false_eq_true]
    simp [partGo_all hd]
  | @two d1 d2 m h1 h2 hm
    h3 =>
    have ha : (d1.any fun l => !isBlank l) = true := by
      obtain ⟨l, hl, hb⟩ := h2
      exact List.any_eq_true.mpr ⟨l, hl, by simp [isBlank_blank, hb]⟩
    rw [partGo_append h1, ha]
    simp only [Bool.false_or, List.append_nil, partGo, (isMarker_iff m).mpr hm, ↓reduceIte,
      List.isEmpty_nil]
    simp [partGo_all h3]
  | @leadTwo b d1 d2 m m' hb hm h1 hm'
    h2 =>
    rw [partGo_append (noMarker_blank hb), any_blank hb]
    simp only [Bool.or_false, List.append_nil, partGo, (isMarker_iff m).mpr hm, ↓reduceIte,
      Bool.false_eq_true]
    rw [partGo_append h1]
    simp only [Bool.true_or, partGo, (isMarker_iff m').mpr hm', ↓reduceIte, List.isEmpty_nil]
    simp [partGo_all h2]

/-! ## A document's lines (Y3) -/

theorem skip_eq : ∀ ls : List Line, skip ls = skipB ls
  | [] => rfl
  | l :: ls => by simp only [skip, skipB, List.dropWhile_cons, isBlank_blank, skip_eq ls]

theorem skipB_cons :
    ∀ {ls ls' : List Line} {l : Line},
      skipB ls = l :: ls' → blank l = false ∧ ls'.length < ls.length
  | [], _, _, h => by simp [skipB] at h
  | x :: xs, ls', l, h => by
    cases hx : blank x
    · simp [skipB, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hx, by simp⟩
    · have h' : skipB xs = l :: ls' := by simpa [skipB, hx] using h
      have := skipB_cons h'
      exact
        ⟨this.1, by
          simp; omega⟩

theorem ends_nil {n : Nat} {ls : List Line} (h : skipB ls = []) : Ends n ls := by simp [Ends, h]

theorem ends_cons {n : Nat} {ls ls' : List Line} {l : Line} (h : skipB ls = l :: ls') :
    Ends n ls ↔ indent l < n := by simp [Ends, h]

theorem spaces_eq : ∀ (cs : List Char) (n : Nat), spaces cs n = n + (cs.takeWhile (· == ' ')).length
  | [], n => by simp [spaces]
  | c :: cs, n => by
    have ih := spaces_eq cs (n + 1)
    by_cases hc : c = ' '
    · subst hc
      simp only [spaces, beq_self_eq_true, ↓reduceIte, ih, List.takeWhile_cons, List.length_cons]
      omega
    · simp [spaces, hc]

theorem indent_eq (l : Line) : FvdepCore.Scan.Yaml.indent l = indent l := by
  simp [FvdepCore.Scan.Yaml.indent, indent, spaces_eq]

theorem dropSpaces_eq : ∀ cs : List Char, dropSpaces cs = cs.dropWhile (· == ' ')
  | [] => rfl
  | c :: cs => by
    by_cases hc : c = ' '
    · subst hc
      simp only [dropSpaces, beq_self_eq_true, ↓reduceIte, List.dropWhile_cons, dropSpaces_eq cs]
    · simp [dropSpaces, hc]

theorem takeWhile_space (cs : List Char) :
    cs.takeWhile (· == ' ') = List.replicate (cs.takeWhile (· == ' ')).length ' ' :=
  List.eq_replicate_iff.mpr
    ⟨rfl, fun b hb => by
      have := List.all_eq_true.mp (List.all_takeWhile (p := (· == ' ')) (l := cs)) b hb
      simpa using this⟩

theorem chars_eq (l : Line) : l.chars = List.replicate (indent l) ' ' ++ content l := by
  rw [content, dropSpaces_eq, indent, ← takeWhile_space, List.takeWhile_append_dropWhile]

theorem dropWhile_head : ∀ {cs r : List Char} {c : Char}, cs.dropWhile (· == ' ') = c :: r → c ≠ ' '
  | [], _, _, h => by simp at h
  | x :: xs, r, c, h => by
    by_cases hx : x = ' '
    · subst hx
      exact dropWhile_head (cs := xs) (by simpa using h)
    · simp only [List.dropWhile_cons, beq_iff_eq, hx, ↓reduceIte, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hx

theorem content_head {l : Line} {c : Char} {r : List Char} (h : content l = c :: r) : c ≠ ' ' :=
  dropWhile_head (cs := l.chars)
    (by
      rw [← dropSpaces_eq]; exact h)

theorem blank_false {l : Line} : blank l = false ↔ content l ≠ [] := by
  constructor
  · intro hb hc
    rw [blank, List.all_eq_false] at hb
    obtain ⟨x, hx, hne⟩ := hb
    rw [chars_eq l, hc, List.append_nil] at hx
    exact hne (by simp [List.eq_of_mem_replicate hx])
  · intro hc
    obtain ⟨c, r, hcr⟩ := List.exists_cons_of_ne_nil hc
    rw [blank, List.all_eq_false]
    refine ⟨c, ?_, by simpa using content_head hcr⟩
    rw [chars_eq l, hcr]
    simp

theorem rep_split {n : Nat} {c : Char} {r : List Char} (hc : c ≠ ' ') :
    (List.replicate n ' ' ++ c :: r).takeWhile (· == ' ') = List.replicate n ' ' ∧
      (List.replicate n ' ' ++ c :: r).dropWhile (· == ' ') = c :: r := by
  induction n with
  | zero => simp [hc]
  | succ n ih => simp [List.replicate_succ, ih]

theorem checkLine_ok {l : Line} {c : Char} {r : List Char} (h : content l = c :: r) :
    checkLine l = .ok () ↔
      c ≠ '\t' ∧ c ≠ '#' ∧ l.chars.getLast? ≠ some ' ' ∧ l.chars.getLast? ≠ some '\t' := by
  simp only [checkLine, h]
  by_cases h1 : c = '\t'
  · simp [h1]
  · by_cases h2 : l.chars.getLast? = some ' '
    · simp [h1, h2]
    · by_cases h3 : l.chars.getLast? = some '\t'
      · simp [h1, h3]
      · by_cases h4 : c = '#'
        · simp [h2, h3, h4]
        · simp [h1, h2, h3, h4]

/-- Y3's structural line = the reader's checks on a line that is not blank. -/
theorem struct_iff {l : Line} {n : Nat} {st : List Char} :
    Struct l n st ↔
      blank l = false ∧
        checkLine l = .ok () ∧ FvdepCore.Scan.Yaml.indent l = n ∧ content l = st := by
  rw [indent_eq]
  constructor
  · rintro ⟨hl, ⟨c, r, rfl, h1, h2, h3⟩, h4, h5⟩
    have hs := rep_split (n := n) (r := r) h1
    have hi : indent l = n := by rw [indent, hl, hs.1, List.length_replicate]
    have hcn : content l = c :: r := by rw [content, dropSpaces_eq, hl, hs.2]
    exact ⟨blank_false.mpr (by simp [hcn]), (checkLine_ok hcn).mpr ⟨h2, h3, h4, h5⟩, hi, hcn⟩
  · rintro ⟨hb, hk, rfl, rfl⟩
    obtain ⟨c, r, hcr⟩ := List.exists_cons_of_ne_nil (blank_false.mp hb)
    obtain ⟨h2, h3, h4, h5⟩ := (checkLine_ok hcr).mp hk
    exact ⟨chars_eq l, ⟨c, r, hcr, content_head hcr, h2, h3⟩, h4, h5⟩

end FvdepAudit.Scan.Yaml.Proof
