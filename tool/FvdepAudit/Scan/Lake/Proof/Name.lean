import FvdepAudit.Scan.Lake.Spec

/-! V3's names: the shipped state machine (`FvdepCore.Scan.Lake.nameGo`) reads exactly the
spec's grammar (`NamesS`: spellings joined by `.`), returning its components. -/

namespace FvdepAudit.Scan.Lake.Proof

open FvdepCore.Scan.Lake FvdepAudit.Scan.Lake.Spec

/-! ## Characters -/

theorem idStart_iff (c : Char) : idStart c = true ↔ IdStartS c := by
  simp [idStart, IdStartS, or_assoc]

theorem idRest_iff (c : Char) : idRest c = true ↔ IdRestS c := by
  simp [idRest, IdRestS, idStart_iff, or_assoc]

theorem isCc_iff (c : Char) : isCc c = true ↔ CcS c := by simp [isCc, CcS]

theorem idStart_ne_open {c : Char} (h : IdStartS c) : c ≠ '«' := by
  rintro rfl
  simp only [IdStartS] at h
  revert h
  decide

theorem idRest_ne_dot {c : Char} (h : IdRestS c) : c ≠ '.' := by
  rintro rfl
  simp only [IdRestS, IdStartS] at h
  revert h
  decide

/-! ## Runs -/

theorem ident_run (tail : List Char) (acc : List String) :
    ∀ (run cur : List Char),
      (∀ d ∈ run, IdRestS d) →
        nameGo .ident (run ++ tail) cur acc = nameGo .ident tail (run.reverse ++ cur) acc
  | [], _, _ => by simp
  | d :: run, cur, h => by
    have hd := h d List.mem_cons_self
    have ih := ident_run tail acc run (d :: cur) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 : (d == '.') = false := by simpa using idRest_ne_dot hd
    have h2 : idRest d = true := (idRest_iff d).mpr hd
    simp only [List.cons_append, nameGo, h1, h2, Bool.false_eq_true, ↓reduceIte, ih,
      List.reverse_cons, List.append_assoc, List.nil_append]

theorem quoted_run (tail : List Char) (acc : List String) :
    ∀ (inner cur : List Char),
      (∀ d ∈ inner, d ≠ '»' ∧ ¬CcS d) →
        nameGo .quoted (inner ++ tail) cur acc = nameGo .quoted tail (inner.reverse ++ cur) acc
  | [], _, _ => by simp
  | d :: inner, cur, h => by
    have hd := h d List.mem_cons_self
    have ih := quoted_run tail acc inner (d :: cur) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 : (d == '»') = false := by simpa using hd.1
    have h2 : isCc d = false := by
      cases hc : isCc d
      · rfl
      · exact absurd ((isCc_iff d).mp hc) hd.2
    simp only [List.cons_append, nameGo, h1, h2, Bool.false_eq_true, ↓reduceIte, ih,
      List.reverse_cons, List.append_assoc, List.nil_append]

/-! ## Completeness -/

/-- A spelling, then the end. -/
theorem spell_end {sp : List Char} {x : String} (h : SpellS sp x) (acc : List String) :
    nameGo .start sp [] acc = some (x :: acc).reverse := by
  cases h with
  | @ident c cs hc
    hcs =>
    have h1 : (c == '«') = false := by simpa using idStart_ne_open hc
    have h2 : idStart c = true := (idStart_iff c).mpr hc
    have hr := ident_run [] acc cs [c] hcs
    simp only [List.append_nil] at hr
    simp only [nameGo, h1, h2, Bool.false_eq_true, ↓reduceIte, hr, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.reverse_reverse,
      List.singleton_append]
  | @quoted cs hne hcs =>
    have hr := quoted_run ['»'] acc cs [] hcs
    have he : cs.reverse.isEmpty = false := by simpa using hne
    simp only [List.cons_append, nameGo, beq_self_eq_true, ↓reduceIte, hr, List.append_nil, he,
      Bool.false_eq_true, List.reverse_reverse]

/-- A spelling, then `.` + the rest. -/
theorem spell_dot {sp : List Char} {x : String} (h : SpellS sp x) (rest : List Char)
    (acc : List String) :
    nameGo .start (sp ++ '.' :: rest) [] acc = nameGo .start rest [] (x :: acc) := by
  cases h with
  | @ident c cs hc
    hcs =>
    have h1 : (c == '«') = false := by simpa using idStart_ne_open hc
    have h2 : idStart c = true := (idStart_iff c).mpr hc
    have hr := ident_run ('.' :: rest) acc cs [c] hcs
    simp only [List.cons_append, nameGo, h1, h2, Bool.false_eq_true, ↓reduceIte, hr,
      beq_self_eq_true, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.reverse_reverse]
  | @quoted cs hne hcs =>
    have hr := quoted_run ('»' :: '.' :: rest) acc cs [] hcs
    have he : cs.reverse.isEmpty = false := by simpa using hne
    have hl : ('«' :: cs ++ ['»']) ++ '.' :: rest = '«' :: (cs ++ '»' :: '.' :: rest) := by simp
    rw [hl]
    simp only [nameGo, beq_self_eq_true, ↓reduceIte, hr, List.append_nil, he, Bool.false_eq_true,
      List.reverse_reverse]

theorem names_go {cs : List Char} {xs : List String} (h : NamesS cs xs) :
    ∀ acc : List String, nameGo .start cs [] acc = some (acc.reverse ++ xs) := by
  induction h with
  | one hs =>
    intro acc
    rw [spell_end hs]
    simp
  | cons hs _ ih =>
    intro acc
    rw [spell_dot hs, ih]
    simp

/-! ## Soundness -/

theorem ident_sound :
    ∀ (r cur : List Char) (acc ys : List String),
      nameGo .ident r cur acc = some ys →
        ∃ run tail,
          r = run ++ tail ∧
            (∀ d ∈ run, IdRestS d) ∧
            (tail = [] ∧ ys = (String.ofList (cur.reverse ++ run) :: acc).reverse ∨
              ∃ rest,
                tail = '.' :: rest ∧
                  nameGo .start rest [] (String.ofList (cur.reverse ++ run) :: acc) = some ys)
  | [], cur, acc, ys, h => by
    simp only [nameGo, Option.some.injEq] at h
    exact ⟨[], [], rfl, by simp, Or.inl ⟨rfl, by simp [h]⟩⟩
  | c :: r, cur, acc, ys, h => by
    simp only [nameGo] at h
    by_cases h1 : (c == '.') = true
    · simp only [h1, ↓reduceIte] at h
      have hc : c = '.' := by simpa using h1
      subst hc
      exact ⟨[], '.' :: r, rfl, by simp, Or.inr ⟨r, rfl, by simpa using h⟩⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : idRest c = true
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨run, tail, hr, hrun, hend⟩ := ident_sound r (c :: cur) acc ys h
        refine ⟨c :: run, tail, by simp [hr], ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact (idRest_iff d).mp h2
          · exact hrun d hd
        · simpa [List.reverse_cons, List.append_assoc] using hend
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

theorem quoted_sound :
    ∀ (r cur : List Char) (acc ys : List String),
      nameGo .quoted r cur acc = some ys →
        ∃ inner tail,
          r = inner ++ '»' :: tail ∧
            (∀ d ∈ inner, d ≠ '»' ∧ ¬CcS d) ∧
            cur.reverse ++ inner ≠ [] ∧
            nameGo .closed tail [] (String.ofList (cur.reverse ++ inner) :: acc) = some ys
  | [], _, _, _, h => by simp [nameGo] at h
  | c :: r, cur, acc, ys, h => by
    simp only [nameGo] at h
    by_cases h1 : (c == '»') = true
    · simp only [h1, ↓reduceIte] at h
      have hc : c = '»' := by simpa using h1
      subst hc
      by_cases he : cur.isEmpty = true
      · simp only [he, ↓reduceIte, reduceCtorEq] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨[], r, rfl, by simp, ?_, ?_⟩
        · simpa using he
        · simpa using h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : isCc c = true
      · simp only [h2, ↓reduceIte, reduceCtorEq] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨inner, tail, hr, hin, hne, hend⟩ := quoted_sound r (c :: cur) acc ys h
        refine ⟨c :: inner, tail, by simp [hr], ?_, by simp, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨by simpa using h1, fun hcc => h2 ((isCc_iff d).mpr hcc)⟩
          · exact hin d hd
        · simpa [List.reverse_cons, List.append_assoc] using hend

theorem closed_sound (tail : List Char) (acc ys : List String)
    (h : nameGo .closed tail [] acc = some ys) :
    tail = [] ∧ ys = acc.reverse ∨
      ∃ rest, tail = '.' :: rest ∧ nameGo .start rest [] acc = some ys := by
  match tail, h with
  | [], h =>
    simp only [nameGo, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | c :: r, h =>
    simp only [nameGo] at h
    by_cases h1 : (c == '.') = true
    · simp only [h1, ↓reduceIte] at h
      have hc : c = '.' := by simpa using h1
      subst hc
      exact Or.inr ⟨r, rfl, h⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

theorem start_sound :
    ∀ (n : Nat) (cs : List Char),
      cs.length ≤ n →
        ∀ (acc ys : List String),
          nameGo .start cs [] acc = some ys → ∃ xs, ys = acc.reverse ++ xs ∧ NamesS cs xs
  | 0, [], _, _, _, h => by simp [nameGo] at h
  | n + 1, [], _, _, _, h => by simp [nameGo] at h
  | 0, _ :: _, hl, _, _, _ => by simp at hl
  | n + 1, c :: r, hl, acc, ys, h => by
    simp only [nameGo] at h
    by_cases h1 : (c == '«') = true
    · simp only [h1, ↓reduceIte] at h
      have hc : c = '«' := by simpa using h1
      subst hc
      obtain ⟨inner, tail, rfl, hin, hne, hend⟩ := quoted_sound r [] acc ys h
      simp only [List.reverse_nil, List.nil_append] at hne hend
      have hsp : SpellS ('«' :: inner ++ ['»']) (String.ofList inner) := .quoted hne hin
      rcases closed_sound tail _ ys hend with ⟨rfl, rfl⟩ | ⟨rest, rfl, hrest⟩
      · exact ⟨[String.ofList inner], by simp, by simpa using NamesS.one hsp⟩
      · have hlen : rest.length ≤ n := by
          simp at hl; omega
        obtain ⟨xs, rfl, hxs⟩ := start_sound n rest hlen _ ys hrest
        refine ⟨String.ofList inner :: xs, by simp, ?_⟩
        have := NamesS.cons hsp hxs
        simpa [List.append_assoc] using this
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : idStart c = true
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨run, tail, rfl, hrun, hend⟩ := ident_sound r [c] acc ys h
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hend
        have hsp : SpellS (c :: run) (String.ofList (c :: run)) :=
          .ident ((idStart_iff c).mp h2) hrun
        rcases hend with ⟨rfl, rfl⟩ | ⟨rest, rfl, hrest⟩
        · exact ⟨[String.ofList (c :: run)], by simp, by simpa using NamesS.one hsp⟩
        · have hlen : rest.length ≤ n := by
            simp at hl; omega
          obtain ⟨xs, rfl, hxs⟩ := start_sound n rest hlen _ ys hrest
          refine ⟨String.ofList (c :: run) :: xs, by simp, ?_⟩
          have := NamesS.cons hsp hxs
          simpa using this
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- V3: `name` returns a text's components exactly when the spec's grammar derives them. -/
theorem name_iff (s : String) (xs : List String) : name s = some xs ↔ NameS s xs := by
  unfold name NameS
  constructor
  · intro h
    obtain ⟨xs', hx, hxs⟩ := start_sound _ s.toList (Nat.le_refl _) [] xs h
    simp only [List.reverse_nil, List.nil_append] at hx
    exact hx ▸ hxs
  · intro h
    simpa using names_go h []

end FvdepAudit.Scan.Lake.Proof
