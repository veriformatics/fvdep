import FvdepProofs.Semver.Parse.V1_1_0
import Steps.Semver.Parse.OnePass

/-! The program takes the text apart from left to right. Each part of the proof says two things
about one loop: what it has read is a part of the version's text, and it reads every such part
back. -/

namespace StepsProof.Semver.Parse.OnePass

open Fvdep.Semver.Parse.V1_1_0 (IsVersion dotted identText isIdent isWord part)
open Fvdep.Semver.Version.V1_0_0 (Ident Version)
open FvdepProofs.Semver.Parse.V1_0_0 (decimal_facts decimal_of_canonical)
open FvdepProofs.Semver.Parse.V1_1_0 (digits_all digits_eq dotted_eq number_digits)
open Steps.Semver.Parse.OnePass (build digits ident number pre)

/-- A letter, a digit or a hyphen. -/
def letter (c : Char) : Bool := c.isAlphanum || c = '-'

theorem isWord_iff (word : List Char) :
    isWord word = true ↔ word ≠ [] ∧ word.all letter = true := by
  simp only [isWord, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

theorem letter_ne {c : Char} (h : letter c = true) : c ≠ '.' ∧ c ≠ '+' :=
  ⟨fun e => absurd (e ▸ h) (by decide), fun e => absurd (e ▸ h) (by decide)⟩

theorem dotted_cons (word : List Char) {words : List (List Char)} (some : words ≠ []) :
    dotted (word :: words) = word ++ '.' :: dotted words := by
  cases words with
  | nil => exact absurd rfl some
  | cons next words => simp only [dotted_eq, Fvdep.Semver.Parse.V1_0_0.joinDot]

theorem dotted_one (word : List Char) : dotted [word] = word := by
  rw [dotted_eq, Fvdep.Semver.Parse.V1_0_0.joinDot]

/-! ## Numbers -/

theorem digits_read (text : List Char) :
    ∀ n,
      ∃ ds,
        ds.all Char.isDigit = true ∧
          text = ds ++ (digits n text).2 ∧ (digits n text).1 = Nat.ofDigitChars 10 ds n := by
  induction text with
  | nil => exact fun n => ⟨[], rfl, rfl, rfl⟩
  | cons c text ih =>
    intro n
    rw [digits]
    split
    · rename_i digit
      obtain ⟨ds, all, text_eq, value⟩ := ih (10 * n + (c.toNat - 48))
      refine
        ⟨c :: ds, by
          rw [List.all_cons, digit, all]; rfl, ?_, ?_⟩
      · rw [List.cons_append, ← text_eq]
      · rw [value, Nat.ofDigitChars_cons]
        rfl
    · exact ⟨[], rfl, rfl, rfl⟩

theorem digits_back {rest : List Char} (stop : ∀ c more, rest = c :: more → c.isDigit = false) :
    ∀ (ds : List Char) (n : Nat),
      ds.all Char.isDigit = true → digits n (ds ++ rest) = (Nat.ofDigitChars 10 ds n, rest)
  | [], n, _ => by
    cases rest with
    | nil => rfl
    | cons c more =>
      rw [List.nil_append, digits, stop c more rfl]
      rfl
  | c :: ds, n, all => by
    rw [List.all_cons, Bool.and_eq_true] at all
    rw [List.cons_append, digits, ite_eq_left all.1, digits_back stop ds _ all.2,
      Nat.ofDigitChars_cons]
    rfl

theorem number_read {text rest : List Char} {n : Nat} (h : number text = some (n, rest)) :
    text = Nat.toDigits 10 n ++ rest := by
  unfold number at h
  split at h
  · cases h
  · cases h
    rfl
  · rename_i c text zero
    split at h
    · rename_i digit
      obtain ⟨ds, all, text_eq, value⟩ := digits_read text (c.toNat - 48)
      have e := Option.some.inj h
      rw [e] at text_eq value
      have number_eq : n = (c :: ds).foldl FvdepProofs.Semver.Parse.V1_0_0.step 0 := by
        rw [show n = Nat.ofDigitChars 10 ds (c.toNat - 48) from value, Nat.ofDigitChars_eq_foldl]
        simp only [List.foldl_cons, FvdepProofs.Semver.Parse.V1_0_0.step, Nat.mul_zero,
          Nat.zero_add]
        rfl
      have canonical :=
        decimal_of_canonical (cs := c :: ds) (by simp)
          (List.all_eq_true.mp
            (by
              rw [List.all_cons, digit, all]; rfl))
          (fun bad => zero (Option.some.inj bad.1))
      rw [digits_eq, number_eq, canonical, text_eq]
      rfl
    · cases h

theorem number_back {rest : List Char} (stop : ∀ c more, rest = c :: more → c.isDigit = false)
    (n : Nat) : number (Nat.toDigits 10 n ++ rest) = some (n, rest) := by
  obtain ⟨ne, -, -, first⟩ := decimal_facts n
  have all := digits_all n
  have value := number_digits n
  rw [digits_eq] at all value ⊢
  cases e : Fvdep.Semver.Parse.V1_0_0.decimal n with
  | nil => exact absurd e ne
  | cons c ds =>
    rw [e] at all value first
    rw [List.all_cons, Bool.and_eq_true] at all
    by_cases zero : n = 0
    · subst zero
      have : Fvdep.Semver.Parse.V1_0_0.decimal 0 = ['0'] := by
        rw [← digits_eq]; rfl
      rw [this] at e
      cases e
      rfl
    · have ne0 : c ≠ '0' := fun e0 =>
        first zero
          (by
            rw [e0]; rfl)
      rw [Fvdep.Semver.Parse.V1_1_0.number, Nat.ofDigitChars_cons, Nat.mul_zero,
        Nat.zero_add] at value
      unfold number
      split
      · rename_i bad
        cases bad
      · rename_i bad
        exact absurd (List.cons.inj bad).1 ne0
      · rename_i d text _ bad
        obtain ⟨rfl, rfl⟩ := List.cons.inj bad
        rw [ite_eq_left all.1]
        exact congrArg some ((digits_back stop ds _ all.2).trans (congrArg (·, rest) value))

/-! ## Identifiers -/

theorem ident_read {word : List Char} {i : Ident} (letters : word.all letter = true)
    (h : ident word = some i) : identText i = word ∧ isIdent i = true := by
  unfold ident at h
  split at h
  · split at h
    · rename_i n number_eq
      cases h
      have := number_read number_eq
      rw [List.append_nil] at this
      exact ⟨this.symm, rfl⟩
    · cases h
  · rename_i mixed
    cases h
    have ne : word ≠ [] := fun e =>
      mixed
        (by
          rw [e]; rfl)
    refine ⟨rfl, ?_⟩
    rw [isIdent, (isWord_iff word).mpr ⟨ne, letters⟩, Bool.true_and, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr mixed

theorem ident_back {i : Ident} (h : isIdent i = true) : ident (identText i) = some i := by
  cases i with
  | num n =>
    have := number_back (rest := []) (fun _ _ bad => nomatch bad) n
    rw [List.append_nil] at this
    simp only [ident, identText, digits_all, ↓reduceIte, this]
  | alnum word =>
    simp only [isIdent, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [ident, identText, h.2, Bool.false_eq_true, ↓reduceIte]

theorem text_letters {i : Ident} (h : isIdent i = true) : (identText i).all letter = true := by
  cases i with
  | num n =>
    refine List.all_eq_true.mpr fun c hc => ?_
    have := List.all_eq_true.mp (digits_all n) c hc
    simp only [letter, Char.isAlphanum, this, Bool.or_true, Bool.true_or]
  | alnum word =>
    rw [isIdent, Bool.and_eq_true] at h
    exact ((isWord_iff word).mp h.1).2

/-! ## The build identifiers -/

theorem build_read (text : List Char) :
    ∀ (word : List Char) (done bs : List (List Char)),
      word.all letter = true →
        build word done text = some bs →
        ∃ ws,
          ws ≠ [] ∧
            word.reverse ++ text = dotted ws ∧ ws.all isWord = true ∧ bs = done.reverse ++ ws := by
  induction text with
  | nil =>
    intro word done bs letters h
    rw [build] at h
    split at h
    · cases h
    · rename_i ne
      cases h
      refine ⟨[word.reverse], by simp, by rw [dotted_one, List.append_nil], ?_, by simp⟩
      rw [List.all_cons, (isWord_iff _).mpr ⟨by simpa using ne, by rwa [List.all_reverse]⟩]
      rfl
  | cons c text ih =>
    intro word done bs letters h
    rw [build] at h
    split at h
    · rename_i dot
      split at h
      · cases h
      · rename_i ne
        obtain ⟨ws, some, text_eq, all, rfl⟩ := ih [] _ bs rfl h
        refine ⟨word.reverse :: ws, by simp, ?_, ?_, by simp⟩
        · rw [dotted_cons _ some, ← text_eq, dot]
          rfl
        · rw [List.all_cons, all, (isWord_iff _).mpr ⟨by simpa using ne, by rwa [List.all_reverse]⟩]
          rfl
    · split at h
      · rename_i ok
        obtain ⟨ws, some, text_eq, all, e⟩ :=
          ih (c :: word) done bs
            (by
              rw [List.all_cons, letters, letter, ok]; rfl)
            h
        exact
          ⟨ws, some, by
            rw [← text_eq]; simp, all, e⟩
      · cases h

theorem build_word (rest : List Char) (done : List (List Char)) :
    ∀ w word : List Char,
      w.all letter = true → build word done (w ++ rest) = build (w.reverse ++ word) done rest
  | [], _, _ => rfl
  | c :: w, word, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ok : (c.isAlphanum || c = '-') = true := h.1
    rw [List.cons_append, build, ite_eq_right (letter_ne h.1).1, ite_eq_left ok,
      build_word rest done w _ h.2]
    simp

theorem build_back :
    ∀ (ws done : List (List Char)),
      ws ≠ [] → ws.all isWord = true → build [] done (dotted ws) = some (done.reverse ++ ws)
  | [], _, bad, _ => absurd rfl bad
  | [w], done, _, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ne, letters⟩ := (isWord_iff w).mp h.1
    have := build_word [] done w [] letters
    rw [List.append_nil, List.append_nil] at this
    rw [dotted_one, this, build, ite_eq_right (by simpa using ne)]
    simp
  | w :: next :: ws, done, _, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ne, letters⟩ := (isWord_iff w).mp h.1
    rw [dotted_cons w (by simp), build_word _ done w [] letters, List.append_nil, build,
      ite_eq_left rfl, ite_eq_right (by simpa using ne), build_back (next :: ws) _ (by simp) h.2]
    simp

/-! ## The pre-release identifiers -/

theorem part_none (sign : Char) : part sign [] = [] := rfl

theorem part_some (sign : Char) {words : List (List Char)} (h : words ≠ []) :
    part sign words = sign :: dotted words := ite_eq_right h

theorem pre_read (text : List Char) :
    ∀ (word : List Char) (done ids : List Ident) (bs : List (List Char)),
      word.all letter = true →
        pre word done text = some (ids, bs) →
        ∃ is,
          is ≠ [] ∧
            word.reverse ++ text = dotted (is.map identText) ++ part '+' bs ∧
            is.all isIdent = true ∧ bs.all isWord = true ∧ ids = done.reverse ++ is := by
  induction text with
  | nil =>
    intro word done ids bs letters h
    rw [pre] at h
    obtain ⟨last, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨last_text, valid⟩ := ident_read (by rwa [List.all_reverse]) h1
    cases h2
    refine
      ⟨[last], by simp, ?_, by
        rw [List.all_cons, valid]; rfl, rfl, by simp⟩
    rw [List.map_cons, List.map_nil, dotted_one, last_text, part_none]
  | cons c text ih =>
    intro word done ids bs letters h
    rw [pre] at h
    split at h
    · rename_i dot
      obtain ⟨last, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨last_text, valid⟩ := ident_read (by rwa [List.all_reverse]) h1
      obtain ⟨is, more, text_eq, all, all', rfl⟩ := ih [] _ ids bs rfl h2
      refine
        ⟨last :: is, by simp, ?_, by
          rw [List.all_cons, valid, all]; rfl, all', by simp⟩
      rw [List.map_cons, dotted_cons _ (by simpa using more), last_text, List.append_assoc,
        List.cons_append, ← text_eq, dot]
      rfl
    · split at h
      · rename_i plus
        obtain ⟨last, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨last_text, valid⟩ := ident_read (by rwa [List.all_reverse]) h1
        obtain ⟨bs', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
        obtain ⟨ws, some, text_eq, all, e⟩ := build_read text [] [] bs' rfl h3
        cases h4
        rw [List.reverse_nil, List.nil_append] at e text_eq
        subst e
        refine
          ⟨[last], by simp, ?_, by
            rw [List.all_cons, valid]; rfl, all, by simp⟩
        rw [List.map_cons, List.map_nil, dotted_one, last_text, part_some _ some, ← text_eq, plus]
      · split at h
        · rename_i ok
          obtain ⟨is, more, text_eq, all, all', e⟩ :=
            ih (c :: word) done ids bs
              (by
                rw [List.all_cons, letters, letter, ok]; rfl)
              h
          exact
            ⟨is, more, by
              rw [← text_eq]; simp, all, all', e⟩
        · cases h

theorem pre_word (rest : List Char) (done : List Ident) :
    ∀ w word : List Char,
      w.all letter = true → pre word done (w ++ rest) = pre (w.reverse ++ word) done rest
  | [], _, _ => rfl
  | c :: w, word, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ok : (c.isAlphanum || c = '-') = true := h.1
    rw [List.cons_append, pre, ite_eq_right (letter_ne h.1).1, ite_eq_right (letter_ne h.1).2,
      ite_eq_left ok, pre_word rest done w _ h.2]
    simp

theorem pre_back {bs : List (List Char)} (valid : bs.all isWord = true) :
    ∀ is done : List Ident,
      is ≠ [] →
        is.all isIdent = true →
        pre [] done (dotted (is.map identText) ++ part '+' bs) = some (done.reverse ++ is, bs)
  | [], _, bad, _ => absurd rfl bad
  | [i], done, _, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_nil, dotted_one, pre_word _ done _ [] (text_letters h.1),
      List.append_nil]
    by_cases none : bs = []
    · subst none
      rw [part_none, pre, List.reverse_reverse, ident_back h.1]
      simp
    · rw [part_some _ none, pre, ite_eq_right (by decide), ite_eq_left rfl, List.reverse_reverse,
        ident_back h.1, build_back bs [] none valid]
      simp
  | i :: next :: is, done, _, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, dotted_cons _ (by simp), List.append_assoc, List.cons_append,
      pre_word _ done _ [] (text_letters h.1), List.append_nil, pre, ite_eq_left rfl,
      List.reverse_reverse, ident_back h.1]
    show pre [] (i :: done) (dotted ((next :: is).map identText) ++ part '+' bs) = _
    rw [pre_back valid (next :: is) _ (by simp) h.2]
    simp

/-! ## The whole version -/

/-- The text of a version, from left to right. -/
theorem text_eq (major minor patch : Nat) (rest : List Char) :
    dotted ([major, minor, patch].map (Nat.toDigits 10)) ++ rest =
      Nat.toDigits 10 major ++
        '.' :: (Nat.toDigits 10 minor ++ '.' :: (Nat.toDigits 10 patch ++ rest)) := by
  simp only [List.map_cons, List.map_nil, dotted_cons _ (List.cons_ne_nil _ _), dotted_one,
    List.append_assoc, List.cons_append]

theorem correct : Fvdep.Semver.Parse.V1_1_0.Correct Steps.Semver.Parse.OnePass.parse := by
  intro text v
  rw [IsVersion, List.append_assoc, text_eq]
  constructor
  · intro h
    obtain ⟨x1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨x2, h2, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨⟨patch, tail⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
        rw [number_read h1, number_read h2, number_read h3]
        dsimp only at h
        split at h
        · cases h
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨⟨ids, bs⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          obtain ⟨is, some, tail_eq, all, all', e⟩ := pre_read _ [] [] ids bs rfl h4
          rw [List.reverse_nil, List.nil_append] at e tail_eq
          subst e
          rw [tail_eq, part_some '-' (by simpa using some)]
          exact ⟨rfl, all, all'⟩
        · obtain ⟨bs, h4, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          obtain ⟨ws, some, tail_eq, all, e⟩ := build_read _ [] [] bs rfl h4
          rw [List.reverse_nil, List.nil_append] at e tail_eq
          subst e
          rw [tail_eq, part_some '+' some]
          exact ⟨rfl, rfl, all⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨rfl, ids, words⟩
    have dot (more : List Char) (c : Char) (rest : List Char) (e : '.' :: more = c :: rest) :
      c.isDigit = false := (List.cons.inj e).1 ▸ rfl
    have stop (c : Char) (rest : List Char)
      (e : part '-' (v.pre.map identText) ++ part '+' v.build = c :: rest) : c.isDigit = false := by
      by_cases h1 : v.pre = []
      · by_cases h2 : v.build = []
        · rw [h1, h2] at e
          cases e
        · rw [h1, List.map_nil, part_none, part_some _ h2] at e
          exact (List.cons.inj e).1 ▸ rfl
      · rw [part_some _ (by simpa using h1)] at e
        exact (List.cons.inj e).1 ▸ rfl
    rw [Steps.Semver.Parse.OnePass.parse, number_back (dot _)]
    show
      (do
          let (minor, '.' :: text) ← number _ | none
          let (patch, text) ← number text
          _) =
        _
    rw [number_back (dot _)]
    show
      (do
          let (patch, text) ← number _
          _) =
        _
    rw [number_back stop]
    by_cases h1 : v.pre = []
    · by_cases h2 : v.build = []
      · rw [h1, h2]
        exact congrArg some (by rw [← h1, ← h2])
      · rw [h1, List.map_nil, part_none, part_some _ h2]
        show
          (do
              let words ← build [] [] (dotted v.build)
              some (Version.mk v.major v.minor v.patch [] words)) =
            _
        rw [build_back _ [] h2 words, ← h1]
        rfl
    · rw [part_some '-' (by simpa using h1)]
      show
        (do
            let (ids, words) ← pre [] [] (dotted (v.pre.map identText) ++ part '+' v.build)
            some (Version.mk v.major v.minor v.patch ids words)) =
          _
      rw [pre_back words _ [] h1 ids]
      rfl

theorem parse : Steps.Semver.Parse.OnePass.parse = Fvdep.Semver.Parse.V1_1_0.parse :=
  (FvdepProofs.Semver.Parse.V1_1_0.oneResult _).mp correct

end StepsProof.Semver.Parse.OnePass
