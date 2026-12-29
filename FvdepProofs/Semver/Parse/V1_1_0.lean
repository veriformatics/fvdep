import Fvdep.Semver.Parse.V1_1_0
import FvdepProofs.Semver.Parse.V1_0_0

/-! Obligations of `Fvdep.Semver.Parse.V1_1_0`, and its equality with 1.0.0. -/

namespace FvdepProofs.Semver.Parse.V1_1_0

open Fvdep.Semver.Version.V1_0_0 Fvdep.Semver.Parse.V1_1_0
open FvdepProofs.Semver.Parse.V1_0_0 (decimal_eq decimal_facts)

/-! ## The statement equals the relation of the 1.0.0 contract -/

theorem digits_eq (n : Nat) : Nat.toDigits 10 n = Fvdep.Semver.Parse.V1_0_0.decimal n := by
  have char : ∀ d, d < 10 → d.digitChar = Fvdep.Semver.Parse.V1_0_0.digit d := by decide
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide), decimal_eq]
    split
    · rw [char n (by assumption)]
    · rw [ih (n / 10) (by omega), char (n % 10) (Nat.mod_lt _ (by decide))]

theorem dotted_eq : ∀ ws, dotted ws = Fvdep.Semver.Parse.V1_0_0.joinDot ws
  | [] => rfl
  | [w] => by simp [dotted, List.intercalate, Fvdep.Semver.Parse.V1_0_0.joinDot]
  | w :: v :: ws => by
    have ih := dotted_eq (v :: ws)
    simp only [dotted, List.intercalate, List.intersperse_cons_cons, List.flatten_cons] at ih ⊢
    rw [ih, Fvdep.Semver.Parse.V1_0_0.joinDot]
    rfl

theorem char_eq (c : Char) :
    (c.isAlphanum || decide (c = '-')) = Fvdep.Semver.Parse.V1_0_0.identChar c := by
  simp only [Char.isAlphanum, Fvdep.Semver.Parse.V1_0_0.identChar, Bool.or_comm c.isAlpha]
  rfl

theorem isWord_iff (w : List Char) :
    isWord w = true ↔ w ≠ [] ∧ ∀ c ∈ w, Fvdep.Semver.Parse.V1_0_0.identChar c = true := by
  simp only [isWord, char_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

theorem text_eq (v : Version) :
    dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10)) ++ part '-' (v.pre.map identText) ++
        part '+' v.build =
      Fvdep.Semver.Parse.V1_0_0.render v := by
  have ids : v.pre.map identText = v.pre.map Fvdep.Semver.Parse.V1_0_0.renderIdent := by
    apply List.map_congr_left
    intro i _
    cases i with
    | num n => exact digits_eq n
    | alnum w => rfl
  rw [FvdepProofs.Semver.Parse.V1_0_0.render_eq, ids]
  simp only [part, dotted_eq, List.map_cons, List.map_nil, digits_eq, List.append_assoc,
    List.map_eq_nil_iff, List.isEmpty_iff]

theorem valid_iff (v : Version) :
    (v.pre.all isIdent ∧ v.build.all isWord) ↔ Fvdep.Semver.Parse.V1_0_0.Valid v := by
  simp only [List.all_eq_true, isWord_iff, Fvdep.Semver.Parse.V1_0_0.Valid]
  apply and_congr _ Iff.rfl
  constructor
  · intro h i hi
    have := h i hi
    cases i with
    | num n => trivial
    | alnum w =>
      simp only [isIdent, Bool.and_eq_true, isWord_iff, Bool.not_eq_true'] at this
      refine ⟨this.1.1, this.1.2, ?_⟩
      have no := this.2
      rw [List.all_eq_false] at no
      simpa using no
  · intro h i hi
    have := h i hi
    cases i with
    | num n => rfl
    | alnum w =>
      simp only [isIdent, Bool.and_eq_true, isWord_iff, Bool.not_eq_true']
      refine ⟨⟨this.1, this.2.1⟩, ?_⟩
      rw [List.all_eq_false]
      simpa using this.2.2

theorem isVersion_iff {text : List Char} {v : Version} :
    IsVersion text v ↔ Fvdep.Semver.Parse.V1_0_0.parse text = some v := by
  rw [IsVersion, text_eq, valid_iff]
  constructor
  · rintro ⟨rfl, valid⟩
    exact FvdepProofs.Semver.Parse.V1_0_0.complete v valid
  · intro h
    have := FvdepProofs.Semver.Parse.V1_0_0.parse_spec h
    exact ⟨this.2.symm, this.1⟩

/-! ## The program reads the parts back -/

theorem split_dotted {ws : List (List Char)} (ne : ws ≠ []) (dots : ∀ w ∈ ws, '.' ∉ w) :
    (dotted ws).splitOn '.' = ws := List.splitOn_intercalate '.' dots ne

theorem drop_all {sign : Char} : ∀ {s : List Char}, sign ∉ s → s.dropWhile (· ≠ sign) = []
  | [], _ => rfl
  | c :: s, h => by
    rw [List.mem_cons, not_or] at h
    rw [List.dropWhile_cons, drop_all h.2]
    simp [Ne.symm h.1]

theorem cut_without {sign : Char} {s : List Char} (h : sign ∉ s) : cut sign s = (s, []) := by
  rw [cut, drop_all h]

theorem cut_at {sign : Char} {s t : List Char} (h : sign ∉ s) :
    cut sign (s ++ sign :: t) = (s, t.splitOn '.') := by
  have all : ∀ c ∈ s, decide (c ≠ sign) = true := by
    intro c hc
    simpa using fun e : c = sign => h (e ▸ hc)
  have drop : (s ++ sign :: t).dropWhile (· ≠ sign) = sign :: t := by
    rw [List.dropWhile_append_of_pos all]
    simp
  have take : (s ++ sign :: t).takeWhile (· ≠ sign) = s := by
    rw [List.takeWhile_append_of_pos all]
    simp
  rw [cut, drop]
  simp only [take]

theorem cut_part {sign : Char} {s : List Char} {ws : List (List Char)} (h : sign ∉ s)
    (dots : ∀ w ∈ ws, '.' ∉ w) : cut sign (s ++ part sign ws) = (s, ws) := by
  by_cases e : ws = []
  · subst e
    simpa [part] using cut_without h
  · rw [part, ite_eq_right e, cut_at h, split_dotted e dots]

theorem number_digits (n : Nat) : number (Nat.toDigits 10 n) = n := Nat.ofDigitChars_ten_toDigits

theorem digits_all (n : Nat) : (Nat.toDigits 10 n).all Char.isDigit = true := by
  rw [digits_eq]
  exact List.all_eq_true.mpr (decimal_facts n).2.1

theorem ident_text {i : Ident} (h : isIdent i = true) : ident (identText i) = i := by
  cases i with
  | num n => simp [identText, ident, digits_all, number_digits]
  | alnum w =>
    simp only [isIdent, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [identText, ident, h.2]

theorem no_sign {c : Char} (hc : Fvdep.Semver.Parse.V1_0_0.identChar c = false) {w : List Char}
    (h : isWord w = true) : c ∉ w := by
  intro m
  have := ((isWord_iff w).mp h).2 c m
  rw [hc] at this
  cases this

theorem no_sign_digits {c : Char} (hc : c.isDigit = false) (n : Nat) : c ∉ Nat.toDigits 10 n := by
  intro m
  have := List.all_eq_true.mp (digits_all n) c m
  rw [hc] at this
  cases this

theorem no_sign_ident {c : Char} (hc : Fvdep.Semver.Parse.V1_0_0.identChar c = false)
    (hd : c.isDigit = false) {i : Ident} (h : isIdent i = true) : c ∉ identText i := by
  cases i with
  | num n => exact no_sign_digits hd n
  | alnum w =>
    simp only [isIdent, Bool.and_eq_true] at h
    exact no_sign hc h.1

theorem mem_dotted {c : Char} (hc : c ≠ '.') {ws : List (List Char)} (h : ∀ w ∈ ws, c ∉ w) :
    c ∉ dotted ws := by
  rw [dotted_eq]
  intro m
  rcases FvdepProofs.Semver.Parse.V1_0_0.mem_joinDot m with e | ⟨w, hw, m⟩
  · exact hc e
  · exact h w hw m

theorem mem_part {c sign : Char} (hs : c ≠ sign) (hc : c ≠ '.') {ws : List (List Char)}
    (h : ∀ w ∈ ws, c ∉ w) : c ∉ part sign ws := by
  rw [part]
  split
  · exact List.not_mem_nil
  · rw [List.mem_cons, not_or]
    exact ⟨hs, mem_dotted hc h⟩

theorem correct : Correct parse := by
  intro text v
  constructor
  · intro h
    rw [parse] at h
    split at h
    split at h
    split at h
    · simp only [] at h
      split at h
      · rename_i ok
        exact Option.some.inj h ▸ ok
      · cases h
    · cases h
  · intro h
    obtain ⟨rfl, pre, build⟩ := h
    have pre := List.all_eq_true.mp pre
    have build := List.all_eq_true.mp build
    have plus :
      '+' ∉
        dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10)) ++
          part '-' (v.pre.map identText) := by
      rw [List.mem_append, not_or]
      refine ⟨mem_dotted (by decide) ?_, mem_part (by decide) (by decide) ?_⟩
      · intro w hw
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp hw
        exact no_sign_digits (by decide) n
      · intro w hw
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        exact no_sign_ident (by decide) (by decide) (pre i hi)
    have dash : '-' ∉ dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10)) := by
      refine mem_dotted (by decide) ?_
      intro w hw
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hw
      exact no_sign_digits (by decide) n
    have core :
      (dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10))).splitOn '.' =
        [Nat.toDigits 10 v.major, Nat.toDigits 10 v.minor, Nat.toDigits 10 v.patch] := by
      refine split_dotted (by simp) ?_
      intro w hw
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hw
      exact no_sign_digits (by decide) n
    have ids : (v.pre.map identText).map ident = v.pre := by
      rw [List.map_map]
      conv =>
        rhs; rw [← List.map_id v.pre]
      exact List.map_congr_left fun i hi => ident_text (pre i hi)
    rw [parse, cut_part plus fun w hw => no_sign (by decide) (build w hw)]
    simp only []
    rw [cut_part dash ?_]
    · simp only [core, number_digits, ids]
      rw [ite_eq_left]
      exact ⟨rfl, List.all_eq_true.mpr pre, List.all_eq_true.mpr build⟩
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact no_sign_ident (by decide) (by decide) (pre i hi)

theorem oneResult : Fvdep.Semver.Parse.V1_1_0.oneResult := by
  intro f
  constructor
  · intro h
    funext text
    apply Option.ext
    intro v
    rw [h text v, correct text v]
  · rintro rfl
    exact correct

/-- The 1.0.0 program is the same function. -/
theorem same : parse = Fvdep.Semver.Parse.V1_0_0.parse := by
  funext text
  apply Option.ext
  intro v
  rw [correct text v, isVersion_iff]

end FvdepProofs.Semver.Parse.V1_1_0
