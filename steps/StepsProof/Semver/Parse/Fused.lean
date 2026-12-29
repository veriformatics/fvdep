import Steps.Semver.Parse.Fused
import StepsProof.Semver.Parse.OnePass

/-! This program gives the same results as the one before it. There, each part returns what it has
read. Here, each part gives it to the next part. So each part here is the part there, and then the
rest of the program. -/

namespace StepsProof.Semver.Parse.Fused

open Fvdep.Semver.Version.V1_0_0 (Ident Version)
open Steps.Semver.Parse
open Steps.Semver.Parse.OnePass (digits number)

theorem digit_facts {c : Char} (h : c.isDigit = true) :
    c ≠ '.' ∧ c ≠ '-' ∧ c ≠ '+' ∧ (c.toNat - 48 = 0 ↔ c = '0') := by
  refine
    ⟨fun e => absurd (e ▸ h) (by decide), fun e => absurd (e ▸ h) (by decide), fun e =>
      absurd (e ▸ h) (by decide), fun e => ?_, fun e => e ▸ rfl⟩
  have := FvdepProofs.Semver.Parse.V1_0_0.isDigit_toNat h
  exact Char.toNat_inj.mp (show c.toNat = 48 by omega)

theorem ident_eq (word : List Char) : Fused.ident word = OnePass.ident word := by
  unfold Fused.ident OnePass.ident
  split
  · rename_i all
    cases word with
    | nil => rfl
    | cons c rest =>
      by_cases zero : c = '0'
      · subst zero
        cases rest <;> rfl
      · rw [List.all_cons, Bool.and_eq_true] at all
        have read :=
          OnePass.digits_back (rest := []) (fun _ _ bad => nomatch bad) rest (c.toNat - 48) all.2
        rw [List.append_nil] at read
        have number_eq : number (c :: rest) = some (Nat.ofDigitChars 10 (c :: rest) 0, []) := by
          unfold number
          split
          · rename_i bad
            cases bad
          · rename_i bad
            exact absurd (List.cons.inj bad).1 zero
          · rename_i d text _ bad
            obtain ⟨rfl, rfl⟩ := List.cons.inj bad
            rw [ite_eq_left all.1, read, Nat.ofDigitChars_cons, Nat.mul_zero, Nat.zero_add]
            rfl
        rw [number_eq]
        split
        · rename_i bad
          cases bad
        · rename_i bad
          exact absurd (List.cons.inj bad).1 zero
        · rename_i bad
          exact absurd (List.cons.inj bad).1 zero
        · rfl
  · rfl

/-! ## The identifiers, and then the version -/

theorem build_eq (major minor patch : Nat) (pre : List Ident) (text : List Char) :
    ∀ (word : List Char) (done : List (List Char)),
      Fused.build major minor patch pre word done text =
        (OnePass.build word done text).map fun build => ⟨major, minor, patch, pre, build⟩ := by
  induction text with
  | nil =>
    intro word done
    rw [Fused.build, OnePass.build]
    split <;> rfl
  | cons c text ih =>
    intro word done
    rw [Fused.build, OnePass.build]
    split
    · split
      · rfl
      · exact ih _ _
    · split
      · exact ih _ _
      · rfl

theorem pre_eq (major minor patch : Nat) (text : List Char) :
    ∀ (word : List Char) (done : List Ident),
      Fused.pre major minor patch word done text =
        (OnePass.pre word done text).map fun (pre, build) => ⟨major, minor, patch, pre, build⟩ := by
  induction text with
  | nil =>
    intro word done
    rw [Fused.pre, OnePass.pre, ident_eq]
    cases OnePass.ident word.reverse <;> rfl
  | cons c text ih =>
    intro word done
    rw [Fused.pre, OnePass.pre, ident_eq]
    split
    · cases OnePass.ident word.reverse with
      | none => rfl
      | some last => exact ih _ _
    · split
      · cases OnePass.ident word.reverse with
        | none => rfl
        | some last =>
          show Fused.build _ _ _ _ _ _ _ = _
          rw [build_eq]
          show _ = (Option.bind (OnePass.build [] [] text) _).map _
          cases OnePass.build [] [] text <;> rfl
      · split
        · exact ih _ _
        · rfl

/-! ## The numbers, and then the rest -/

/-- The digits after `n`, and then `next`. No digit follows a leading zero. -/
def after (next : Nat → List Char → Option Version) (n : Nat) (text : List Char) :
    Option Version := if n = 0 then next 0 text else next (digits n text).1 (digits n text).2

theorem number_eq (next : Nat → List Char → Option Version) (c : Char) (text : List Char) :
    ((number (c :: text)).bind fun (n, rest) => next n rest) =
      if c.isDigit then after next (c.toNat - 48) text else none := by
  by_cases zero : c = '0'
  · subst zero
    rfl
  · unfold number
    split
    · rename_i bad
      cases bad
    · rename_i bad
      exact absurd (List.cons.inj bad).1 zero
    · rename_i d rest _ bad
      obtain ⟨rfl, rfl⟩ := List.cons.inj bad
      split
      · rename_i digit
        rw [after, ite_eq_right fun e => zero ((digit_facts digit).2.2.2.mp e)]
        rfl
      · rfl

/-- What comes after a character that is no digit. -/
theorem after_sign (next : Nat → List Char → Option Version) (n : Nat) {c : Char}
    (h : c.isDigit = false) (text : List Char) : after next n (c :: text) = next n (c :: text) := by
  rw [after, digits, h]
  split
  · rename_i zero
    rw [zero]
  · rfl

/-- What comes after a digit. -/
theorem after_digit (next : Nat → List Char → Option Version) {n : Nat} (ne : n ≠ 0) {c : Char}
    (h : c.isDigit = true) (text : List Char) :
    after next n (c :: text) = after next (10 * n + (c.toNat - 48)) text := by
  rw [after, after, ite_eq_right ne, ite_eq_right (by omega), digits, ite_eq_left h]

/-- The rest of a version after its patch number. -/
def finish (major minor patch : Nat) : List Char → Option Version
  | [] => some ⟨major, minor, patch, [], []⟩
  | '-' :: text =>
    (OnePass.pre [] [] text).map fun (pre, build) => ⟨major, minor, patch, pre, build⟩
  | '+' :: text => (OnePass.build [] [] text).map fun build => ⟨major, minor, patch, [], build⟩
  | _ => none

theorem finish_none (major minor patch : Nat) {c : Char} (h : c ≠ '-') (h' : c ≠ '+')
    (text : List Char) : finish major minor patch (c :: text) = none := by
  unfold finish
  split
  · rename_i bad
    cases bad
  · rename_i bad
    exact absurd (List.cons.inj bad).1 h
  · rename_i bad
    exact absurd (List.cons.inj bad).1 h'
  · rfl

theorem patch_eq (major minor : Nat) (text : List Char) :
    ∀ n, Fused.patch major minor n text = after (finish major minor) n text := by
  induction text with
  | nil =>
    intro n
    rw [Fused.patch, after]
    split
    · rename_i zero
      rw [zero]
      rfl
    · rfl
  | cons c text ih =>
    intro n
    rw [Fused.patch]
    by_cases dash : c = '-'
    · subst dash
      rw [ite_eq_left rfl, after_sign _ _ rfl, pre_eq]
      rfl
    · by_cases plus : c = '+'
      · subst plus
        rw [ite_eq_right (by decide), ite_eq_left rfl, after_sign _ _ rfl, build_eq]
        rfl
      · rw [ite_eq_right dash, ite_eq_right plus]
        by_cases digit : c.isDigit = true
        · by_cases zero : n = 0
          · subst zero
            rw [after, ite_eq_left rfl, finish_none _ _ _ dash plus]
            simp
          · rw [ite_eq_left (by simp [digit, zero]), ih, after_digit _ zero digit]
        · have no := Bool.eq_false_iff.mpr digit
          rw [after_sign _ _ no, finish_none _ _ _ dash plus]
          simp [no]

/-- A dot, a number, and then `next`. -/
def dot (next : Nat → List Char → Option Version) : List Char → Option Version
  | '.' :: text => (number text).bind fun (n, rest) => next n rest
  | _ => none

theorem dot_none (next : Nat → List Char → Option Version) {c : Char} (h : c ≠ '.')
    (text : List Char) : dot next (c :: text) = none := by
  unfold dot
  split
  · rename_i bad
    exact absurd (List.cons.inj bad).1 h
  · rfl

/-- A loop that reads the digits of a number, then a dot, then the first digit of the next one. -/
theorem read_eq {loop : Nat → List Char → Option Version}
    {next : Nat → Nat → List Char → Option Version} (nil : ∀ n, loop n [] = none)
    (one : ∀ n, loop n ['.'] = none)
    (dotted :
      ∀ n c text,
        loop n ('.' :: c :: text) = if c.isDigit then after (next n) (c.toNat - 48) text else none)
    (digit :
      ∀ n c text,
        c ≠ '.' →
          loop n (c :: text) =
            if c.isDigit && n ≠ 0 then loop (10 * n + (c.toNat - 48)) text else none)
    (text : List Char) : ∀ n, loop n text = after (fun n => dot (next n)) n text := by
  induction text with
  | nil =>
    intro n
    rw [nil, after]
    split <;> rfl
  | cons c text ih =>
    intro n
    by_cases sign : c = '.'
    · subst sign
      rw [after_sign _ _ rfl]
      cases text with
      | nil => exact one n
      | cons d text =>
        rw [dotted, ← number_eq]
        rfl
    · rw [digit n c text sign]
      by_cases h : c.isDigit = true
      · by_cases zero : n = 0
        · subst zero
          rw [after, ite_eq_left rfl, dot_none _ sign]
          simp
        · rw [ite_eq_left (by simp [h, zero]), ih, after_digit _ zero h]
      · have no := Bool.eq_false_iff.mpr h
        rw [after_sign _ _ no, dot_none _ sign]
        simp [no]

theorem minor_eq (major n : Nat) (text : List Char) :
    Fused.minor major n text = after (fun n => dot (finish major n)) n text := by
  refine
    read_eq (loop := Fused.minor major) (next := finish major) (fun _ => rfl) (fun n => ?_)
      (fun n c text => ?_) (fun n c text h => ?_) text n
  · simp [Fused.minor]
  · rw [Fused.minor, patch_eq]
  · rw [Fused.minor.eq_def]
    split
    · rename_i bad
      cases bad
    · rename_i bad
      exact absurd (List.cons.inj bad).1 h
    · rename_i bad
      obtain ⟨rfl, rfl⟩ := List.cons.inj bad
      rfl

theorem major_eq (n : Nat) (text : List Char) :
    Fused.major n text = after (fun n => dot fun m => dot (finish n m)) n text := by
  refine
    read_eq (loop := Fused.major) (next := fun n m => dot (finish n m)) (fun _ => rfl) (fun n => ?_)
      (fun n c text => ?_) (fun n c text h => ?_) text n
  · simp [Fused.major]
  · rw [Fused.major, minor_eq]
  · rw [Fused.major.eq_def]
    split
    · rename_i bad
      cases bad
    · rename_i bad
      exact absurd (List.cons.inj bad).1 h
    · rename_i bad
      obtain ⟨rfl, rfl⟩ := List.cons.inj bad
      rfl

/-- The program before this one, with the same names for its parts. -/
theorem before_eq (text : List Char) :
    Steps.Semver.Parse.OnePass.parse text =
      (number text).bind fun (n, rest) => dot (fun m => dot (finish n m)) rest := by
  rw [Steps.Semver.Parse.OnePass.parse]
  show Option.bind _ _ = Option.bind _ _
  congr 1
  funext x
  split
  · show Option.bind _ _ = Option.bind _ _
    congr 1
    funext y
    split
    · show Option.bind _ _ = Option.bind _ _
      congr 1
      funext ⟨patch, rest⟩
      dsimp only
      unfold finish
      split
      · rfl
      · show Option.bind _ _ = Option.map _ _
        cases OnePass.pre [] [] _ <;> rfl
      · show Option.bind _ _ = Option.map _ _
        cases OnePass.build [] [] _ <;> rfl
      · rename_i end' dash plus
        split
        · exact absurd rfl end'
        · exact absurd rfl (dash _)
        · exact absurd rfl (plus _)
        · rfl
    · rename_i no
      obtain ⟨minor, rest⟩ := y
      unfold dot
      dsimp only
      split
      · exact absurd rfl (no minor _)
      · rfl
  · rename_i no
    obtain ⟨major, rest⟩ := x
    unfold dot
    dsimp only
    split
    · exact absurd rfl (no major _)
    · rfl

theorem parse : Steps.Semver.Parse.Fused.parse = Fvdep.Semver.Parse.V1_1_0.parse := by
  rw [← StepsProof.Semver.Parse.OnePass.parse]
  funext text
  rw [before_eq]
  cases text with
  | nil => rfl
  | cons c text =>
    rw [Steps.Semver.Parse.Fused.parse, major_eq]
    exact (number_eq _ c text).symm

end StepsProof.Semver.Parse.Fused
