/-! What bytes mean as a number, the lowest first (base 256): the measure + the invariant of the
runtime's long division (`FvdepCore.Wasm.Number`), + the words of the claims about it. -/

namespace FvdepCore.Wasm.Number

/-- The number that bytes spell, the lowest first. -/
def value : List UInt8 → Nat
  | [] => 0
  | b :: t => b.toNat + 256 * value t

/-- The number that an array of bytes spells. -/
def number (a : ByteArray) : Nat := value a.data.toList

/-- The number that the bytes from i on spell. -/
def above (a : ByteArray) (i : Nat) : Nat := value (a.data.toList.drop i)

/-- The number that the bytes below n spell. -/
def lower (a : ByteArray) (n : Nat) : Nat := value (a.data.toList.take n)

theorem value_append (l m : List UInt8) : value (l ++ m) = value l + 256 ^ l.length * value m := by
  induction l with
  | nil => simp [value]
  | cons b t
    ih =>
    simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (256 ^ t.length) 256, Nat.mul_assoc]
    omega

theorem value_lt (l : List UInt8) : value l < 256 ^ l.length := by
  induction l with
  | nil => simp [value]
  | cons b t ih =>
    have := b.toNat_lt
    simp only [value, List.length_cons, Nat.pow_succ]
    omega

theorem length_eq (a : ByteArray) : a.data.toList.length = a.size := rfl

theorem number_lt (a : ByteArray) : number a < 256 ^ a.size := value_lt _

theorem lower_add (a : ByteArray) {n : Nat} (h : n ≤ a.size) :
    lower a n + 256 ^ n * above a n = number a := by
  have e := value_append (a.data.toList.take n) (a.data.toList.drop n)
  rw [List.take_append_drop, List.length_take, length_eq, Nat.min_eq_left h] at e
  exact e.symm

theorem lower_lt (a : ByteArray) (n : Nat) : lower a n < 256 ^ n :=
  Nat.lt_of_lt_of_le (value_lt _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

theorem above_zero (a : ByteArray) : above a 0 = number a := rfl

theorem above_end (a : ByteArray) {i : Nat} (h : a.size ≤ i) : above a i = 0 := by
  rw [above,
    List.drop_eq_nil_of_le
      (by
        rw [length_eq]; exact h),
    value]

theorem above_step (a : ByteArray) {i : Nat} (h : i < a.size) :
    above a i = a[i].toNat + 256 * above a (i + 1) := by
  rw [above,
    List.drop_eq_getElem_cons
      (by
        rw [length_eq]; exact h),
    value]
  rfl

theorem lower_step (a : ByteArray) {n : Nat} (h : n < a.size) :
    lower a (n + 1) = lower a n + 256 ^ n * a[n].toNat := by
  have length : (a.data.toList.take n).length = n := List.length_take_of_le (Nat.le_of_lt h)
  rw [lower,
    List.take_succ_eq_append_getElem
      (by
        rw [length_eq]; exact h),
    value_append, length]
  simp only [value, Nat.mul_zero, Nat.add_zero]
  rfl

theorem lower_size (a : ByteArray) : lower a a.size = number a := by
  rw [lower, List.take_of_length_le (Nat.le_of_eq (length_eq a))]
  rfl

theorem number_push (a : ByteArray) (b : UInt8) :
    number (a.push b) = number a + 256 ^ a.size * b.toNat := by
  rw [number, ByteArray.data_push, Array.toList_push, value_append]
  simp only [value, Nat.mul_zero, Nat.add_zero]
  rfl

theorem lower_set (a : ByteArray) {i : Nat} (h : i < a.size) (b : UInt8) :
    lower (a.set i b h) i = lower a i := by
  show value ((a.data.set i b h).toList.take i) = _
  rw [Array.toList_set, List.take_set_of_le (Nat.le_refl i)]
  rfl

theorem above_set (a : ByteArray) {i : Nat} (h : i < a.size) (b : UInt8) :
    above (a.set i b h) i = b.toNat + 256 * above a (i + 1) := by
  have hs : i < (a.set i b h).size := by
    show i < (a.data.set i b h).size
    rw [Array.size_set]
    exact h
  have high : above (a.set i b h) (i + 1) = above a (i + 1) := by
    show value ((a.data.set i b h).toList.drop (i + 1)) = _
    rw [Array.toList_set, List.drop_set_of_lt (Nat.lt_succ_self i)]
    rfl
  have same : (a.set i b h)[i] = b := Array.getElem_set_self h
  rw [above_step _ hs, high, same]

/-- One byte written: the number moves by the difference at that place. -/
theorem number_set (a : ByteArray) {i : Nat} (h : i < a.size) (b : UInt8) :
    number (a.set i b h) + 256 ^ i * a[i].toNat = number a + 256 ^ i * b.toNat := by
  have hs : i ≤ (a.set i b h).size := by
    show i ≤ (a.data.set i b h).size
    rw [Array.size_set]
    exact Nat.le_of_lt h
  have e := lower_add (a.set i b h) hs
  have e' := lower_add a (Nat.le_of_lt h)
  rw [lower_set, above_set, Nat.mul_add] at e
  rw [above_step _ h, Nat.mul_add] at e'
  omega

end FvdepCore.Wasm.Number
