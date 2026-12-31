import FvdepCore.Wasm.Number.Value

/-! The arithmetic of fvdep's WebAssembly runtime on numbers past the small range (contract
`docs/contracts/U27-numbers.md`). A big number = bytes, the lowest first (base 256), the highest not
0. No program of fvdep runs this module: Lean's C of its entries stands in `c/wasm/digits.c`
(`fvdep-dev wasm numbers`), the C around it in `c/wasm/number.c` hands them the arrays.

Here = the code + what the end + the invariant of the long division rest on; the claims' proofs =
`FvdepAudit.Wasm.Number`. Places = machine words of either width. No constant: it would need a place
that outlives a call → an empty array is made anew, its room = an argument. -/

namespace FvdepCore.Wasm.Number

/-! ## Machine words -/

theorem word_bits : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem small_word {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h word_bits)

theorem one_nat : (1 : UInt64).toNat = 1 := rfl

theorem zero_nat : (0 : UInt64).toNat = 0 := rfl

theorem zero_word : (0 : USize).toNat = 0 := USize.toNat_zero

theorem usize_le (a : ByteArray) : a.usize.toNat ≤ a.size := by
  show (a.size.toUSize).toNat ≤ a.size
  rw [Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_le _ _

theorem usize_eq {a : ByteArray} (h : a.size < 2 ^ 32) : a.usize.toNat = a.size := by
  show (a.size.toUSize).toNat = a.size
  rw [Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h word_bits)

theorem below {a : ByteArray} {i : USize} (h : i < a.usize) : i.toNat < a.size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (usize_le a)

theorem past {a : ByteArray} {i : USize} (hs : a.size < 2 ^ 32) (h : ¬i < a.usize) :
    a.size ≤ i.toNat := by
  rw [← usize_eq hs]
  exact Nat.le_of_not_lt fun g => h (USize.lt_iff_toNat_lt.mpr g)

theorem next {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.mp h
  have := n.toNat_lt_two_pow_numBits
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by omega)

theorem next_small {i : USize} (h : i.toNat + 1 < 2 ^ 32) : (i + 1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h word_bits)

theorem back {n m : USize} (h : n - 1 < m) : n.toNat = (n - 1).toNat + 1 := by
  have h' := USize.lt_iff_toNat_lt.mp h
  have hm := m.toNat_lt_two_pow_numBits
  have hn := n.toNat_lt_two_pow_numBits
  rw [USize.toNat_sub, USize.toNat_one] at h' ⊢
  rcases Nat.eq_zero_or_pos n.toNat with e | e
  · rw [e, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · have :
      2 ^ System.Platform.numBits - 1 + n.toNat = 2 ^ System.Platform.numBits + (n.toNat - 1) := by
      omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem back_of {n : USize} (h : 0 < n.toNat) : n.toNat = (n - 1).toNat + 1 := by
  have hn := n.toNat_lt_two_pow_numBits
  rw [USize.toNat_sub, USize.toNat_one]
  have :
    2 ^ System.Platform.numBits - 1 + n.toNat = 2 ^ System.Platform.numBits + (n.toNat - 1) := by
    omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem done {a : ByteArray} {n : USize} (hs : a.size < 2 ^ 32) (hn : n.toNat ≤ a.size)
    (h : ¬n - 1 < a.usize) : n.toNat = 0 := by
  have := past hs h
  rcases Nat.eq_zero_or_pos n.toNat with e | e
  · exact e
  · have := back_of e
    omega

theorem uset_size (a : ByteArray) (i : USize) (b : UInt8) (h : i.toNat < a.size) :
    (a.uset i b h).size = a.size := Array.size_set ..

theorem push_size (a : ByteArray) (b : UInt8) : (a.push b).size = a.size + 1 := Array.size_push ..

theorem number_uset (a : ByteArray) (i : USize) (b : UInt8) (h : i.toNat < a.size) :
    number (a.uset i b h) + 256 ^ i.toNat * (a.uget i h).toNat =
      number a + 256 ^ i.toNat * b.toNat := number_set a h b

theorem shift8 (t : UInt64) : (t >>> 8).toNat = t.toNat / 256 := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow _ 8

theorem byte_of (t : UInt64) : t.toUInt8.toNat = t.toNat % 256 := UInt64.toNat_toUInt8 t

theorem byte_shift (t n : Nat) : 256 ^ n * (t % 256) + 256 ^ (n + 1) * (t / 256) = 256 ^ n * t := by
  rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, Nat.add_comm, Nat.div_add_mod]

/-! ## A multiple added at a place -/

/-- `c * 256 ^ k` added. -/
def carryAt (out : ByteArray) (k : USize) (c : UInt64) : ByteArray :=
  if _hc : c == 0 then out
  else
    if h : k < out.usize then
      let t := c + (out.uget k (below h)).toUInt64
      carryAt (out.uset k t.toUInt8 (below h)) (k + 1) (t >>> 8)
    else carryAt (out.push c.toUInt8) (k + 1) (c >>> 8)
termination_by (c.toNat, out.size - k.toNat)
decreasing_by
  · have hd := (out.uget k (below h)).toNat_lt
    have ht :
      (c + (out.uget k (below h)).toUInt64).toNat ≤ c.toNat + (out.uget k (below h)).toNat := by
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
      exact Nat.mod_le _ _
    have hk := below h
    rw [Prod.lex_def]
    simp only [shift8, uset_size, next h]
    omega
  · have hc' : c.toNat ≠ 0 := fun e =>
      _hc (by simpa using UInt64.toNat_inj.mp (e.trans UInt64.toNat_zero.symm))
    rw [Prod.lex_def]
    simp only [shift8]
    omega

/-- `q * a * 256 ^ k` added, from the byte i of a on. -/
def addMul (out : ByteArray) (a : @& ByteArray) (q : UInt64) (i k : USize) (c : UInt64) :
    ByteArray :=
  if h : i < a.usize then
    let t := q * (a.uget i (below h)).toUInt64 + c
    if g : k < out.usize then
      let t := t + (out.uget k (below g)).toUInt64
      addMul (out.uset k t.toUInt8 (below g)) a q (i + 1) (k + 1) (t >>> 8)
    else addMul (out.push t.toUInt8) a q (i + 1) (k + 1) (t >>> 8)
  else carryAt out k c
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have := below h
    rw [next h]
    omega

/-! ## A multiple taken away at a place -/

/-- `c * 256 ^ k` taken away, where x holds it. -/
def borrowAt (x : ByteArray) (k : USize) (c : UInt64) : ByteArray :=
  if c == 0 then x
  else
    if h : k < x.usize then
      let d := x.uget k (below h)
      borrowAt (x.uset k (d - c.toUInt8) (below h)) (k + 1) ((c + 255 - d.toUInt64) >>> 8)
    else x
termination_by x.size - k.toNat
decreasing_by
  have := below h
  rw [next h, uset_size]
  omega

/-- `q * b * 256 ^ k` taken away, from the byte i of b on, where x holds it. -/
def subMul (x : ByteArray) (b : @& ByteArray) (q : UInt64) (i k : USize) (c : UInt64) : ByteArray :=
  if h : i < b.usize then
    if g : k < x.usize then
      let s := q * (b.uget i (below h)).toUInt64 + c
      let d := x.uget k (below g)
      subMul (x.uset k (d - s.toUInt8) (below g)) b q (i + 1) (k + 1) ((s + 255 - d.toUInt64) >>> 8)
    else x
  else borrowAt x k c
termination_by b.size - i.toNat
decreasing_by
  have := below h
  rw [next h]
  omega

/-- What one byte of a difference is: the byte that stays + what the next one owes. -/
theorem borrow_step (s : UInt64) (d : UInt8) (hs : s.toNat + 255 < 2 ^ 64) :
    (d - s.toUInt8).toNat + s.toNat = d.toNat + 256 * ((s + 255 - d.toUInt64) >>> 8).toNat ∧
      ((s + 255 - d.toUInt64) >>> 8).toNat = (s.toNat + 255 - d.toNat) / 256 := by
  have hd := d.toNat_lt
  have e : ((s + 255 - d.toUInt64) >>> 8).toNat = (s.toNat + 255 - d.toNat) / 256 := by
    have plus : (s + 255).toNat = s.toNat + 255 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt hs
    rw [shift8, UInt64.toNat_sub_of_le, plus, UInt8.toNat_toUInt64]
    rw [UInt64.le_iff_toNat_le, plus, UInt8.toNat_toUInt64]
    omega
  refine ⟨?_, e⟩
  rw [e, UInt8.toNat_sub, byte_of]
  omega

/-- The value of one step of a difference. -/
theorem taken {x : ByteArray} {k : USize} (h : k.toNat < x.size) (s : UInt64)
    (hs : s.toNat + 255 < 2 ^ 64) :
    number (x.uset k (x.uget k h - s.toUInt8) h) + 256 ^ k.toNat * s.toNat =
      number x + 256 ^ (k.toNat + 1) * ((s + 255 - (x.uget k h).toUInt64) >>> 8).toNat := by
  have ⟨step, _⟩ := borrow_step s (x.uget k h) hs
  have set := number_uset x k (x.uget k h - s.toUInt8) h
  have e := congrArg (256 ^ k.toNat * ·) step
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one] at e
  omega

theorem zero_of {P s : Nat} {x n k : Nat} (small : x < 256 ^ n) (le : n ≤ k) (eq : P = 256 ^ k)
    (holds : P * s ≤ x) : s = 0 := by
  rcases s with _ | s
  · rfl
  · have : 256 ^ n ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) le
    rw [eq, Nat.mul_succ] at holds
    omega

theorem borrowAt_number (x : ByteArray) (k : USize) (c : UInt64) :
    c.toNat + 255 < 2 ^ 64 →
      x.size < 2 ^ 32 →
      256 ^ k.toNat * c.toNat ≤ number x →
      number (borrowAt x k c) + 256 ^ k.toNat * c.toNat = number x ∧
        (borrowAt x k c).size = x.size := by
  fun_induction borrowAt x k c with
  | case1 x k c hc =>
    intro _ _ _
    have : c.toNat = 0 := by
      rw [eq_of_beq hc]; rfl
    rw [this]
    exact ⟨rfl, rfl⟩
  | case2 x k c hc h d ih =>
    intro small hs holds
    have step :
      number (x.uset k (d - c.toUInt8) (below h)) + 256 ^ k.toNat * c.toNat =
        number x + 256 ^ (k.toNat + 1) * ((c + 255 - d.toUInt64) >>> 8).toNat :=
      taken (below h) c small
    have e : ((c + 255 - d.toUInt64) >>> 8).toNat = (c.toNat + 255 - d.toNat) / 256 :=
      (borrow_step c d small).2
    have hn := next h
    have ⟨ih1, ih2⟩ :=
      ih
        (by
          rw [e]; omega)
        (by
          rw [uset_size]; exact hs)
        (by
          rw [hn]; omega)
    rw [hn] at ih1
    exact ⟨by omega, by rw [ih2, uset_size]⟩
  | case3 x k c hc h =>
    intro _ hs holds
    have : c.toNat = 0 := zero_of (number_lt x) (past hs h) rfl holds
    rw [this]
    exact ⟨rfl, rfl⟩

theorem subMul_number (x : ByteArray) (b : ByteArray) (q : UInt64) (i k : USize) (c : UInt64)
    (hq : q.toNat < 2 ^ 48) :
    c.toNat ≤ q.toNat →
      b.size < 2 ^ 32 →
      x.size < 2 ^ 32 →
      256 ^ k.toNat * (q.toNat * above b i.toNat + c.toNat) ≤ number x →
      number (subMul x b q i k c) + 256 ^ k.toNat * (q.toNat * above b i.toNat + c.toNat) =
          number x ∧
        (subMul x b q i k c).size = x.size := by
  fun_induction subMul x b q i k c with
  | case1 x i k c h g s d ih =>
    intro hc hb hs holds
    have hi' := below h
    have ha := (b.uget i (below h)).toNat_lt
    have most : q.toNat * (b.uget i (below h)).toNat ≤ q.toNat * 255 :=
      Nat.mul_le_mul_left _ (by omega)
    have es : s.toNat = q.toNat * (b.uget i (below h)).toNat + c.toNat := by
      show (q * (b.uget i (below h)).toUInt64 + c).toNat = _
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
      rw [Nat.mod_eq_of_lt (show q.toNat * (b.uget i (below h)).toNat < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have small : s.toNat + 255 < 2 ^ 64 := by omega
    have step :
      number (x.uset k (d - s.toUInt8) (below g)) + 256 ^ k.toNat * s.toNat =
        number x + 256 ^ (k.toNat + 1) * ((s + 255 - d.toUInt64) >>> 8).toNat :=
      taken (below g) s small
    have e : ((s + 255 - d.toUInt64) >>> 8).toNat = (s.toNat + 255 - d.toNat) / 256 :=
      (borrow_step s d small).2
    have hn := next h
    have hm := next g
    have digit : above b i.toNat = (b.uget i (below h)).toNat + 256 * above b (i.toNat + 1) :=
      above_step b hi'
    have split :
      256 ^ k.toNat * (q.toNat * above b i.toNat + c.toNat) =
        256 ^ k.toNat * s.toNat + 256 ^ (k.toNat + 1) * (q.toNat * above b (i.toNat + 1)) := by
      rw [es, digit, Nat.pow_succ]
      grind
    rw [split] at holds ⊢
    have ⟨ih1, ih2⟩ :=
      ih
        (by
          rw [e]; omega)
        hb
        (by
          rw [uset_size]; exact hs)
        (by
          rw [hn, hm, Nat.mul_add]
          omega)
    rw [hn, hm, Nat.mul_add] at ih1
    exact ⟨by omega, by rw [ih2, uset_size]⟩
  | case2 x i k c h g =>
    intro _ _ hs holds
    have : q.toNat * above b i.toNat + c.toNat = 0 := zero_of (number_lt x) (past hs g) rfl holds
    rw [this]
    exact ⟨rfl, rfl⟩
  | case3 x i k c h =>
    intro hc hb hs holds
    rw [above_end b (past hb h), Nat.mul_zero, Nat.zero_add] at holds ⊢
    exact borrowAt_number x k c (by omega) hs holds

/-! ## The bytes that count -/

/-- The highest byte is not 0. -/
def Plain (a : ByteArray) : Prop := ∀ h : 0 < a.size, a[a.size - 1] ≠ 0

/-- The number of bytes below n up to the highest that is not 0. -/
def lengthFrom (a : @& ByteArray) (n : USize) : USize :=
  if h : n - 1 < a.usize then if a.uget (n - 1) (below h) == 0 then lengthFrom a (n - 1) else n
  else 0
termination_by n.toNat
decreasing_by
  have := back h
  omega

theorem lengthFrom_exact (a : ByteArray) (n : USize) (hs : a.size < 2 ^ 32) :
    n.toNat ≤ a.size →
      (lengthFrom a n).toNat ≤ n.toNat ∧
        lower a (lengthFrom a n).toNat = lower a n.toNat ∧
        ((lengthFrom a n).toNat = 0 ∨
          ∃ h : (lengthFrom a n).toNat - 1 < a.size,
            0 < (lengthFrom a n).toNat ∧ a[(lengthFrom a n).toNat - 1] ≠ 0) := by
  fun_induction lengthFrom a n with
  | case1 n h zero ih =>
    intro hn
    have e := back h
    have ⟨i1, i2, i3⟩ := ih (by omega)
    have step := lower_step a (below h)
    have z : (a[(n - 1).toNat]'(below h)).toNat = 0 := by
      have : a.uget (n - 1) (below h) = 0 := eq_of_beq zero
      exact congrArg UInt8.toNat this
    rw [z, Nat.mul_zero, Nat.add_zero, ← e] at step
    exact ⟨by omega, by rw [i2, step, Nat.add_zero], i3⟩
  | case2 n h zero =>
    intro hn
    have e := back h
    refine ⟨Nat.le_refl _, rfl, Or.inr ⟨by omega, by omega, ?_⟩⟩
    intro bad
    apply zero
    have : a.uget (n - 1) (below h) = 0 := by
      rw [← bad]
      show a[(n - 1).toNat] = a[n.toNat - 1]
      congr 1
      omega
    simpa using this
  | case3 n h =>
    intro hn
    rw [done hs hn h]
    exact ⟨Nat.le_refl _, rfl, Or.inl rfl⟩

/-- The bytes from i on up to n, with room for more. -/
def copy (a : @& ByteArray) (i n more : USize) : ByteArray :=
  a.copySlice i.toNat (ByteArray.emptyWithCapacity (n - i + more).toNat) 0 (n - i).toNat

theorem copy_list (a : ByteArray) (i n more : USize) (h : i.toNat ≤ n.toNat) :
    (copy a i n more).data.toList = (a.data.toList.drop i.toNat).take (n.toNat - i.toNat) := by
  have e : (n - i).toNat = n.toNat - i.toNat :=
    USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr h)
  rw [copy, e]
  simp [ByteArray.copySlice, ByteArray.emptyWithCapacity, List.extract_eq_take_drop]
  exact Or.inr (Nat.zero_le _)

theorem copy_low (a : ByteArray) (n more : USize) (h : n.toNat ≤ a.size) :
    number (copy a 0 n more) = lower a n.toNat ∧ (copy a 0 n more).size = n.toNat := by
  have e := copy_list a 0 n more (Nat.zero_le _)
  simp only [USize.toNat_zero, List.drop_zero, Nat.sub_zero] at e
  constructor
  · rw [number, e, lower]
  · rw [← length_eq, e]
    exact List.length_take_of_le h

theorem whole (a : ByteArray) (more : USize) (h : a.size < 2 ^ 32) :
    number (copy a 0 a.usize more) = number a ∧ (copy a 0 a.usize more).size = a.size := by
  have ⟨n, s⟩ := copy_low a a.usize more (usize_le a)
  rw [usize_eq h] at n s
  exact ⟨by rw [n, lower_size], s⟩

def trim (a : ByteArray) : ByteArray :=
  let n := lengthFrom a a.usize
  if n == a.usize then a else copy a 0 n 0

/-- A new array without a byte (a constant one would need a place that outlives the call). -/
def nothing (a : @& ByteArray) : ByteArray := copy a 0 0 0

theorem plain_least {a : ByteArray} (h : Plain a) (pos : 0 < a.size) :
    256 ^ (a.size - 1) ≤ number a := by
  have top := h pos
  have step := lower_step a (n := a.size - 1) (by omega)
  have e : a.size - 1 + 1 = a.size := by omega
  rw [e, lower_size] at step
  have : 1 ≤ (a[a.size - 1]).toNat := by
    rcases Nat.eq_zero_or_pos (a[a.size - 1]).toNat with z | z
    · exact absurd (UInt8.toNat_inj.mp (z.trans UInt8.toNat_zero.symm)) top
    · exact z
  have : 256 ^ (a.size - 1) * 1 ≤ 256 ^ (a.size - 1) * (a[a.size - 1]).toNat :=
    Nat.mul_le_mul_left _ this
  omega

/-! ## Order -/

/-- The order of what the bytes below n spell. -/
def compareFrom (a b : @& ByteArray) (n : USize) : Ordering :=
  if h : n - 1 < a.usize then
    if g : n - 1 < b.usize then
      let x := a.uget (n - 1) (below h)
      let y := b.uget (n - 1) (below g)
      if x == y then compareFrom a b (n - 1) else if x < y then .lt else .gt
    else .eq
  else .eq
termination_by n.toNat
decreasing_by
  have := back h
  omega

theorem compareFrom_exact (a b : ByteArray) (n : USize) (ha : a.size < 2 ^ 32)
    (hb : b.size < 2 ^ 32) :
    n.toNat ≤ a.size →
      n.toNat ≤ b.size → compareFrom a b n = Ord.compare (lower a n.toNat) (lower b n.toNat) := by
  fun_induction compareFrom a b n with
  | case1 n h g x y same ih =>
    intro ha hb
    have e := back h
    rw [ih (by omega) (by omega), e, lower_step a (below h), lower_step b (below g)]
    have : (a[(n - 1).toNat]'(below h)).toNat = (b[(n - 1).toNat]'(below g)).toNat :=
      congrArg UInt8.toNat (eq_of_beq same)
    rw [this, Nat.compare_eq_ite_lt, Nat.compare_eq_ite_lt]
    simp only [Nat.add_lt_add_iff_right]
  | case2 n h g x y other less =>
    intro ha hb
    have e := back h
    have l := UInt8.lt_iff_toNat_lt.mp less
    have la := lower_lt a (n - 1).toNat
    rw [e, lower_step a (below h), lower_step b (below g)]
    symm
    rw [Nat.compare_eq_lt]
    have :
      256 ^ (n - 1).toNat * ((a[(n - 1).toNat]'(below h)).toNat + 1) ≤
        256 ^ (n - 1).toNat * (b[(n - 1).toNat]'(below g)).toNat :=
      Nat.mul_le_mul_left _ l
    rw [Nat.mul_add] at this
    omega
  | case3 n h g x y other less =>
    intro ha hb
    have e := back h
    have l : y.toNat < x.toNat := by
      have n1 : ¬x.toNat < y.toNat := fun q => less (UInt8.lt_iff_toNat_lt.mpr q)
      have n2 : x.toNat ≠ y.toNat := fun q => other (by simpa using UInt8.toNat_inj.mp q)
      omega
    have lb := lower_lt b (n - 1).toNat
    rw [e, lower_step a (below h), lower_step b (below g)]
    symm
    rw [Nat.compare_eq_gt]
    have :
      256 ^ (n - 1).toNat * ((b[(n - 1).toNat]'(below g)).toNat + 1) ≤
        256 ^ (n - 1).toNat * (a[(n - 1).toNat]'(below h)).toNat :=
      Nat.mul_le_mul_left _ l
    rw [Nat.mul_add] at this
    omega
  | case4 n h g =>
    intro _ hn
    have e := back h
    have := past hb g
    omega
  | case5 n h =>
    intro hn _
    rw [done ha hn h]
    exact Eq.symm (Nat.compare_eq_eq.mpr rfl)

theorem isLT_iff {m n : Nat} : (Ord.compare m n).isLT = true ↔ m < n := by
  rw [Ordering.isLT_iff_eq_lt, Nat.compare_eq_lt]

/-! ## Windows -/

/-- The bytes from low up to i as a number, those of acc above them. -/
def window (a : @& ByteArray) (low i : USize) (acc : UInt64) : UInt64 :=
  if low < i then
    if h : i - 1 < a.usize then
      window a low (i - 1) (acc * 256 + (a.uget (i - 1) (below h)).toUInt64)
    else acc
  else acc
termination_by i.toNat
decreasing_by
  have := back h
  omega

theorem window_exact (a : ByteArray) (low i : USize) (acc : UInt64) (hs : a.size < 2 ^ 32) :
    ∀ r : Nat,
      acc.toNat < 256 ^ r →
        r + (i.toNat - low.toNat) ≤ 8 →
        low.toNat ≤ i.toNat →
        i.toNat ≤ a.size →
        lower a i.toNat + 256 ^ i.toNat * acc.toNat =
            lower a low.toNat + 256 ^ low.toNat * (window a low i acc).toNat ∧
          (window a low i acc).toNat < 256 ^ (r + (i.toNat - low.toNat)) := by
  fun_induction window a low i acc with
  | case1 i acc lt h ih =>
    intro r hr h8 hl hi
    have e := back h
    have lt' := USize.lt_iff_toNat_lt.mp lt
    have hd := (a.uget (i - 1) (below h)).toNat_lt
    have pow : 256 ^ (r + 1) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at pow
    have ha :
      (acc * 256 + (a.uget (i - 1) (below h)).toUInt64).toNat =
        acc.toNat * 256 + (a.uget (i - 1) (below h)).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
      have : (256 : UInt64).toNat = 256 := rfl
      rw [this, Nat.mod_eq_of_lt (show acc.toNat * 256 < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have ⟨i1, i2⟩ :=
      ih (r + 1)
        (by
          rw [ha, Nat.pow_succ]; omega)
        (by omega) (by omega) (by omega)
    have step := lower_step a (below h)
    rw [← i1, ha, e, step, Nat.pow_succ]
    refine
      ⟨?_, by
        have : r + 1 + ((i - 1).toNat - low.toNat) = r + ((i - 1).toNat + 1 - low.toNat) := by omega
        rw [← this]; exact i2⟩
    show _ + 256 ^ (i - 1).toNat * (a.uget (i - 1) (below h)).toNat + _ = _
    grind
  | case2 i acc lt h =>
    intro r hr h8 hl hi
    have := done hs hi h
    have := USize.lt_iff_toNat_lt.mp lt
    omega
  | case3 i acc lt =>
    intro r hr h8 hl hi
    have : ¬low.toNat < i.toNat := fun g => lt (USize.lt_iff_toNat_lt.mpr g)
    have e : low.toNat = i.toNat := by omega
    rw [e, Nat.sub_self]
    exact ⟨rfl, hr⟩

/-- The bytes from j on = those of a window + those above it. -/
theorem window_above (b : ByteArray) {j n : USize} (hs : b.size < 2 ^ 32) (hj : j.toNat ≤ n.toNat)
    (h8 : n.toNat ≤ j.toNat + 8) (hn : n.toNat ≤ b.size) :
    256 ^ j.toNat * above b j.toNat =
        256 ^ j.toNat * (window b j n 0).toNat + 256 ^ n.toNat * above b n.toNat ∧
      (window b j n 0).toNat < 256 ^ (n.toNat - j.toNat) := by
  have ⟨w, lt⟩ := window_exact b j n 0 hs 0 (by decide) (by omega) hj hn
  rw [zero_nat, Nat.mul_zero, Nat.add_zero] at w
  have e := lower_add b hn
  have e' := lower_add b (Nat.le_trans hj hn)
  rw [Nat.zero_add] at lt
  exact ⟨by omega, lt⟩

/-! ## Division -/

structure Division where
  quotient : ByteArray
  rest : ByteArray

structure Short where
  digits : ByteArray
  rest : UInt64

/-- The bytes of x below i, under `rest`, divided by d; the quotient stays in their place. -/
def divShort (x : ByteArray) (d : UInt64) (i : USize) (rest : UInt64) : Short :=
  if h : i - 1 < x.usize then
    let t := rest * 256 + (x.uget (i - 1) (below h)).toUInt64
    divShort (x.uset (i - 1) (t / d).toUInt8 (below h)) d (i - 1) (t % d)
  else ⟨x, rest⟩
termination_by i.toNat
decreasing_by
  have := back h
  omega

/-- What a step of the division rests on: `top` = one more than the five highest bytes of b spell, x
has nothing from the byte n on. -/
structure Ready (x b : ByteArray) (top : UInt64) (n : USize) : Prop where
  plain : Plain b
  long : 8 ≤ b.size
  fits : b.size < 2 ^ 32 ∧ x.size < 2 ^ 32
  inside : n.toNat ≤ x.size
  small : number x < 256 ^ n.toNat
  highest : top.toNat = above b (b.size - 5) + 1

/-- x, whose highest byte stands below n, is below b. -/
def smaller (x b : @& ByteArray) (n : USize) : Bool :=
  if n < b.usize then true else if b.usize < n then false else (compareFrom x b n).isLT

/-- The byte from which the highest of x are read: eight of them, or those from `low` on. -/
def start (n low : USize) : USize := if n - low < 8 then low else n - 8

theorem lower_whole {x : ByteArray} {n : Nat} (hn : n ≤ x.size) (small : number x < 256 ^ n) :
    lower x n = number x := by
  have e := lower_add x hn
  rcases Nat.eq_zero_or_pos (above x n) with z | z
  · rw [z] at e
    omega
  · have : 256 ^ n * 1 ≤ 256 ^ n * above x n := Nat.mul_le_mul_left _ z
    omega

section

variable {x b : ByteArray} {top : UInt64} {n : USize}

theorem Ready.length (h : Ready x b top n) :
    (lengthFrom x n).toNat ≤ x.size ∧
      number x < 256 ^ (lengthFrom x n).toNat ∧
      ((lengthFrom x n).toNat = 0 ∨ 256 ^ ((lengthFrom x n).toNat - 1) ≤ number x) := by
  have ⟨le, same, top⟩ := lengthFrom_exact x n h.fits.2 h.inside
  rw [lower_whole h.inside h.small] at same
  refine
    ⟨Nat.le_trans le h.inside, by
      rw [← same]; exact lower_lt _ _, ?_⟩
  rcases top with z | ⟨p, pos, top⟩
  · exact Or.inl z
  · refine Or.inr ?_
    have step := lower_step x p
    have e : (lengthFrom x n).toNat - 1 + 1 = (lengthFrom x n).toNat := by omega
    rw [e, same] at step
    have : 1 ≤ (x[(lengthFrom x n).toNat - 1]'p).toNat := by
      rcases Nat.eq_zero_or_pos (x[(lengthFrom x n).toNat - 1]'p).toNat with z | z
      · exact absurd (UInt8.toNat_inj.mp (z.trans UInt8.toNat_zero.symm)) top
      · exact z
    have := Nat.mul_le_mul_left (256 ^ ((lengthFrom x n).toNat - 1)) this
    omega

theorem Ready.smaller_iff (h : Ready x b top n) :
    smaller x b (lengthFrom x n) = true ↔ number x < number b := by
  have ⟨le, lt, least⟩ := h.length
  have bl :=
    plain_least h.plain
      (by
        have := h.long; omega)
  have bu := number_lt b
  have eb := usize_eq h.fits.1
  have := h.long
  rw [smaller]
  split
  · rename_i l
    rw [USize.lt_iff_toNat_lt, eb] at l
    have : 256 ^ (lengthFrom x n).toNat ≤ 256 ^ (b.size - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [true_iff]
    omega
  · rename_i l
    rw [USize.lt_iff_toNat_lt, eb] at l
    split
    · rename_i g
      rw [USize.lt_iff_toNat_lt, eb] at g
      have : 256 ^ b.size ≤ 256 ^ ((lengthFrom x n).toNat - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      simp only [Bool.false_eq_true, false_iff]
      omega
    · rename_i g
      rw [USize.lt_iff_toNat_lt, eb] at g
      have e : (lengthFrom x n).toNat = b.size := by omega
      rw [compareFrom_exact x b _ h.fits.2 h.fits.1 le (by omega), isLT_iff, lower_whole le lt, e,
        lower_size]

/-- The part of the quotient that a step takes: what the highest bytes of x hold of `top`. -/
def guess (x b : @& ByteArray) (top : UInt64) (n : USize) : UInt64 :=
  window x (start n (b.usize - 5)) n 0 / top

theorem Ready.place (h : Ready x b top n) (big : ¬smaller x b (lengthFrom x n) = true) :
    b.size ≤ (lengthFrom x n).toNat ∧
      (b.usize - 5).toNat = b.size - 5 ∧
      b.size - 5 ≤ (start (lengthFrom x n) (b.usize - 5)).toNat ∧
      (start (lengthFrom x n) (b.usize - 5)).toNat ≤ (lengthFrom x n).toNat ∧
      (lengthFrom x n).toNat ≤ (start (lengthFrom x n) (b.usize - 5)).toNat + 8 ∧
      ((start (lengthFrom x n) (b.usize - 5)).toNat = b.size - 5 ∨
        (start (lengthFrom x n) (b.usize - 5)).toNat + 8 = (lengthFrom x n).toNat) := by
  have eb := usize_eq h.fits.1
  have lg := h.long
  have e5 : (5 : USize).toNat = 5 := small_word (by decide)
  have e8 : (8 : USize).toNat = 8 := small_word (by decide)
  have low : (b.usize - 5).toNat = b.size - 5 := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), eb, e5]
  have ge : b.size ≤ (lengthFrom x n).toNat := by
    apply Nat.le_of_not_lt
    intro l
    apply big
    rw [smaller, ite_eq_left (USize.lt_iff_toNat_lt.mpr (by omega))]
  have sub : (lengthFrom x n - (b.usize - 5)).toNat = (lengthFrom x n).toNat - (b.size - 5) := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), low]
  refine ⟨ge, low, ?_⟩
  rw [start]
  split
  · rename_i g
    rw [USize.lt_iff_toNat_lt, sub, e8] at g
    omega
  · rename_i g
    rw [USize.lt_iff_toNat_lt, sub, e8] at g
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e8]
    omega

theorem Ready.guess_holds (h : Ready x b top n) (big : ¬smaller x b (lengthFrom x n) = true) :
    (guess x b top (lengthFrom x n)).toNat < 2 ^ 32 ∧
      256 ^ (start (lengthFrom x n) (b.usize - 5) - (b.usize - 5)).toNat *
          ((guess x b top (lengthFrom x n)).toNat * number b) ≤
        number x ∧
      (start (lengthFrom x n) (b.usize - 5) - (b.usize - 5)).toNat + b.size ≤ x.size := by
  have ⟨le, lt, _⟩ := h.length
  have ⟨ge, low, p1, p2, p3, p4⟩ := h.place big
  have lg := h.long
  have ⟨w, _⟩ :=
    window_exact x (start (lengthFrom x n) (b.usize - 5)) (lengthFrom x n) 0 h.fits.2 0 (by decide)
      (by omega) p2 le
  rw [zero_nat, Nat.mul_zero, Nat.add_zero, lower_whole le lt] at w
  have j :
    (start (lengthFrom x n) (b.usize - 5) - (b.usize - 5)).toNat =
      (start (lengthFrom x n) (b.usize - 5)).toNat - (b.size - 5) := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), low]
  have eb := lower_add b (n := b.size - 5) (by omega)
  have bl := lower_lt b (b.size - 5)
  have least := plain_least h.plain (by omega)
  -- the five highest bytes spell at least 256 ^ 4
  have high : 256 ^ 4 ≤ above b (b.size - 5) := by
    apply Nat.le_of_not_lt
    intro l
    have : 256 ^ (b.size - 5) * (above b (b.size - 5) + 1) ≤ 256 ^ (b.size - 5) * 256 ^ 4 :=
      Nat.mul_le_mul_left _ l
    rw [← Nat.pow_add, Nat.mul_add] at this
    have e : b.size - 5 + 4 = b.size - 1 := by omega
    rw [e] at this
    omega
  have g :
    (guess x b top (lengthFrom x n)).toNat =
      (window x (start (lengthFrom x n) (b.usize - 5)) (lengthFrom x n) 0).toNat / top.toNat :=
    UInt64.toNat_div _ _
  have wl := (window x (start (lengthFrom x n) (b.usize - 5)) (lengthFrom x n) 0).toNat_lt
  have ht := h.highest
  refine ⟨?_, ?_, by omega⟩
  · rw [g, Nat.div_lt_iff_lt_mul (show 0 < top.toNat by omega)]
    have : 2 ^ 32 * (256 ^ 4 + 1) ≤ 2 ^ 32 * top.toNat := Nat.mul_le_mul_left _ (by omega)
    omega
  · have part :
      (guess x b top (lengthFrom x n)).toNat * top.toNat ≤
        (window x (start (lengthFrom x n) (b.usize - 5)) (lengthFrom x n) 0).toNat := by
      rw [g]
      exact Nat.div_mul_le_self _ _
    have bt : number b ≤ 256 ^ (b.size - 5) * top.toNat := by
      rw [ht, Nat.mul_add]
      omega
    have e :
      (start (lengthFrom x n) (b.usize - 5)).toNat =
        (start (lengthFrom x n) (b.usize - 5)).toNat - (b.size - 5) + (b.size - 5) := by
      omega
    rw [j]
    calc
      _ ≤
          256 ^ ((start (lengthFrom x n) (b.usize - 5)).toNat - (b.size - 5)) *
            ((guess x b top (lengthFrom x n)).toNat * (256 ^ (b.size - 5) * top.toNat)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bt)
      _ =
          256 ^ (start (lengthFrom x n) (b.usize - 5)).toNat *
            ((guess x b top (lengthFrom x n)).toNat * top.toNat) :=
        by
        rw [e, Nat.pow_add, Nat.add_sub_cancel]
        grind
      _ ≤
          256 ^ (start (lengthFrom x n) (b.usize - 5)).toNat *
            (window x (start (lengthFrom x n) (b.usize - 5)) (lengthFrom x n) 0).toNat :=
        Nat.mul_le_mul_left _ part
      _ ≤ number x := by omega

/-- A step: `q * b` taken away at the byte j, where x holds it. -/
theorem Ready.step (h : Ready x b top n) {q : UInt64} {j : USize} (hq : q.toNat < 2 ^ 32)
    (holds : 256 ^ j.toNat * (q.toNat * number b) ≤ number x) :
    number (subMul x b q 0 j 0) + 256 ^ j.toNat * (q.toNat * number b) = number x ∧
      Ready (subMul x b q 0 j 0) b top (lengthFrom x n) := by
  have ⟨le, lt, _⟩ := h.length
  have ⟨v, s⟩ :=
    subMul_number x b q 0 j 0 (by omega) (Nat.zero_le _) h.fits.1 h.fits.2
      (by
        rw [zero_word, zero_nat, above_zero, Nat.add_zero]; exact holds)
  rw [zero_word, zero_nat, above_zero, Nat.add_zero] at v
  exact
    ⟨v,
      ⟨h.plain, h.long, by
        rw [s]; exact h.fits, by
        rw [s]; exact le, by omega, h.highest⟩⟩

theorem Ready.pos (h : Ready x b top n) : 0 < number b := by
  have :=
    plain_least h.plain
      (by
        have := h.long; omega)
  have : 0 < 256 ^ (b.size - 1) := Nat.pow_pos (by decide)
  omega

theorem Ready.one_holds (h : Ready x b top n) (big : ¬smaller x b (lengthFrom x n) = true) :
    256 ^ (0 : USize).toNat * ((1 : UInt64).toNat * number b) ≤ number x := by
  rw [h.smaller_iff] at big
  rw [zero_word, one_nat]
  omega

end

/-- q = the quotient so far, x = what is left to divide. -/
def divLong (x q : ByteArray) (b : @& ByteArray) (top : UInt64) (n : USize) (h : Ready x b top n) :
    Division :=
  let m := lengthFrom x n
  if big : smaller x b m then ⟨trim q, copy x 0 m 0⟩
  else
    let g := guess x b top m
    let j := start m (b.usize - 5) - (b.usize - 5)
    if zero : g == 0 then
      divLong (subMul x b 1 0 0 0) (carryAt q 0 1) b top m (h.step (by decide) (h.one_holds big)).2
    else
      divLong (subMul x b g 0 j 0) (carryAt q j g) b top m
        (h.step (h.guess_holds big).1 (h.guess_holds big).2.1).2
termination_by number x
decreasing_by
  · have := (h.step (by decide) (h.one_holds big)).1
    have := h.pos
    rw [zero_word, one_nat] at *
    omega
  · have := (h.step (h.guess_holds big).1 (h.guess_holds big).2.1).1
    have g0 : 0 < (guess x b top (lengthFrom x n)).toNat := by
      apply Nat.pos_of_ne_zero
      intro e
      exact
        zero
          (by
            show (guess x b top (lengthFrom x n) == 0) = true
            rw [beq_iff_eq]
            exact UInt64.toNat_inj.mp (e.trans zero_nat.symm))
    have :
      0 <
        256 ^ (start (lengthFrom x n) (b.usize - 5) - (b.usize - 5)).toNat *
          ((guess x b top (lengthFrom x n)).toNat * number b) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos g0 h.pos)
    omega

/-- m more bytes of 0. -/
def pad (out : ByteArray) (m : USize) : ByteArray :=
  if m == 0 then out else pad (out.push 0) (m - 1)
termination_by m.toNat
decreasing_by
  rename_i h
  have : m.toNat ≠ 0 := fun e =>
    h
      (by
        rw [beq_iff_eq]
        exact USize.toNat_inj.mp (e.trans zero_word.symm))
  have := back_of (n := m) (by omega)
  omega

/-- Together they fit a memory of 32-bit places. -/
def Fits (n : Nat) : Prop := n + 32 ≤ 2 ^ 32

theorem ready_first {a b : ByteArray} (hb : Plain b) (long : 8 ≤ b.size)
    (f : Fits (a.size + b.size)) :
    Ready (copy a 0 a.usize 0) b (window b (b.usize - 5) b.usize 0 + 1) a.usize := by
  rw [Fits] at f
  have ⟨n, s⟩ := whole a 0 (by omega)
  have ea := usize_eq (a := a) (by omega)
  have eb := usize_eq (a := b) (by omega)
  have e5 : (5 : USize).toNat = 5 := small_word (by decide)
  have low : (b.usize - 5).toNat = b.size - 5 := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), eb, e5]
  refine
    ⟨hb, long, by omega, by omega, by
      rw [n, ea]; exact number_lt a, ?_⟩
  have ⟨w, lt⟩ :=
    window_above b (j := b.usize - 5) (n := b.usize) (by omega) (by omega) (by omega) (usize_le b)
  rw [above_end b (Nat.le_of_eq eb.symm), Nat.mul_zero, Nat.add_zero, low] at w
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) w
  have : 256 ^ (b.usize.toNat - (b.usize - 5).toNat) ≤ 256 ^ 5 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt64.toNat_add, one_nat, ← e, Nat.mod_eq_of_lt (by omega)]

/-! ## The entries -/

/-- What a number object holds: plain bytes, no more than a memory of 32-bit places has. -/
structure Big where
  bytes : ByteArray
  plain : Plain bytes
  fits : bytes.size + 16 ≤ 2 ^ 31

theorem Big.small (a : Big) : a.bytes.size < 2 ^ 32 := by
  have := a.fits; omega

theorem Big.both (a b : Big) : Fits (a.bytes.size + b.bytes.size) := by
  have := a.fits
  have := b.fits
  rw [Fits]
  omega

def of (room : USize) (n : UInt64) : ByteArray :=
  trim (carryAt (ByteArray.emptyWithCapacity room.toNat) 0 n)

/-- The number modulo 2 ^ 64. -/
def low (a : @& Big) : UInt64 := window a.bytes 0 (if a.bytes.usize < 8 then a.bytes.usize else 8) 0

def compare (a b : @& Big) : Ordering :=
  if a.bytes.usize < b.bytes.usize then .lt
  else if b.bytes.usize < a.bytes.usize then .gt else compareFrom a.bytes b.bytes a.bytes.usize

def add (a b : @& Big) : ByteArray :=
  if a.bytes.usize < b.bytes.usize then
    trim (addMul (copy b.bytes 0 b.bytes.usize 1) a.bytes 1 0 0 0)
  else trim (addMul (copy a.bytes 0 a.bytes.usize 1) b.bytes 1 0 0 0)

/-- 0 where b is larger. -/
def sub (a b : @& Big) : ByteArray :=
  if (compare a b).isLT then nothing a.bytes
  else trim (subMul (copy a.bytes 0 a.bytes.usize 0) b.bytes 1 0 0 0)

/-- The end of the next six bytes. -/
def six (b : @& ByteArray) (j : USize) : USize := if b.usize - j < 6 then b.usize else j + 6

theorem six_exact {b : ByteArray} {j : USize} (h : j < b.usize) :
    j.toNat < (six b j).toNat ∧
      (six b j).toNat ≤ j.toNat + 6 ∧
      (six b j).toNat ≤ b.usize.toNat ∧
      ((six b j).toNat = b.usize.toNat ∨ (six b j).toNat = j.toNat + 6) := by
  have lt := USize.lt_iff_toNat_lt.mp h
  have e : (b.usize - j).toNat = b.usize.toNat - j.toNat :=
    USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (Nat.le_of_lt lt))
  have s : (6 : USize).toNat = 6 := small_word (by decide)
  rw [six]
  split
  · rename_i g
    rw [USize.lt_iff_toNat_lt, s, e] at g
    omega
  · rename_i g
    rw [USize.lt_iff_toNat_lt, s, e] at g
    have := b.usize.toNat_lt_two_pow_numBits
    have : (j + 6).toNat = j.toNat + 6 := by
      rw [USize.toNat_add, s]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- `a * b` added from the byte j of b on, six bytes of b at a time. -/
def mulFrom (out : ByteArray) (a b : @& ByteArray) (j : USize) : ByteArray :=
  if j < b.usize then mulFrom (addMul out a (window b j (six b j) 0) 0 j 0) a b (six b j) else out
termination_by b.size - j.toNat
decreasing_by
  rename_i h
  have := below h
  have := six_exact h
  omega

def mul (a b : @& Big) : ByteArray :=
  let out := copy a.bytes 0 0 (a.bytes.usize + b.bytes.usize)
  if a.bytes.usize < b.bytes.usize then trim (mulFrom out b.bytes a.bytes 0)
  else trim (mulFrom out a.bytes b.bytes 0)

theorem long_of {b : ByteArray} (hs : b.size < 2 ^ 32) (h : ¬b.usize < 8) : 8 ≤ b.size := by
  have e8 : (8 : USize).toNat = 8 := small_word (by decide)
  rw [USize.lt_iff_toNat_lt, usize_eq hs, e8] at h
  omega

def divide (a b : @& Big) : Division :=
  let n := a.bytes.usize
  let m := b.bytes.usize
  if m == 0 || n < m then ⟨nothing a.bytes, copy a.bytes 0 n 0⟩
  else
    if short : m < 8 then
      let r := divShort (copy a.bytes 0 n 0) (window b.bytes 0 m 0) n 0
      ⟨trim r.digits, of m r.rest⟩
    else
      divLong (copy a.bytes 0 n 0) (pad (nothing a.bytes) (n - m + 1)) b.bytes
        (window b.bytes (m - 5) m 0 + 1) n (ready_first b.plain (long_of b.small short) (a.both b))

/-- a times 2 ^ s. -/
def up (a : @& Big) (s : UInt64) : ByteArray :=
  let w := (s >>> 3).toUSize
  trim (addMul (pad (nothing a.bytes) w) a.bytes (1 <<< (s &&& 7)) 0 w 0)

/-- As `divShort` by the power of two d = 2 ^ s, without a division. -/
def downFrom (x : ByteArray) (s d : UInt64) (i : USize) (rest : UInt64) : ByteArray :=
  if h : i - 1 < x.usize then
    let t := rest * 256 + (x.uget (i - 1) (below h)).toUInt64
    downFrom (x.uset (i - 1) (t >>> s).toUInt8 (below h)) s d (i - 1) (t &&& (d - 1))
  else x
termination_by i.toNat
decreasing_by
  have := back h
  omega

/-- a / 2 ^ t. A t of more than eight bytes leaves nothing: no array has 2 ^ 64 bits. -/
def down (a t : @& Big) : ByteArray :=
  let n := a.bytes.usize
  if 8 < t.bytes.usize then nothing a.bytes
  else
    let s := window t.bytes 0 t.bytes.usize 0
    let w := s >>> 3
    if w < n.toUInt64 then
      let w := w.toUSize
      trim (downFrom (copy a.bytes w n 0) (s &&& 7) (1 <<< (s &&& 7)) (n - w) 0)
    else nothing a.bytes

/-- In place: of each byte of out + the one of b beside it (0 past its end) the bits that stand in
both, where `both` has them, + those that stand in one, where `one` has them. -/
def bitsFrom (out : ByteArray) (b : @& ByteArray) (both one : UInt8) (k : USize) : ByteArray :=
  if h : k < out.usize then
    let x := out.uget k (below h)
    let y := if g : k < b.usize then b.uget k (below g) else 0
    bitsFrom (out.uset k ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)) (below h)) b both one (k + 1)
  else out
termination_by out.size - k.toNat
decreasing_by
  have := below h
  rw [next h, uset_size]
  omega

def bits (a b : @& ByteArray) (both one : UInt8) : ByteArray :=
  if a.usize < b.usize then trim (bitsFrom (copy b 0 b.usize 0) a both one 0)
  else trim (bitsFrom (copy a 0 a.usize 0) b both one 0)

def land (a b : @& Big) : ByteArray := bits a.bytes b.bytes 255 0

def lor (a b : @& Big) : ByteArray := bits a.bytes b.bytes 255 255

def xor (a b : @& Big) : ByteArray := bits a.bytes b.bytes 0 255

def log2 (a : @& Big) : UInt64 :=
  let n := a.bytes.usize
  if h : n - 1 < a.bytes.usize then
    (n - 1).toUInt64 * 8 + (a.bytes.uget (n - 1) (below h)).log2.toUInt64
  else 0

/-- The zeros below the lowest one bit, from the byte i on. -/
def zerosFrom (a : @& ByteArray) (i : USize) : UInt64 :=
  if h : i < a.usize then
    let x := a.uget i (below h)
    if x == 0 then zerosFrom a (i + 1) else i.toUInt64 * 8 + (x &&& (0 - x)).log2.toUInt64
  else 0
termination_by a.size - i.toNat
decreasing_by
  have := below h
  rw [next h]
  omega

def trailing (a : @& Big) : UInt64 := zerosFrom a.bytes 0

/-! ## Powers, divisors, digits -/

/-- acc = a power of a modulo m; the j lowest bits of an exponent's byte more, the highest first. -/
def powerByte (a m : @& Nat) (byte j : UInt8) (acc : Nat) : Nat :=
  if j == 0 then acc
  else
    let acc := acc * acc % m
    powerByte a m byte (j - 1) (if (byte >>> (j - 1)) &&& 1 == 0 then acc else acc * a % m)
termination_by j.toNat
decreasing_by
  rename_i h
  have ne : j.toNat ≠ 0 := fun e =>
    h
      (by
        rw [beq_iff_eq]
        exact UInt8.toNat_inj.mp (e.trans UInt8.toNat_zero.symm))
  have one : (1 : UInt8).toNat = 1 := rfl
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by omega)), one]
  omega

/-- acc = a power of a modulo m; the bytes of e below i more, the highest first. -/
def powerFrom (a m : @& Nat) (e : @& ByteArray) (i : USize) (acc : Nat) : Nat :=
  if h : i - 1 < e.usize then
    powerFrom a m e (i - 1) (powerByte a m (e.uget (i - 1) (below h)) 8 acc)
  else acc
termination_by i.toNat
decreasing_by
  have := back h
  omega

/-- a ^ e modulo m; a ^ e where m = 0. -/
def power (a : @& Nat) (e : @& Big) (m : @& Nat) : Nat :=
  powerFrom a m e.bytes e.bytes.usize (1 % m)

def gcd (a b : Nat) : Nat := if b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

def decimalFrom (s : @& ByteArray) (i : USize) (acc : Nat) : Nat :=
  if h : i < s.usize then decimalFrom s (i + 1) (acc * 10 + (s.uget i (below h) - 48).toNat)
  else acc
termination_by s.size - i.toNat
decreasing_by
  have := below h
  rw [next h]
  omega

def decimal (s : @& ByteArray) : Nat := decimalFrom s 0 0

/-! ## Integers -/

/-- A sign + an amount; the sign of the amount 0 means nothing. -/
structure Signed where
  amount : Nat
  negative : Bool

def iadd (x : Bool) (a : @& Nat) (y : Bool) (b : @& Nat) : Signed :=
  if x == y then ⟨a + b, x⟩ else if a < b then ⟨b - a, y⟩ else ⟨a - b, x⟩

def isub (x : Bool) (a : @& Nat) (y : Bool) (b : @& Nat) : Signed := iadd x a (!y) b

def ineg (x : Bool) (a : Nat) : Signed := ⟨a, !x⟩

def imul (x : Bool) (a : @& Nat) (y : Bool) (b : @& Nat) : Signed := ⟨a * b, x != y⟩

/-- Rounded towards 0. -/
def itdiv (x : Bool) (a : @& Nat) (y : Bool) (b : @& Nat) : Signed := ⟨a / b, x != y⟩

def itmod (x : Bool) (a : @& Nat) (b : @& Nat) : Signed := ⟨a % b, x⟩

/-- Rounded so that the rest is not negative; 0 where b = 0. -/
def iediv (x : Bool) (a : @& Nat) (y : Bool) (b : @& Nat) : Signed :=
  ⟨if x && b != 0 then (a + b - 1) / b else a / b, x != y⟩

/-- The rest that is not negative; the dividend where b = 0. -/
def iemod (x : Bool) (a : @& Nat) (b : @& Nat) : Signed :=
  let r := a % b
  if x then if b == 0 then ⟨r, true⟩ else if r == 0 then ⟨r, false⟩ else ⟨b - r, false⟩
  else ⟨r, false⟩

def icompare (x : Bool) (a : @& Nat) (y : Bool) (b : @& Nat) : Ordering :=
  if a == b && (x == y || a == 0) then .eq
  else if x then (if y && a < b then .gt else .lt) else if y || b < a then .gt else .lt

/-- The value modulo 2 ^ 64. -/
def ilow (x : Bool) (d : @& Big) : UInt64 := if x then 0 - low d else low d

end FvdepCore.Wasm.Number
