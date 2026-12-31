import FvdepAudit.Wasm.Number.Proof.Rows

/-! Shifts, bit operations, counts of bits (contract U27 N). -/

namespace FvdepAudit.Wasm.Number.Proof

open FvdepCore.Wasm.Number

theorem shift_word (s : UInt64) :
    ((1 : UInt64) <<< (s &&& 7)).toNat = 2 ^ (s.toNat % 8) ∧ (s &&& 7).toNat = s.toNat % 8 := by
  have e : (s &&& 7).toNat = s.toNat % 8 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod s.toNat 3
  have lt : s.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  refine ⟨?_, e⟩
  rw [UInt64.toNat_shiftLeft, e, Nat.mod_eq_of_lt (show s.toNat % 8 < 64 by omega), one_nat,
    Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.mod_eq_of_lt
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem third (s : UInt64) : (s >>> 3).toNat = s.toNat / 8 := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow _ 3

theorem word_of {w : UInt64} (h : w.toNat < 2 ^ 32) : w.toUSize.toNat = w.toNat := by
  rw [UInt64.toNat_toUSize]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h word_bits)

theorem pow_split (s : Nat) : 256 ^ (s / 8) * 2 ^ (s % 8) = 2 ^ s := by
  have : (256 : Nat) = 2 ^ 8 := by decide
  rw [this, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]

theorem up_number (a : Big) (s : UInt64) (h : s.toNat < 2 ^ 34) :
    number (up a s) = number a.bytes * 2 ^ s.toNat ∧ Plain (up a s) := by
  have fits := a.fits
  have w : (s >>> 3).toUSize.toNat = s.toNat / 8 := by
    rw [word_of
        (by
          rw [third]; omega),
      third]
  have ⟨one, _⟩ := shift_word s
  have small : 2 ^ (s.toNat % 8) < 2 ^ 48 := Nat.pow_lt_pow_right (by decide) (by omega)
  have ⟨pn, ps⟩ := pad_exact (nothing a.bytes) (s >>> 3).toUSize
  have ⟨nn, ns⟩ := nothing_exact a.bytes
  rw [nn] at pn
  rw [ns, Nat.zero_add, w] at ps
  have n :=
    addMul_number (pad (nothing a.bytes) (s >>> 3).toUSize) a.bytes (1 <<< (s &&& 7)) 0
      (s >>> 3).toUSize 0
      (by
        rw [one]; exact small)
      (Nat.zero_le _) (by omega)
      (by
        rw [zero_word]; omega)
      (by omega)
  have z :=
    addMul_size (pad (nothing a.bytes) (s >>> 3).toUSize) a.bytes (1 <<< (s &&& 7)) 0
      (s >>> 3).toUSize 0
      (by
        rw [one]; exact small)
      (Nat.zero_le _) (by omega)
      (by
        rw [zero_word]; omega)
      (by omega)
  rw [zero_word] at z
  rw [zero_word, zero_nat, above_zero, pn, one, w, Nat.zero_add, Nat.add_zero, ← Nat.mul_assoc,
    pow_split, Nat.mul_comm] at n
  have ⟨t, p, _⟩ :=
    trim_exact _
      (show
        (addMul (pad (nothing a.bytes) (s >>> 3).toUSize) a.bytes (1 <<< (s &&& 7)) 0
              (s >>> 3).toUSize 0).size <
          2 ^ 32
        by omega)
  exact
    ⟨by
      simp only [up]; rw [t, n], p⟩

theorem downFrom_eq (x : ByteArray) (s d : UInt64) (i : USize) (rest : UInt64) (hs : s.toNat < 64)
    (hd : d.toNat = 2 ^ s.toNat) : downFrom x s d i rest = (divShort x d i rest).digits := by
  have sh (t : UInt64) : t >>> s = t / d := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, UInt64.toNat_div, hd, Nat.mod_eq_of_lt hs,
      Nat.shiftRight_eq_div_pow]
  have ma (t : UInt64) : t &&& (d - 1) = t % d := by
    apply UInt64.toNat_inj.mp
    have : (d - 1).toNat = 2 ^ s.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _
          (UInt64.le_iff_toNat_le.mpr
            (by
              rw [one_nat, hd]
              exact Nat.pow_pos (by decide))),
        hd, one_nat]
    rw [UInt64.toNat_and, UInt64.toNat_mod, this, hd, Nat.and_two_pow_sub_one_eq_mod]
  fun_induction downFrom x s d i rest with
  | case1 x i rest h t ih =>
    rw [divShort, dite_eq_left h]
    simp only [sh, ma] at ih ⊢
    exact ih
  | case2 x i rest h => rw [divShort, dite_eq_right h]

theorem nothing_left {n s w : Nat} {x : Nat} (hx : x < 256 ^ n) (hw : n ≤ w) (hs : 8 * w ≤ s) :
    x / 2 ^ s = 0 := by
  apply Nat.div_eq_of_lt
  have e : (256 : Nat) = 2 ^ 8 := by decide
  rw [e, ← Nat.pow_mul] at hx
  exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))

theorem down_number (a t : Big) :
    number (down a t) = number a.bytes / 2 ^ number t.bytes ∧ Plain (down a t) := by
  have sa := a.small
  have st := t.small
  have fits := a.fits
  have ea := usize_eq sa
  have et := usize_eq st
  have al := number_lt a.bytes
  have ⟨nn, ns⟩ := nothing_exact a.bytes
  have np := plain_nothing a.bytes
  have e8 : (8 : USize).toNat = 8 := small_word (by decide)
  simp only [down]
  split
  · rename_i h
    rw [USize.lt_iff_toNat_lt, et, e8] at h
    have least := plain_least t.plain (by omega)
    have : 256 ^ 8 ≤ 256 ^ (t.bytes.size - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨?_, np⟩
    rw [nn, nothing_left al (Nat.le_refl _) (by omega)]
  · rename_i h
    rw [USize.lt_iff_toNat_lt, et, e8] at h
    have ⟨w, _⟩ :=
      window_exact t.bytes 0 t.bytes.usize 0 st 0 (by decide)
        (by
          rw [zero_word]; omega)
        (by
          rw [zero_word]; omega)
        (usize_le _)
    have z : lower t.bytes 0 = 0 := rfl
    rw [zero_nat, Nat.mul_zero, Nat.add_zero, zero_word, Nat.pow_zero, Nat.one_mul, z, Nat.zero_add,
      et, lower_size] at w
    rw [w]
    generalize window t.bytes 0 t.bytes.usize 0 = s
    have en : a.bytes.usize.toUInt64.toNat = a.bytes.size := by rw [USize.toNat_toUInt64, ea]
    split
    · rename_i g
      rw [UInt64.lt_iff_toNat_lt, third, en] at g
      have ew : (s >>> 3).toUSize.toNat = s.toNat / 8 := by
        rw [word_of
            (by
              rw [third]; omega),
          third]
      have sub : (a.bytes.usize - (s >>> 3).toUSize).toNat = a.bytes.size - s.toNat / 8 := by
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), ea, ew]
      have ⟨one, seven⟩ := shift_word s
      have l := copy_list a.bytes (s >>> 3).toUSize a.bytes.usize 0 (by omega)
      rw [ew, ea,
        List.take_of_length_le
          (by
            rw [List.length_drop, length_eq]; omega)] at l
      have cn :
        number (copy a.bytes (s >>> 3).toUSize a.bytes.usize 0) = above a.bytes (s.toNat / 8) := by
        rw [number, l, above]
      have cs :
        (copy a.bytes (s >>> 3).toUSize a.bytes.usize 0).size = a.bytes.size - s.toNat / 8 := by
        rw [← length_eq, l, List.length_drop, length_eq]
      have lt8 : s.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
      have p1 : 0 < 2 ^ (s.toNat % 8) := Nat.pow_pos (by decide)
      have p2 : 2 ^ (s.toNat % 8) < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) (by omega)
      have ⟨q, _, dz⟩ :=
        divShort_exact (copy a.bytes (s >>> 3).toUSize a.bytes.usize 0) (1 <<< (s &&& 7))
          (a.bytes.usize - (s >>> 3).toUSize) 0
          (by
            rw [one]; exact ⟨p1, p2⟩)
          (by
            rw [zero_nat, one]; exact p1)
          (by omega) (by omega)
      rw [zero_nat, Nat.zero_mul, Nat.zero_add, one, sub, ← cs, lower_size,
        above_end _ (Nat.le_refl _), Nat.mul_zero, Nat.zero_add, cn] at q
      rw [downFrom_eq _ _ _ _ _
          (by
            rw [seven]; omega)
          (by rw [one, seven])]
      have ⟨t, p, _⟩ :=
        trim_exact
          (divShort (copy a.bytes (s >>> 3).toUSize a.bytes.usize 0) (1 <<< (s &&& 7))
              (a.bytes.usize - (s >>> 3).toUSize) 0).digits
          (by omega)
      refine ⟨?_, p⟩
      rw [t, q, ← pow_split s.toNat, ← Nat.div_div_eq_div_mul]
      congr 1
      have e := lower_add a.bytes (n := s.toNat / 8) (by omega)
      have low := lower_lt a.bytes (s.toNat / 8)
      rw [← e, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt low,
        Nat.zero_add]
    · rename_i g
      rw [UInt64.lt_iff_toNat_lt, third, en] at g
      refine ⟨?_, np⟩
      rw [nn, nothing_left al (Nat.le_of_not_lt g) (by omega)]

theorem bitsFrom_exact {op : Nat → Nat → Nat} {both one : UInt8} (zero : op 0 0 = 0)
    (step :
      ∀ (x y : UInt8) (u v : Nat),
        op (x.toNat + 256 * u) (y.toNat + 256 * v) =
          ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)).toNat + 256 * op u v)
    (out b : ByteArray) (k : USize) (hb : b.size < 2 ^ 32) :
    out.size < 2 ^ 32 →
      b.size ≤ out.size →
      k.toNat ≤ out.size →
      number (bitsFrom out b both one k) =
          lower out k.toNat + 256 ^ k.toNat * op (above out k.toNat) (above b k.toNat) ∧
        (bitsFrom out b both one k).size = out.size := by
  fun_induction bitsFrom out b both one k with
  | case1 out k h x y ih =>
    intro hs le hk
    have hk' := below h
    have hn := next h
    have ⟨i1, i2⟩ :=
      ih
        (by
          rw [uset_size]; exact hs)
        (by
          rw [uset_size]; exact le)
        (by
          rw [uset_size, hn]; omega)
    have hb' : above b k.toNat = y.toNat + 256 * above b (k.toNat + 1) := by
      show above b k.toNat = (if g : k < b.usize then b.uget k (below g) else 0).toNat + _
      split
      · rename_i g
        exact above_step b (below g)
      · rename_i g
        have := past hb g
        rw [above_end b this, above_end b (Nat.le_succ_of_le this)]
        rfl
    have ho : above out k.toNat = x.toNat + 256 * above out (k.toNat + 1) := above_step out hk'
    have lo :
      lower (out.uset k ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)) (below h)) (k.toNat + 1) =
        lower out k.toNat + 256 ^ k.toNat * ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)).toNat := by
      have s :=
        lower_step (out.uset k ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)) (below h)) (n :=
          k.toNat)
          (by
            rw [uset_size]; exact hk')
      rw [s]
      have l :
        lower (out.uset k ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)) (below h)) k.toNat =
          lower out k.toNat :=
        lower_set out (below h) _
      rw [l]
      congr 3
      exact Array.getElem_set_self hk'
    have hi :
      above (out.uset k ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)) (below h)) (k.toNat + 1) =
        above out (k.toNat + 1) := by
      show value ((out.data.set k.toNat _ hk').toList.drop (k.toNat + 1)) = _
      rw [Array.toList_set, List.drop_set_of_lt (Nat.lt_succ_self _)]
      rfl
    rw [hn, lo, hi] at i1
    refine ⟨?_, by rw [i2, uset_size]⟩
    rw [i1, ho, hb', step, Nat.pow_succ]
    grind
  | case2 out k h =>
    intro hs le hk
    have := past hs h
    have e : k.toNat = out.size := Nat.le_antisymm hk this
    rw [above_end out this, above_end b (Nat.le_trans le this), zero, e, lower_size]
    exact ⟨rfl, rfl⟩

theorem bits_exact {op : Nat → Nat → Nat} {both one : UInt8} (zero : op 0 0 = 0)
    (comm : ∀ m n, op m n = op n m)
    (step :
      ∀ (x y : UInt8) (u v : Nat),
        op (x.toNat + 256 * u) (y.toNat + 256 * v) =
          ((x &&& y &&& both) ||| ((x ^^^ y) &&& one)).toNat + 256 * op u v)
    {a b : ByteArray} (sa : a.size < 2 ^ 32) (sb : b.size < 2 ^ 32) :
    number (bits a b both one) = op (number a) (number b) ∧ Plain (bits a b both one) := by
  have key :
    ∀ c d : ByteArray,
      c.size < 2 ^ 32 →
        d.size < 2 ^ 32 →
        d.size ≤ c.size →
        number (trim (bitsFrom (copy c 0 c.usize 0) d both one 0)) = op (number c) (number d) ∧
          Plain (trim (bitsFrom (copy c 0 c.usize 0) d both one 0)) := by
    intro c d sc sd le
    have ⟨n, s⟩ := whole c 0 sc
    have ⟨v, z⟩ :=
      bitsFrom_exact zero step (copy c 0 c.usize 0) d 0 sd (by omega) (by omega)
        (by
          rw [zero_word]; omega)
    have l0 : lower (copy c 0 c.usize 0) 0 = 0 := rfl
    rw [zero_word, l0, Nat.pow_zero, Nat.one_mul, Nat.zero_add, above_zero, above_zero, n] at v
    have ⟨t, p, _⟩ := trim_exact (bitsFrom (copy c 0 c.usize 0) d both one 0) (by omega)
    exact ⟨by rw [t, v], p⟩
  rw [bits]
  split
  · rename_i h
    rw [USize.lt_iff_toNat_lt, usize_eq sa, usize_eq sb] at h
    rw [comm]
    exact key b a sb sa (by omega)
  · rename_i h
    rw [USize.lt_iff_toNat_lt, usize_eq sa, usize_eq sb] at h
    exact key a b sa sb (by omega)

theorem testBit_byte (x : UInt8) (u i : Nat) :
    (x.toNat + 256 * u).testBit i = if i < 8 then x.toNat.testBit i else u.testBit (i - 8) := by
  rw [Nat.add_comm]
  exact Nat.testBit_two_pow_mul_add u (i := 8) x.toNat_lt i

theorem ones {i : Nat} (h : i < 8) : (255 : UInt8).toNat.testBit i = true := by
  have all : ∀ i < 8, Nat.testBit 255 i = true := by decide
  exact all i h

theorem noughts (i : Nat) : (0 : UInt8).toNat.testBit i = false := Nat.zero_testBit i

theorem land_step (x y : UInt8) (u v : Nat) :
    (x.toNat + 256 * u) &&& (y.toNat + 256 * v) =
      ((x &&& y &&& 255) ||| ((x ^^^ y) &&& 0)).toNat + 256 * (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_byte, testBit_byte, testBit_byte, Nat.testBit_and]
  split
  · rename_i h
    simp only [UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_xor, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_xor, ones h, noughts, Bool.and_true, Bool.and_false, Bool.or_false]
  · rfl

theorem lor_step (x y : UInt8) (u v : Nat) :
    (x.toNat + 256 * u) ||| (y.toNat + 256 * v) =
      ((x &&& y &&& 255) ||| ((x ^^^ y) &&& 255)).toNat + 256 * (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_byte, testBit_byte, testBit_byte, Nat.testBit_or]
  split
  · rename_i h
    simp only [UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_xor, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_xor, ones h, Bool.and_true]
    cases x.toNat.testBit i <;> cases y.toNat.testBit i <;> rfl
  · rfl

theorem xor_step (x y : UInt8) (u v : Nat) :
    (x.toNat + 256 * u) ^^^ (y.toNat + 256 * v) =
      ((x &&& y &&& 0) ||| ((x ^^^ y) &&& 255)).toNat + 256 * (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_byte, testBit_byte, testBit_byte, Nat.testBit_xor]
  split
  · rename_i h
    simp only [UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_xor, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_xor, ones h, noughts, Bool.and_true, Bool.and_false, Bool.false_or]
  · rfl

theorem land_number (a b : Big) :
    number (land a b) = number a.bytes &&& number b.bytes ∧ Plain (land a b) :=
  bits_exact rfl Nat.and_comm land_step a.small b.small

theorem lor_number (a b : Big) :
    number (lor a b) = number a.bytes ||| number b.bytes ∧ Plain (lor a b) :=
  bits_exact rfl Nat.or_comm lor_step a.small b.small

theorem xor_number (a b : Big) :
    number (xor a b) = number a.bytes ^^^ number b.bytes ∧ Plain (xor a b) :=
  bits_exact rfl Nat.xor_comm xor_step a.small b.small

theorem count_word {i : USize} (h : i.toNat < 2 ^ 32) (c : UInt8) (hc : c.toNat < 8) :
    (i.toUInt64 * 8 + c.toUInt64).toNat = 8 * i.toNat + c.toNat := by
  have e : (8 : UInt64).toNat = 8 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_mul, USize.toNat_toUInt64, UInt8.toNat_toUInt64, e,
    Nat.mod_eq_of_lt (show i.toNat * 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem log_nat (x : UInt8) : x.log2.toNat = x.toNat.log2 := rfl

theorem byte_log (x : UInt8) : x.log2.toNat < 8 := by
  rw [log_nat]
  rcases Nat.eq_zero_or_pos x.toNat with e | e
  · rw [e]
    decide
  · exact (Nat.log2_lt (by omega)).mpr x.toNat_lt

theorem log2_number (a : Big) : (log2 a).toNat = (number a.bytes).log2 := by
  have sa := a.small
  have ea := usize_eq sa
  simp only [log2]
  split
  · rename_i h
    have e := back h
    have hk := below h
    have top : a.bytes[a.bytes.size - 1]'(by omega) ≠ 0 := a.plain (by omega)
    have ei : (a.bytes.usize - 1).toNat = a.bytes.size - 1 := by omega
    have same :
      a.bytes.uget (a.bytes.usize - 1) (below h) = a.bytes[a.bytes.size - 1]'(by omega) := by
      show a.bytes[(a.bytes.usize - 1).toNat] = _
      congr 1
    have tn : (a.bytes[a.bytes.size - 1]'(by omega)).toNat ≠ 0 := fun z =>
      top (UInt8.toNat_inj.mp (z.trans UInt8.toNat_zero.symm))
    rw [count_word (by omega) _ (byte_log _), same, log_nat, ei]
    have step := lower_step a.bytes (n := a.bytes.size - 1) (by omega)
    have es : a.bytes.size - 1 + 1 = a.bytes.size := by omega
    rw [es, lower_size] at step
    have low := lower_lt a.bytes (a.bytes.size - 1)
    generalize (a.bytes[a.bytes.size - 1]'(by omega)).toNat = t at step tn ⊢
    have pos : 0 < 256 ^ (a.bytes.size - 1) := Nat.pow_pos (by decide)
    have t1 : 256 ^ (a.bytes.size - 1) * 1 ≤ 256 ^ (a.bytes.size - 1) * t :=
      Nat.mul_le_mul_left _ (by omega)
    symm
    rw [Nat.log2_eq_iff (by omega)]
    have two : (256 : Nat) = 2 ^ 8 := by decide
    have l1 := Nat.log2_self_le tn
    have l2 := Nat.lt_log2_self (n := t)
    have p : ∀ k, 2 ^ (8 * (a.bytes.size - 1) + k) = 256 ^ (a.bytes.size - 1) * 2 ^ k := by
      intro k
      rw [Nat.pow_add, Nat.pow_mul, ← two]
    constructor
    · rw [p]
      have := Nat.mul_le_mul_left (256 ^ (a.bytes.size - 1)) l1
      omega
    · rw [Nat.add_assoc, p]
      have := Nat.mul_le_mul_left (256 ^ (a.bytes.size - 1)) l2
      rw [Nat.succ_eq_add_one, Nat.mul_add] at this
      omega
  · rename_i h
    have := done sa (usize_le _) h
    have z : number a.bytes = 0 := by
      have := number_lt a.bytes
      have e : a.bytes.size = 0 := by omega
      rw [e] at this
      omega
    rw [z]
    rfl

set_option maxRecDepth 10000 in
theorem byte_zeros (x : UInt8) : x ≠ 0 → (x &&& (0 - x)).log2.toNat = x.toNat.trailingZeros := by
  have h :
    ∀ n : Fin 256,
      n.val.toUInt8 ≠ 0 →
        (n.val.toUInt8 &&& (0 - n.val.toUInt8)).log2.toNat = n.val.toUInt8.toNat.trailingZeros := by
    decide
  simpa using h ⟨x.toNat, x.toNat_lt⟩

theorem trailing_shift {n : Nat} (h : n ≠ 0) : ∀ k, (2 ^ k * n).trailingZeros = k + n.trailingZeros
  | 0 => by rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | k + 1 => by
    have : 2 ^ k * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide))) h
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.trailingZeros_two_mul this,
      trailing_shift h k]
    omega

theorem low_bits {n : Nat} (hn : n ≠ 0) : ∀ j < n.trailingZeros, n.testBit j = false := by
  induction n using Nat.div2Induction with
  | ind n ih =>
    intro j hj
    rw [Nat.trailingZeros_def, ite_eq_right hn] at hj
    split at hj
    · rename_i even
      rcases j with _ | j
      · rw [Nat.testBit_zero]
        simp [show n % 2 = 0 by omega]
      · rw [Nat.testBit_succ]
        exact ih (by omega) (by omega) j (by omega)
    · omega

theorem trailing_low {b u : Nat} (hb : b ≠ 0) (lt : b < 256) :
    (b + 256 * u).trailingZeros = b.trailingZeros := by
  have bit := Nat.testBit_trailingZeros hb
  have small : b.trailingZeros < 8 := Nat.trailingZeros_lt_of_lt_two_pow hb lt
  have same (i : Nat) (h : i < 8) : (b + 256 * u).testBit i = b.testBit i := by
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add u (i := 8) lt i, ite_eq_left h]
  apply Nat.trailingZeros_eq_of_testBit
  · rw [same _ small, bit]
  · intro j hj
    rw [same _ (by omega)]
    exact low_bits hb j hj

theorem zerosFrom_exact (a : ByteArray) (i : USize) (hs : a.size + 16 ≤ 2 ^ 31) :
    i.toNat ≤ a.size →
      (zerosFrom a i).toNat =
        if above a i.toNat = 0 then 0 else 8 * i.toNat + (above a i.toNat).trailingZeros := by
  fun_induction zerosFrom a i with
  | case1 i h x zero ih =>
    intro hi
    have hi' := below h
    have hn := next h
    have z : (a.uget i (below h)).toNat = 0 := congrArg UInt8.toNat (eq_of_beq zero)
    have step : above a i.toNat = 256 * above a (i.toNat + 1) := by
      have := above_step a hi'
      have z' : a[i.toNat].toNat = 0 := z
      rw [this, z', Nat.zero_add]
    rw [ih (by omega), hn, step]
    by_cases e : above a (i.toNat + 1) = 0
    · rw [e]
      rfl
    · have ne : 256 * above a (i.toNat + 1) ≠ 0 := by omega
      rw [ite_eq_right e, ite_eq_right ne]
      have := trailing_shift e 8
      have two : (2 : Nat) ^ 8 = 256 := by decide
      rw [two] at this
      rw [this]
      omega
  | case2 i h x zero =>
    intro hi
    have hi' := below h
    have ne : a.uget i (below h) ≠ 0 := fun e =>
      zero
        (by
          show (a.uget i (below h) == 0) = true
          rw [e]
          rfl)
    have nz : (a.uget i (below h)).toNat ≠ 0 := fun e =>
      ne (UInt8.toNat_inj.mp (e.trans UInt8.toNat_zero.symm))
    have step : above a i.toNat = (a.uget i (below h)).toNat + 256 * above a (i.toNat + 1) :=
      above_step a hi'
    rw [step, ite_eq_right (by omega), trailing_low nz (a.uget i (below h)).toNat_lt, ←
      byte_zeros _ ne]
    exact count_word (by omega) _ (byte_log _)
  | case3 i h =>
    intro hi
    rw [above_end a (past (by omega) h)]
    rfl

theorem trailing_number (a : Big) : (trailing a).toNat = (number a.bytes).trailingZeros := by
  rw [trailing,
    zerosFrom_exact a.bytes 0 a.fits
      (by
        rw [zero_word]; omega),
    zero_word, above_zero]
  split
  · rename_i e
    rw [e]
    rfl
  · omega

end FvdepAudit.Wasm.Number.Proof
