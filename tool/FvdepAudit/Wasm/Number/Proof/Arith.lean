import FvdepAudit.Wasm.Number.Proof.Rows

/-! Order, sum, difference, product, quotient + rest, words (contract U27 N). -/

namespace FvdepAudit.Wasm.Number.Proof

open FvdepCore.Wasm.Number

theorem compare_order (a b : Big) :
    compare a b = Ord.compare (number a.bytes) (number b.bytes) := by
  have ha := a.plain
  have hb := b.plain
  have sa := a.small
  have sb := b.small
  simp only [FvdepCore.Wasm.Number.compare]
  split
  · rename_i h
    rw [USize.lt_iff_toNat_lt, usize_eq sa, usize_eq sb] at h
    exact (Nat.compare_eq_lt.mpr (shorter hb h)).symm
  · rename_i h
    rw [USize.lt_iff_toNat_lt, usize_eq sa, usize_eq sb] at h
    split
    · rename_i g
      rw [USize.lt_iff_toNat_lt, usize_eq sa, usize_eq sb] at g
      exact (Nat.compare_eq_gt.mpr (shorter ha g)).symm
    · rename_i g
      rw [USize.lt_iff_toNat_lt, usize_eq sa, usize_eq sb] at g
      have e : a.bytes.size = b.bytes.size := by omega
      rw [compareFrom_exact a.bytes b.bytes _ sa sb (usize_le a.bytes)
          (by
            rw [usize_eq sa]; omega),
        usize_eq sa, lower_size, e, lower_size]

theorem add_number (a b : Big) :
    number (add a b) = number a.bytes + number b.bytes ∧ Plain (add a b) := by
  have h := a.both b
  have h' := h
  rw [Fits] at h'
  rw [add]
  split
  · have ⟨n, s⟩ := whole b.bytes 1 (by omega)
    have ⟨n', s'⟩ :=
      sum_exact (out := copy b.bytes 0 b.bytes.usize 1) (a := a.bytes)
        (by
          rw [s, Fits]; omega)
    have ⟨t, p, _⟩ := trim_exact _ s'
    exact ⟨by rw [t, n', n, Nat.add_comm], p⟩
  · have ⟨n, s⟩ := whole a.bytes 1 (by omega)
    have ⟨n', s'⟩ :=
      sum_exact (out := copy a.bytes 0 a.bytes.usize 1) (a := b.bytes)
        (by
          rw [s, Fits]; omega)
    have ⟨t, p, _⟩ := trim_exact _ s'
    exact ⟨by rw [t, n', n], p⟩

theorem sub_number (a b : Big) :
    number (sub a b) = number a.bytes - number b.bytes ∧ Plain (sub a b) := by
  have h := a.both b
  rw [Fits] at h
  rw [sub, compare_order]
  split
  · rename_i l
    rw [isLT_iff] at l
    exact
      ⟨by
        rw [(nothing_exact a.bytes).1]; omega, plain_nothing a.bytes⟩
  · rename_i l
    rw [isLT_iff] at l
    have ⟨n, s⟩ := whole a.bytes 0 (by omega)
    have ⟨r, z⟩ :=
      subMul_number (copy a.bytes 0 a.bytes.usize 0) b.bytes 1 0 0 0 (by decide) (by decide)
        (by omega) (by omega)
        (by
          rw [zero_word, one_nat, zero_nat, above_zero, n]
          omega)
    rw [zero_word, one_nat, zero_nat, above_zero, n] at r
    have ⟨t, p, _⟩ :=
      trim_exact (subMul (copy a.bytes 0 a.bytes.usize 0) b.bytes 1 0 0 0) (by omega)
    exact ⟨by omega, p⟩

theorem mul_number (a b : Big) :
    number (mul a b) = number a.bytes * number b.bytes ∧ Plain (mul a b) := by
  have h := a.both b
  have h' := h
  rw [Fits] at h'
  have ⟨n, s⟩ :=
    copy_low a.bytes 0 (a.bytes.usize + b.bytes.usize)
      (by
        rw [zero_word]; exact Nat.zero_le _)
  have z : lower a.bytes (0 : USize).toNat = 0 := by
    rw [zero_word]; rfl
  rw [z] at n
  rw [zero_word] at s
  simp only [mul]
  split
  · rename_i l
    rw [USize.lt_iff_toNat_lt, usize_eq (by omega), usize_eq (by omega)] at l
    have ⟨n', s'⟩ :=
      mulFrom_exact (copy a.bytes 0 0 (a.bytes.usize + b.bytes.usize)) b.bytes a.bytes 0
        (by
          rw [Fits]; omega)
        (by omega)
        (by
          rw [zero_word]; omega)
        (by omega)
        (by
          rw [zero_word]; omega)
    rw [zero_word, above_zero, n, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at n'
    have ⟨t, p, _⟩ := trim_exact _ s'
    exact ⟨by rw [t, n', Nat.mul_comm], p⟩
  · rename_i l
    rw [USize.lt_iff_toNat_lt, usize_eq (by omega), usize_eq (by omega)] at l
    have ⟨n', s'⟩ :=
      mulFrom_exact (copy a.bytes 0 0 (a.bytes.usize + b.bytes.usize)) a.bytes b.bytes 0 h
        (by omega)
        (by
          rw [zero_word]; omega)
        (by omega)
        (by
          rw [zero_word]; omega)
    rw [zero_word, above_zero, n, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at n'
    have ⟨t, p, _⟩ := trim_exact _ s'
    exact ⟨by rw [t, n'], p⟩

theorem of_number (room : USize) (n : UInt64) :
    number (of room n) = n.toNat ∧ Plain (of room n) := by
  have e : (ByteArray.emptyWithCapacity room.toNat).size = 0 := rfl
  have z : number (ByteArray.emptyWithCapacity room.toNat) = 0 := rfl
  have v :=
    carryAt_number (ByteArray.emptyWithCapacity room.toNat) 0 n 8 n.toNat_lt
      (by
        rw [e]; decide)
      (by
        rw [zero_word, e]; exact Nat.le_refl _)
      (Or.inr (by rw [zero_word, e]))
  have s :=
    carryAt_size (ByteArray.emptyWithCapacity room.toNat) 0 n 8 (Nat.le_of_lt n.toNat_lt)
      (by
        rw [e]; decide)
      (by
        rw [zero_word]; exact Nat.zero_le _)
  rw [zero_word, z, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at v
  rw [zero_word] at s
  have ⟨t, p, _⟩ := trim_exact (carryAt (ByteArray.emptyWithCapacity room.toNat) 0 n) (by omega)
  exact ⟨by rw [of, t, v], p⟩

theorem low_number (a : Big) : (low a).toNat = number a.bytes % 2 ^ 64 := by
  have h := a.small
  have e8 : (8 : USize).toNat = 8 := small_word (by decide)
  have key :
    ∀ n : USize,
      n.toNat ≤ a.bytes.size →
        n.toNat ≤ 8 →
        (n.toNat = a.bytes.size ∨ n.toNat = 8) →
        (window a.bytes 0 n 0).toNat = number a.bytes % 2 ^ 64 := by
    intro n hn h8 hor
    have ⟨w, lt⟩ :=
      window_exact a.bytes 0 n 0 h 0 (by decide)
        (by
          rw [zero_word]; omega)
        (by
          rw [zero_word]; omega)
        hn
    rw [zero_nat, Nat.mul_zero, Nat.add_zero, zero_word, Nat.pow_zero, Nat.one_mul] at w
    have z : lower a.bytes 0 = 0 := rfl
    rw [z, Nat.zero_add] at w
    have e := lower_add a.bytes hn
    rw [← w]
    rcases hor with q | q
    · rw [q, lower_size]
      have := number_lt a.bytes
      have : 256 ^ a.bytes.size ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [q] at e ⊢
      have := lower_lt a.bytes 8
      omega
  rw [low]
  split
  · rename_i l
    rw [USize.lt_iff_toNat_lt, usize_eq h, e8] at l
    exact
      key _ (usize_le a.bytes)
        (by
          rw [usize_eq h]; omega)
        (Or.inl (usize_eq h))
  · rename_i l
    rw [USize.lt_iff_toNat_lt, usize_eq h, e8] at l
    exact key _ (by omega) (by omega) (Or.inr e8)

theorem divide_number (a b : Big) :
    number (divide a b).quotient = number a.bytes / number b.bytes ∧
      Plain (divide a b).quotient ∧
      number (divide a b).rest = number a.bytes % number b.bytes ∧ Plain (divide a b).rest := by
  have sa := a.small
  have sb := b.small
  have ea := usize_eq sa
  have eb := usize_eq sb
  have ⟨cn, cs⟩ := whole a.bytes 0 sa
  have cp := plain_whole a.plain sa
  have nn := nothing_exact a.bytes
  have np := plain_nothing a.bytes
  simp only [divide]
  split
  · rename_i h
    rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨?_, np, ?_, cp⟩
    all_goals
      rcases h with h | h
      · have z : b.bytes.size = 0 := by rw [← eb, h, zero_word]
        have : number b.bytes = 0 := by
          have := number_lt b.bytes
          rw [z] at this
          omega
        rw [this]
        first
        | rw [nn.1, Nat.div_zero]
        | rw [cn, Nat.mod_zero]
      · rw [USize.lt_iff_toNat_lt, ea, eb] at h
        have := shorter b.plain h
        first
        | rw [nn.1, Nat.div_eq_of_lt this]
        | rw [cn, Nat.mod_eq_of_lt this]
  · rename_i h
    rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, USize.lt_iff_toNat_lt, ea, eb] at h
    have pos : 0 < b.bytes.size := by
      apply Nat.pos_of_ne_zero
      intro z
      exact h.1 (USize.toNat_inj.mp (by rw [eb, z, zero_word]))
    have least := plain_least b.plain pos
    have bpos : 0 < number b.bytes := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) least
    split
    · rename_i short
      have e8 : (8 : USize).toNat = 8 := small_word (by decide)
      rw [USize.lt_iff_toNat_lt, eb, e8] at short
      have ⟨w, _⟩ :=
        window_exact b.bytes 0 b.bytes.usize 0 sb 0 (by decide)
          (by
            rw [zero_word]; omega)
          (by
            rw [zero_word]; omega)
          (usize_le _)
      have z : lower b.bytes 0 = 0 := rfl
      rw [zero_nat, Nat.mul_zero, Nat.add_zero, zero_word, Nat.pow_zero, Nat.one_mul, z,
        Nat.zero_add, eb, lower_size] at w
      have bl := number_lt b.bytes
      have : 256 ^ b.bytes.size ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have ⟨q, r, s⟩ :=
        divShort_exact (copy a.bytes 0 a.bytes.usize 0) (window b.bytes 0 b.bytes.usize 0)
          a.bytes.usize 0 (by omega)
          (by
            rw [zero_nat]; omega)
          (by omega) (by omega)
      rw [zero_nat, Nat.zero_mul, Nat.zero_add, ← w, ea] at q r
      have full : lower (copy a.bytes 0 a.bytes.usize 0) a.bytes.size = number a.bytes := by
        rw [← cs, lower_size, cn]
      rw [full, above_end _ (Nat.le_of_eq cs), Nat.mul_zero, Nat.zero_add] at q
      rw [full] at r
      have ⟨t, p, _⟩ :=
        trim_exact
          (divShort (copy a.bytes 0 a.bytes.usize 0) (window b.bytes 0 b.bytes.usize 0)
              a.bytes.usize 0).digits
          (by omega)
      have ⟨o, op⟩ :=
        of_number b.bytes.usize
          (divShort (copy a.bytes 0 a.bytes.usize 0) (window b.bytes 0 b.bytes.usize 0)
              a.bytes.usize 0).rest
      exact ⟨by rw [t, q], p, by rw [o, r], op⟩
    · rename_i short
      have long := long_of sb short
      have room : (a.bytes.usize - b.bytes.usize + 1).toNat = a.bytes.size - b.bytes.size + 1 := by
        have e : (a.bytes.usize - b.bytes.usize).toNat = a.bytes.size - b.bytes.size := by
          rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), ea, eb]
        rw [next_small (by omega), e]
      have ⟨pn, ps⟩ := pad_exact (nothing a.bytes) (a.bytes.usize - b.bytes.usize + 1)
      rw [nn.1] at pn
      rw [nn.2, room, Nat.zero_add] at ps
      have al := number_lt a.bytes
      apply divLong_exact
      · rw [pn, cn, Nat.zero_mul, Nat.zero_add]
      · rw [ps]
        have :
          256 ^ (b.bytes.size - 1) * 256 ^ (a.bytes.size - b.bytes.size + 1) ≤
            number b.bytes * 256 ^ (a.bytes.size - b.bytes.size + 1) :=
          Nat.mul_le_mul_right _ least
        rw [← Nat.pow_add] at this
        have e : b.bytes.size - 1 + (a.bytes.size - b.bytes.size + 1) = a.bytes.size := by omega
        rw [e] at this
        omega
      · have := a.fits
        omega
      · omega

end FvdepAudit.Wasm.Number.Proof
