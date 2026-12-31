import FvdepCore.Wasm.Number

/-! What the loops of the runtime's arithmetic do to the number that their arrays spell (contract
`docs/contracts/U27-numbers.md` N). -/

namespace FvdepAudit.Wasm.Number.Proof

open FvdepCore.Wasm.Number

theorem next_le (i : USize) : (i + 1).toNat ≤ i.toNat + 1 := by
  rw [USize.toNat_add]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_eq (by rw [USize.toNat_one]))

theorem carryAt_number (out : ByteArray) (k : USize) (c : UInt64) :
    ∀ r : Nat,
      c.toNat < 256 ^ r →
        out.size + r < 2 ^ 32 →
        k.toNat ≤ out.size →
        c.toNat + 255 < 2 ^ 64 ∨ out.size = k.toNat →
        number (carryAt out k c) = number out + 256 ^ k.toNat * c.toNat := by
  fun_induction carryAt out k c with
  | case1 out k c hc =>
    intro r _ _ _ _
    have : c.toNat = 0 := by
      rw [eq_of_beq hc]; rfl
    rw [this]
    rfl
  | case2 out k c hc h t ih =>
    intro r hr hs hk ho
    have hd := (out.uget k (below h)).toNat_lt
    have hk' := below h
    have ht : t.toNat = c.toNat + (out.uget k (below h)).toNat := by
      show (c + (out.uget k (below h)).toUInt64).toNat = _
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
      exact Nat.mod_eq_of_lt (by omega)
    have hn : (k + 1).toNat = k.toNat + 1 := next h
    have set := number_uset out k t.toUInt8 (below h)
    rw [byte_of] at set
    have split := byte_shift t.toNat k.toNat
    have r1 : 1 ≤ r := by
      rcases r with _ | r
      · simp at hr
        exact absurd (by simpa using UInt64.toNat_inj.mp (hr.trans UInt64.toNat_zero.symm)) hc
      · omega
    have pow : 256 ≤ 256 ^ r := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) r1)
    rw [ih r
        (by
          rw [shift8]; omega)
        (by
          rw [uset_size]; exact hs)
        (by
          rw [uset_size, hn]; omega)
        (by
          rw [shift8]; omega),
      hn, shift8]
    rw [ht, Nat.mul_add] at split
    rw [ht] at set ⊢
    omega
  | case3 out k c hc h ih =>
    intro r hr hs hk ho
    rcases r with _ | r
    · simp at hr
      exact absurd (by simpa using UInt64.toNat_inj.mp (hr.trans UInt64.toNat_zero.symm)) hc
    have he : out.size = k.toNat := Nat.le_antisymm (past (by omega) h) hk
    have hn : (k + 1).toNat = k.toNat + 1 := next_small (by omega)
    have split := byte_shift c.toNat k.toNat
    rw [Nat.pow_succ] at hr
    rw [ih r
        (by
          rw [shift8]; omega)
        (by
          rw [push_size]; omega)
        (by
          rw [push_size, hn]; omega)
        (by
          rw [push_size, hn]; omega),
      hn, shift8, number_push, byte_of, he]
    omega

theorem carryAt_size (out : ByteArray) (k : USize) (c : UInt64) :
    ∀ r : Nat,
      c.toNat ≤ 256 ^ r →
        out.size + r + 1 < 2 ^ 32 →
        k.toNat ≤ out.size →
        out.size ≤ (carryAt out k c).size ∧
          (carryAt out k c).size ≤ max (out.size + 1) (k.toNat + r + 1) := by
  fun_induction carryAt out k c with
  | case1 out k c hc =>
    intro r _ _ _
    omega
  | case2 out k c hc h t ih =>
    intro r hr hs hk
    have hk' := below h
    have hd := (out.uget k (below h)).toNat_lt
    have ht : t.toNat ≤ c.toNat + (out.uget k (below h)).toNat := by
      show (c + (out.uget k (below h)).toUInt64).toNat ≤ _
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
      exact Nat.mod_le _ _
    have hn := next h
    rcases r with _ | r
    · have :=
        ih 0
          (by
            rw [shift8]; omega)
          (by
            rw [uset_size]; omega)
          (by
            rw [uset_size, hn]; omega)
      rw [uset_size, hn] at this
      omega
    · rw [Nat.pow_succ] at hr
      have :=
        ih r
          (by
            rw [shift8]; omega)
          (by
            rw [uset_size]; omega)
          (by
            rw [uset_size, hn]; omega)
      rw [uset_size, hn] at this
      omega
  | case3 out k c hc h ih =>
    intro r hr hs hk
    have he : out.size = k.toNat := Nat.le_antisymm (past (by omega) h) hk
    have hn : (k + 1).toNat = k.toNat + 1 := next_small (by omega)
    rcases r with _ | r
    · have z : c >>> 8 = 0 := by
        apply UInt64.toNat_inj.mp
        rw [shift8, UInt64.toNat_zero]
        omega
      rw [z, carryAt]
      simp only [beq_self_eq_true, ↓reduceDIte, push_size]
      omega
    · rw [Nat.pow_succ] at hr
      have :=
        ih r
          (by
            rw [shift8]; omega)
          (by
            rw [push_size]; omega)
          (by
            rw [push_size, hn]; omega)
      rw [push_size, hn] at this
      omega

theorem row_step (q d c : UInt64) (a : UInt8) (hq : q.toNat < 2 ^ 48) (hc : c.toNat ≤ q.toNat)
    (hd : d.toNat < 256) :
    (q * a.toUInt64 + c + d).toNat = q.toNat * a.toNat + c.toNat + d.toNat ∧
      (q.toNat * a.toNat + c.toNat + d.toNat) / 256 ≤ q.toNat := by
  have ha := a.toNat_lt
  have most : q.toNat * a.toNat ≤ q.toNat * 255 := Nat.mul_le_mul_left _ (by omega)
  constructor
  · rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
    rw [Nat.mod_eq_of_lt (show q.toNat * a.toNat < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (show q.toNat * a.toNat + c.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  · omega

theorem addMul_number (out : ByteArray) (a : ByteArray) (q : UInt64) (i k : USize) (c : UInt64)
    (hq : q.toNat < 2 ^ 48) :
    c.toNat ≤ q.toNat →
      a.size < 2 ^ 32 →
      out.size + 8 < 2 ^ 32 ∧ k.toNat + (a.size - i.toNat) + 8 < 2 ^ 32 →
      k.toNat ≤ out.size →
      number (addMul out a q i k c) =
        number out + 256 ^ k.toNat * (q.toNat * above a i.toNat + c.toNat) := by
  fun_induction addMul out a q i k c with
  | case1 out i k c h t g t' ih =>
    intro hc ha hs hk
    have hi' := below h
    have hk' := below g
    have hd := (out.uget k (below g)).toNat_lt
    have ⟨ht, hb⟩ :=
      row_step q (out.uget k (below g)).toUInt64 c (a.uget i (below h)) hq hc
        (by
          rw [UInt8.toNat_toUInt64]; exact hd)
    rw [UInt8.toNat_toUInt64] at ht hb
    have ht' :
      t'.toNat = q.toNat * (a.uget i (below h)).toNat + c.toNat + (out.uget k (below g)).toNat := ht
    have hn := next h
    have hm := next g
    have set := number_uset out k t'.toUInt8 (below g)
    rw [byte_of] at set
    have split := byte_shift t'.toNat k.toNat
    have step : above a i.toNat = (a.uget i (below h)).toNat + 256 * above a (i.toNat + 1) :=
      above_step a hi'
    rw [ih
        (by
          rw [shift8, ht']; exact hb)
        ha
        (by
          rw [uset_size, hn, hm]; omega)
        (by
          rw [uset_size, hm]; omega),
      hn, hm, shift8, step, Nat.mul_add (256 ^ (k.toNat + 1))]
    have e :
      256 ^ k.toNat *
            (q.toNat * ((a.uget i (below h)).toNat + 256 * above a (i.toNat + 1)) + c.toNat) +
          256 ^ k.toNat * (out.uget k (below g)).toNat =
        256 ^ k.toNat * t'.toNat + 256 ^ (k.toNat + 1) * (q.toNat * above a (i.toNat + 1)) := by
      rw [ht', Nat.pow_succ]
      grind
    omega
  | case2 out i k c h t g ih =>
    intro hc ha hs hk
    have hi' := below h
    have he : out.size = k.toNat := Nat.le_antisymm (past (by omega) g) hk
    have ⟨ht, hb⟩ := row_step q 0 c (a.uget i (below h)) hq hc (by decide)
    have ht' : t.toNat = q.toNat * (a.uget i (below h)).toNat + c.toNat := by
      have : t = q * (a.uget i (below h)).toUInt64 + c + 0 := (UInt64.add_zero _).symm
      rw [this, ht]
      rfl
    have hn := next h
    have hm : (k + 1).toNat = k.toNat + 1 := next_small (by omega)
    have split := byte_shift t.toNat k.toNat
    have step : above a i.toNat = (a.uget i (below h)).toNat + 256 * above a (i.toNat + 1) :=
      above_step a hi'
    rw [ih
        (by
          rw [shift8, ht']; exact hb)
        ha
        (by
          rw [push_size, hn, hm]; omega)
        (by
          rw [push_size, hm]; omega),
      hn, hm, shift8, number_push, byte_of, he, step, Nat.mul_add (256 ^ (k.toNat + 1))]
    have e :
      256 ^ k.toNat *
          (q.toNat * ((a.uget i (below h)).toNat + 256 * above a (i.toNat + 1)) + c.toNat) =
        256 ^ k.toNat * t.toNat + 256 ^ (k.toNat + 1) * (q.toNat * above a (i.toNat + 1)) := by
      rw [ht', Nat.pow_succ]
      grind
    omega
  | case3 out i k c h =>
    intro hc ha hs hk
    have hi' := past ha h
    rw [carryAt_number out k c 8 (Nat.lt_of_le_of_lt hc (by omega)) (by omega) hk (by omega),
      above_end a hi']
    simp

theorem addMul_size (out : ByteArray) (a : ByteArray) (q : UInt64) (i k : USize) (c : UInt64)
    (hq : q.toNat < 2 ^ 48) :
    c.toNat ≤ q.toNat →
      a.size < 2 ^ 32 →
      out.size + 8 < 2 ^ 32 ∧ k.toNat + (a.size - i.toNat) + 8 < 2 ^ 32 →
      k.toNat ≤ out.size →
      out.size ≤ (addMul out a q i k c).size ∧
        k.toNat + (a.size - i.toNat) ≤ (addMul out a q i k c).size ∧
        (addMul out a q i k c).size ≤ max (out.size + 1) (k.toNat + (a.size - i.toNat) + 7) := by
  fun_induction addMul out a q i k c with
  | case1 out i k c h t g t' ih =>
    intro hc ha hs hk
    have hi' := below h
    have hk' := below g
    have hn := next h
    have hm := next g
    have hd := (out.uget k (below g)).toNat_lt
    have ⟨ht, hb⟩ :=
      row_step q (out.uget k (below g)).toUInt64 c (a.uget i (below h)) hq hc
        (by
          rw [UInt8.toNat_toUInt64]; exact hd)
    have ht' : t'.toNat = _ := ht
    have :=
      ih
        (by
          rw [shift8, ht']; exact hb)
        ha
        (by
          rw [uset_size, hn, hm]; omega)
        (by
          rw [uset_size, hm]; omega)
    rw [uset_size, hn, hm] at this
    omega
  | case2 out i k c h t g ih =>
    intro hc ha hs hk
    have hi' := below h
    have he : out.size = k.toNat := Nat.le_antisymm (past (by omega) g) hk
    have hn := next h
    have hm : (k + 1).toNat = k.toNat + 1 := next_small (by omega)
    have ⟨ht, hb⟩ := row_step q 0 c (a.uget i (below h)) hq hc (by decide)
    have ht' : t.toNat = _ := (congrArg UInt64.toNat (UInt64.add_zero _).symm).trans ht
    have :=
      ih
        (by
          rw [shift8, ht']; exact hb)
        ha
        (by
          rw [push_size, hn, hm]; omega)
        (by
          rw [push_size, hm]; omega)
    rw [push_size, hn, hm] at this
    omega
  | case3 out i k c h =>
    intro hc ha hs hk
    have := past ha h
    have := carryAt_size out k c 6 (by omega) (by omega) hk
    omega

/-- A sum that made its array longer has a highest byte that is not 0. -/
theorem carryAt_grows (out : ByteArray) (k : USize) (c : UInt64) :
    ∀ r : Nat,
      c.toNat < 256 ^ r →
        out.size + r < 2 ^ 32 →
        k.toNat ≤ out.size →
        c.toNat + 255 < 2 ^ 64 ∨ out.size = k.toNat →
        (carryAt out k c).size = out.size ∨
          256 ^ ((carryAt out k c).size - 1) ≤ number (carryAt out k c) := by
  fun_induction carryAt out k c with
  | case1 out k c hc => exact fun r _ _ _ _ => Or.inl rfl
  | case2 out k c hc h t ih =>
    intro r hr hs hk ho
    have hk' := below h
    have hd := (out.uget k (below h)).toNat_lt
    have ht : t.toNat ≤ c.toNat + (out.uget k (below h)).toNat := by
      show (c + (out.uget k (below h)).toUInt64).toNat ≤ _
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
      exact Nat.mod_le _ _
    have hc' : c.toNat ≠ 0 := fun e =>
      hc (by simpa using UInt64.toNat_inj.mp (e.trans UInt64.toNat_zero.symm))
    have :=
      ih r
        (by
          rw [shift8]; omega)
        (by
          rw [uset_size]; exact hs)
        (by
          rw [uset_size, next h]; omega)
        (by
          rw [shift8]; omega)
    rwa [uset_size] at this
  | case3 out k c hc h ih =>
    intro r hr hs hk ho
    have hc' : c.toNat ≠ 0 := fun e =>
      hc (by simpa using UInt64.toNat_inj.mp (e.trans UInt64.toNat_zero.symm))
    have v := carryAt_number out k c r hr hs hk ho
    rw [carryAt] at v
    simp only [hc, h, ↓reduceDIte, Bool.false_eq_true] at v
    rcases r with _ | r
    · simp at hr
      omega
    have he : out.size = k.toNat := Nat.le_antisymm (past (by omega) h) hk
    have hn : (k + 1).toNat = k.toNat + 1 := next_small (by omega)
    rw [Nat.pow_succ] at hr
    rcases
      ih r
        (by
          rw [shift8]; omega)
        (by
          rw [push_size]; omega)
        (by
          rw [push_size, hn]; omega)
        (by
          rw [push_size, hn]; omega) with
      e | e
    · refine Or.inr ?_
      rw [v, e, push_size, he, Nat.add_sub_cancel]
      have : 256 ^ k.toNat * 1 ≤ 256 ^ k.toNat * c.toNat := Nat.mul_le_mul_left _ (by omega)
      omega
    · exact Or.inr e

theorem pad_exact (out : ByteArray) (m : USize) :
    number (pad out m) = number out ∧ (pad out m).size = out.size + m.toNat := by
  fun_induction pad out m with
  | case1 out m h =>
    rw [eq_of_beq h, zero_word]
    exact ⟨rfl, rfl⟩
  | case2 out m h
    ih =>
    have : m.toNat ≠ 0 := fun e =>
      h
        (by
          rw [beq_iff_eq]
          exact USize.toNat_inj.mp (e.trans zero_word.symm))
    have := back_of (n := m) (by omega)
    have z : (0 : UInt8).toNat = 0 := rfl
    rw [number_push, push_size, z, Nat.mul_zero, Nat.add_zero] at ih
    exact
      ⟨ih.1, by
        rw [ih.2]; omega⟩

theorem trim_exact (a : ByteArray) (hs : a.size < 2 ^ 32) :
    number (trim a) = number a ∧ Plain (trim a) ∧ (trim a).size ≤ a.size := by
  have ⟨le, same, top⟩ := lengthFrom_exact a a.usize hs (usize_le a)
  rw [usize_eq hs, lower_size] at same
  rw [usize_eq hs] at le
  simp only [trim]
  split
  · rename_i e
    have e : (lengthFrom a a.usize).toNat = a.size := by rw [eq_of_beq e, usize_eq hs]
    refine ⟨rfl, ?_, Nat.le_refl _⟩
    intro h
    rcases top with z | ⟨_, _, top⟩
    · omega
    · simpa only [e] using top
  · have ⟨num, size⟩ := copy_low a (lengthFrom a a.usize) 0 le
    refine ⟨by rw [num, same], ?_, by omega⟩
    intro h
    rcases top with z | ⟨_, _, top⟩
    · omega
    · intro bad
      apply top
      rw [← bad]
      have l := copy_list a 0 (lengthFrom a a.usize) 0 (Nat.zero_le _)
      simp only [USize.toNat_zero, List.drop_zero, Nat.sub_zero] at l
      have :
        (copy a 0 (lengthFrom a a.usize) 0)[(copy a 0 (lengthFrom a a.usize) 0).size - 1] =
          (copy a 0 (lengthFrom a a.usize)
                0).data.toList[(copy a 0 (lengthFrom a a.usize) 0).size - 1]'(by
              rw [length_eq]; omega) :=
        rfl
      rw [this]
      simp only [l, size, List.getElem_take]
      rfl

theorem nothing_exact (a : ByteArray) : number (nothing a) = 0 ∧ (nothing a).size = 0 := by
  have ⟨n, s⟩ :=
    copy_low a 0 0
      (by
        rw [zero_word]; exact Nat.zero_le _)
  exact ⟨n, s⟩

theorem plain_nothing (a : ByteArray) : Plain (nothing a) := by
  intro h
  rw [(nothing_exact a).2] at h
  exact absurd h (Nat.lt_irrefl 0)

theorem shorter {a b : ByteArray} (hb : Plain b) (h : a.size < b.size) : number a < number b := by
  have l := plain_least hb (by omega)
  have u := number_lt a
  have : 256 ^ a.size ≤ 256 ^ (b.size - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem sum_exact {out a : ByteArray} (h : Fits (out.size + a.size)) :
    number (addMul out a 1 0 0 0) = number out + number a ∧
      (addMul out a 1 0 0 0).size < 2 ^ 32 := by
  rw [Fits] at h
  have n :=
    addMul_number out a 1 0 0 0 (by decide) (by decide) (by omega)
      (by
        rw [zero_word]; omega)
      (by
        rw [zero_word]; omega)
  have s :=
    addMul_size out a 1 0 0 0 (by decide) (by decide) (by omega)
      (by
        rw [zero_word]; omega)
      (by
        rw [zero_word]; omega)
  rw [zero_word, one_nat, zero_nat, above_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul] at n
  rw [zero_word] at s
  exact ⟨n, by omega⟩

theorem mulFrom_exact (out a b : ByteArray) (j : USize) :
    Fits (a.size + b.size) →
      b.size ≤ a.size →
      (j.toNat < b.size → j.toNat ≤ out.size) →
      out.size ≤ a.size + j.toNat + 8 →
      j.toNat ≤ b.size →
      number (mulFrom out a b j) = number out + 256 ^ j.toNat * (number a * above b j.toNat) ∧
        (mulFrom out a b j).size < 2 ^ 32 := by
  fun_induction mulFrom out a b j with
  | case1 out j h ih =>
    intro f le hj hs hb
    have f' := f
    rw [Fits] at f'
    have hj' := below h
    have ⟨s1, s2, s3, s4⟩ := six_exact h
    rw [usize_eq (by omega)] at s3 s4
    have ⟨w, lt⟩ := window_above b (j := j) (n := six b j) (by omega) (by omega) (by omega) s3
    have small : (window b j (six b j) 0).toNat < 2 ^ 48 :=
      Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (n := 256) (by decide) (show _ ≤ 6 by omega))
    have n :=
      addMul_number out a (window b j (six b j) 0) 0 j 0 small (Nat.zero_le _) (by omega)
        (by
          rw [zero_word]; omega)
        (hj hj')
    have z :=
      addMul_size out a (window b j (six b j) 0) 0 j 0 small (Nat.zero_le _) (by omega)
        (by
          rw [zero_word]; omega)
        (hj hj')
    rw [zero_word, above_zero, zero_nat, Nat.add_zero] at n
    rw [zero_word, Nat.sub_zero] at z
    have ⟨i1, i2⟩ := ih f le (by omega) (by omega) (by omega)
    refine ⟨?_, i2⟩
    rw [i1, n]
    have :
      256 ^ j.toNat * (number a * above b j.toNat) =
        number a * (256 ^ j.toNat * above b j.toNat) := by
      grind
    rw [this, w]
    grind
  | case2 out j h =>
    intro f le hj hs hb
    rw [Fits] at f
    have := past (by omega) h
    rw [above_end b this]
    exact ⟨rfl, by omega⟩

theorem divShort_exact (x : ByteArray) (d : UInt64) (i : USize) (rest : UInt64)
    (hd : 0 < d.toNat ∧ d.toNat < 2 ^ 56) :
    rest.toNat < d.toNat →
      x.size < 2 ^ 32 →
      i.toNat ≤ x.size →
      number (divShort x d i rest).digits =
          256 ^ i.toNat * above x i.toNat +
            (rest.toNat * 256 ^ i.toNat + lower x i.toNat) / d.toNat ∧
        (divShort x d i rest).rest.toNat =
          (rest.toNat * 256 ^ i.toNat + lower x i.toNat) % d.toNat ∧
        (divShort x d i rest).digits.size = x.size := by
  fun_induction divShort x d i rest with
  | case1 x i rest h t ih =>
    intro hr hs hi
    have e := back h
    have hb := (x.uget (i - 1) (below h)).toNat_lt
    have ht : t.toNat = rest.toNat * 256 + (x.uget (i - 1) (below h)).toNat := by
      show (rest * 256 + (x.uget (i - 1) (below h)).toUInt64).toNat = _
      have : (256 : UInt64).toNat = 256 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, this,
        Nat.mod_eq_of_lt (show rest.toNat * 256 < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hq : t.toNat / d.toNat < 256 := by
      rw [Nat.div_lt_iff_lt_mul hd.1]
      omega
    have q : ((t / d).toUInt8).toNat = t.toNat / d.toNat := by
      rw [byte_of, UInt64.toNat_div]
      exact Nat.mod_eq_of_lt hq
    have r : (t % d).toNat = t.toNat % d.toNat := UInt64.toNat_mod _ _
    have ⟨i1, i2, i3⟩ :=
      ih
        (by
          rw [r]; exact Nat.mod_lt _ hd.1)
        (by
          rw [uset_size]; exact hs)
        (by
          rw [uset_size]; omega)
    have lo :
      lower (x.uset (i - 1) (t / d).toUInt8 (below h)) (i - 1).toNat = lower x (i - 1).toNat :=
      lower_set x (below h) _
    have hi' :
      above (x.uset (i - 1) (t / d).toUInt8 (below h)) (i - 1).toNat =
        t.toNat / d.toNat + 256 * above x ((i - 1).toNat + 1) := by
      rw [← q]
      exact above_set x (below h) _
    have step :
      lower x ((i - 1).toNat + 1) =
        lower x (i - 1).toNat + 256 ^ (i - 1).toNat * (x.uget (i - 1) (below h)).toNat :=
      lower_step x (below h)
    have all :
      rest.toNat * 256 ^ ((i - 1).toNat + 1) + lower x ((i - 1).toNat + 1) =
        t.toNat % d.toNat * 256 ^ (i - 1).toNat + lower x (i - 1).toNat +
          t.toNat / d.toNat * 256 ^ (i - 1).toNat * d.toNat := by
      have dm := Nat.div_add_mod t.toNat d.toNat
      have :
        rest.toNat * 256 ^ ((i - 1).toNat + 1) + lower x ((i - 1).toNat + 1) =
          t.toNat * 256 ^ (i - 1).toNat + lower x (i - 1).toNat := by
        rw [step, ht, Nat.pow_succ]
        grind
      rw [this]
      have :
        t.toNat * 256 ^ (i - 1).toNat =
          (d.toNat * (t.toNat / d.toNat) + t.toNat % d.toNat) * 256 ^ (i - 1).toNat := by
        rw [dm]
      rw [this]
      grind
    rw [r, lo] at i1 i2
    rw [hi'] at i1
    rw [uset_size] at i3
    refine ⟨?_, ?_, i3⟩
    · rw [i1, e, all, Nat.add_mul_div_right _ _ hd.1, Nat.pow_succ]
      grind
    · rw [i2, e, all, Nat.add_mul_mod_self_right]
  | case2 x i rest h =>
    intro hr hs hi
    rw [done hs hi h]
    have z : lower x 0 = 0 := rfl
    rw [z, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero, above_zero, Nat.div_eq_of_lt hr,
      Nat.mod_eq_of_lt hr]
    exact ⟨rfl, rfl, rfl⟩

/-- The quotient so far: one more part. -/
theorem quotient_step {q : ByteArray} {j : USize} {g : UInt64} {A B x : Nat} (hg : g.toNat < 2 ^ 32)
    (hj : j.toNat ≤ q.size) (fits : q.size + 8 < 2 ^ 32) (bound : A < B * 256 ^ q.size)
    (sum : (number q + 256 ^ j.toNat * g.toNat) * B + x = A) :
    number (carryAt q j g) = number q + 256 ^ j.toNat * g.toNat ∧
      (carryAt q j g).size = q.size := by
  have v := carryAt_number q j g 8 g.toNat_lt fits hj (Or.inl (by omega))
  refine ⟨v, ?_⟩
  have least := carryAt_size q j g 4 (by omega) (by omega) hj
  rcases carryAt_grows q j g 8 g.toNat_lt fits hj (Or.inl (by omega)) with e | e
  · exact e
  · apply Nat.le_antisymm _ least.1
    apply Nat.le_of_not_lt
    intro l
    have p : 256 ^ q.size ≤ 256 ^ ((carryAt q j g).size - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have : B * 256 ^ q.size ≤ B * number (carryAt q j g) := Nat.mul_le_mul_left _ (by omega)
    rw [v, Nat.mul_comm B (number q + _)] at this
    omega

theorem divLong_exact (x q b : ByteArray) (top : UInt64) (n : USize) (h : Ready x b top n)
    (A : Nat) :
    number q * number b + number x = A →
      A < number b * 256 ^ q.size →
      q.size + 8 < 2 ^ 32 →
      x.size < q.size + b.size →
      number (divLong x q b top n h).quotient = A / number b ∧
        Plain (divLong x q b top n h).quotient ∧
        number (divLong x q b top n h).rest = A % number b ∧
        Plain (divLong x q b top n h).rest := by
  fun_induction divLong x q b top n h with
  | case1 x q n h m big =>
    intro sum bound fits room
    have ⟨le, lt, least⟩ := h.length
    have less := h.smaller_iff.mp big
    have ⟨t, p, _⟩ := trim_exact q (by omega)
    have ⟨c, s⟩ := copy_low x (lengthFrom x n) 0 le
    rw [lower_whole le lt] at c
    have eq : A / number b = number q ∧ A % number b = number x := by
      have e : A = number x + number q * number b := by omega
      rw [e, Nat.add_mul_div_right _ _ h.pos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt less,
        Nat.mod_eq_of_lt less, Nat.zero_add]
      exact ⟨rfl, rfl⟩
    refine
      ⟨by rw [t, eq.1], p, by
        rw [eq.2]; exact c, ?_⟩
    intro pos
    intro bad
    have pos' : 0 < (copy x 0 (lengthFrom x n) 0).size := pos
    rcases least with z | z
    · omega
    · have step :=
        lower_step (copy x 0 (lengthFrom x n) 0) (n := (copy x 0 (lengthFrom x n) 0).size - 1)
          (by omega)
      have e : (copy x 0 (lengthFrom x n) 0).size - 1 + 1 = (copy x 0 (lengthFrom x n) 0).size := by
        omega
      have low := lower_lt (copy x 0 (lengthFrom x n) 0) ((copy x 0 (lengthFrom x n) 0).size - 1)
      have zero :
        ((copy x 0 (lengthFrom x n) 0)[(copy x 0 (lengthFrom x n) 0).size - 1]).toNat = 0 :=
        congrArg UInt8.toNat bad
      rw [e, lower_size, zero, Nat.mul_zero, Nat.add_zero, c, s] at step
      rw [s] at low
      omega
  | case2 x q n h m big g zero ih =>
    intro sum bound fits room
    have ⟨v, r⟩ := h.step (q := 1) (j := 0) (by decide) (h.one_holds big)
    have size :=
      (subMul_number x b 1 0 0 0 (by decide) (Nat.zero_le _) h.fits.1 h.fits.2
          (by
            rw [zero_word, zero_nat, above_zero, Nat.add_zero]; exact h.one_holds big)).2
    rw [zero_word, one_nat, Nat.pow_zero, Nat.one_mul, Nat.one_mul] at v
    have ⟨qv, qs⟩ :=
      quotient_step (q := q) (j := 0) (g := 1) (A := A) (B := number b) (x :=
        number (subMul x b 1 0 0 0)) (by decide)
        (by
          rw [zero_word]; exact Nat.zero_le _)
        fits bound
        (by
          rw [zero_word, one_nat, Nat.pow_zero, Nat.add_mul]
          omega)
    rw [zero_word, one_nat, Nat.pow_zero] at qv
    exact
      ih
        (by
          rw [qv, Nat.add_mul]; omega)
        (by
          rw [qs]; exact bound)
        (by
          rw [qs]; exact fits)
        (by
          rw [qs, size]; exact room)
  | case3 x q n h m big g j zero ih =>
    intro sum bound fits room
    have
      ⟨(g1 : g.toNat < 2 ^ 32), (g2 : 256 ^ j.toNat * (g.toNat * number b) ≤ number x),
        (g3 : j.toNat + b.size ≤ x.size)⟩ :=
      h.guess_holds big
    have ⟨v, r⟩ := h.step g1 g2
    have size :=
      (subMul_number x b g 0 j 0 (by omega) (Nat.zero_le _) h.fits.1 h.fits.2
          (by
            rw [zero_word, zero_nat, above_zero, Nat.add_zero]; exact g2)).2
    have dist :
      (number q + 256 ^ j.toNat * g.toNat) * number b =
        number q * number b + 256 ^ j.toNat * (g.toNat * number b) := by
      grind
    have ⟨qv, qs⟩ :=
      quotient_step (q := q) (j := j) (g := g) (A := A) (B := number b) (x :=
        number (subMul x b g 0 j 0)) g1 (by omega) fits bound
        (by
          rw [dist]; omega)
    exact
      ih
        (by
          rw [qv, dist]; omega)
        (by
          rw [qs]; exact bound)
        (by
          rw [qs]; exact fits)
        (by
          rw [qs, size]; exact room)

theorem plain_whole {a : ByteArray} (h : Plain a) (hs : a.size < 2 ^ 32) :
    Plain (copy a 0 a.usize 0) := by
  have l := copy_list a 0 a.usize 0 (Nat.zero_le _)
  simp only [USize.toNat_zero, List.drop_zero, Nat.sub_zero, usize_eq hs] at l
  rw [List.take_of_length_le (Nat.le_of_eq (length_eq a))] at l
  have e : copy a 0 a.usize 0 = a := by
    apply ByteArray.ext
    exact Array.toList_inj.mp l
  rw [e]
  exact h

end FvdepAudit.Wasm.Number.Proof
