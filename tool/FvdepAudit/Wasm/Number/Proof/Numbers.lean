import FvdepAudit.Wasm.Number.Proof.Arith
import FvdepAudit.Wasm.Number.Spec

/-! Powers, divisors, decimal digits, integers (contract U27 Z). -/

namespace FvdepAudit.Wasm.Number.Proof

open FvdepCore.Wasm.Number
open FvdepAudit.Wasm.Number.Spec (spells Top signed meaning spelled)

theorem powerByte_exact (a m : Nat) (byte j : UInt8) (acc : Nat) :
    ∀ E : Nat,
      j.toNat ≤ 8 →
        acc = a ^ E % m →
        powerByte a m byte j acc = a ^ (E * 2 ^ j.toNat + byte.toNat % 2 ^ j.toNat) % m := by
  fun_induction powerByte a m byte j acc with
  | case1 j acc h =>
    intro E _ hacc
    have : j.toNat = 0 := by
      rw [eq_of_beq h]; rfl
    rw [this, hacc, Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]
  | case2 j acc h acc' ih =>
    intro E hj hacc
    have ne : j.toNat ≠ 0 := fun e =>
      h
        (by
          rw [beq_iff_eq]
          exact UInt8.toNat_inj.mp (e.trans UInt8.toNat_zero.symm))
    have one : (1 : UInt8).toNat = 1 := rfl
    have ej : (j - 1).toNat = j.toNat - 1 := by
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by omega)), one]
    have sq : acc' = a ^ (2 * E) % m := by
      show acc * acc % m = _
      rw [hacc, ← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]
    have bit : ((byte >>> (j - 1)) &&& 1).toNat = byte.toNat / 2 ^ (j - 1).toNat % 2 := by
      rw [UInt8.toNat_and, one, UInt8.toNat_shiftRight, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have next :
      (if (byte >>> (j - 1)) &&& 1 == 0 then acc' else acc' * a % m) =
        a ^ (2 * E + byte.toNat / 2 ^ (j - 1).toNat % 2) % m := by
      split
      · rename_i z
        have : byte.toNat / 2 ^ (j - 1).toNat % 2 = 0 := by
          rw [← bit, eq_of_beq z]
          rfl
        rw [this, Nat.add_zero, sq]
      · rename_i z
        have : byte.toNat / 2 ^ (j - 1).toNat % 2 = 1 := by
          have ne0 : ((byte >>> (j - 1)) &&& 1).toNat ≠ 0 := fun e =>
            z
              (by
                rw [beq_iff_eq]
                exact UInt8.toNat_inj.mp (e.trans UInt8.toNat_zero.symm))
          rw [bit] at ne0
          omega
        rw [this, sq, Nat.pow_succ, Nat.mod_mul_mod]
    simp only [dite_eq_ite] at ih
    rw [ih (2 * E + byte.toNat / 2 ^ (j - 1).toNat % 2) (by omega) next]
    congr 2
    have split :
      byte.toNat % 2 ^ j.toNat =
        2 ^ (j - 1).toNat * (byte.toNat / 2 ^ (j - 1).toNat % 2) +
          byte.toNat % 2 ^ (j - 1).toNat := by
      have e : j.toNat = (j - 1).toNat + 1 := by omega
      rw [e, Nat.pow_succ, Nat.mod_mul]
      omega
    have e : j.toNat = (j - 1).toNat + 1 := by omega
    rw [split, e, Nat.pow_succ]
    grind

theorem powerFrom_exact (a m : Nat) (e : ByteArray) (i : USize) (acc : Nat) (hs : e.size < 2 ^ 32) :
    ∀ E : Nat,
      i.toNat ≤ e.size →
        acc = a ^ E % m →
        powerFrom a m e i acc = a ^ (E * 256 ^ i.toNat + lower e i.toNat) % m := by
  fun_induction powerFrom a m e i acc with
  | case1 i acc h ih =>
    intro E hi hacc
    have b := back h
    have p := powerByte_exact a m (e.uget (i - 1) (below h)) 8 acc E (by decide) hacc
    have e8 : (8 : UInt8).toNat = 8 := rfl
    have two : (2 : Nat) ^ 8 = 256 := by decide
    rw [e8, two, Nat.mod_eq_of_lt (e.uget (i - 1) (below h)).toNat_lt] at p
    rw [ih _ (by omega) p, b, lower_step e (below h), Nat.pow_succ]
    congr 2
    show
      _ =
        E * (256 ^ (i - 1).toNat * 256) +
          (lower e (i - 1).toNat + 256 ^ (i - 1).toNat * (e.uget (i - 1) (below h)).toNat)
    grind
  | case2 i acc h =>
    intro E hi hacc
    rw [done hs hi h, hacc]
    have : lower e 0 = 0 := rfl
    rw [this, Nat.pow_zero, Nat.mul_one, Nat.add_zero]

theorem power_number (a : Nat) (e : Big) (m : Nat) : power a e m = a ^ number e.bytes % m := by
  have p :=
    powerFrom_exact a m e.bytes e.bytes.usize (1 % m) e.small 0 (usize_le _) (by rw [Nat.pow_zero])
  rw [power, p, usize_eq e.small, lower_size, Nat.zero_mul, Nat.zero_add]

theorem gcd_number (a b : Nat) : gcd a b = Nat.gcd a b := by
  fun_induction gcd a b with
  | case1 a => rw [Nat.gcd_zero_right]
  | case2 a b h ih => rw [ih, Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

theorem decimalFrom_exact (s : ByteArray) (i : USize) (acc : Nat) (hs : s.size < 2 ^ 32)
    (digits : ∀ c ∈ s.data.toList, 48 ≤ c.toNat) :
    decimalFrom s i acc =
      (s.data.toList.drop i.toNat).foldl (fun n c => 10 * n + (c.toNat - 48)) acc := by
  fun_induction decimalFrom s i acc with
  | case1 i acc h ih =>
    have hi := below h
    have l : i.toNat < s.data.toList.length := hi
    have e48 : (48 : UInt8).toNat = 48 := rfl
    have ge : 48 ≤ (s.uget i (below h)).toNat := digits _ (List.getElem_mem l)
    rw [ih, next h, List.drop_eq_getElem_cons l, List.foldl_cons]
    congr 1
    rw [UInt8.toNat_sub_of_le _ _
        (UInt8.le_iff_toNat_le.mpr
          (by
            rw [e48]; exact ge)),
      e48, Nat.mul_comm acc 10]
    rfl
  | case2 i acc h =>
    rw [List.drop_eq_nil_of_le (past hs h)]
    rfl

theorem decimal_number (s : ByteArray) (hs : s.size + 16 ≤ 2 ^ 31)
    (digits : ∀ c ∈ s.data.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57) :
    decimal s = spelled s.data.toList := by
  rw [decimal, decimalFrom_exact s 0 0 (by omega) (fun c h => (digits c h).1), zero_word]
  rfl

/-! ## Integers -/

theorem iadd_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    meaning (iadd x a y b) = signed x a + signed y b := by
  have mixed (p : Bool) :
    meaning (if a < b then (⟨b - a, !p⟩ : Signed) else ⟨a - b, p⟩) =
      signed p a + signed (!p) b := by
    split <;> cases p <;>
      simp only [meaning, signed, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  cases x <;> cases y
  · show signed false (a + b) = _
    simp only [signed, Bool.false_eq_true, ↓reduceIte]
    omega
  · exact mixed false
  · exact mixed true
  · show signed true (a + b) = _
    simp only [signed, ↓reduceIte]
    omega

theorem signed_not (x : Bool) (a : Nat) : signed (!x) a = -signed x a := by
  cases x <;> simp [signed]

theorem isub_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    meaning (isub x a y b) = signed x a - signed y b := by
  rw [isub, iadd_exact, signed_not]
  omega

theorem ineg_exact (x : Bool) (a : Nat) : meaning (ineg x a) = -signed x a := signed_not x a

theorem imul_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    meaning (imul x a y b) = signed x a * signed y b := by
  cases x <;> cases y <;> simp [imul, meaning, signed, Int.mul_neg, Int.neg_mul]

theorem itdiv_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    meaning (itdiv x a y b) = (signed x a).tdiv (signed y b) := by
  cases x <;> cases y <;> simp [itdiv, meaning, signed, Int.tdiv_neg, Int.neg_tdiv]

theorem itmod_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    meaning (itmod x a b) = (signed x a).tmod (signed y b) := by
  cases x <;> cases y <;> simp [itmod, meaning, signed, Int.tmod_neg, Int.neg_tmod] <;> rfl

theorem up_div {a b : Nat} (h : 0 < b) :
    (((a + b - 1) / b : Nat) : Int) = -(-(a : Int) / (b : Int)) := by
  have hb : (0 : Int) < b := by omega
  have key : (-(a : Int)) / (b : Int) = -(((a + b - 1) / b : Nat) : Int) := by
    rw [Int.ediv_eq_iff_of_pos hb]
    have dm := Nat.div_add_mod (a + b - 1) b
    have lt := Nat.mod_lt (a + b - 1) h
    generalize hq : (a + b - 1) / b = q at dm ⊢
    generalize (a + b - 1) % b = r at dm lt
    have e : (b : Int) * (q : Int) + (r : Int) = (a : Int) + (b : Int) - 1 := by
      have := congrArg (Nat.cast (R := Int)) dm
      rw [Int.natCast_add, Int.natCast_mul] at this
      omega
    constructor
    · rw [Int.neg_mul, Int.mul_comm]
      omega
    · rw [Int.neg_mul, Int.mul_comm]
      omega
  rw [key, Int.neg_neg]

theorem iediv_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    meaning (iediv x a y b) = signed x a / signed y b := by
  rcases Nat.eq_zero_or_pos b with z | pos
  · rw [z]
    cases x <;> cases y <;> simp [iediv, meaning, signed]
  · have ne : (b != 0) = true := by
      simp; omega
    have u := up_div (a := a) pos
    cases x <;> cases y <;>
      simp only [iediv, meaning, signed, ne, Bool.and_self, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.not_false, Int.ediv_neg,
        Int.natCast_ediv]
    · omega
    · omega

theorem iemod_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    meaning (iemod x a b) = signed x a % signed y b := by
  have flip (n : Int) : n % signed y b = n % (b : Int) := by cases y <;> simp [signed]
  rw [flip]
  cases x
  · simp [iemod, meaning, signed]
  · simp only [iemod, ↓reduceIte]
    split
    · rename_i z
      have : b = 0 := eq_of_beq z
      rw [this]
      simp [meaning, signed]
    · rename_i z
      have pos : 0 < b :=
        Nat.pos_of_ne_zero fun e =>
          z
            (by
              rw [e]; rfl)
      have hb : (0 : Int) < b := by omega
      split
      · rename_i r
        have r := eq_of_beq r
        simp only [meaning, signed, r, Bool.false_eq_true, ↓reduceIte]
        symm
        apply Int.emod_eq_zero_of_dvd
        rw [Int.dvd_neg]
        exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero r)
      · rename_i r
        have rpos : a % b ≠ 0 := fun e =>
          r
            (by
              rw [e]; rfl)
        have lt := Nat.mod_lt a pos
        have dm := Nat.div_add_mod a b
        simp only [meaning, signed, Bool.false_eq_true, ↓reduceIte]
        have e :
          -(a : Int) = ((b - a % b : Nat) : Int) + (b : Int) * (-((a / b : Nat) : Int) - 1) := by
          have := congrArg (Nat.cast (R := Int)) dm
          rw [Int.natCast_add, Int.natCast_mul] at this
          rw [Int.natCast_sub (Nat.le_of_lt lt), Int.mul_sub, Int.mul_neg, Int.mul_one]
          omega
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem order_of (m n : Int) :
    (m < n → Ord.compare m n = .lt) ∧
      (m = n → Ord.compare m n = .eq) ∧ (n < m → Ord.compare m n = .gt) := by
  rw [show Ord.compare m n = compareOfLessAndEq m n from rfl, compareOfLessAndEq]
  refine ⟨fun h => ite_eq_left h, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem icompare_exact (x : Bool) (a : Nat) (y : Bool) (b : Nat) :
    icompare x a y b = Ord.compare (signed x a) (signed y b) := by
  have ⟨lt, eq, gt⟩ := order_of (signed x a) (signed y b)
  rw [icompare]
  split
  · rename_i h
    rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    refine (eq ?_).symm
    rcases h with ⟨e, s | z⟩
    · rw [e, s]
    · rw [← e, z]
      cases x <;> cases y <;> rfl
  · rename_i h
    rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    cases x <;> cases y <;>
      simp only [signed, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and,
        Bool.true_or, Bool.false_or, decide_eq_true_eq] at lt eq gt ⊢
    · split
      · exact (gt (by omega)).symm
      · exact
          (lt
              (by
                have : a ≠ b := fun e => h ⟨e, Or.inl rfl⟩
                omega)).symm
    · refine (gt ?_).symm
      have : ¬(a = b ∧ a = 0) := fun e => h ⟨e.1, Or.inr e.2⟩
      omega
    · refine (lt ?_).symm
      have : ¬(a = b ∧ a = 0) := fun e => h ⟨e.1, Or.inr e.2⟩
      omega
    · split
      · exact (gt (by omega)).symm
      · exact
          (lt
              (by
                have : a ≠ b := fun e => h ⟨e, Or.inl rfl⟩
                omega)).symm

theorem ilow_number (x : Bool) (d : Big) :
    ((ilow x d).toNat : Int) = signed x (number d.bytes) % 2 ^ 64 := by
  have l := low_number d
  cases x
  · simp only [ilow, signed, Bool.false_eq_true, ↓reduceIte, l]
    omega
  · simp only [ilow, signed, ↓reduceIte, UInt64.toNat_sub, l, zero_nat]
    omega

end FvdepAudit.Wasm.Number.Proof
