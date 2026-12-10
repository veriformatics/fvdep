import Fvdep.Profiles.Cpython.Base64.V1_0_0

/-! Proofs of `cpython:base64@3.14` 1.0.0's claims (phase 2). The decoder's exact relation rests on
two lemmas: the strict path = strict decoding of its input with the filling bits cleared
(`strict_eq`), and a canonical spelling has no filling bits to clear (`clearFill_of_decode`). -/

namespace FvdepProofs.Profiles.Cpython.Base64.V1_0_0

set_option linter.unusedSimpArgs false
open Fvdep.Profile.V1_0_0
open Fvdep.Profiles.Cpython.Base64.V1_0_0
open Fvdep.Base64.Rfc4648.V1_0_0 (value standard decodeWith)

theorem b64encodeExact : Fvdep.Profiles.Cpython.Base64.V1_0_0.b64encodeExact := by
  intro x _
  rfl

theorem urlsafeB64encodeExact : Fvdep.Profiles.Cpython.Base64.V1_0_0.urlsafeB64encodeExact := by
  intro x _
  rfl

set_option maxRecDepth 8192 in
/-- `table_a2b_base64` = the standard alphabet's values, byte by byte. -/
theorem sextetOf_value_all : ∀ n, n < 256 → sextetOf n = value standard (Char.ofNat n) := by decide

set_option maxRecDepth 8192 in
theorem sextetOf_lt_all : ∀ n, n < 256 → (sextetOf n).all (fun i => decide (i < 64)) = true := by
  decide

set_option maxRecDepth 8192 in
theorem symbolByte_sextetOf_all :
    ∀ n, n < 256 → (sextetOf n).all (fun i => decide ((symbolByte i).toNat = n)) = true := by decide

set_option maxRecDepth 8192 in
theorem sextet_symbolByte_all : ∀ i, i < 64 → sextet (symbolByte i) = some i := by decide

set_option maxRecDepth 8192 in
theorem pad_all : ∀ n, n < 256 → decide (Char.ofNat n = '=') = decide (n = 61) := by decide

theorem sextet_value (b : UInt8) : value standard (Char.ofNat b.toNat) = sextet b :=
  (sextetOf_value_all b.toNat (UInt8.toNat_lt_size b)).symm

theorem sextet_lt {b : UInt8} {i : Nat} (h : sextet b = some i) : i < 64 := by
  have hall := sextetOf_lt_all b.toNat (UInt8.toNat_lt_size b)
  simp only [sextet] at h
  rw [h] at hall
  simpa using hall

theorem symbolByte_of_sextet {b : UInt8} {i : Nat} (h : sextet b = some i) : symbolByte i = b := by
  have hall := symbolByte_sextetOf_all b.toNat (UInt8.toNat_lt_size b)
  simp only [sextet] at h
  rw [h] at hall
  exact UInt8.toNat.inj (by simpa using hall)

theorem pad_iff (b : UInt8) : Char.ofNat b.toNat = '=' ↔ b = 61 := by
  have h := pad_all b.toNat (UInt8.toNat_lt_size b)
  constructor
  · intro e
    have hn : b.toNat = 61 := by simpa [e] using h
    exact UInt8.toNat.inj (by simpa using hn)
  · intro e
    subst e
    decide

theorem sextet_pad : sextet 61 = none := by decide

theorem clearLow_some {k : Nat} (hk : k = 16 ∨ k = 4) {c : UInt8} {i : Nat}
    (h : sextet c = some i) : sextet (clearLow k c) = some (i / k * k) := by
  simp only [clearLow, h]
  apply sextet_symbolByte_all
  have := sextet_lt h
  rcases hk with rfl | rfl <;> omega

theorem clearLow_none {k : Nat} {c : UInt8} (h : sextet c = none) : clearLow k c = c := by
  simp [clearLow, h]

theorem bytes3 (i0 i1 i2 i3 : Nat) (h2 : i2 < 64) (h3 : i3 < 64) :
    [(i0 * 4 + i1 / 16).toUInt8, (i1 % 16 * 16 + i2 / 4).toUInt8, (i2 % 4 * 64 + i3).toUInt8] =
      [((i0 * 262144 + i1 * 4096 + i2 * 64 + i3) / 65536).toUInt8,
        ((i0 * 262144 + i1 * 4096 + i2 * 64 + i3) / 256 % 256).toUInt8,
        ((i0 * 262144 + i1 * 4096 + i2 * 64 + i3) % 256).toUInt8] := by
  rw [show i0 * 4 + i1 / 16 = (i0 * 262144 + i1 * 4096 + i2 * 64 + i3) / 65536 by omega,
    show i1 % 16 * 16 + i2 / 4 = (i0 * 262144 + i1 * 4096 + i2 * 64 + i3) / 256 % 256 by omega,
    show i2 % 4 * 64 + i3 = (i0 * 262144 + i1 * 4096 + i2 * 64 + i3) % 256 by omega]

theorem bytes2 (i0 i1 i2 : Nat) (h2 : i2 < 64) :
    [(i0 * 4 + i1 / 16).toUInt8, (i1 % 16 * 16 + i2 / 4).toUInt8] =
      [((i0 * 4096 + i1 * 64 + i2 / 4 * 4) / 1024).toUInt8,
        ((i0 * 4096 + i1 * 64 + i2 / 4 * 4) / 4 % 256).toUInt8] := by
  rw [show i0 * 4 + i1 / 16 = (i0 * 4096 + i1 * 64 + i2 / 4 * 4) / 1024 by omega,
    show i1 % 16 * 16 + i2 / 4 = (i0 * 4096 + i1 * 64 + i2 / 4 * 4) / 4 % 256 by omega]

theorem bytes1 (i0 i1 : Nat) :
    [(i0 * 4 + i1 / 16).toUInt8] = [(i0 * 4 + i1 / 16 * 16 / 16).toUInt8] := by
  rw [show i1 / 16 * 16 / 16 = i1 / 16 by omega]

theorem quad_eq (c0 c1 c2 c3 : UInt8) :
    quad c0 c1 c2 c3 =
      Fvdep.Base64.Rfc4648.V1_0_0.quad standard (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
        (Char.ofNat c2.toNat) (Char.ofNat c3.toNat) := by
  simp only [quad, Fvdep.Base64.Rfc4648.V1_0_0.quad, sextet_value]
  cases h0 : sextet c0 with
  | none => simp only [Bind.bind, Option.bind]
  | some i0 =>
    cases h1 : sextet c1 with
    | none => simp only [Bind.bind, Option.bind]
    | some i1 =>
      cases h2 : sextet c2 with
      | none => simp only [Bind.bind, Option.bind]
      | some i2 =>
        cases h3 : sextet c3 with
        | none => simp only [Bind.bind, Option.bind]
        | some i3 =>
          simp only [Bind.bind, Option.bind]
          exact congrArg some (bytes3 i0 i1 i2 i3 (sextet_lt h2) (sextet_lt h3))

theorem clearLow_ne_pad {k : Nat} (hk : k = 16 ∨ k = 4) {c : UInt8} (hc : c ≠ 61) :
    clearLow k c ≠ 61 := by
  cases h : sextet c with
  | none =>
    rw [clearLow_none h]
    exact hc
  | some i =>
    intro e
    have := clearLow_some hk h
    rw [e, sextet_pad] at this
    cases this

theorem lat_pad : Char.ofNat (61 : UInt8).toNat = '=' := by decide

theorem final_eq (c0 c1 c2 c3 : UInt8) :
    final c0 c1 c2 c3 = decodeWith standard (latin1 (clearFill [c0, c1, c2, c3])) := by
  by_cases h3 : c3 = 61
  · subst h3
    by_cases h2 : c2 = 61
    · subst h2
      simp only [final, clearFill, latin1, List.map, decodeWith, List.isEmpty_nil, ite_true,
        Fvdep.Base64.Rfc4648.V1_0_0.final, lat_pad, sextet_value]
      cases h0 : sextet c0 with
      | none => simp only [Bind.bind, Option.bind]
      | some i0 =>
        cases h1 : sextet c1 with
        | none =>
          rw [clearLow_none h1, h1]
          simp only [Bind.bind, Option.bind]
        | some i1 =>
          rw [clearLow_some (Or.inl rfl) h1]
          have hz : i1 / 16 * 16 % 16 = 0 := by omega
          simp only [Bind.bind, Option.bind]
          show
            some [(i0 * 4 + i1 / 16).toUInt8] =
              if i1 / 16 * 16 % 16 = 0 then some [(i0 * 4 + i1 / 16 * 16 / 16).toUInt8] else none
          rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
          exact congrArg some (bytes1 i0 i1)
    · have hne : ¬Char.ofNat (clearLow 4 c2).toNat = '=' := fun e =>
        clearLow_ne_pad (Or.inr rfl) h2 ((pad_iff _).mp e)
      simp only [final, clearFill, latin1, List.map, decodeWith, List.isEmpty_nil, ite_true, h2,
        ite_false, Fvdep.Base64.Rfc4648.V1_0_0.final, lat_pad, hne, sextet_value]
      cases h0 : sextet c0 with
      | none => simp only [Bind.bind, Option.bind]
      | some i0 =>
        cases h1 : sextet c1 with
        | none => simp only [Bind.bind, Option.bind]
        | some i1 =>
          cases hc : sextet c2 with
          | none =>
            rw [clearLow_none hc, hc]
            simp only [Bind.bind, Option.bind]
          | some i2 =>
            rw [clearLow_some (Or.inr rfl) hc]
            have hz : i2 / 4 * 4 % 4 = 0 := by
              have := sextet_lt hc
              omega
            simp only [Bind.bind, Option.bind]
            show
              some [(i0 * 4 + i1 / 16).toUInt8, (i1 % 16 * 16 + i2 / 4).toUInt8] =
                if i2 / 4 * 4 % 4 = 0 then
                  some
                    [((i0 * 4096 + i1 * 64 + i2 / 4 * 4) / 1024).toUInt8,
                      ((i0 * 4096 + i1 * 64 + i2 / 4 * 4) / 4 % 256).toUInt8]
                else none
            rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
            exact congrArg some (bytes2 i0 i1 i2 (sextet_lt hc))
  · have hne : ¬Char.ofNat c3.toNat = '=' := fun e => h3 ((pad_iff _).mp e)
    simp only [final, clearFill, latin1, List.map, decodeWith, List.isEmpty_nil, h3, ite_false,
      Fvdep.Base64.Rfc4648.V1_0_0.final, hne]
    exact quad_eq c0 c1 c2 c3

theorem clearFill_ne_nil {x : List UInt8} (h : x ≠ []) : clearFill x ≠ [] := by
  match x, h with
  | [c0, c1, c2, c3], _ =>
    simp only [clearFill]
    split <;> (try split) <;> simp
  | _ :: _ :: _ :: _ :: _ :: _, _ => simp [clearFill]
  | [_], _ => simp [clearFill]
  | [_, _], _ => simp [clearFill]
  | [_, _, _], _ => simp [clearFill]

theorem strict_cons5 (c0 c1 c2 c3 c4 : UInt8) (rest : List UInt8) :
    strict (c0 :: c1 :: c2 :: c3 :: c4 :: rest) =
      (do
        let q ← quad c0 c1 c2 c3
        let t ← strict (c4 :: rest)
        some (q ++ t)) := rfl

theorem clearFill_cons5 (c0 c1 c2 c3 c4 : UInt8) (rest : List UInt8) :
    clearFill (c0 :: c1 :: c2 :: c3 :: c4 :: rest) =
      c0 :: c1 :: c2 :: c3 :: clearFill (c4 :: rest) := rfl

theorem decodeWith_cons5 (a0 a1 a2 a3 a4 : Char) (l : List Char) :
    decodeWith standard (a0 :: a1 :: a2 :: a3 :: a4 :: l) =
      (do
        let q ← Fvdep.Base64.Rfc4648.V1_0_0.quad standard a0 a1 a2 a3
        let t ← decodeWith standard (a4 :: l)
        some (q ++ t)) := rfl

theorem clearFill_cons {c : UInt8} {rest : List UInt8} :
    ∃ d ds, clearFill (c :: rest) = d :: ds := by
  cases h : clearFill (c :: rest) with
  | nil => exact absurd h (clearFill_ne_nil (List.cons_ne_nil _ _))
  | cons d ds => exact ⟨d, ds, rfl⟩

/-- The strict path = strict decoding of the input with its filling bits cleared. -/
theorem strict_eq : ∀ x : List UInt8, strict x = decodeWith standard (latin1 (clearFill x))
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [c0, c1, c2, c3] => final_eq c0 c1 c2 c3
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest => by
    obtain ⟨d, ds, hd⟩ := clearFill_cons (c := c4) (rest := rest)
    have ih := strict_eq (c4 :: rest)
    rw [strict_cons5, clearFill_cons5, ih, hd]
    simp only [latin1, List.map]
    rw [decodeWith_cons5, quad_eq]

/-- A canonical spelling has no filling bits to clear. -/
theorem clearFill_of_decode :
    ∀ (x b : List UInt8), decodeWith standard (latin1 x) = some b → clearFill x = x
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | [_, _, _], _, _ => rfl
  | [c0, c1, c2, c3], b, h => by
    have hb : final c0 c1 c2 c3 = decodeWith standard (latin1 (clearFill [c0, c1, c2, c3])) :=
      final_eq c0 c1 c2 c3
    by_cases h3 : c3 = 61
    · subst h3
      by_cases h2 : c2 = 61
      · subst h2
        simp only [decodeWith, latin1, List.map, List.isEmpty_nil, ite_true,
          Fvdep.Base64.Rfc4648.V1_0_0.final, lat_pad, sextet_value] at h
        cases h0 : sextet c0 <;> cases h1 : sextet c1 <;> simp [h0, h1, Option.bind] at h
        rename_i i1
        obtain ⟨hz, -⟩ := h
        have he : clearLow 16 c1 = c1 := by
          simp only [clearLow, h1]
          rw [show i1 / 16 * 16 = i1 by omega]
          exact symbolByte_of_sextet h1
        simp [clearFill, he]
      · have hne : ¬Char.ofNat c2.toNat = '=' := fun e => h2 ((pad_iff _).mp e)
        simp only [decodeWith, latin1, List.map, List.isEmpty_nil, ite_true,
          Fvdep.Base64.Rfc4648.V1_0_0.final, lat_pad, hne, ite_false, sextet_value] at h
        cases h0 : sextet c0 <;> cases h1 : sextet c1 <;> cases hc : sextet c2 <;>
          simp [h0, h1, hc, Option.bind] at h
        rename_i i2
        obtain ⟨hz, -⟩ := h
        have he : clearLow 4 c2 = c2 := by
          simp only [clearLow, hc]
          rw [show i2 / 4 * 4 = i2 by omega]
          exact symbolByte_of_sextet hc
        simp [clearFill, h2, he]
    · simp [clearFill, h3]
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest, b, h => by
    simp only [latin1, List.map] at h
    rw [decodeWith_cons5] at h
    cases hq :
      Fvdep.Base64.Rfc4648.V1_0_0.quad standard (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
        (Char.ofNat c2.toNat) (Char.ofNat c3.toNat) with
    | none =>
      rw [hq] at h
      cases h
    | some q =>
      rw [hq] at h
      cases ht :
        decodeWith standard
          (Char.ofNat c4.toNat :: List.map (fun x => Char.ofNat x.toNat) rest) with
      | none =>
        rw [ht] at h
        cases h
      | some t =>
        have ih := clearFill_of_decode (c4 :: rest) t (by simpa [latin1] using ht)
        rw [clearFill_cons5, ih]

theorem b64decodeValidateExact : Fvdep.Profiles.Cpython.Base64.V1_0_0.b64decodeValidateExact := by
  intro x _
  show
    some (strict x) =
      expected [⟨unusedBitsGuard, unusedBitsBehaviour⟩] latin1In resultOut
        Fvdep.Base64.Decode.V1_0_0.decode x
  rw [strict_eq x]
  by_cases hg : unusedBitsGuard x = true
  · simp [expected, pick, hg, unusedBitsBehaviour, Fvdep.Base64.Decode.V1_0_0.decode]
  · have hpick : pick [⟨unusedBitsGuard, unusedBitsBehaviour⟩] x = none := by simp [pick, hg]
    simp only [expected, hpick, latin1In, resultOut, Option.map_some]
    by_cases hc : clearFill x = x
    · rw [hc]
      rfl
    · have hnone : decodeWith standard (latin1 (clearFill x)) = none := by
        simp only [unusedBitsGuard, Fvdep.Base64.Decode.V1_0_0.decode, Bool.and_eq_true, bne_iff_ne,
          ne_eq, hc, not_false_eq_true, true_and, Option.isSome_iff_ne_none,
          Decidable.not_not] at hg
        exact hg
      have hx : decodeWith standard (latin1 x) = none := by
        cases h : decodeWith standard (latin1 x) with
        | none => rfl
        | some b => exact absurd (clearFill_of_decode x b h) hc
      rw [hnone]
      show some none = some (decodeWith standard (latin1 x))
      rw [hx]

theorem unusedBitsClaim : Fvdep.Profiles.Cpython.Base64.V1_0_0.unusedBitsClaim := by
  unfold Fvdep.Profiles.Cpython.Base64.V1_0_0.unusedBitsClaim Witness
  decide

end FvdepProofs.Profiles.Cpython.Base64.V1_0_0
