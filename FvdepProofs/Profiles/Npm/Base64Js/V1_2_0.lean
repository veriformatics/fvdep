import Fvdep.Profiles.Npm.Base64Js.V1_2_0
import FvdepProofs.Base64.Rfc4648.V1_0_0

/-! Proofs of `npm:base64-js@1.5.1` 1.2.0's `toByteArray` claims (phase 2): the exact relation —
the loop + the tails = the strict decoding of the sanitized spelling (`ordinary`), an input outside
every guard is its own sanitized spelling or rejected by both sides — and the six witnesses. -/

namespace FvdepProofs.Profiles.Npm.Base64Js.V1_2_0

open Fvdep.Base64.Rfc4648.V1_0_0 Fvdep.Profile.V1_0_0
open Fvdep.Profiles.Npm.Base64Js.V1_2_0
open FvdepProofs.Base64.Rfc4648.V1_0_0

/-! ## The sanitized units -/

theorem rev_lt (u : UInt16) : rev u < 64 := by
  unfold rev
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals omega

theorem value_sanitize (u : UInt16) : value standard (sanitize u) = some (rev u) :=
  standard_good.valueSymbol _ (rev_lt u)

theorem sanitize_ne (u : UInt16) : sanitize u ≠ '=' := standard_good.symbolNePad _ (rev_lt u)

theorem cleared_lt (m : Nat) (u : UInt16) : rev u / m * m < 64 :=
  Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (rev_lt u)

theorem value_cleared (m : Nat) (u : UInt16) :
    value standard (cleared m u) = some (rev u / m * m) :=
  standard_good.valueSymbol _ (cleared_lt m u)

theorem cleared_ne (m : Nat) (u : UInt16) : cleared m u ≠ '=' :=
  standard_good.symbolNePad _ (cleared_lt m u)

theorem quad_units (a b c d : UInt16) :
    quad standard (sanitize a) (sanitize b) (sanitize c) (sanitize d) =
      some (quartets [a, b, c, d] 1) := by
  have ha := rev_lt a
  have hb := rev_lt b
  have hc := rev_lt c
  have hd := rev_lt d
  simp only [quad, value_sanitize, Option.bind_eq_bind, Option.bind_some, quartets, List.append_nil]
  rw [Nat.mod_eq_of_lt (a := (rev a * 262144 + rev b * 4096 + rev c * 64 + rev d) / 65536)
      (by omega)]

/-! ## The quartet loop -/

theorem quartets_cons (a b c d : UInt16) (rest : List UInt16) (k : Nat) :
    quartets (a :: b :: c :: d :: rest) (k + 1) = quartets [a, b, c, d] 1 ++ quartets rest k := by
  simp only [quartets, List.append_nil]

theorem quartets_zero (us : List UInt16) : quartets us 0 = [] := by
  unfold quartets
  split <;> simp_all

theorem quartets_length :
    ∀ (k : Nat) (us : List UInt16), us.length = 4 * k → (quartets us k).length = 3 * k
  | 0, us, _ => by simp [quartets_zero]
  | k + 1, a :: b :: c :: d :: rest, h => by
    have hr : rest.length = 4 * k := by
      simp only [List.length_cons] at h
      omega
    simp only [quartets, List.length_append, List.length_cons, List.length_nil,
      quartets_length k rest hr]
    omega
  | _ + 1, [], h | _ + 1, [_], h | _ + 1, [_, _], h | _ + 1, [_, _, _], h => by
    simp only [List.length_cons, List.length_nil] at h
    omega

theorem quartets_append :
    ∀ (k : Nat) (us t : List UInt16), us.length = 4 * k → quartets (us ++ t) k = quartets us k
  | 0, us, t, _ => by simp only [quartets_zero]
  | k + 1, a :: b :: c :: d :: rest, t, h => by
    have hr : rest.length = 4 * k := by
      simp only [List.length_cons] at h
      omega
    simp only [List.cons_append, quartets, quartets_append k rest t hr]
  | _ + 1, [], _, h | _ + 1, [_], _, h | _ + 1, [_, _], _, h | _ + 1, [_, _, _], _, h => by
    simp only [List.length_cons, List.length_nil] at h
    omega

theorem take_length {s : List UInt16} {n : Nat} (h : n ≤ s.length) : (s.take n).length = n := by
  rw [List.length_take, Nat.min_eq_left h]

theorem quartets_take {s : List UInt16} {k : Nat} (h : 4 * k ≤ s.length) :
    quartets (s.take (4 * k)) k = quartets s k := by
  have e := quartets_append k (s.take (4 * k)) (s.drop (4 * k)) (take_length h)
  rwa [List.take_append_drop, eq_comm] at e

/-- Whole quartets before a tail decode to the loop's bytes, the tail after them. -/
theorem decode_units :
    ∀ (k : Nat) (us : List UInt16) (t : List Char),
      us.length = 4 * k →
        t ≠ [] →
        decodeWith standard (us.map sanitize ++ t) =
          (decodeWith standard t).map fun b => quartets us k ++ b
  | 0, us, t, h, _ => by
    have hu : us = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    simp [quartets_zero]
  | k + 1, a :: b :: c :: d :: rest, t, h, ht => by
    have hr : rest.length = 4 * k := by
      simp only [List.length_cons] at h
      omega
    have hne : (rest.map sanitize ++ t).isEmpty = false := by
      cases t with
      | nil => exact absurd rfl ht
      | cons x xs => cases rest <;> rfl
    simp only [List.map_cons, List.cons_append, decodeWith, hne, Bool.false_eq_true, ↓reduceIte,
      quad_units, decode_units k rest t hr ht, Option.bind_eq_bind, Option.bind_some,
      quartets_cons a b c d rest k]
    cases decodeWith standard t with
    | none => rfl
    | some x => simp only [Option.map_some, Option.bind_some, List.append_assoc]
  | _ + 1, [], _, h, _ | _ + 1, [_], _, h, _ | _ + 1, [_, _], _, h, _ | _ + 1, [_, _, _], _, h, _ =>
    by
    simp only [List.length_cons, List.length_nil] at h
    omega

/-- Whole quartets alone decode to the loop's bytes. -/
theorem decode_all :
    ∀ (k : Nat) (us : List UInt16),
      us.length = 4 * k → decodeWith standard (us.map sanitize) = some (quartets us k)
  | 0, us, h => by
    have hu : us = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    rfl
  | k + 1, a :: b :: c :: d :: rest, h => by
    have hr : rest.length = 4 * k := by
      simp only [List.length_cons] at h
      omega
    rw [quartets_cons]
    cases rest with
    | nil =>
      have hk : k = 0 := by
        simp only [List.length_nil] at hr
        omega
      subst hk
      simp only [List.map_cons, List.map_nil, decodeWith, List.isEmpty_nil, ↓reduceIte, final,
        sanitize_ne, quad_units, quartets_zero, List.append_nil]
    | cons e more =>
      have ih := decode_all k (e :: more) hr
      simp only [List.map_cons] at ih ⊢
      simp only [decodeWith, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, quad_units, ih,
        Option.bind_eq_bind, Option.bind_some]
  | _ + 1, [], h | _ + 1, [_], h | _ + 1, [_, _], h | _ + 1, [_, _, _], h => by
    simp only [List.length_cons, List.length_nil] at h
    omega

/-! ## The tails -/

theorem decode_two (a b : UInt16) :
    decodeWith standard [sanitize a, cleared 16 b, '=', '='] =
      some [(rev a * 4 + rev b / 16).toUInt8] := by
  simp only [decodeWith, List.isEmpty_nil, ↓reduceIte, final, value_sanitize, value_cleared,
    Option.bind_eq_bind, Option.bind_some, Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.succ_pos 15)]

theorem decode_three (a b c : UInt16) :
    decodeWith standard [sanitize a, sanitize b, cleared 4 c, '='] =
      some
        [((rev a * 1024 + rev b * 16 + rev c / 4) / 256 % 256).toUInt8,
          ((rev a * 1024 + rev b * 16 + rev c / 4) % 256).toUInt8] := by
  have ha := rev_lt a
  have hb := rev_lt b
  have hc := rev_lt c
  simp only [decodeWith, List.isEmpty_nil, ↓reduceIte, final, cleared_ne, value_sanitize,
    value_cleared, Option.bind_eq_bind, Option.bind_some, Nat.mul_mod_left]
  have h1 :
    (rev a * 4096 + rev b * 64 + rev c / 4 * 4) / 1024 =
      (rev a * 1024 + rev b * 16 + rev c / 4) / 256 % 256 := by
    omega
  have h2 :
    (rev a * 4096 + rev b * 64 + rev c / 4 * 4) / 4 % 256 =
      (rev a * 1024 + rev b * 16 + rev c / 4) % 256 := by
    omega
  rw [h1, h2]

theorem take_one {s : List UInt16} {n : Nat} (h : n < s.length) :
    s.take (n + 1) = s.take n ++ [s.getD n 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem fit_self {n : Nat} {b : List UInt8} (h : b.length = n) : fit n b = b := by
  subst h
  exact List.take_left' rfl

theorem fit_two {n : Nat} {b : List UInt8} (h : b.length + 2 = n) : fit n b = b ++ [0, 0] := by
  subst h
  rw [fit, List.take_length_add_append, List.take_replicate, Nat.min_eq_left (Nat.le_add_left ..)]
  rfl

/-! ## The model by the first `=` -/

theorem validLen_le (s : List UInt16) : validLen s ≤ s.length := List.idxOf_le_length

theorem model_whole {s : List UInt16} (hl : s.length % 4 = 0) (hv : validLen s = s.length) :
    toByteArray s = some (quartets s (s.length / 4)) := by
  have h : List.idxOf 61 s = s.length := hv
  have hf : fit (s.length * 3 / 4) (quartets s (s.length / 4)) = quartets s (s.length / 4) :=
    fit_self
      (by
        rw [quartets_length (s.length / 4) s (by omega)]; omega)
  simp only [toByteArray, h, hl, ne_eq, not_true_eq_false, ↓reduceIte]
  simp [hf]

/-- Padded: `p` placeholders after `v` units. -/
theorem model_padded {s : List UInt16} (hl : s.length % 4 = 0) (hv : validLen s < s.length)
    (h0 : validLen s ≠ 0) (k p : Nat) (hk : (validLen s - 1) / 4 = k)
    (hp : 4 - validLen s % 4 = p) :
    toByteArray s =
      some
        (fit ((validLen s + p) * 3 / 4 - p)
          (quartets s k ++
            if p = 2 then [(rev (s.getD (4 * k) 0) * 4 + rev (s.getD (4 * k + 1) 0) / 16).toUInt8]
            else
              if p = 1 then
                [((rev (s.getD (4 * k) 0) * 1024 + rev (s.getD (4 * k + 1) 0) * 16 +
                          rev (s.getD (4 * k + 2) 0) / 4) /
                        256 %
                      256).toUInt8,
                  ((rev (s.getD (4 * k) 0) * 1024 + rev (s.getD (4 * k + 1) 0) * 16 +
                        rev (s.getD (4 * k + 2) 0) / 4) %
                      256).toUInt8]
              else [])) := by
  have hp0 : p ≠ 0 := by omega
  have hvl : ¬validLen s = s.length := by omega
  subst hk hp
  unfold toByteArray
  rw [ite_eq_right (by omega)]
  simp only [show List.idxOf 61 s = validLen s from rfl, hvl, hp0, h0, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- `eligible`, as numbers. -/
theorem eligible_iff (s : List UInt16) :
    eligible s = true ↔ s.length % 4 = 0 ∧ (validLen s < s.length → validLen s ≠ 0) := by
  simp only [eligible, padded, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun hv => h'.resolve_left (fun g => g hv)⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    by_cases hv : validLen s < s.length
    · exact .inr (h' hv)
    · exact .inl hv

/-- Outside the first two guards the model = the strict decoding of the sanitized spelling. -/
theorem ordinary {s : List UInt16} (he : eligible s = true)
    (hv : validLen s = s.length ∨ validLen s % 4 = 2 ∨ validLen s % 4 = 3) :
    toByteArray s = ordinaryDecode s := by
  obtain ⟨hl, h0⟩ := (eligible_iff s).mp he
  have hle := validLen_le s
  by_cases hw : validLen s = s.length
  · rw [model_whole hl hw, ordinaryDecode, sanitized]
    simp only [hw, ↓reduceIte]
    exact (decode_all _ s (by omega)).symm
  · have hlt : validLen s < s.length := by omega
    have hz := h0 hlt
    rcases hv with hv | hv | hv
    · exact absurd hv hw
    · obtain ⟨q, hq⟩ : ∃ q, validLen s = 4 * q + 2 := ⟨validLen s / 4, by omega⟩
      have hn : 4 * q ≤ s.length := by omega
      have hq1 : 4 * q < s.length := by omega
      rw [model_padded hl hlt hz q 2 (by omega) (by omega), ordinaryDecode, sanitized]
      simp only [hw, hv, ↓reduceIte]
      have h1 : validLen s - 1 = 4 * q + 1 := by omega
      have h2 : (validLen s + 2) * 3 / 4 - 2 = 3 * q + 1 := by omega
      rw [h1, h2, take_one hq1, List.map_append, List.append_assoc]
      refine Eq.trans ?_ (decode_units q _ _ (take_length hn) (by simp)).symm
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, decode_two,
        Option.map_some, quartets_take hn]
      rw [fit_self]
      rw [List.length_append, ← quartets_take hn, quartets_length q _ (take_length hn)]
      rfl
    · obtain ⟨q, hq⟩ : ∃ q, validLen s = 4 * q + 3 := ⟨validLen s / 4, by omega⟩
      have hn : 4 * q ≤ s.length := by omega
      have hq1 : 4 * q < s.length := by omega
      have hq2 : 4 * q + 1 < s.length := by omega
      rw [model_padded hl hlt hz q 1 (by omega) (by omega), ordinaryDecode, sanitized]
      have hne : ¬validLen s % 4 = 2 := by omega
      simp only [hw, hne, ↓reduceIte, Nat.reduceEqDiff]
      have h1 : validLen s - 1 = 4 * q + 1 + 1 := by omega
      have h2 : (validLen s + 1) * 3 / 4 - 1 = 3 * q + 2 := by omega
      rw [h1, h2, take_one hq2, take_one hq1, List.append_assoc, List.map_append, List.append_assoc]
      refine Eq.trans ?_ (decode_units q _ _ (take_length hn) (by simp)).symm
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, decode_three,
        Option.map_some, quartets_take hn]
      rw [fit_self]
      rw [List.length_append, ← quartets_take hn, quartets_length q _ (take_length hn)]
      rfl

theorem excess {s : List UInt16} (h : excessPaddingGuard s = true) :
    toByteArray s = excessPaddingBehaviour s := by
  simp only [excessPaddingGuard, padded, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨he, hlt⟩, hm⟩ := h
  obtain ⟨hl, h0⟩ := (eligible_iff s).mp he
  have hz := h0 hlt
  obtain ⟨q, hq⟩ : ∃ q, validLen s = 4 * q + 4 := ⟨validLen s / 4 - 1, by omega⟩
  have hn : 4 * q ≤ s.length := by omega
  have h1 : validLen s - 4 = 4 * q := by omega
  have h2 : (validLen s + 4) * 3 / 4 - 4 = 3 * q + 2 := by omega
  have hd : Fvdep.Base64.Decode.V1_0_0.decode ((s.take (4 * q)).map sanitize) = _ :=
    decode_all q _ (take_length hn)
  rw [model_padded hl hlt hz q 4 (by omega) (by omega), excessPaddingBehaviour, h1, h2, hd,
    quartets_take hn]
  simp only [Nat.reduceEqDiff, ↓reduceIte, List.append_nil, Option.map_some]
  rw [fit_two]
  rw [← quartets_take hn, quartets_length q _ (take_length hn)]

theorem singleton {s : List UInt16} (h : singletonGuard s = true) :
    toByteArray s = singletonBehaviour s := by
  simp only [singletonGuard, padded, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨he, hlt⟩, hm⟩ := h
  obtain ⟨hl, h0⟩ := (eligible_iff s).mp he
  have hz := h0 hlt
  obtain ⟨q, hq⟩ : ∃ q, validLen s = 4 * q + 1 := ⟨validLen s / 4, by omega⟩
  have hn : 4 * q ≤ s.length := by omega
  have h1 : validLen s - 1 = 4 * q := by omega
  have h2 : (validLen s + 3) * 3 / 4 - 3 = 3 * q := by omega
  have hd : Fvdep.Base64.Decode.V1_0_0.decode ((s.take (4 * q)).map sanitize) = _ :=
    decode_all q _ (take_length hn)
  rw [model_padded hl hlt hz q 3 (by omega) (by omega), singletonBehaviour, h1, h2, hd,
    quartets_take hn]
  simp only [Nat.reduceEqDiff, ↓reduceIte, List.append_nil]
  rw [fit_self]
  rw [← quartets_take hn, quartets_length q _ (take_length hn)]

/-! ## Text the contract accepts is ASCII, unit by unit -/

theorem ofNat_toNat {n : Nat} (h : n < 55296 ∨ 57343 < n ∧ n < 1114112) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := h
  simp only [Char.ofNat, hv, ↓reduceDIte]
  rfl

theorem scalars_plain :
    ∀ s : List UInt16, (∀ u ∈ s, u.toNat < 55296) → scalars s = s.map fun u => Char.ofNat u.toNat
  | [], _ => rfl
  | [u], h => by
    have hu := h u (List.mem_cons_self ..)
    simp only [scalars, hu, decide_true, Bool.true_or, ↓reduceIte, List.map_cons, List.map_nil]
  | u :: v :: more, h => by
    have hu := h u (List.mem_cons_self ..)
    simp only [scalars, hu, decide_true, Bool.true_or, ↓reduceIte, List.map_cons]
    rw [scalars_plain (v :: more) fun x hx => h x (List.mem_cons_of_mem _ hx), List.map_cons]

theorem scalars_ascii : ∀ s : List UInt16, (∀ c ∈ scalars s, c.toNat < 128) → ∀ u ∈ s, u.toNat < 128
  | [], _ => fun _ hu => absurd hu List.not_mem_nil
  | [u], h => by
    have hb := u.toNat_lt
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    simp only [scalars, List.mem_singleton, forall_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc
      rwa [ofNat_toNat (hc.imp id fun hc => ⟨hc, by omega⟩)] at h
    · rw [ofNat_toNat (by omega)] at h
      omega
  | u :: v :: more, h => by
    have hb := u.toNat_lt
    have hb' := v.toNat_lt
    simp only [scalars, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc
      have h1 := h _ (List.mem_cons_self ..)
      rw [ofNat_toNat (hc.imp id fun hc => ⟨hc, by omega⟩)] at h1
      have h2 := scalars_ascii (v :: more) fun c hc => h c (List.mem_cons_of_mem _ hc)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact h2 x hx
    · split at h
      · have h1 := h _ (List.mem_cons_self ..)
        rw [ofNat_toNat (by omega)] at h1
        omega
      · have h1 := h _ (List.mem_cons_self ..)
        rw [ofNat_toNat (by omega)] at h1
        omega

set_option maxRecDepth 8000 in
theorem symbol_ascii_all : ∀ i, i < 64 → (symbol standard i).toNat < 128 := by decide

theorem encode_ascii : ∀ (b : List UInt8), ∀ c ∈ encodeWith standard b, c.toNat < 128
  | x :: y :: z :: rest => by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have hz := z.toNat_lt
    simp only [encodeWith, List.mem_cons]
    rintro c (rfl | rfl | rfl | rfl | h)
    · exact symbol_ascii_all _ (by omega)
    · exact symbol_ascii_all _ (Nat.mod_lt _ (by decide))
    · exact symbol_ascii_all _ (Nat.mod_lt _ (by decide))
    · exact symbol_ascii_all _ (Nat.mod_lt _ (by decide))
    · exact encode_ascii rest c h
  | [x, y] => by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simp only [encodeWith, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl)
    · exact symbol_ascii_all _ (by omega)
    · exact symbol_ascii_all _ (Nat.mod_lt _ (by decide))
    · exact symbol_ascii_all _ (Nat.mod_lt _ (by decide))
    · decide
  | [x] => by
    have hx := x.toNat_lt
    simp only [encodeWith, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl)
    · exact symbol_ascii_all _ (by omega)
    · exact symbol_ascii_all _ (Nat.mod_lt _ (by decide))
    · decide
    · decide
  | [] => fun _ h => absurd h List.not_mem_nil

/-- An encoding never starts with `=`. -/
theorem encode_head : ∀ (b : List UInt8) (t : List Char), encodeWith standard b ≠ '=' :: t
  | x :: y :: z :: rest, t, h => by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have hz := z.toNat_lt
    simp only [encodeWith, List.cons.injEq] at h
    exact standard_good.symbolNePad _ (by omega) h.1
  | [x, y], t, h => by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simp only [encodeWith, List.cons.injEq] at h
    exact standard_good.symbolNePad _ (by omega) h.1
  | [x], t, h => by
    have hx := x.toNat_lt
    simp only [encodeWith, List.cons.injEq] at h
    exact standard_good.symbolNePad _ (by omega) h.1
  | [], t, h => by simp only [encodeWith, reduceCtorEq] at h

/-- Not eligible: the package throws, the contract rejects the text. -/
theorem rejected {s : List UInt16} (he : eligible s = false) :
    toByteArray s = none ∧ Fvdep.Base64.Decode.V1_0_0.decode (scalars s) = none := by
  have hn : ¬(s.length % 4 = 0 ∧ (validLen s < s.length → validLen s ≠ 0)) := fun h => by
    rw [(eligible_iff s).mpr h] at he
    cases he
  constructor
  · by_cases hl : s.length % 4 = 0
    · have hz : validLen s = 0 ∧ validLen s < s.length := by
        by_cases hv : validLen s < s.length
        · by_cases h0 : validLen s = 0
          · exact ⟨h0, hv⟩
          · exact absurd ⟨hl, fun _ => h0⟩ hn
        · exact absurd ⟨hl, fun g => absurd g hv⟩ hn
      have h0 : List.idxOf 61 s = 0 := hz.1
      have hs : ¬0 = s.length := by omega
      unfold toByteArray
      rw [ite_eq_right (by omega)]
      simp only [h0, hs, ↓reduceIte, Nat.zero_mod, Nat.sub_zero, decide_true, Bool.and_self]
    · unfold toByteArray
      rw [ite_eq_left hl]
  · cases hd : Fvdep.Base64.Decode.V1_0_0.decode (scalars s) with
    | none => rfl
    | some
      b =>
      have hc : encodeWith standard b = scalars s :=
        encodeWith_decodeWith standard_good (scalars s) b hd
      have ha : ∀ u ∈ s, u.toNat < 128 := scalars_ascii s (hc ▸ encode_ascii b)
      have hp := scalars_plain s fun u hu => Nat.lt_trans (ha u hu) (by decide)
      have hlen := congrArg List.length hc
      rw [encodeWith_length, hp, List.length_map] at hlen
      refine absurd ⟨by omega, fun hv h0 => ?_⟩ hn
      cases s with
      | nil => simp only [List.length_nil, Nat.not_lt_zero] at hv
      | cons u
        rest =>
        have hu : u = 61 := by
          have h1 : List.idxOf 61 (u :: rest) = 0 := h0
          rw [List.idxOf_cons] at h1
          by_cases hu : u = 61
          · exact hu
          · simp [hu] at h1
        subst hu
        rw [hp, List.map_cons] at hc
        exact encode_head b _ hc

/-! ## Outside every guard the input is its own sanitized spelling -/

set_option maxRecDepth 8000 in
theorem symbol_ne_zero : ∀ i, i < 64 → symbol standard i ≠ Char.ofNat 0 := by decide

set_option maxRecDepth 20000 in
theorem sanitize_standard_all :
    ∀ n,
      n < 128 →
        standardUnit (UInt16.ofNat n) = true → sanitize (UInt16.ofNat n) = Char.ofNat n := by
  decide

theorem standard_unit {u : UInt16} (h : standardUnit u = true) :
    u.toNat < 128 ∧ sanitize u = Char.ofNat u.toNat := by
  have hlt : u.toNat < 128 := by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hi, he⟩ := value_spec standard_good hi
    have hb := u.toNat_lt
    by_cases hv : u.toNat < 55296 ∨ 57343 < u.toNat
    · have := symbol_ascii_all i hi
      rwa [he, ofNat_toNat (hv.imp id fun hv => ⟨hv, by omega⟩)] at this
    · refine absurd ?_ (symbol_ne_zero i hi)
      have hn : ¬u.toNat.isValidChar := by
        simp only [Nat.isValidChar]
        omega
      rw [he]
      simp only [Char.ofNat, hn, ↓reduceDIte]
      rfl
  have h' := sanitize_standard_all u.toNat hlt
  rw [UInt16.ofNat_toNat] at h'
  exact ⟨hlt, h' h⟩

theorem sanitize_units {us : List UInt16} (h : ∀ u ∈ us, standardUnit u = true) :
    us.map sanitize = us.map fun u => Char.ofNat u.toNat :=
  List.map_congr_left fun u hu => (standard_unit (h u hu)).2

theorem getD_mem_take {s : List UInt16} {n : Nat} (h : n < s.length) :
    s.getD n 0 ∈ s.take (n + 1) := by
  rw [take_one h]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Outside every guard an eligible input is its own sanitized spelling. -/
theorem plain {s : List UInt16} (he : eligible s = true)
    (hv : validLen s = s.length ∨ validLen s % 4 = 2 ∨ validLen s % 4 = 3)
    (hc : padded s = true → canonicalTail s = true) (hr : ∀ u ∈ readUnits s, standardUnit u = true)
    (hb :
      padded s = true →
        (if validLen s % 4 = 2 then rev (s.getD (validLen s - 1) 0) % 16
          else rev (s.getD (validLen s - 1) 0) % 4) =
          0) :
    sanitized s = scalars s := by
  obtain ⟨hl, h0⟩ := (eligible_iff s).mp he
  have hle := validLen_le s
  by_cases hw : validLen s = s.length
  · have hr' : ∀ u ∈ s, standardUnit u = true := by
      simpa only [readUnits, hw, List.take_length] using hr
    rw [scalars_plain s fun u hu => Nat.lt_trans (standard_unit (hr' u hu)).1 (by decide), ←
      sanitize_units hr', sanitized]
    simp only [hw, ↓reduceIte]
  · have hlt : validLen s < s.length := by omega
    have hz := h0 hlt
    have hp : padded s = true := by simp only [padded, hlt, decide_true]
    have hc := hc hp
    have hb := hb hp
    simp only [canonicalTail, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hd, hn⟩ := hc
    have hsplit : s.take (validLen s) ++ List.replicate (4 - validLen s % 4) 61 = s := by
      rw [← hn, ← hd, List.take_append_drop]
    have hall : ∀ u ∈ s, u.toNat < 55296 := by
      intro u hu
      rw [← hsplit] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact Nat.lt_trans (standard_unit (hr u hu)).1 (by decide)
      · rw [(List.mem_replicate.mp hu).2]
        decide
    have hg : s.getD (validLen s - 1) 0 ∈ readUnits s := by
      have := getD_mem_take (s := s) (n := validLen s - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have ht : s.take (validLen s) = s.take (validLen s - 1) ++ [s.getD (validLen s - 1) 0] := by
      have := take_one (s := s) (n := validLen s - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hs :
      scalars s =
        (s.take (validLen s - 1)).map sanitize ++
          sanitize (s.getD (validLen s - 1) 0) :: List.replicate (4 - validLen s % 4) '=' := by
      rw [scalars_plain s hall]
      conv =>
        lhs; rw [← hsplit]
      rw [List.map_append, ← sanitize_units (us := s.take (validLen s)) hr, ht, List.map_append,
        List.map_replicate, List.append_assoc]
      rfl
    have hk :
      ∀ m,
        rev (s.getD (validLen s - 1) 0) % m = 0 →
          cleared m (s.getD (validLen s - 1) 0) = sanitize (s.getD (validLen s - 1) 0) := by
      intro m hm
      rw [cleared, sanitize, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)]
    rw [hs, sanitized]
    simp only [hw, ↓reduceIte]
    rcases hv with hv | hv | hv
    · exact absurd hv hw
    · simp only [hv, ↓reduceIte] at hb ⊢
      rw [hk 16 hb]
      rfl
    · have h2 : ¬validLen s % 4 = 2 := by omega
      simp only [h2, ↓reduceIte] at hb ⊢
      rw [hk 4 hb, hv]
      rfl

/-! ## The exact relation -/

theorem toByteArrayExact : Fvdep.Profiles.Npm.Base64Js.V1_2_0.toByteArrayExact := by
  intro s _
  simp only [expected, pick]
  by_cases h1 : excessPaddingGuard s = true
  · simp only [h1, ↓reduceIte, excess h1]
  by_cases h2 : singletonGuard s = true
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, singleton h2]
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
  cases he : eligible s with
  | false =>
    obtain ⟨hm, hc⟩ := rejected he
    have h3 : afterPaddingGuard s = false := by simp only [afterPaddingGuard, he, Bool.false_and]
    have h4 : invalidGuard s = false := by simp only [invalidGuard, he, Bool.false_and]
    have h5 : urlGuard s = false := by simp only [urlGuard, he, Bool.false_and]
    have h6 : unusedBitsGuard s = false := by simp only [unusedBitsGuard, he, Bool.false_and]
    simp only [h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte, scalarsIn, resultOut, hm, hc,
      Option.map_some]
  | true =>
    have hv : validLen s = s.length ∨ validLen s % 4 = 2 ∨ validLen s % 4 = 3 := by
      have hle := validLen_le s
      by_cases hw : validLen s = s.length
      · exact .inl hw
      · have hp : padded s = true := by
          simp only [padded, decide_eq_true_eq]; omega
        simp only [excessPaddingGuard, singletonGuard, he, hp, Bool.true_and, beq_iff_eq] at h1 h2
        omega
    have ho := ordinary he hv
    by_cases h3 : afterPaddingGuard s = true
    · simp only [h3, ↓reduceIte, ho, afterPaddingBehaviour]
    by_cases h4 : invalidGuard s = true
    · simp only [h3, h4, ↓reduceIte, ho, invalidBehaviour, Bool.false_eq_true]
    by_cases h5 : urlGuard s = true
    · simp only [h3, h4, h5, ↓reduceIte, ho, urlBehaviour, Bool.false_eq_true]
    by_cases h6 : unusedBitsGuard s = true
    · simp only [h3, h4, h5, h6, ↓reduceIte, ho, unusedBitsBehaviour, Bool.false_eq_true]
    simp only [h3, h4, h5, h6, ↓reduceIte, Bool.false_eq_true, scalarsIn, resultOut,
      Option.map_some, ho, ordinaryDecode]
    have hc : padded s = true → canonicalTail s = true := by
      intro hp
      have hlt : validLen s < s.length := by simpa only [padded, decide_eq_true_eq] using hp
      cases hc : canonicalTail s with
      | true => rfl
      | false =>
        refine absurd ?_ h3
        simp only [afterPaddingGuard, he, hp, hc, Bool.true_and, Bool.not_false, Bool.and_true,
          Bool.or_eq_true, beq_iff_eq]
        exact hv.resolve_left (by omega)
    have hg : (!padded s || canonicalTail s) = true := by
      cases hp : padded s with
      | false => rfl
      | true => simp only [hc hp, Bool.or_true]
    have hr : ∀ u ∈ readUnits s, standardUnit u = true := by
      intro u hu
      have g : ¬(u = 45 ∨ u = 95) := fun e =>
        h5
          (by
            simp only [urlGuard, he, hg, Bool.true_and, List.any_eq_true]
            exact ⟨u, hu, by simpa using e⟩)
      cases hs : standardUnit u with
      | true => rfl
      | false =>
        have g1 : u ≠ 45 := fun e => g (.inl e)
        have g2 : u ≠ 95 := fun e => g (.inr e)
        refine absurd ?_ h4
        simp only [invalidGuard, he, hg, Bool.true_and, List.any_eq_true]
        exact ⟨u, hu, by simp [hs, g1, g2]⟩
    rw [plain he hv hc hr fun hp => ?_]
    have h6' := h6
    simp only [unusedBitsGuard, he, hp, hc hp, Bool.true_and, beq_iff_eq] at h6'
    split at h6' <;> rename_i hm
    · simp only [hm, ↓reduceIte]
      simpa using h6'
    · simp only [hm, ↓reduceIte]
      simpa using h6'

/-! ## The witnesses -/

theorem excessPaddingClaim : Fvdep.Profiles.Npm.Base64Js.V1_2_0.excessPaddingClaim := by
  unfold Fvdep.Profiles.Npm.Base64Js.V1_2_0.excessPaddingClaim Witness
  decide

theorem singletonClaim : Fvdep.Profiles.Npm.Base64Js.V1_2_0.singletonClaim := by
  unfold Fvdep.Profiles.Npm.Base64Js.V1_2_0.singletonClaim Witness
  decide

theorem afterPaddingClaim : Fvdep.Profiles.Npm.Base64Js.V1_2_0.afterPaddingClaim := by
  unfold Fvdep.Profiles.Npm.Base64Js.V1_2_0.afterPaddingClaim Witness
  decide

theorem invalidClaim : Fvdep.Profiles.Npm.Base64Js.V1_2_0.invalidClaim := by
  unfold Fvdep.Profiles.Npm.Base64Js.V1_2_0.invalidClaim Witness
  decide

theorem urlClaim : Fvdep.Profiles.Npm.Base64Js.V1_2_0.urlClaim := by
  unfold Fvdep.Profiles.Npm.Base64Js.V1_2_0.urlClaim Witness
  decide

theorem unusedBitsClaim : Fvdep.Profiles.Npm.Base64Js.V1_2_0.unusedBitsClaim := by
  unfold Fvdep.Profiles.Npm.Base64Js.V1_2_0.unusedBitsClaim Witness
  decide

end FvdepProofs.Profiles.Npm.Base64Js.V1_2_0
