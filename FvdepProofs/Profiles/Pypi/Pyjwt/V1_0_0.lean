import Fvdep.Profiles.Pypi.Pyjwt.V1_0_0
import FvdepProofs.Profiles.Cpython.Base64.V1_0_0

/-! Proofs of `pypi:pyjwt@2.15.1` 1.0.0's claims (phase 2). The decoder's exact relation rests on
two lemmas: the lax loop = strict decoding of its symbols' one spelling where it accepts
(`lax_spelling`), and a text the contract accepts is its symbols' one spelling
(`spelling_of_decode`). -/

namespace FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Profiles.Pypi.Pyjwt.V1_0_0
open Fvdep.Base64.Rfc4648.V1_0_0 (symbol value url encodeWith decodeWith)

/-! ## Symbols -/

set_option maxRecDepth 8192 in
theorem symbol_ne_pad : ∀ i, i < 64 → symbol url i ≠ '=' := by decide

set_option maxRecDepth 8192 in
theorem symbol_byte : ∀ i, i < 64 → (UInt8.ofNat (symbol url i).toNat != 61) = true := by decide

set_option maxRecDepth 8192 in
theorem value_symbol : ∀ i, i < 64 → value url (symbol url i) = some i := by decide

set_option maxRecDepth 8192 in
theorem sextet_lt_all :
    ∀ n, n < 256 → (sextet (UInt8.ofNat n)).all (fun v => decide (v < 64)) = true := by decide

set_option maxRecDepth 16384 in
theorem value_byte_all :
    ∀ n,
      n < 256 →
        (value url (Char.ofNat n)).all
            (fun i =>
              sextet (UInt8.ofNat n) == some i &&
                (decide (symbol url i = Char.ofNat n) && UInt8.ofNat n != 61)) =
          true := by
  decide

set_option maxRecDepth 8192 in
theorem pad_all : ∀ n, n < 256 → decide (Char.ofNat n = '=') = decide (UInt8.ofNat n = 61) := by
  decide

theorem ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat

theorem sextet_lt {b : UInt8} {v : Nat} (h : sextet b = some v) : v < 64 := by
  have hall := sextet_lt_all b.toNat (UInt8.toNat_lt_size b)
  rw [ofNat_toNat, h] at hall
  simpa using hall

/-- A character the contract reads as `i`, as a byte: the decoder's symbol `i`, no `=`. -/
theorem value_byte {b : UInt8} {i : Nat} (h : value url (Char.ofNat b.toNat) = some i) :
    sextet b = some i ∧ symbol url i = Char.ofNat b.toNat ∧ b ≠ 61 := by
  have hall := value_byte_all b.toNat (UInt8.toNat_lt_size b)
  rw [ofNat_toNat, h] at hall
  simpa using hall

theorem pad_iff (b : UInt8) : Char.ofNat b.toNat = '=' ↔ b = 61 := by
  have h := pad_all b.toNat (UInt8.toNat_lt_size b)
  rw [ofNat_toNat] at h
  simpa using h

theorem sextet_pad : sextet 61 = none := by decide

/-! ## Encoder -/

theorem encode_eq :
    ∀ x : List UInt8,
      (ascii (encodeWith url x)).filter (fun b => b != 61) =
        if x.length % 3 != 0 then ascii ((encodeWith url x).takeWhile fun c => c != '=')
        else ascii (encodeWith url x)
  | [] => rfl
  | [a] => by
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have l0 : a.toNat * 65536 / 262144 < 64 := by omega
    have l1 : a.toNat * 65536 / 4096 % 64 < 64 := by omega
    simp [encodeWith, ascii, symbol_byte _ l0, symbol_byte _ l1, symbol_ne_pad _ l0,
      symbol_ne_pad _ l1]
  | [a, b] => by
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have l0 : (a.toNat * 65536 + b.toNat * 256) / 262144 < 64 := by omega
    have l1 : (a.toNat * 65536 + b.toNat * 256) / 4096 % 64 < 64 := by omega
    have l2 : (a.toNat * 65536 + b.toNat * 256) / 64 % 64 < 64 := by omega
    simp [encodeWith, ascii, symbol_byte _ l0, symbol_byte _ l1, symbol_byte _ l2,
      symbol_ne_pad _ l0, symbol_ne_pad _ l1, symbol_ne_pad _ l2]
  | a :: b :: c :: rest => by
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hc : c.toNat < 256 := UInt8.toNat_lt c
    have l0 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 262144 < 64 := by omega
    have l1 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 4096 % 64 < 64 := by omega
    have l2 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) / 64 % 64 < 64 := by omega
    have l3 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64 < 64 := by omega
    have ih := encode_eq rest
    have hl : (a :: b :: c :: rest).length % 3 = rest.length % 3 := by
      simp only [List.length_cons]
      omega
    have b0 := bne_iff_ne.2 (symbol_ne_pad _ l0)
    have b1 := bne_iff_ne.2 (symbol_ne_pad _ l1)
    have b2 := bne_iff_ne.2 (symbol_ne_pad _ l2)
    have b3 := bne_iff_ne.2 (symbol_ne_pad _ l3)
    rw [hl]
    simp only [ascii] at ih ⊢
    simp only [encodeWith, List.map_cons, List.filter_cons, symbol_byte _ l0, symbol_byte _ l1,
      symbol_byte _ l2, symbol_byte _ l3, List.takeWhile_cons, b0, b1, b2, b3, ite_true, ih]
    split <;> rfl

theorem base64urlEncodeExact : Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlEncodeExact := by
  intro x _
  show
    some (base64urlEncode x) =
      expected [⟨noPaddingGuard, noPaddingBehaviour⟩] bytesIn asciiOut
        Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl x
  have h := encode_eq x
  by_cases hg : noPaddingGuard x = true
  · have hg' : (x.length % 3 != 0) = true := hg
    simp only [hg', ite_true] at h
    simp only [expected, pick, hg, ite_true]
    exact congrArg some h
  · have hg' : (x.length % 3 != 0) = false := Bool.eq_false_iff.2 hg
    simp only [hg', Bool.false_eq_true, ite_false] at h
    simp only [expected, pick, hg, Bool.false_eq_true, ite_false, bytesIn, Option.map_some]
    exact congrArg some h

theorem noPaddingClaim : Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingClaim := by
  unfold Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.noPaddingClaim Witness
  decide

/-! ## Decoder: the loop over the symbols alone -/

/-- The loop with the bytes it skips left out: the symbols + the `=` signs after the last one. -/
def dec : List Nat → Nat → Nat → Nat → Option (List UInt8)
  | [], pos, _, p => if ends pos p then some [] else none
  | v :: vs, pos, left, p =>
    match pos with
    | 0 => dec vs 1 v p
    | 1 => (dec vs 2 (v % 16) p).map fun t => (left * 4 + v / 16).toUInt8 :: t
    | 2 => (dec vs 3 (v % 4) p).map fun t => (left * 16 + v / 4).toUInt8 :: t
    | _ => (dec vs 0 0 p).map fun t => (left * 64 + v).toUInt8 :: t

theorem symbols_some {b : UInt8} {v : Nat} (h : sextet b = some v) (r : List UInt8) :
    symbols (b :: r) = v :: symbols r := by simp [symbols, h]

theorem symbols_none {b : UInt8} (h : sextet b = none) (r : List UInt8) :
    symbols (b :: r) = symbols r := by simp [symbols, h]

theorem pads_some {b : UInt8} {v : Nat} (hb : b ≠ 61) (h : sextet b = some v) (p : Nat)
    (r : List UInt8) : padsAfter p (b :: r) = padsAfter 0 r := by simp [padsAfter, hb, h]

theorem lax_eq :
    ∀ (y : List UInt8) (pos left pads : Nat),
      lax pos left pads y = dec (symbols y) pos left (padsAfter pads y)
  | [], _, _, _ => rfl
  | b :: rest, pos, left, pads => by
    by_cases hb : b = 61
    · subst hb
      rw [symbols_none sextet_pad]
      simp only [lax, padsAfter, ite_true]
      exact lax_eq rest pos left (pads + 1)
    · cases h : sextet b with
      | none =>
        rw [symbols_none h]
        simp only [lax, padsAfter, hb, ite_false, h, Option.isSome_none, Bool.false_eq_true]
        exact lax_eq rest pos left pads
      | some v =>
        rw [symbols_some h, pads_some hb h]
        rcases pos with _ | _ | _ | pos <;> simp only [lax, hb, ite_false, h, dec, lax_eq rest]

/-! ## Decoder: the symbols' one spelling -/

theorem quad_symbols {a b c d : Nat} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    Fvdep.Base64.Rfc4648.V1_0_0.quad url (symbol url a) (symbol url b) (symbol url c)
        (symbol url d) =
      some [(a * 4 + b / 16).toUInt8, (b % 16 * 16 + c / 4).toUInt8, (c % 4 * 64 + d).toUInt8] := by
  simp only [Fvdep.Base64.Rfc4648.V1_0_0.quad, value_symbol _ ha, value_symbol _ hb,
    value_symbol _ hc, value_symbol _ hd, Bind.bind, Option.bind]
  exact congrArg some (Cpython.Base64.V1_0_0.bytes3 a b c d hc hd).symm

/-- Four symbols ahead of a text: their three bytes ahead of its bytes. -/
theorem decode_symbols {a b c d : Nat} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64)
    (t : List Char) :
    decodeWith url (symbol url a :: symbol url b :: symbol url c :: symbol url d :: t) =
      (decodeWith url t).map fun r =>
        (a * 4 + b / 16).toUInt8 ::
          (b % 16 * 16 + c / 4).toUInt8 :: (c % 4 * 64 + d).toUInt8 :: r := by
  cases t with
  | nil =>
    simp only [decodeWith, List.isEmpty_nil, ite_true, Fvdep.Base64.Rfc4648.V1_0_0.final,
      symbol_ne_pad _ hd, ite_false, quad_symbols ha hb hc hd, Option.map_some]
  | cons x
    xs =>
    show
      (do
          let q ←
            Fvdep.Base64.Rfc4648.V1_0_0.quad url (symbol url a) (symbol url b) (symbol url c)
                (symbol url d)
          let r ← decodeWith url (x :: xs)
          some (q ++ r)) =
        _
    rw [quad_symbols ha hb hc hd]
    cases decodeWith url (x :: xs) <;> rfl

theorem ends_two (p : Nat) : ends 2 p = decide (4 ≤ 2 + p) := by simp [ends]

theorem ends_three (p : Nat) : ends 3 p = decide (4 ≤ 3 + p) := by simp [ends]

theorem dec_eq :
    ∀ (vs : List Nat) (l p : Nat),
      (∀ v ∈ vs, v < 64) →
        dec vs 0 l p = if ends (vs.length % 4) p then decodeWith url (spelling vs) else none
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | [a, b], l, p, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hb' : b / 16 * 16 < 64 := by omega
    have hz : b / 16 * 16 % 16 = 0 := by omega
    have he : b / 16 * 16 / 16 = b / 16 := by omega
    show (if ends 2 p then some [] else none).map _ = if ends 2 p then _ else none
    cases ends 2 p with
    | false => rfl
    | true =>
      simp only [ite_true, Option.map_some, spelling, decodeWith, List.isEmpty_nil,
        Fvdep.Base64.Rfc4648.V1_0_0.final, value_symbol _ ha, value_symbol _ hb', Bind.bind,
        Option.bind, hz, he]
  | [a, b, c], l, p, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have hc' : c / 4 * 4 < 64 := by omega
    have hz : c / 4 * 4 % 4 = 0 := by omega
    show ((if ends 3 p then some [] else none).map _).map _ = if ends 3 p then _ else none
    cases ends 3 p with
    | false => rfl
    | true =>
      simp only [ite_true, Option.map_some, spelling, decodeWith, List.isEmpty_nil,
        Fvdep.Base64.Rfc4648.V1_0_0.final, symbol_ne_pad _ hc', ite_false, value_symbol _ ha,
        value_symbol _ hb, value_symbol _ hc', Bind.bind, Option.bind, hz]
      exact congrArg some (Cpython.Base64.V1_0_0.bytes2 a b c hc)
  | a :: b :: c :: d :: rest, l, p, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have hd := h d (by simp)
    have ih := dec_eq rest 0 p fun v hv => h v (by simp [hv])
    have hl : (a :: b :: c :: d :: rest).length % 4 = rest.length % 4 := by
      simp only [List.length_cons]
      omega
    rw [hl, spelling, decode_symbols ha hb hc hd]
    show (((dec rest 0 0 p).map _).map _).map _ = _
    rw [ih]
    cases ends (rest.length % 4) p with
    | false => rfl
    | true =>
      simp only [ite_true]
      cases decodeWith url (spelling rest) <;> rfl

theorem symbols_lt (y : List UInt8) : ∀ v ∈ symbols y, v < 64 := by
  intro v hv
  simp only [symbols, List.mem_filterMap] at hv
  obtain ⟨b, -, h⟩ := hv
  exact sextet_lt h

/-- The lax loop: where it accepts, strict decoding of its symbols' one spelling. -/
theorem lax_spelling (y : List UInt8) :
    lax 0 0 0 y =
      if ends ((symbols y).length % 4) (padsAfter 0 y) then decodeWith url (spelling (symbols y))
      else none := by
  rw [lax_eq]
  exact dec_eq _ _ _ (symbols_lt y)

/-! ## Decoder: what the contract accepts -/

theorem spelling_cons (a b c d : Nat) (rest : List Nat) :
    spelling (a :: b :: c :: d :: rest) =
      symbol url a :: symbol url b :: symbol url c :: symbol url d :: spelling rest := rfl

theorem quad_some {c0 c1 c2 c3 : UInt8} {q : List UInt8}
    (h :
      Fvdep.Base64.Rfc4648.V1_0_0.quad url (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
          (Char.ofNat c2.toNat) (Char.ofNat c3.toNat) =
        some q) :
    ∃ i0 i1 i2 i3,
      value url (Char.ofNat c0.toNat) = some i0 ∧
        value url (Char.ofNat c1.toNat) = some i1 ∧
        value url (Char.ofNat c2.toNat) = some i2 ∧ value url (Char.ofNat c3.toNat) = some i3 := by
  simp only [Fvdep.Base64.Rfc4648.V1_0_0.quad, Bind.bind, Option.bind] at h
  cases h0 : value url (Char.ofNat c0.toNat) <;> cases h1 : value url (Char.ofNat c1.toNat) <;>
    cases h2 : value url (Char.ofNat c2.toNat) <;>
    cases h3 : value url (Char.ofNat c3.toNat) <;>
    simp [h0, h1, h2, h3] at h ⊢

/-- Four alphabet bytes ahead of `r`: four symbols, the `=` count restarted. -/
theorem group {c0 c1 c2 c3 : UInt8} {i0 i1 i2 i3 : Nat}
    (h0 : value url (Char.ofNat c0.toNat) = some i0)
    (h1 : value url (Char.ofNat c1.toNat) = some i1)
    (h2 : value url (Char.ofNat c2.toNat) = some i2)
    (h3 : value url (Char.ofNat c3.toNat) = some i3) (r : List UInt8) :
    symbols (c0 :: c1 :: c2 :: c3 :: r) = i0 :: i1 :: i2 :: i3 :: symbols r ∧
      padsAfter 0 (c0 :: c1 :: c2 :: c3 :: r) = padsAfter 0 r ∧
      symbol url i0 = Char.ofNat c0.toNat ∧
      symbol url i1 = Char.ofNat c1.toNat ∧
      symbol url i2 = Char.ofNat c2.toNat ∧ symbol url i3 = Char.ofNat c3.toNat := by
  obtain ⟨s0, e0, n0⟩ := value_byte h0
  obtain ⟨s1, e1, n1⟩ := value_byte h1
  obtain ⟨s2, e2, n2⟩ := value_byte h2
  obtain ⟨s3, e3, n3⟩ := value_byte h3
  refine ⟨?_, ?_, e0, e1, e2, e3⟩
  · rw [symbols_some s0, symbols_some s1, symbols_some s2, symbols_some s3]
  · rw [pads_some n0 s0, pads_some n1 s1, pads_some n2 s2, pads_some n3 s3]

/-- A text the contract accepts: the decoder accepts it, + it is its symbols' one spelling. -/
theorem spelling_of_decode :
    ∀ (y b : List UInt8),
      decodeWith url (latin1 y) = some b →
        ends ((symbols y).length % 4) (padsAfter 0 y) = true ∧ spelling (symbols y) = latin1 y
  | [], _, _ => ⟨rfl, rfl⟩
  | [_], _, h => by cases h
  | [_, _], _, h => by cases h
  | [_, _, _], _, h => by cases h
  | [c0, c1, c2, c3], b, h => by
    have h' :
      Fvdep.Base64.Rfc4648.V1_0_0.final url (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
          (Char.ofNat c2.toNat) (Char.ofNat c3.toNat) =
        some b :=
      h
    by_cases h3 : c3 = 61
    · have p3 := (pad_iff c3).2 h3
      by_cases h2 : c2 = 61
      · have p2 := (pad_iff c2).2 h2
        simp only [Fvdep.Base64.Rfc4648.V1_0_0.final, p3, p2, ite_true, Bind.bind,
          Option.bind] at h'
        cases v0 : value url (Char.ofNat c0.toNat) with
        | none => simp [v0] at h'
        | some i0 =>
          cases v1 : value url (Char.ofNat c1.toNat) with
          | none => simp [v0, v1] at h'
          | some i1 =>
            simp only [v0, v1] at h'
            have hz : i1 % 16 = 0 := by
              by_cases hz : i1 % 16 = 0
              · exact hz
              · simp [hz] at h'
            obtain ⟨s0, e0, n0⟩ := value_byte v0
            obtain ⟨s1, e1, n1⟩ := value_byte v1
            have hs : symbols [c0, c1, c2, c3] = [i0, i1] := by
              rw [symbols_some s0, symbols_some s1, h2, h3, symbols_none sextet_pad,
                symbols_none sextet_pad]
              rfl
            have hp : padsAfter 0 [c0, c1, c2, c3] = 2 := by
              rw [pads_some n0 s0, pads_some n1 s1, h2, h3]
              rfl
            rw [hs, hp]
            refine ⟨rfl, ?_⟩
            show [symbol url i0, symbol url (i1 / 16 * 16), '=', '='] = _
            rw [show i1 / 16 * 16 = i1 by omega, e0, e1]
            simp [latin1, p2, p3]
      · have p2 : ¬Char.ofNat c2.toNat = '=' := fun e => h2 ((pad_iff c2).1 e)
        simp only [Fvdep.Base64.Rfc4648.V1_0_0.final, p3, p2, ite_true, ite_false, Bind.bind,
          Option.bind] at h'
        cases v0 : value url (Char.ofNat c0.toNat) with
        | none => simp [v0] at h'
        | some i0 =>
          cases v1 : value url (Char.ofNat c1.toNat) with
          | none => simp [v0, v1] at h'
          | some i1 =>
            cases v2 : value url (Char.ofNat c2.toNat) with
            | none => simp [v0, v1, v2] at h'
            | some i2 =>
              simp only [v0, v1, v2] at h'
              have hz : i2 % 4 = 0 := by
                by_cases hz : i2 % 4 = 0
                · exact hz
                · simp [hz] at h'
              obtain ⟨s0, e0, n0⟩ := value_byte v0
              obtain ⟨s1, e1, n1⟩ := value_byte v1
              obtain ⟨s2, e2, n2⟩ := value_byte v2
              have hs : symbols [c0, c1, c2, c3] = [i0, i1, i2] := by
                rw [symbols_some s0, symbols_some s1, symbols_some s2, h3, symbols_none sextet_pad]
                rfl
              have hp : padsAfter 0 [c0, c1, c2, c3] = 1 := by
                rw [pads_some n0 s0, pads_some n1 s1, pads_some n2 s2, h3]
                rfl
              rw [hs, hp]
              refine ⟨rfl, ?_⟩
              show [symbol url i0, symbol url i1, symbol url (i2 / 4 * 4), '='] = _
              rw [show i2 / 4 * 4 = i2 by omega, e0, e1, e2]
              simp [latin1, p3]
    · have p3 : ¬Char.ofNat c3.toNat = '=' := fun e => h3 ((pad_iff c3).1 e)
      simp only [Fvdep.Base64.Rfc4648.V1_0_0.final, p3, ite_false] at h'
      obtain ⟨i0, i1, i2, i3, v0, v1, v2, v3⟩ := quad_some h'
      obtain ⟨hs, hp, e0, e1, e2, e3⟩ := group v0 v1 v2 v3 []
      rw [hs, hp, show symbols ([] : List UInt8) = [] from rfl]
      refine ⟨by simp [ends], ?_⟩
      show [symbol url i0, symbol url i1, symbol url i2, symbol url i3] = _
      rw [e0, e1, e2, e3]
      rfl
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest, b, h => by
    have h' :
      (do
          let q ←
            Fvdep.Base64.Rfc4648.V1_0_0.quad url (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
                (Char.ofNat c2.toNat) (Char.ofNat c3.toNat)
          let t ← decodeWith url (latin1 (c4 :: rest))
          some (q ++ t)) =
        some b :=
      h
    cases hq :
      Fvdep.Base64.Rfc4648.V1_0_0.quad url (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
        (Char.ofNat c2.toNat) (Char.ofNat c3.toNat) with
    | none =>
      rw [hq] at h'
      cases h'
    | some q =>
      cases ht : decodeWith url (latin1 (c4 :: rest)) with
      | none =>
        rw [hq, ht] at h'
        cases h'
      | some t =>
        obtain ⟨i0, i1, i2, i3, v0, v1, v2, v3⟩ := quad_some hq
        obtain ⟨hs, hp, e0, e1, e2, e3⟩ := group v0 v1 v2 v3 (c4 :: rest)
        obtain ⟨ihe, ihs⟩ := spelling_of_decode (c4 :: rest) t ht
        rw [hs, hp]
        constructor
        · rw [show
              (i0 :: i1 :: i2 :: i3 :: symbols (c4 :: rest)).length % 4 =
                (symbols (c4 :: rest)).length % 4
              by
              simp only [List.length_cons]
              omega]
          exact ihe
        · rw [spelling_cons, ihs, e0, e1, e2, e3]
          rfl

/-- A text the contract accepts has whole groups. -/
theorem length_of_decode :
    ∀ (y b : List UInt8), decodeWith url (latin1 y) = some b → y.length % 4 = 0
  | [], _, _ => rfl
  | [_], _, h => by cases h
  | [_, _], _, h => by cases h
  | [_, _, _], _, h => by cases h
  | [_, _, _, _], _, _ => by simp
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest, b, h => by
    have h' :
      (do
          let q ←
            Fvdep.Base64.Rfc4648.V1_0_0.quad url (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
                (Char.ofNat c2.toNat) (Char.ofNat c3.toNat)
          let t ← decodeWith url (latin1 (c4 :: rest))
          some (q ++ t)) =
        some b :=
      h
    cases ht : decodeWith url (latin1 (c4 :: rest)) with
    | none =>
      rw [ht] at h'
      cases hq :
        Fvdep.Base64.Rfc4648.V1_0_0.quad url (Char.ofNat c0.toNat) (Char.ofNat c1.toNat)
          (Char.ofNat c2.toNat) (Char.ofNat c3.toNat) with
      | none =>
        rw [hq] at h'
        cases h'
      | some q =>
        rw [hq] at h'
        cases h'
    | some t =>
      have ih := length_of_decode (c4 :: rest) t ht
      simp only [List.length_cons] at ih ⊢
      omega

/-- No `=` is added to whole groups. -/
theorem completed_whole {x : List UInt8} (h : x.length % 4 = 0) : completed x = x := by
  simp [completed, h]

/-- The decoder on an input whose completed form the contract accepts: the contract's bytes. -/
theorem lax_of_decode {y b : List UInt8} (h : decodeWith url (latin1 y) = some b) :
    lax 0 0 0 y = some b := by
  obtain ⟨he, hs⟩ := spelling_of_decode y b h
  rw [lax_spelling, he, hs, h]
  rfl

/-- The decoder on an input the contract rejects + whose symbols are not another spelling. -/
theorem lax_none {y : List UInt8} (h : decodeWith url (latin1 y) = none)
    (ho :
      ¬(ends ((symbols y).length % 4) (padsAfter 0 y) && spelling (symbols y) != latin1 y) = true) :
    lax 0 0 0 y = none := by
  rw [lax_spelling]
  by_cases ha : ends ((symbols y).length % 4) (padsAfter 0 y) = true
  · have hs : spelling (symbols y) = latin1 y := by simpa [ha] using ho
    rw [ha, hs, h]
    rfl
  · rw [Bool.eq_false_iff.2 ha]
    rfl

theorem base64urlDecodeExact : Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.base64urlDecodeExact := by
  intro x _
  show
    some (lax 0 0 0 (completed x)) =
      expected
        [⟨paddingGuard, completedBehaviour⟩, ⟨unusedBitsGuard, spellingBehaviour⟩,
          ⟨laxAlphabetGuard, spellingBehaviour⟩]
        latin1In resultOut Fvdep.Base64.DecodeUrl.V1_0_0.decodeUrl x
  by_cases hp : paddingGuard x = true
  · have hsome : (completedBehaviour x).isSome = true := by
      simp only [paddingGuard, Bool.and_eq_true] at hp
      exact hp.2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
    simp only [expected, pick, hp, ite_true]
    rw [lax_of_decode (show decodeWith url (latin1 (completed x)) = some b from hb), hb]
  · by_cases ho : otherSpelling x = true
    · have ha : ends ((symbols (completed x)).length % 4) (padsAfter 0 (completed x)) = true := by
        simp only [otherSpelling, Bool.and_eq_true] at ho
        exact ho.1
      have hk :
        pick
            [⟨paddingGuard, completedBehaviour⟩, ⟨unusedBitsGuard, spellingBehaviour⟩,
              ⟨laxAlphabetGuard, spellingBehaviour⟩]
            x =
          some (spellingBehaviour x) := by
        simp only [pick, hp, Bool.false_eq_true, ite_false]
        split
        · rfl
        · simp [laxAlphabetGuard, ho]
      rw [lax_spelling, ha]
      simp only [ite_true, expected, hk]
      rfl
    · have hk :
        pick
            [⟨paddingGuard, completedBehaviour⟩, ⟨unusedBitsGuard, spellingBehaviour⟩,
              ⟨laxAlphabetGuard, spellingBehaviour⟩]
            x =
          none := by
        simp [pick, hp, unusedBitsGuard, laxAlphabetGuard, ho]
      simp only [expected, hk, latin1In, resultOut, Option.map_some]
      refine congrArg some ?_
      show lax 0 0 0 (completed x) = decodeWith url (latin1 x)
      by_cases hw : x.length % 4 = 0
      · rw [completed_whole hw]
        cases h : decodeWith url (latin1 x) with
        | some b => exact lax_of_decode h
        | none =>
          exact lax_none h (by simpa only [otherSpelling, accepted, completed_whole hw] using ho)
      · have hn : decodeWith url (latin1 x) = none := by
          cases h : decodeWith url (latin1 x) with
          | none => rfl
          | some b => exact absurd (length_of_decode x b h) hw
        have hc : decodeWith url (latin1 (completed x)) = none := by
          cases h : decodeWith url (latin1 (completed x)) with
          | none => rfl
          | some b =>
            have hs : completedBehaviour x = some b := h
            exact absurd (by simp [paddingGuard, hw, hs]) hp
        rw [hn]
        exact lax_none hc ho

theorem paddingClaim : Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.paddingClaim := by
  unfold Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.paddingClaim Witness
  decide

theorem unusedBitsClaim : Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.unusedBitsClaim := by
  unfold Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.unusedBitsClaim Witness
  decide

theorem laxAlphabetClaim : Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.laxAlphabetClaim := by
  unfold Fvdep.Profiles.Pypi.Pyjwt.V1_0_0.laxAlphabetClaim Witness
  decide

end FvdepProofs.Profiles.Pypi.Pyjwt.V1_0_0
