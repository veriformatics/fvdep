import FvdepProofs.Base64.Rfc4648.V1_1_0

/-! What the proofs of the base64 steps share about lists. The contract's programs work on a row of
bits. These lemmas say what they do with three bytes and with four characters at a time. -/

namespace StepsProof.Base64

open Fvdep.Base64.Rfc4648.V1_1_0

/-! ## Three bytes give four symbols -/

/-- The symbol for the last six bits of `n`. -/
def symbol (a : Vector Char 64) (n : Nat) : Char := a.get (Fin.ofNat 64 n)

theorem byte_bits (x : UInt8) :
    bits x.toBitVec =
      [x.toNat.testBit 7, x.toNat.testBit 6, x.toNat.testBit 5, x.toNat.testBit 4,
        x.toNat.testBit 3, x.toNat.testBit 2, x.toNat.testBit 1, x.toNat.testBit 0] := rfl

theorem six (a : Vector Char 64) {b0 b1 b2 b3 b4 b5 : Bool} (n : Nat)
    (h :
      n % 64 =
        b0.toNat * 32 + b1.toNat * 16 + b2.toNat * 8 + b3.toNat * 4 + b4.toNat * 2 + b5.toNat) :
    a.get (BitVec.ofBoolListBE [b0, b1, b2, b3, b4, b5] : BitVec 6).toFin = symbol a n := by
  have e : (BitVec.ofBoolListBE [b0, b1, b2, b3, b4, b5] : BitVec 6).toFin = Fin.ofNat 64 n := by
    apply Fin.ext
    show _ = n % 64
    rw [h]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  rw [e]
  rfl

theorem encodeWith_three (a : Vector Char 64) (x y z : UInt8) (rest : List UInt8) :
    encodeWith a (x :: y :: z :: rest) =
      symbol a ((x.toNat * 65536 + y.toNat * 256 + z.toNat) / 262144) ::
        symbol a ((x.toNat * 65536 + y.toNat * 256 + z.toNat) / 4096) ::
        symbol a ((x.toNat * 65536 + y.toNat * 256 + z.toNat) / 64) ::
        symbol a (x.toNat * 65536 + y.toNat * 256 + z.toNat) :: encodeWith a rest := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hz := z.toNat_lt
  simp only [encodeWith, List.flatMap_cons, byte_bits, List.cons_append, List.nil_append, sixes,
    List.map_cons, List.length_cons]
  rw [six a ((x.toNat * 65536 + y.toNat * 256 + z.toNat) / 262144)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow]; omega),
    six a ((x.toNat * 65536 + y.toNat * 256 + z.toNat) / 4096)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow]; omega),
    six a ((x.toNat * 65536 + y.toNat * 256 + z.toNat) / 64)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow]; omega),
    six a (x.toNat * 65536 + y.toNat * 256 + z.toNat)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow]; omega)]
  have pads (n : Nat) : (4 - (n + 1 + 1 + 1 + 1) % 4) % 4 = (4 - n % 4) % 4 := by omega
  rw [pads]

theorem encodeWith_two (a : Vector Char 64) (x y : UInt8) :
    encodeWith a [x, y] =
      [symbol a ((x.toNat * 65536 + y.toNat * 256) / 262144),
        symbol a ((x.toNat * 65536 + y.toNat * 256) / 4096),
        symbol a ((x.toNat * 65536 + y.toNat * 256) / 64), '='] := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [encodeWith, List.flatMap_cons, List.flatMap_nil, byte_bits, List.cons_append,
    List.nil_append, List.append_nil, sixes, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil]
  rw [six a ((x.toNat * 65536 + y.toNat * 256) / 262144)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow]; omega),
    six a ((x.toNat * 65536 + y.toNat * 256) / 4096)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow]; omega),
    six a ((x.toNat * 65536 + y.toNat * 256) / 64)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow, Bool.toNat_false]; omega)]
  rfl

theorem encodeWith_one (a : Vector Char 64) (x : UInt8) :
    encodeWith a [x] =
      [symbol a (x.toNat * 65536 / 262144), symbol a (x.toNat * 65536 / 4096), '=', '='] := by
  have hx := x.toNat_lt
  simp only [encodeWith, List.flatMap_cons, List.flatMap_nil, byte_bits, List.cons_append,
    List.nil_append, List.append_nil, sixes, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil]
  rw [six a (x.toNat * 65536 / 262144)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow]; omega),
    six a (x.toNat * 65536 / 4096)
      (by
        simp only [Nat.toNat_testBit, Nat.reducePow, Bool.toNat_false]; omega)]
  rfl

theorem encodeWith_nil (a : Vector Char 64) : encodeWith a [] = [] := by simp [encodeWith, sixes]

/-- Whole groups of three bytes, and then the rest: each part gives its own text. -/
theorem encodeWith_append (a : Vector Char 64) :
    ∀ l m : List UInt8, l.length % 3 = 0 → encodeWith a (l ++ m) = encodeWith a l ++ encodeWith a m
  | [], m, _ => by
    rw [encodeWith_nil]; rfl
  | x :: y :: z :: l, m, h => by
    simp only [List.length_cons] at h
    rw [List.cons_append, List.cons_append, List.cons_append, encodeWith_three, encodeWith_three,
      encodeWith_append a l m (by omega)]
    rfl
  | [_], _, h | [_, _], _, h => by simp at h

/-! ## Four characters give three bytes -/

/-- What the proofs of the decoders need of an alphabet. Both alphabets have it. -/
structure Good (a : Vector Char 64) : Prop where
  places : FvdepProofs.Base64.Rfc4648.V1_1_0.Good a
  old : FvdepProofs.Base64.Rfc4648.V1_0_0.Good a.toList

theorem standard_good : Good standard :=
  ⟨FvdepProofs.Base64.Rfc4648.V1_1_0.standard_good, FvdepProofs.Base64.Rfc4648.V1_0_0.standard_good⟩

theorem url_good : Good url :=
  ⟨FvdepProofs.Base64.Rfc4648.V1_1_0.url_good, FvdepProofs.Base64.Rfc4648.V1_0_0.url_good⟩

/-- The contract's decoder accepts the texts of the contract's encoder, and only these. -/
theorem decodeWith_iff {a : Vector Char 64} (good : Good a) {text : List Char} {b : List UInt8} :
    decodeWith a text = some b ↔ encodeWith a b = text :=
  (FvdepProofs.Base64.Rfc4648.V1_1_0.decodeWith_iff good.places).trans
    (FvdepProofs.Base64.Rfc4648.V1_1_0.isBase64_iff.trans eq_comm)

/-- The number of a symbol. `none` for every other character. -/
def number (a : Vector Char 64) (c : Char) : Option Nat := a.toList.idxOf? c

theorem number_lt {a : Vector Char 64} (good : Good a) {c : Char} {n : Nat}
    (h : number a c = some n) : n < 64 :=
  (FvdepProofs.Base64.Rfc4648.V1_0_0.value_spec good.old h).1

/-- What four characters give: three bytes, or two before `=`, or one before `==`. Only the last
group can have `=`. -/
def group (a : Vector Char 64) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do
  let v0 ← number a c0
  let v1 ← number a c1
  if last && c2 == '=' && c3 == '=' then
    if v1 % 16 = 0 then
      some [(v0 * 4 + v1 / 16).toUInt8]
    else
      none
  else
    let v2 ← number a c2
    if last && c3 == '=' then
      if v2 % 4 = 0 then
        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]
      else
        none
    else
      let v3 ← number a c3
      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]

theorem byte {m n : Nat} (h : m % 256 = n % 256) : m.toUInt8 = n.toUInt8 := by
  apply UInt8.toNat.inj
  simpa using h

theorem group_quad {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : Char) :
    Fvdep.Base64.Rfc4648.V1_0_0.quad a.toList c0 c1 c2 c3 = group a c0 c1 c2 c3 false := by
  have e (c : Char) : Fvdep.Base64.Rfc4648.V1_0_0.value a.toList c = number a c := rfl
  simp only [group, Fvdep.Base64.Rfc4648.V1_0_0.quad, e, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  cases h0 : number a c0 <;> cases h1 : number a c1 <;> cases h2 : number a c2 <;>
    cases h3 : number a c3 <;>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none]
  have := number_lt good h0
  have := number_lt good h1
  have := number_lt good h2
  have := number_lt good h3
  simp only [Option.some.injEq, List.cons.injEq, and_true]
  refine ⟨byte ?_, byte ?_, byte ?_⟩ <;> omega

theorem group_final {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : Char) :
    Fvdep.Base64.Rfc4648.V1_0_0.final a.toList c0 c1 c2 c3 = group a c0 c1 c2 c3 true := by
  have e (c : Char) : Fvdep.Base64.Rfc4648.V1_0_0.value a.toList c = number a c := rfl
  by_cases h3 : c3 = '='
  · subst h3
    by_cases h2 : c2 = '='
    · subst h2
      simp only [group, Fvdep.Base64.Rfc4648.V1_0_0.final, e, beq_self_eq_true, Bool.and_self,
        ↓reduceIte]
    · simp only [group, Fvdep.Base64.Rfc4648.V1_0_0.final, e, beq_self_eq_true, Bool.true_and,
        Bool.and_true, beq_iff_eq, h2, ↓reduceIte]
      cases h0 : number a c0 <;> cases h1 : number a c1 <;> cases hc : number a c2 <;>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      have := number_lt good h0
      have := number_lt good h1
      have := number_lt good hc
      split
      · simp only [Option.some.injEq, List.cons.injEq, and_true]
        refine ⟨byte ?_, byte ?_⟩ <;> omega
      · rfl
  · have := group_quad good c0 c1 c2 c3
    simp only [group, Fvdep.Base64.Rfc4648.V1_0_0.final, h3, ↓reduceIte, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, beq_iff_eq, Bool.and_eq_true, and_false] at this ⊢
    exact this

/-- The contract's decoder, four characters at a time. -/
theorem decodeWith_four {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : Char)
    (rest : List Char) :
    decodeWith a (c0 :: c1 :: c2 :: c3 :: rest) =
      (do
        let bytes ← group a c0 c1 c2 c3 rest.isEmpty
        let more ← decodeWith a rest
        some (bytes ++ more)) := by
  simp only [FvdepProofs.Base64.Rfc4648.V1_1_0.decodeWith_eq good.places good.old,
    Fvdep.Base64.Rfc4648.V1_0_0.decodeWith]
  cases rest with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, group_final good,
      Fvdep.Base64.Rfc4648.V1_0_0.decodeWith, Option.bind_eq_bind, Option.bind_some,
      List.append_nil]
    cases group a c0 c1 c2 c3 true <;> rfl
  | cons c rest => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, group_quad good]

theorem decodeWith_nil (a : Vector Char 64) : decodeWith a [] = some [] := by
  rw [decodeWith]
  exact ite_eq_left (encodeWith_nil a)

theorem decodeWith_short {a : Vector Char 64} (good : Good a) :
    ∀ text : List Char, text ≠ [] → text.length < 4 → decodeWith a text = none
  | [], h, _ => absurd rfl h
  | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ => by
    rw [FvdepProofs.Base64.Rfc4648.V1_1_0.decodeWith_eq good.places good.old]
    rfl
  | _ :: _ :: _ :: _ :: _, _, h => by
    simp only [List.length_cons] at h
    omega

/-- What groups give that are not the last one. -/
def wholes (a : Vector Char 64) : List Char → Option (List UInt8)
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let bytes ← group a c0 c1 c2 c3 false
    let more ← wholes a rest
    some (bytes ++ more)
  | _ => some []

theorem wholes_append (a : Vector Char 64) :
    ∀ s t : List Char,
      s.length % 4 = 0 →
        wholes a (s ++ t) =
          (do
            let bytes ← wholes a s
            let more ← wholes a t
            some (bytes ++ more))
  | [], t, _ => by
    simp only [List.nil_append, wholes, Option.bind_eq_bind, Option.bind_some, Option.bind_fun_some]
  | c0 :: c1 :: c2 :: c3 :: s, t, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, wholes, wholes_append a s t (by omega)]
    cases group a c0 c1 c2 c3 false <;> cases wholes a s <;> cases wholes a t <;>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, List.append_assoc]
  | [_], _, h | [_, _], _, h | [_, _, _], _, h => by simp at h

/-- Whole groups, and after them a text that is not empty. -/
theorem decodeWith_append {a : Vector Char 64} (good : Good a) :
    ∀ s t : List Char,
      s.length % 4 = 0 →
        t ≠ [] →
        decodeWith a (s ++ t) =
          (do
            let bytes ← wholes a s
            let more ← decodeWith a t
            some (bytes ++ more))
  | [], t, _, _ => by
    simp only [List.nil_append, wholes, Option.bind_eq_bind, Option.bind_some, Option.bind_fun_some]
  | c0 :: c1 :: c2 :: c3 :: s, t, h, ht => by
    simp only [List.length_cons] at h
    have more : (s ++ t).isEmpty = false := by simp [ht]
    simp only [List.cons_append, wholes, decodeWith_four good, more,
      decodeWith_append good s t (by omega) ht]
    cases group a c0 c1 c2 c3 false <;> cases wholes a s <;> cases decodeWith a t <;>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, List.append_assoc]
  | [_], _, h, _ | [_, _], _, h, _ | [_, _, _], _, h, _ => by simp at h

end StepsProof.Base64
