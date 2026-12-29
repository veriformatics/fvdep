import Steps.Base64.Decode.S1
import Steps.Proof.Encode.S1

namespace Steps.Proof.Decode.S1

open Steps.Base64 Steps.Base64.Decode.S1

set_option maxRecDepth 20000 in
theorem number_byte : ∀ b : UInt8, (number (byteBits b)).toUInt8 = b := by
  have all : ∀ n : Fin 256, (number (byteBits n.val.toUInt8)).toUInt8 = n.val.toUInt8 := by decide
  intro b
  simpa using all ⟨b.toNat, b.toNat_lt⟩

theorem eights_bytes : ∀ (l : List UInt8) (zeros : Nat), zeros < 6 →
    eights (l.flatMap byteBits ++ List.replicate zeros false) = l
  | [], zeros, h => by
    match zeros, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  | b :: l, zeros, h => by
    have e := eights_bytes l zeros h
    have n := number_byte b
    simp only [byteBits_eq] at n
    simp only [List.flatMap_cons, byteBits_eq, List.cons_append, List.nil_append, eights, e, n]

set_option maxRecDepth 20000 in
theorem symbol_bits : ∀ g : Fin 64, bits 6 (alphabet.idxOf (symbol g.val)) = groupBits g ∧
    symbol g.val ≠ '=' := by decide

theorem read (l : List (Fin 64)) : (l.map fun g => symbol g.val).flatMap
    (fun c => bits 6 (alphabet.idxOf c)) = l.flatMap groupBits := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [List.map_cons, List.flatMap_cons, ih, (symbol_bits g).1, List.flatMap_cons]

theorem before_pad (l : List (Fin 64)) (pads : Nat) :
    ((l.map fun g => symbol g.val) ++ List.replicate pads '=').takeWhile (· ≠ '=') =
      l.map fun g => symbol g.val := by
  induction l with
  | nil => cases pads <;> simp [List.replicate_succ]
  | cons g l ih =>
    rw [List.map_cons, List.cons_append, List.takeWhile_cons, ih]
    simp [(symbol_bits g).2]

theorem correct : CorrectDecoder decode := by
  intro text bytes
  have one (b : List UInt8) := Encode.S1.correct b
  constructor
  · intro h
    simp only [decode] at h
    split at h
    · rename_i e
      rw [Option.some.inj h] at e
      have o := one bytes
      rw [e] at o
      exact o
    · cases h
  · intro h
    have e : Steps.Base64.Encode.S1.encode bytes = text := unique (one bytes) h
    obtain ⟨groups, zeros, pads, h1, h2, rfl, -, -⟩ := h
    simp only [decode, before_pad, read, h1, eights_bytes bytes zeros h2, e, ↓reduceIte]

/-- A program is correct exactly when it always gives the result of step 1. -/
theorem only (f : List Char → Option (List UInt8)) : CorrectDecoder f ↔ f = decode := by
  rw [correctDecoder_iff, correctDecoder_iff.mp correct]

end Steps.Proof.Decode.S1
