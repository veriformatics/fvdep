import FvdepProofs.Base64.Decode.V1_0_0
import FvdepProofs.Base64.Encode.V1_0_0
import Steps.Base64.Statement

/-! The statement and the library's list program `encodeWith` say the same. -/

namespace Steps.Proof

open Steps.Base64
open Fvdep.Base64.Rfc4648.V1_0_0 (encodeWith decodeWith standard)
open FvdepProofs.Base64.Rfc4648.V1_0_0 (standard_good)

theorem byteBits_eq (x : UInt8) : byteBits x =
    [x.toNat.testBit 7, x.toNat.testBit 6, x.toNat.testBit 5, x.toNat.testBit 4,
      x.toNat.testBit 3, x.toNat.testBit 2, x.toNat.testBit 1, x.toNat.testBit 0] := rfl

theorem groupBits_eq (g : Fin 64) : groupBits g =
    [g.val.testBit 5, g.val.testBit 4, g.val.testBit 3, g.val.testBit 2, g.val.testBit 1,
      g.val.testBit 0] := rfl

theorem groupBits_length (g : Fin 64) : (groupBits g).length = 6 := rfl

theorem byteBits_length (b : UInt8) : (byteBits b).length = 8 := rfl

set_option maxRecDepth 20000 in
theorem groupBits_inj : ∀ g h : Fin 64, groupBits g = groupBits h → g = h := by
  have back : ∀ g : Fin 64, (groupBits g).foldl (fun n d => 2 * n + d.toNat) 0 = g.val := by decide
  intro g h e
  apply Fin.ext
  rw [← back g, ← back h, e]

theorem groups_length (l : List (Fin 64)) : (l.flatMap groupBits).length = 6 * l.length := by
  induction l with
  | nil => rfl
  | cons g l ih => simp only [List.flatMap_cons, List.length_append, ih, groupBits_length,
      List.length_cons]; omega

theorem bytes_length (l : List UInt8) : (l.flatMap byteBits).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons g l ih => simp only [List.flatMap_cons, List.length_append, ih, byteBits_length,
      List.length_cons]; omega

theorem groups_inj : ∀ l m : List (Fin 64), l.flatMap groupBits = m.flatMap groupBits → l = m
  | [], [], _ => rfl
  | [], h :: m, e => by
    have := congrArg List.length e
    rw [groups_length, groups_length, List.length_cons, List.length_nil] at this
    omega
  | g :: l, [], e => by
    have := congrArg List.length e
    rw [groups_length, groups_length, List.length_cons, List.length_nil] at this
    omega
  | g :: l, h :: m, e => by
    simp only [List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [groupBits_length])
    rw [groupBits_inj g h e1, groups_inj l m e2]

/-- A byte list has at most one text. -/
theorem unique {t u : List Char} {b : List UInt8} (ht : IsBase64 t b) (hu : IsBase64 u b) :
    t = u := by
  obtain ⟨g, z, p, h1, h2, h3, h4, h5⟩ := ht
  obtain ⟨g', z', p', h1', h2', h3', h4', h5'⟩ := hu
  have l := congrArg List.length h1
  have l' := congrArg List.length h1'
  simp only [List.length_append, groups_length, bytes_length, List.length_replicate] at l l'
  have hz : z = z' := by omega
  subst hz
  have hg : g = g' := groups_inj _ _ (h1.trans h1'.symm)
  subst hg
  subst h3 h3'
  simp only [List.length_append, List.length_map, List.length_replicate] at h5 h5'
  have hp : p = p' := by omega
  rw [hp]

theorem symbol_eq (n : Nat) :
    symbol n = Fvdep.Base64.Rfc4648.V1_0_0.symbol standard n := rfl

theorem bit_congr {m n i j : Nat} (h : m / 2 ^ i % 2 = n / 2 ^ j % 2) :
    m.testBit i = n.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h]

/-- The library's encoder gives the text that the statement describes. -/
theorem encodeWith_isBase64 : ∀ b : List UInt8, IsBase64 (encodeWith standard b) b
  | x :: y :: z :: rest => by
    obtain ⟨g, zs, p, h1, h2, h3, h4, h5⟩ := encodeWith_isBase64 rest
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have hz := z.toNat_lt
    generalize hn : x.toNat * 65536 + y.toNat * 256 + z.toNat = n
    refine ⟨⟨n / 262144, by omega⟩ :: ⟨n / 4096 % 64, by omega⟩ :: ⟨n / 64 % 64, by omega⟩ ::
      ⟨n % 64, by omega⟩ :: g, zs, p, ?_, h2, ?_, h4, ?_⟩
    · simp only [List.flatMap_cons, h1, ← List.append_assoc]
      congr 2
      simp only [groupBits_eq, byteBits_eq, List.cons_append, List.nil_append, List.cons.injEq,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩ <;> apply bit_congr <;> simp only [Nat.reducePow] <;> omega
    · simp only [encodeWith, hn, h3, List.map_cons, List.cons_append, symbol_eq]
    · simp only [encodeWith, List.length_cons]
      omega
  | [x, y] => by
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    generalize hn : x.toNat * 65536 + y.toNat * 256 = n
    refine ⟨[⟨n / 262144, by omega⟩, ⟨n / 4096 % 64, by omega⟩, ⟨n / 64 % 64, by omega⟩], 2, 1, ?_,
      by omega, ?_, by omega, by simp [encodeWith]⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, groupBits_eq, byteBits_eq, List.cons_append,
        List.nil_append, List.append_nil, List.replicate, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (apply bit_congr; simp only [Nat.reducePow]; omega)
        | (rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
           simp only [Nat.reducePow]; omega)
    · simp only [encodeWith, hn, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        symbol_eq, List.replicate]
  | [x] => by
    have hx := x.toNat_lt
    generalize hn : x.toNat * 65536 = n
    refine ⟨[⟨n / 262144, by omega⟩, ⟨n / 4096 % 64, by omega⟩], 4, 2, ?_, by omega, ?_, by omega,
      by simp [encodeWith]⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, groupBits_eq, byteBits_eq, List.cons_append,
        List.nil_append, List.append_nil, List.replicate, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (apply bit_congr; simp only [Nat.reducePow]; omega)
        | (rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
           simp only [Nat.reducePow]; omega)
    · simp only [encodeWith, hn, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        symbol_eq, List.replicate]
  | [] => ⟨[], 0, 0, rfl, by omega, rfl, by omega, ⟨0, rfl⟩⟩

theorem isBase64_iff {t : List Char} {b : List UInt8} :
    IsBase64 t b ↔ t = encodeWith standard b :=
  ⟨fun h => unique h (encodeWith_isBase64 b), fun h => h ▸ encodeWith_isBase64 b⟩

theorem correctEncoder_iff {f : List UInt8 → List Char} :
    CorrectEncoder f ↔ f = encodeWith standard :=
  ⟨fun h => funext fun b => isBase64_iff.mp (h b), fun h b => h ▸ encodeWith_isBase64 b⟩

theorem decodeWith_iff {t : List Char} {b : List UInt8} :
    decodeWith standard t = some b ↔ IsBase64 t b := by
  rw [isBase64_iff]
  constructor
  · intro h
    exact (FvdepProofs.Base64.Rfc4648.V1_0_0.encodeWith_decodeWith standard_good t b h).symm
  · rintro rfl
    exact FvdepProofs.Base64.Rfc4648.V1_0_0.decodeWith_encodeWith standard_good b

theorem correctDecoder_iff {f : List Char → Option (List UInt8)} :
    CorrectDecoder f ↔ f = decodeWith standard := by
  constructor
  · intro h
    funext t
    apply Option.ext
    intro b
    rw [h t b, decodeWith_iff]
  · rintro rfl t b
    exact decodeWith_iff

end Steps.Proof
