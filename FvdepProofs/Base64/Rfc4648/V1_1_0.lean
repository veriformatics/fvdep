import Fvdep.Abi.V1_0_0
import Fvdep.Base64.Rfc4648.V1_1_0
import FvdepProofs.Base64.Rfc4648.V1_0_0

/-! `IsBase64` leaves one text for each list of bytes, and the simplest programs give it. So a
program is correct exactly when it equals them, over lists and over byte arrays. They also equal the
programs of the 1.0.0 contracts. -/

namespace FvdepProofs.Base64.Rfc4648.V1_1_0

open Fvdep.Base64.Rfc4648.V1_1_0

theorem bits_length {w : Nat} (x : BitVec w) : (bits x).length = w := List.length_ofFn

theorem bits_inj {w : Nat} {x y : BitVec w} (h : bits x = bits y) : x = y := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have at_i : ∀ z : BitVec w, (bits z)[i]? = some (z.getMsbD i) := by
    intro z
    rw [bits, List.getElem?_ofFn]
    simp [hi, BitVec.getMsbD, BitVec.getMsb, BitVec.getLsbD, BitVec.getLsb]
  exact Option.some.inj ((at_i x).symm.trans ((congrArg (·[i]?) h).trans (at_i y)))

theorem flat_length {w : Nat} (l : List (BitVec w)) : (l.flatMap bits).length = w * l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, List.length_append, ih, bits_length, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem row_eq (l : List UInt8) :
    l.flatMap (bits ·.toBitVec) = (l.map UInt8.toBitVec).flatMap bits := by rw [List.flatMap_map]

theorem flat_inj {w : Nat} (hw : 0 < w) :
    ∀ l m : List (BitVec w), l.flatMap bits = m.flatMap bits → l = m
  | [], [], _ => rfl
  | [], h :: m, e => by
    have := congrArg List.length e
    rw [flat_length, flat_length, List.length_cons, List.length_nil, Nat.mul_succ] at this
    omega
  | g :: l, [], e => by
    have := congrArg List.length e
    rw [flat_length, flat_length, List.length_cons, List.length_nil, Nat.mul_succ] at this
    omega
  | g :: l, h :: m, e => by
    simp only [List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [bits_length, bits_length])
    rw [bits_inj e1, flat_inj hw l m e2]

/-- A byte list has at most one text. -/
theorem unique {a : Vector Char 64} {t u : List Char} {b : List UInt8} (ht : IsBase64 a t b)
    (hu : IsBase64 a u b) : t = u := by
  obtain ⟨g, z, p, h1, h2, h3, h4, h5⟩ := ht
  obtain ⟨g', z', p', h1', h2', h3', h4', h5'⟩ := hu
  have l := congrArg List.length h1
  have l' := congrArg List.length h1'
  rw [row_eq] at l l'
  simp only [List.length_append, flat_length, List.length_replicate] at l l'
  have hz : z = z' := by omega
  subst hz
  have hg : g = g' := flat_inj (by decide) _ _ (h1.trans h1'.symm)
  subst hg
  subst h3 h3'
  simp only [List.length_append, List.length_map, List.length_replicate] at h4 h4'
  have hp : p = p' := by omega
  rw [hp]

theorem bits_six (a b c d e f : Bool) :
    bits (.ofBoolListBE [a, b, c, d, e, f] : BitVec 6) = [a, b, c, d, e, f] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem sixes_bits (row : List Bool) (even : row.length % 2 = 0) :
    ∃ zeros, zeros < 6 ∧ (sixes row).flatMap bits = row ++ List.replicate zeros false := by
  fun_induction sixes row with
  | case1 a b c d e f rest ih =>
    simp only [List.length_cons] at even
    obtain ⟨zeros, hz, h⟩ := ih (by omega)
    exact
      ⟨zeros, hz, by
        rw [List.flatMap_cons, h, bits_six]; rfl⟩
  | case2 a b c d =>
    exact
      ⟨2, by omega, by
        rw [List.flatMap_cons, bits_six]; rfl⟩
  | case3 a b =>
    exact
      ⟨4, by omega, by
        rw [List.flatMap_cons, bits_six]; rfl⟩
  | case4 row h1 h2
    h3 =>
    rcases row with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, r⟩⟩⟩⟩⟩⟩
    · exact ⟨0, by omega, rfl⟩
    · simp at even
    · exact absurd rfl (h3 a b)
    · simp at even
    · exact absurd rfl (h2 a b c d)
    · simp at even
    · exact absurd rfl (h1 a b c d e f r)

theorem encodeWith_correct (a : Vector Char 64) (b : List UInt8) :
    IsBase64 a (encodeWith a b) b := by
  have even : (b.flatMap (bits ·.toBitVec)).length % 2 = 0 := by
    rw [row_eq, flat_length]
    omega
  obtain ⟨zeros, hz, h⟩ := sixes_bits _ even
  refine ⟨_, zeros, _, h, hz, rfl, ?_, Nat.mod_lt _ (by decide)⟩
  simp only [encodeWith, List.length_append, List.length_replicate, List.length_map]
  omega

theorem isBase64_iff {a : Vector Char 64} {t : List Char} {b : List UInt8} :
    IsBase64 a t b ↔ t = encodeWith a b :=
  ⟨fun h => unique h (encodeWith_correct a b), fun h => h ▸ encodeWith_correct a b⟩

/-- What a decoder needs of an alphabet: each symbol names its place, and none is `=`. -/
def Good (a : Vector Char 64) : Prop :=
  ∀ g : Fin 64, a.toList.idxOf (a.get g) = g.val ∧ a.get g ≠ '='

set_option maxRecDepth 20000 in
theorem standard_good : Good standard := by
  unfold Good; decide

set_option maxRecDepth 20000 in
theorem url_good : Good url := by
  unfold Good; decide

theorem bits_eight (a b c d e f g h : Bool) :
    bits (.ofBoolListBE [a, b, c, d, e, f, g, h] : BitVec 8) = [a, b, c, d, e, f, g, h] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    rfl

theorem eight (x : BitVec 8) : ∃ a b c d e f g h, bits x = [a, b, c, d, e, f, g, h] :=
  ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem eights_bytes :
    ∀ (l : List UInt8) (zeros : Nat),
      zeros < 6 → eights (l.flatMap (bits ·.toBitVec) ++ List.replicate zeros false) = l
  | [], zeros, h => by
    match zeros, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  | x :: l, zeros, z => by
    obtain ⟨a, b, c, d, e, f, g, h, eq⟩ := eight x.toBitVec
    have back : UInt8.ofBitVec (.ofBoolListBE [a, b, c, d, e, f, g, h]) = x := by
      apply UInt8.toBitVec_inj.mp
      apply bits_inj
      rw [eq]
      exact bits_eight a b c d e f g h
    rw [List.flatMap_cons, eq]
    simp only [List.cons_append, List.nil_append, eights, back, eights_bytes l zeros z]

theorem read_symbols {a : Vector Char 64} (good : Good a) (l : List (BitVec 6)) :
    (l.map (a.get ·.toFin)).flatMap (fun c => bits (BitVec.ofNat 6 (a.toList.idxOf c))) =
      l.flatMap bits := by
  induction l with
  | nil => rfl
  | cons g l
    ih =>
    rw [List.map_cons, List.flatMap_cons, ih, (good g.toFin).1, List.flatMap_cons]
    congr 2
    exact BitVec.ofNat_toNat 6 g |>.trans (BitVec.setWidth_eq g)

theorem before_pads {a : Vector Char 64} (good : Good a) (l : List (BitVec 6)) (pads : Nat) :
    (l.map (a.get ·.toFin) ++ List.replicate pads '=').takeWhile (· ≠ '=') =
      l.map (a.get ·.toFin) := by
  induction l with
  | nil => cases pads <;> simp [List.replicate_succ]
  | cons g l ih =>
    rw [List.map_cons, List.cons_append, List.takeWhile_cons, ih]
    simp [(good g.toFin).2]

theorem decodeWith_iff {a : Vector Char 64} (good : Good a) {t : List Char} {b : List UInt8} :
    decodeWith a t = some b ↔ IsBase64 a t b := by
  constructor
  · intro h
    simp only [decodeWith] at h
    split at h
    · rename_i e
      rw [Option.some.inj h] at e
      exact e ▸ encodeWith_correct a b
    · cases h
  · intro h
    have e : encodeWith a b = t := (isBase64_iff.mp h).symm
    obtain ⟨groups, zeros, pads, h1, h2, rfl, -, -⟩ := h
    simp only [decodeWith, before_pads good, read_symbols good, h1, eights_bytes b zeros h2, e,
      ↓reduceIte]

/-! ## A program is correct exactly when it equals the simplest one -/

theorem encoder_iff {a : Vector Char 64} {f : List UInt8 → List Char} :
    (∀ bytes, IsBase64 a (f bytes) bytes) ↔ f = encodeWith a :=
  ⟨fun h => funext fun b => isBase64_iff.mp (h b), fun h b => h ▸ encodeWith_correct a b⟩

theorem decoder_iff {a : Vector Char 64} (good : Good a) {f : List Char → Option (List UInt8)} :
    (∀ text bytes, f text = some bytes ↔ IsBase64 a text bytes) ↔ f = decodeWith a := by
  constructor
  · intro h
    funext t
    apply Option.ext
    intro b
    rw [h t b, decodeWith_iff good]
  · rintro rfl t b
    exact decodeWith_iff good

/-! ### Over byte arrays -/

open Fvdep.Abi.V1_0_0 (encoder decoder)

theorem toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    have h' : i < b.data.toList.length := h
    rw [ih, List.drop_eq_getElem_cons h']
    have : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      simp [getElem!_pos b.data i h]
    simp [this]
  | case2 i r h =>
    have h' : b.data.toList.length ≤ i := Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le h']

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, toList_loop]

theorem encoderBytes_iff {a : Vector Char 64} {f : ByteArray → ByteArray} :
    (∀ input, ∃ text : String, f input = text.toUTF8 ∧ IsBase64 a text.toList input.data.toList) ↔
      f = encoder (encodeWith a) := by
  constructor
  · intro h
    funext b
    obtain ⟨t, h1, h2⟩ := h b
    rw [h1, encoder, toList_eq, ← isBase64_iff.mp h2, String.ofList_toList]
  · rintro rfl b
    refine ⟨String.ofList (encodeWith a b.data.toList), by rw [encoder, toList_eq], ?_⟩
    rw [String.toList_ofList]
    exact encodeWith_correct a _

theorem fromUTF8_of_string (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  rw [String.fromUTF8?, dite_eq_left h]
  rfl

theorem fromUTF8_some {b : ByteArray} {s : String} (h : String.fromUTF8? b = some s) :
    b = s.toUTF8 := by
  rw [String.fromUTF8?] at h
  split at h
  · exact congrArg String.toUTF8 (Option.some.inj h)
  · cases h

theorem decodeBytes_iff {a : Vector Char 64} (good : Good a) {b out : ByteArray} :
    decoder (decodeWith a) b = some out ↔
      ∃ text : String, b = text.toUTF8 ∧ IsBase64 a text.toList out.data.toList := by
  constructor
  · intro h
    simp only [decoder, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s, h1, l, h2, rfl⟩ := h
    exact ⟨s, fromUTF8_some h1, (decodeWith_iff good).mp h2⟩
  · rintro ⟨s, rfl, h⟩
    simp only [decoder, fromUTF8_of_string, Option.bind_some, (decodeWith_iff good).mpr h,
      Option.map_some]

theorem decoderBytes_iff {a : Vector Char 64} (good : Good a) {f : ByteArray → Option ByteArray} :
    (∀ input output,
        f input = some output ↔
          ∃ text : String, input = text.toUTF8 ∧ IsBase64 a text.toList output.data.toList) ↔
      f = decoder (decodeWith a) := by
  constructor
  · intro h
    funext b
    apply Option.ext
    intro out
    rw [h b out, decodeBytes_iff good]
  · rintro rfl b out
    exact decodeBytes_iff good

/-! ## The published 1.0.0 programs -/

open Fvdep.Base64.Rfc4648.V1_0_0 (encodeBits sextets valueOf bitsOf)

theorem bitsOf_eq (x : UInt8) : bitsOf x = bits x.toBitVec := rfl

theorem value_six (a b c d e f : Bool) :
    (.ofBoolListBE [a, b, c, d, e, f] : BitVec 6).toFin.val = valueOf [a, b, c, d, e, f] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem symbol_eq (a : Vector Char 64) (i : Fin 64) :
    Fvdep.Base64.Rfc4648.V1_0_0.symbol a.toList i.val = a.get i := by
  simp [Fvdep.Base64.Rfc4648.V1_0_0.symbol, List.getD, Vector.get]

theorem sixes_eq (a : Vector Char 64) (row : List Bool) (even : row.length % 2 = 0) :
    (sextets row).map
        (fun g =>
          Fvdep.Base64.Rfc4648.V1_0_0.symbol a.toList
            (valueOf (g ++ List.replicate (6 - g.length) false))) =
      (sixes row).map (a.get ·.toFin) := by
  fun_induction sixes row with
  | case1 b0 b1 b2 b3 b4 b5 rest
    ih =>
    simp only [List.length_cons] at even
    simp only [sextets, List.map_cons, ih (by omega), ← symbol_eq, value_six, List.length_cons,
      List.length_nil, List.replicate, List.append_nil, Nat.sub_self]
  | case2 b0 b1 b2
    b3 =>
    simp only [sextets, List.map_cons, List.map_nil, ← symbol_eq, value_six]
    rfl
  | case3 b0 b1 =>
    simp only [sextets, List.map_cons, List.map_nil, ← symbol_eq, value_six]
    rfl
  | case4 row h1 h2
    h3 =>
    rcases row with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, r⟩⟩⟩⟩⟩⟩
    · rfl
    · simp at even
    · exact absurd rfl (h3 b0 b1)
    · simp at even
    · exact absurd rfl (h2 b0 b1 b2 b3)
    · simp at even
    · exact absurd rfl (h1 b0 b1 b2 b3 b4 b5 r)

theorem encodeWith_eq (a : Vector Char 64) (b : List UInt8) :
    encodeWith a b = Fvdep.Base64.Rfc4648.V1_0_0.encodeWith a.toList b := by
  have row : b.flatMap bitsOf = b.flatMap (bits ·.toBitVec) :=
    congrArg (b.flatMap ·) (funext bitsOf_eq)
  have even : (b.flatMap (bits ·.toBitVec)).length % 2 = 0 := by
    rw [row_eq, flat_length]
    omega
  rw [FvdepProofs.Base64.Rfc4648.V1_0_0.encodeWith_encodeBits]
  simp only [encodeBits, encodeWith, row, sixes_eq a _ even]

theorem decodeWith_eq {a : Vector Char 64} (good : Good a)
    (old : FvdepProofs.Base64.Rfc4648.V1_0_0.Good a.toList) (t : List Char) :
    decodeWith a t = Fvdep.Base64.Rfc4648.V1_0_0.decodeWith a.toList t := by
  apply Option.ext
  intro b
  rw [decodeWith_iff good, isBase64_iff, encodeWith_eq]
  constructor
  · rintro rfl
    exact FvdepProofs.Base64.Rfc4648.V1_0_0.decodeWith_encodeWith old b
  · intro h
    exact (FvdepProofs.Base64.Rfc4648.V1_0_0.encodeWith_decodeWith old t b h).symm

end FvdepProofs.Base64.Rfc4648.V1_1_0
