import Steps.Base64.Encode.S7
import Steps.Proof.Bytes

namespace Steps.Proof.Encode.S7

open Steps.Base64 Steps.Base64.Encode.S7
open Fvdep.Base64.Rfc4648.V1_0_0 (encodeWith standard)

theorem pad : String.utf8EncodeChar '=' = [61] := by decide

set_option maxRecDepth 20000 in
theorem read (i : UInt8) {n : Nat} (h : i.toNat % 64 = n) :
    String.utf8EncodeChar (symbol n) = [letter i] := by
  have all : ∀ i : Fin 256, String.utf8EncodeChar (symbol (i.val % 64)) =
      [letters.get! i.val] := by decide
  subst h
  rw [all ⟨i.toNat, i.toNat_lt⟩]
  exact congrArg (fun x => [x]) (getElem!_pos letters.data i.toNat _)

theorem three (x y z : UInt8) (l : List UInt8) :
    bytesOf (encodeWith standard (x :: y :: z :: l)) =
      letter (x / 4) :: letter (x * 16 + y / 16) :: letter (y * 4 + z / 64) :: letter z ::
        bytesOf (encodeWith standard l) := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hz := z.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, ← symbol_eq]
  rw [read (x / 4) (by simp; omega), read (x * 16 + y / 16) (by simp; omega),
    read (y * 4 + z / 64) (by simp; omega), read z (by omega)]
  simp

theorem two (x y : UInt8) :
    bytesOf (encodeWith standard [x, y]) =
      [letter (x / 4), letter (x * 16 + y / 16), letter (y * 4), 61] := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, List.flatMap_nil, ← symbol_eq]
  rw [read (x / 4) (by simp; omega), read (x * 16 + y / 16) (by simp; omega),
    read (y * 4) (by simp; omega), pad]
  simp

theorem one (x : UInt8) :
    bytesOf (encodeWith standard [x]) = [letter (x / 4), letter (x * 16), 61, 61] := by
  have hx := x.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, List.flatMap_nil, ← symbol_eq]
  rw [read (x / 4) (by simp; omega), read (x * 16) (by simp; omega), pad]
  simp

theorem encodeFrom_eq (input : ByteArray) (i : Nat) (out : ByteArray) :
    (encodeFrom input i out).data.toList =
      out.data.toList ++ bytesOf (encodeWith standard (input.data.toList.drop i)) := by
  fun_induction encodeFrom input i out with
  | case1 i out h a b c ih =>
    have h' : i + 2 < input.data.toList.length := h
    rw [ih, List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega), three]
    simp [ByteArray.data_push, a, b, c, ByteArray.getElem_eq_getElem_data]
  | case2 i out h0 h a b =>
    have h' : i + 1 < input.data.toList.length := h
    have h1 : input.data.toList.length ≤ i + 1 + 1 := Nat.le_of_not_lt h0
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_nil_of_le h1, two]
    simp [ByteArray.data_push, a, b, ByteArray.getElem_eq_getElem_data]
  | case3 i out h0 h1 h a =>
    have h' : i < input.data.toList.length := h
    have h2 : input.data.toList.length ≤ i + 1 := Nat.le_of_not_lt h1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le h2, one]
    simp [ByteArray.data_push, a, ByteArray.getElem_eq_getElem_data]
  | case4 i out h0 h1 h =>
    have h' : input.data.toList.length ≤ i := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h']
    simp [bytesOf, encodeWith]

theorem encodePiece_eq (input : ByteArray) :
    (encodePiece input).data.toList = bytesOf (encodeWith standard input.data.toList) := by
  rw [encodePiece, encodeFrom_eq]
  rfl

theorem encodeWith_append : ∀ (l m : List UInt8), l.length % 3 = 0 →
    encodeWith standard (l ++ m) = encodeWith standard l ++ encodeWith standard m
  | [], m, _ => rfl
  | x :: y :: z :: l, m, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, encodeWith, encodeWith_append l m (by omega)]
  | [_], _, h | [_, _], _, h => by simp at h

/-- A piece of whole groups and the rest after it give the text of the two together. -/
theorem seam (l : List UInt8) (k : Nat) :
    encodeWith standard l =
      encodeWith standard (l.take (3 * k)) ++ encodeWith standard (l.drop (3 * k)) := by
  by_cases h : 3 * k ≤ l.length
  · rw [← encodeWith_append _ _ (by rw [List.length_take]; omega), List.take_append_drop]
  · rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [encodeWith]

theorem pieces_eq (input : ByteArray) (start : Nat) : ∀ out : ByteArray,
    ((pieces input start).foldl (fun out piece => out ++ piece.get) out).data.toList =
      out.data.toList ++ bytesOf (encodeWith standard (input.data.toList.drop start)) := by
  fun_induction pieces input start with
  | case1 start h ih =>
    intro out
    rw [List.foldl_cons, ih, seam (input.data.toList.drop start) groups]
    have hp : (input.extract start (start + 3 * groups)).data.toList =
        (input.data.toList.drop start).take (3 * groups) := by
      simp [ByteArray.data_extract, List.extract_eq_take_drop]
    show (out ++ encodePiece (input.extract start (start + 3 * groups))).data.toList ++ _ = _
    simp only [ByteArray.data_append, Array.toList_append, encodePiece_eq, hp, bytesOf,
      List.flatMap_append, List.append_assoc, List.drop_drop]
  | case2 start h =>
    intro out
    have h' : input.data.toList.length ≤ start := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h']
    simp [bytesOf, encodeWith]

theorem encode_eq : encode = Fvdep.Abi.V1_0_0.encoder (encodeWith standard) := by
  funext input
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [encode, pieces_eq]
  simp only [Fvdep.Abi.V1_0_0.encoder, toList_eq]
  rfl

theorem correct : CorrectByteEncoder encode := correctByteEncoder_iff.mpr encode_eq

end Steps.Proof.Encode.S7
