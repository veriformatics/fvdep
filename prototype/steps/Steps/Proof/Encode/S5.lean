import Steps.Base64.Encode.S5
import Steps.Proof.Bytes

namespace Steps.Proof.Encode.S5

open Steps.Base64 Steps.Base64.Encode.S5
open Fvdep.Base64.Rfc4648.V1_0_0 (encodeWith standard)

theorem pad : String.utf8EncodeChar '=' = [61] := by decide

set_option maxRecDepth 8000 in
theorem read (i : UInt8) {n : Nat} (h : i.toNat = n) (hn : n < 64) :
    String.utf8EncodeChar (symbol n) = [letter i] := by
  have all : ∀ n : Fin 64, String.utf8EncodeChar (symbol n.val) = [letters.get! n.val] := by decide
  subst h
  exact all ⟨i.toNat, hn⟩

theorem three (x y z : UInt8) (l : List UInt8) :
    bytesOf (encodeWith standard (x :: y :: z :: l)) =
      letter (x / 4) :: letter (x % 4 * 16 + y / 16) :: letter (y % 16 * 4 + z / 64) ::
        letter (z % 64) ::
        bytesOf (encodeWith standard l) := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hz := z.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, ← symbol_eq]
  rw [read (x / 4) (by simp; omega) (by omega),
    read (x % 4 * 16 + y / 16) (by simp; omega) (by omega),
    read (y % 16 * 4 + z / 64) (by simp; omega) (by omega),
    read (z % 64) (by simp; omega) (by omega)]
  simp

theorem two (x y : UInt8) :
    bytesOf (encodeWith standard [x, y]) =
      [letter (x / 4), letter (x % 4 * 16 + y / 16), letter (y % 16 * 4), 61] := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, List.flatMap_nil, ← symbol_eq]
  rw [read (x / 4) (by simp; omega) (by omega),
    read (x % 4 * 16 + y / 16) (by simp; omega) (by omega),
    read (y % 16 * 4) (by simp; omega) (by omega), pad]
  simp

theorem one (x : UInt8) :
    bytesOf (encodeWith standard [x]) = [letter (x / 4), letter (x % 4 * 16), 61, 61] := by
  have hx := x.toNat_lt
  simp only [bytesOf, encodeWith, List.flatMap_cons, List.flatMap_nil, ← symbol_eq]
  rw [read (x / 4) (by simp; omega) (by omega), read (x % 4 * 16) (by simp; omega) (by omega), pad]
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

theorem encode_eq : encode = Fvdep.Abi.V1_0_0.encoder (encodeWith standard) := by
  funext input
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [encode, encodeFrom_eq]
  simp only [Fvdep.Abi.V1_0_0.encoder, toList_eq]
  rfl

theorem correct : CorrectByteEncoder encode := correctByteEncoder_iff.mpr encode_eq

end Steps.Proof.Encode.S5
