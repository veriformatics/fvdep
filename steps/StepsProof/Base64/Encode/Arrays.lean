import Fvdep.Base64.Encode.V1_1_0
import Fvdep.Base64.EncodeUrl.V1_1_0
import Steps.Base64.Encode.Arrays
import StepsProof.Base64.Bytes

namespace StepsProof.Base64.Encode.Arrays

open Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)
open Steps.Base64.Encode.Arrays (encodeFrom)

theorem letter_eq (a : Vector Char 64) (n : Nat) :
    Steps.Base64.Encode.Arrays.letter a n = letter a n := rfl

/-- The loop writes the text of the bytes from place `i` on after `out`. -/
theorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (input : ByteArray) (i : Nat)
    (out : ByteArray) :
    (encodeFrom a input i out).data.toList =
      out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop i)) := by
  fun_induction encodeFrom a input i out with
  | case1 i out h n out1 out2 out3 out4
    ih =>
    have h' : i + 2 < input.data.toList.length := h
    rw [ih, List.drop_eq_getElem_cons (i := i) (by omega),
      List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega), encodeWith_three]
    simp [bytesOf_symbol ascii, letter_eq, ByteArray.data_push, n, out1, out2, out3, out4,
      ByteArray.getElem_eq_getElem_data]
  | case2 i out h0 h n out1 out2
    out3 =>
    have h' : i + 1 < input.data.toList.length := h
    have h1 : input.data.toList.length ≤ i + 1 + 1 := Nat.le_of_not_lt h0
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_nil_of_le h1, encodeWith_two]
    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,
      ByteArray.getElem_eq_getElem_data, bytesOf_nil]
  | case3 i out h0 h1 h n out1 out2
    out3 =>
    have h' : i < input.data.toList.length := h
    have h2 : input.data.toList.length ≤ i + 1 := Nat.le_of_not_lt h1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le h2, encodeWith_one]
    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,
      ByteArray.getElem_eq_getElem_data, bytesOf_nil]
  | case4 i out h0 h1
    h =>
    have h' : input.data.toList.length ≤ i := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h', bytes_nil, List.append_nil]

theorem encode :
    Steps.Base64.Encode.Arrays.encode =
      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode :=
  encoder_of fun input => encodeFrom_eq standard_ascii input 0 ByteArray.empty

theorem encodeUrl :
    Steps.Base64.Encode.Arrays.encodeUrl =
      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=
  encoder_of fun input => encodeFrom_eq url_ascii input 0 ByteArray.empty

end StepsProof.Base64.Encode.Arrays
