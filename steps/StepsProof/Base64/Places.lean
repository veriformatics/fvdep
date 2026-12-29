import StepsProof.Base64.Bytes

/-! What the proofs of the steps with pieces share. Such a program reads the input in pieces of
whole groups. The texts of the pieces, one after the other, are the text of all whole groups. -/

namespace StepsProof.Base64

open Fvdep.Abi.V1_0_0 (encoder)
open Fvdep.Base64.Rfc4648.V1_1_0

/-! ## Slices -/

/-- `n` elements from place `i` on. -/
def slice {α : Type} (l : List α) (i n : Nat) : List α := (l.drop i).take n

/-- A part of an array, as a list. -/
theorem extract_eq (b : ByteArray) (i n : Nat) :
    (b.extract i (i + n)).data.toList = slice b.data.toList i n := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, slice]

theorem slice_length_le {α : Type} (l : List α) (i n : Nat) : (slice l i n).length ≤ n := by
  rw [slice, List.length_take]
  exact Nat.min_le_left _ _

/-- The next three elements of a list. -/
theorem drop_three {α : Type} {l : List α} {i : Nat} (h : i + 3 ≤ l.length) :
    l.drop i = l[i] :: l[i + 1] :: l[i + 2] :: l.drop (i + 3) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
    List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega)]

/-! ## Whole groups of three -/

/-- The whole groups of three at the start of a list. -/
def triples {α : Type} (l : List α) : List α := l.take (l.length / 3 * 3)

theorem triples_short {α : Type} {l : List α} (h : l.length < 3) : triples l = [] := by
  rw [triples, Nat.div_eq_of_lt h, Nat.zero_mul, List.take_zero]

theorem triples_next {α : Type} (x y z : α) (l : List α) :
    triples (x :: y :: z :: l) = x :: y :: z :: triples l := by
  have e : (x :: y :: z :: l).length / 3 * 3 = l.length / 3 * 3 + 1 + 1 + 1 := by
    simp only [List.length_cons]
    omega
  rw [triples, e, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, triples]

theorem triples_length {α : Type} (l : List α) : (triples l).length % 3 = 0 := by
  rw [triples, List.length_take, Nat.min_eq_left (Nat.div_mul_le_self _ _), Nat.mul_mod_left]

theorem triples_append {α : Type} {l : List α} (h : l.length % 3 = 0) (m : List α) :
    triples (l ++ m) = triples l ++ triples m := by
  have e : (l ++ m).length / 3 * 3 = l.length + m.length / 3 * 3 := by
    rw [List.length_append]
    omega
  have e' : l.length / 3 * 3 = l.length := by omega
  rw [triples, e, List.take_length_add_append, triples, e', List.take_length, triples]

/-- One more piece after the first `m` elements. -/
theorem triples_add {α : Type} (l : List α) {m : Nat} (hm : m % 3 = 0) (n : Nat) :
    triples (l.take (m + n)) = triples (l.take m) ++ triples (slice l m n) := by
  by_cases h : m ≤ l.length
  · rw [List.take_add, triples_append (by rw [List.length_take, Nat.min_eq_left h, hm]), slice]
  · have h' : l.length ≤ m := Nat.le_of_not_le h
    rw [slice, List.drop_eq_nil_of_le h', List.take_nil, triples_short (l := []) (by simp),
      List.append_nil, List.take_of_length_le h', List.take_of_length_le (by omega)]

/-! ## Writes -/

theorem take_set_succ {α : Type} {l : List α} {j : Nat} (h : j < l.length) (x : α) :
    (l.set j x).take (j + 1) = l.take j ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.take_set_of_le (Nat.le_refl j),
    List.getElem_set_self]

/-- Three writes, one place after the other. -/
theorem take_set_three {α : Type} {l : List α} {j : Nat} (h : j + 3 ≤ l.length) (x y z : α) :
    (((l.set j x).set (j + 1) y).set (j + 2) z).take (j + 3) = l.take j ++ [x, y, z] := by
  rw [take_set_succ
      (by
        simp only [List.length_set]; omega),
    take_set_succ
      (by
        simp only [List.length_set]; omega),
    take_set_succ (by omega)]
  simp

/-- Four writes, one place after the other. -/
theorem take_set_four {α : Type} {l : List α} {j : Nat} (h : j + 4 ≤ l.length) (w x y z : α) :
    ((((l.set j w).set (j + 1) x).set (j + 2) y).set (j + 3) z).take (j + 4) =
      l.take j ++ [w, x, y, z] := by
  rw [take_set_succ
      (by
        simp only [List.length_set]; omega),
    take_set_three (by omega)]
  simp

/-- A write into an array, as a list. -/
theorem set_eq (b : ByteArray) (i : Nat) (x : UInt8) (h : i < b.size) :
    (b.set i x h).data.toList = b.data.toList.set i x := Array.toList_set _ _ _ h

/-- The size of an array after a copy of the first `len` bytes of `src` to its end. -/
theorem copy_size {src dest : ByteArray} {size len : Nat} (hd : dest.size = size)
    (h : len ≤ src.size) : (src.copySlice 0 dest size len).size = size + len := by
  subst hd
  have hs : src.data.size = src.size := rfl
  have hd : dest.data.size = dest.size := rfl
  simp only [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_extract, hs, hd,
    Nat.zero_add, Nat.sub_zero, Nat.min_self, Nat.min_eq_left h, Nat.sub_self_add, Nat.add_zero]

/-! ## The encoders with pieces -/

/-- The texts of the first `n` pieces, one after the other. -/
theorem pieces_eq {a : Vector Char 64} {input : ByteArray} {step : ByteArray → Nat → ByteArray}
    (h :
      ∀ out k,
        (step out k).data.toList =
          out.data.toList ++
            bytesOf (encodeWith a (triples (slice input.data.toList (49152 * k) 49152))))
    (out : ByteArray) :
    ∀ n : Nat,
      ((List.range n).foldl step out).data.toList =
        out.data.toList ++ bytesOf (encodeWith a (triples (input.data.toList.take (49152 * n))))
  | 0 => by
    rw [Nat.mul_zero, List.take_zero, triples_short (by decide), bytes_nil, List.append_nil]
    rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h, pieces_eq h out n,
      Nat.mul_succ, triples_add _ (by omega), encodeWith_append a _ _ (triples_length _),
      bytesOf_append, List.append_assoc]

/-- What the steps write for the last one or two bytes, from the number of a group. -/
def lastNumber (a : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 1 < input.size then
    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256
    (((out.push (letter a (n / 262144))).push (letter a (n / 4096))).push (letter a (n / 64))).push
      61
  else
    if h : i < input.size then
      let n := input[i].toNat * 65536
      (((out.push (letter a (n / 262144))).push (letter a (n / 4096))).push 61).push 61
    else out

theorem lastNumber_eq {a : Vector Char 64} (ascii : Ascii a) (input : ByteArray) {i : Nat}
    (h : input.size ≤ i + 2) (out : ByteArray) :
    (lastNumber a input i out).data.toList =
      out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop i)) := by
  have hl : input.data.toList.length = input.size := rfl
  rw [lastNumber]
  split
  · rename_i h1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_nil_of_le (by omega), encodeWith_two]
    simp [bytesOf_symbol ascii, bytesOf_pad, ByteArray.data_push, ByteArray.getElem_eq_getElem_data,
      bytesOf_nil]
  · split
    · rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega), encodeWith_one]
      simp [bytesOf_symbol ascii, bytesOf_pad, ByteArray.data_push,
        ByteArray.getElem_eq_getElem_data, bytesOf_nil]
    · rw [List.drop_eq_nil_of_le (by omega), bytes_nil, List.append_nil]

/-- What the steps write for the last one or two bytes, from the bytes alone. -/
def lastText (letter : UInt8 → UInt8) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 1 < input.size then
    let a := input[i]
    let b := input[i + 1]
    (((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push (letter (b * 4))).push 61
  else
    if h : i < input.size then
      let a := input[i]
      (((out.push (letter (a / 4))).push (letter (a * 16))).push 61).push 61
    else out

theorem lastText_eq {a : Vector Char 64} (ascii : Ascii a) {f : UInt8 → UInt8}
    (hf : ∀ n, f n = letter a n.toNat) (input : ByteArray) {i : Nat} (h : input.size ≤ i + 2)
    (out : ByteArray) :
    (lastText f input i out).data.toList =
      out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop i)) := by
  have hl : input.data.toList.length = input.size := rfl
  rw [lastText]
  split
  · rename_i h1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
      List.drop_eq_nil_of_le (by omega), bytes_two ascii]
    simp [hf, ByteArray.data_push, ByteArray.getElem_eq_getElem_data]
  · split
    · rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega), bytes_one ascii]
      simp [hf, ByteArray.data_push, ByteArray.getElem_eq_getElem_data]
    · rw [List.drop_eq_nil_of_le (by omega), bytes_nil, List.append_nil]

/-- All pieces, and after them the last one or two bytes: this is the contract's text. -/
theorem encoder_pieces {a : Vector Char 64} {input : ByteArray} {last : ByteArray → ByteArray}
    (hl :
      ∀ out,
        (last out).data.toList =
          out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop (input.size / 3 * 3))))
    {step : ByteArray → Nat → ByteArray}
    (h :
      ∀ out k,
        (step out k).data.toList =
          out.data.toList ++
            bytesOf (encodeWith a (triples (slice input.data.toList (49152 * k) 49152))))
    {out : ByteArray} (empty : out.data.toList = []) :
    last ((List.range (input.size / 49152 + 1)).foldl step out) = encoder (encodeWith a) input := by
  have length : input.data.toList.length = input.size := rfl
  apply encoder_at
  rw [hl, pieces_eq h, empty, List.nil_append, List.take_of_length_le (by omega), ← bytesOf_append,
    ← encodeWith_append a _ _ (triples_length _), triples, length, List.take_append_drop]

/-- The last piece after the tasks of the others: the same as all pieces in their order. -/
theorem tasks_append (f : Nat → ByteArray) (out : ByteArray) (n : Nat) :
    (((List.range n).map fun k => Task.spawn fun _ => f k).foldl (fun out task => out ++ task.get)
          out) ++
        f n =
      (List.range (n + 1)).foldl (fun out k => out ++ f k) out := by
  rw [List.foldl_map, List.range_succ, List.foldl_append]
  rfl

end StepsProof.Base64
