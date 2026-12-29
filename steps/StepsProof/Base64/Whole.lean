import StepsProof.Base64.Numbers
import StepsProof.Base64.Places

/-! What the proofs of the decoders with pieces share. Such a program reads the whole groups first,
in pieces, and then the last one, because only the last group can have `=`. -/

namespace StepsProof.Base64

open Fvdep.Abi.V1_0_0 (decoder)
open Fvdep.Base64.Rfc4648.V1_1_0

/-! ## Whole groups of four -/

theorem wholes_short (a : Vector Char 64) :
    ∀ text : List Char, text.length < 4 → wholes a text = some []
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, h => by
    simp only [List.length_cons] at h
    omega

/-- The next group. -/
theorem wholes_next (a : Vector Char 64) {l : List UInt8} {i : Nat} (h : i + 4 ≤ l.length) :
    wholes a ((l.drop i).map chr) =
      if place a l[i] ||| place a l[i + 1] ||| place a l[i + 2] ||| place a l[i + 3] < 64 then
        (wholes a ((l.drop (i + 4)).map chr)).map
          (three (place a l[i]) (place a l[i + 1]) (place a l[i + 2]) (place a l[i + 3]) ++ ·)
      else none := by
  rw [drop_four h]
  simp only [List.map_cons, wholes, group_bytes]
  split
  · cases wholes a ((l.drop (i + 4)).map chr) <;>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_some,
        Option.map_none]
  · rfl

/-! ## The pieces -/

/-- A piece of the first `size` bytes, as a list. -/
theorem piece_eq (text : ByteArray) (size i n : Nat) :
    (text.extract i (min (i + n) size)).data.toList = slice (text.data.toList.take size) i n := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, slice,
    List.drop_take, List.take_take]
  congr 1
  omega

/-- The bytes of the first `n` pieces, one after the other. -/
theorem wholes_pieces {a : Vector Char 64} {l : List UInt8} (hl : l.length % 4 = 0)
    {step : ByteArray → Nat → Option ByteArray}
    (h :
      ∀ out k,
        (step out k).map (·.data.toList) =
          (wholes a ((slice l (65536 * k) 65536).map chr)).map (out.data.toList ++ ·))
    (out : ByteArray) :
    ∀ n : Nat,
      ((List.range n).foldlM step out).map (·.data.toList) =
        (wholes a ((l.take (65536 * n)).map chr)).map (out.data.toList ++ ·)
  | 0 => by
    rw [Nat.mul_zero, List.take_zero, List.map_nil, wholes_short a [] (by simp), Option.map_some,
      List.append_nil]
    rfl
  | n + 1 => by
    have before := wholes_pieces hl h out n
    rw [List.range_succ, List.foldlM_append, Nat.mul_succ, List.take_add, List.map_append,
      wholes_append a _ _
        (by
          rw [List.length_map, List.length_take]; omega)]
    cases first : (List.range n).foldlM step out with
    | none =>
      rw [first] at before
      have none := Option.map_eq_none_iff.mp before.symm
      rw [none]
      rfl
    | some so =>
      rw [first] at before
      obtain ⟨bytes, e, e'⟩ := Option.map_eq_some_iff.mp before.symm
      have e' : so.data.toList = out.data.toList ++ bytes := e'.symm
      have next := h so n
      rw [slice, e'] at next
      simp only [e, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
        Option.pure_def, Option.bind_fun_some]
      rw [next]
      cases wholes a (((l.drop (65536 * n)).take 65536).map chr) <;>
        simp only [Option.bind_some, Option.bind_none, Option.map_some, Option.map_none,
          List.append_assoc]

/-- All pieces of the whole groups. -/
theorem all_pieces {a : Vector Char 64} {text : ByteArray} {groups : Nat}
    (hs : 4 * groups + 4 = text.size) {step : ByteArray → Nat → Option ByteArray}
    (h :
      ∀ out k,
        (step out k).map (·.data.toList) =
          (wholes a ((slice (text.data.toList.take (4 * groups)) (65536 * k) 65536).map chr)).map
            (out.data.toList ++ ·))
    {out : ByteArray} (empty : out.data.toList = []) :
    ((List.range (groups / 16384 + 1)).foldlM step out).map (·.data.toList) =
      wholes a ((text.data.toList.take (4 * groups)).map chr) := by
  have length : (text.data.toList.take (4 * groups)).length = 4 * groups := by
    rw [List.length_take]
    show min _ text.size = _
    omega
  rw [wholes_pieces (by omega) h, empty, List.take_of_length_le (i := 65536 * _) (by omega)]
  simp only [List.nil_append, Option.map_id']

/-- A step that adds the bytes of a piece. -/
theorem add_piece (out : ByteArray) (piece : Option ByteArray) :
    (do
            some (out ++ (← piece)) : Option ByteArray).map
        (·.data.toList) =
      (piece.map (·.data.toList)).map (out.data.toList ++ ·) := by
  cases piece <;> simp

/-- The pieces of the tasks, one after the other, and then the last piece: these are all pieces. -/
theorem tasks_eq (decode : Nat → Option ByteArray) (count : Nat) (out : ByteArray)
    (last : ByteArray → Option ByteArray) :
    (((List.range count).map fun k => Task.spawn fun _ => decode k).foldlM
          (fun out task => do
            some (out ++ (← task.get)))
          out >>=
        fun out => do
        last (out ++ (← decode count))) =
      ((List.range (count + 1)).foldlM
          (fun out k => do
            some (out ++ (← decode k)))
          out >>=
        last) := by
  rw [List.foldlM_map, List.range_succ, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_assoc,
    Option.bind_some, Option.pure_def]
  rfl

/-! ## The last group -/

theorem decodeWith_odd {a : Vector Char 64} (good : Good a) :
    ∀ text : List Char, text.length % 4 ≠ 0 → decodeWith a text = none
  | c0 :: c1 :: c2 :: c3 :: rest, h => by
    simp only [List.length_cons] at h
    rw [decodeWith_four good, decodeWith_odd good rest (by omega)]
    cases group a c0 c1 c2 c3 rest.isEmpty <;> rfl
  | [], h => absurd rfl h
  | [_], _ | [_, _], _ | [_, _, _], _ => decodeWith_short good _ (by simp) (by simp)

/-- An empty text gives no bytes. -/
theorem empty_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) {text : ByteArray}
    (h : text.size = 0) : some ByteArray.empty = decoder (decodeWith a) text := by
  apply decoder_at good ascii
  have none : text.data.toList = [] := List.eq_nil_of_length_eq_zero h
  rw [none, List.map_nil, decodeWith_nil]
  rfl

/-- A program refuses a text that does not end with a whole group. -/
theorem odd_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) {text : ByteArray}
    (some : ¬text.size = 0) (h : ¬4 * (text.size / 4 - 1) + 4 = text.size) :
    none = decoder (decodeWith a) text := by
  apply decoder_at good ascii
  have length : (text.data.toList.map chr).length = text.size := List.length_map ..
  rw [decodeWith_odd good _ (by omega)]
  rfl

/-- The whole groups first, and then the last one. -/
theorem whole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) {text : ByteArray}
    {groups : Nat} (h : 4 * groups + 4 = text.size) {first : Option ByteArray}
    (hf : first.map (·.data.toList) = wholes a ((text.data.toList.take (4 * groups)).map chr))
    {last : ByteArray → Option ByteArray}
    (hl :
      ∀ out,
        (last out).map (·.data.toList) =
          (decodeWith a
                [chr text[4 * groups], chr text[4 * groups + 1], chr text[4 * groups + 2],
                  chr text[4 * groups + 3]]).map
            (out.data.toList ++ ·)) :
    (first >>= last) = decoder (decodeWith a) text := by
  apply decoder_at good ascii
  have length : text.data.toList.length = text.size := rfl
  have split :
    text.data.toList.map chr =
      (text.data.toList.take (4 * groups)).map chr ++
        [chr text[4 * groups], chr text[4 * groups + 1], chr text[4 * groups + 2],
          chr text[4 * groups + 3]] := by
    conv =>
      lhs; rw [← List.take_append_drop (4 * groups) text.data.toList]
    rw [List.map_append, drop_four (i := 4 * groups) (by omega),
      List.drop_eq_nil_of_le (i := 4 * groups + 4) (by omega)]
    rfl
  rw [split,
    decodeWith_append good _ _
      (by
        rw [List.length_map, List.length_take]; omega)
      (by simp),
    ← hf]
  cases first with
  | none => rfl
  | some out =>
    simp only [Option.bind_eq_bind, Option.bind_some, hl out, Option.map_some]
    cases
        decodeWith a
          [chr text[4 * groups], chr text[4 * groups + 1], chr text[4 * groups + 2],
            chr text[4 * groups + 3]] <;>
      rfl

end StepsProof.Base64
