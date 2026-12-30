import FvdepProofs.Regexp.Escape.V2_0_0

/-! What the proofs of the steps of `regexp.escape` over byte arrays share. Such a program reads the
characters of the string from the byte array one after the other (`next_pair`, `next_one`), and it
is the contract's operation when it writes the bytes of the contract's result (`utf16le_of`). -/

namespace StepsProof.Regexp

open Fvdep.Abi.V1_1_0 (bytesOf stringOf utf16le)
open Fvdep.Regexp.Escape.V2_0_0
open FvdepProofs.Regexp.Escape.V2_0_0 (bytesOf_stringOf stringOf_odd marked plain_unit)

/-! ## Bytes and code units -/

/-- The bytes of a string, as a list. -/
def bytes (string : List UInt16) : List UInt8 := (bytesOf string).data.toList

theorem bytes_nil : bytes [] = [] := rfl

theorem bytes_append (s t : List UInt16) : bytes (s ++ t) = bytes s ++ bytes t := by
  simp [bytes, bytesOf]

theorem bytes_cons (unit : UInt16) (rest : List UInt16) :
    bytes (unit :: rest) = [(unit % 256).toUInt8, (unit / 256).toUInt8] ++ bytes rest := by
  simp [bytes, bytesOf]

/-- Two bytes, read as a code unit and written again. -/
theorem bytes_two (low high : UInt8) :
    bytes [low.toUInt16 + 256 * high.toUInt16] = [low, high] := bytesOf_stringOf [low, high] _ rfl

/-- The code units in a list of bytes. A last byte without a partner is left out. -/
def unitsOf : List UInt8 → List UInt16
  | low :: high :: rest => (low.toUInt16 + 256 * high.toUInt16) :: unitsOf rest
  | _ => []

theorem unitsOf_short {l : List UInt8} (h : l.length ≤ 1) : unitsOf l = [] := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp at h

theorem stringOf_even : ∀ l : List UInt8, l.length % 2 = 0 → stringOf l = some (unitsOf l)
  | [], _ => rfl
  | [_], h => by simp at h
  | low :: high :: rest, h => by
    have even : rest.length % 2 = 0 := by
      simp only [List.length_cons] at h
      omega
    rw [stringOf, stringOf_even rest even, Option.map_some, unitsOf]

/-- A program is the contract's operation on byte arrays when it refuses an odd number of bytes and
writes the bytes of the contract's result for an even number. -/
theorem utf16le_of {f : ByteArray → Option ByteArray}
    (odd : ∀ input : ByteArray, input.size % 2 = 1 → f input = none)
    (even :
      ∀ input : ByteArray,
        input.size % 2 = 0 →
          ∃ out,
            f input = some out ∧ out.data.toList = bytes (escape (unitsOf input.data.toList))) :
    f = utf16le escape := by
  funext input
  rcases Nat.mod_two_eq_zero_or_one input.size with h | h
  · obtain ⟨out, given, right⟩ := even input h
    rw [given, utf16le, stringOf_even input.data.toList h, Option.map_some, Option.some.injEq]
    exact ByteArray.ext (Array.toList_inj.mp right)
  · rw [odd input h, utf16le, (stringOf_odd input.data.toList).mpr h, Option.map_none]

/-! ## One character after the other -/

/-- The characters of a string, each one as `written` says. -/
def others (string : List UInt16) : List UInt16 := (characters string).flatMap written

theorem others_nil : others [] = [] := rfl

theorem others_pair {a b : UInt16} (rest : List UInt16)
    (pair : (isLeading a && isTrailing b) = true) :
    others (a :: b :: rest) = a :: b :: others rest := by
  rw [others, characters, ite_eq_left pair, List.flatMap_cons]
  rfl

theorem others_one {a : UInt16} {rest : List UInt16}
    (one : ∀ b tail, rest = b :: tail → (isLeading a && isTrailing b) = false) :
    others (a :: rest) = written [a] ++ others rest := by
  cases rest with
  | nil => rfl
  | cons b tail =>
    rw [others, characters, one b tail rfl]
    rfl

theorem escape_letter {first : UInt16} (rest : List UInt16)
    (letter : isAsciiLetterOrDigit first = true) :
    escape (first :: rest) = code first ++ others rest := by
  rw [escape, ite_eq_left letter]
  rfl

theorem escape_other :
    ∀ {string : List UInt16},
      (∀ first rest, string = first :: rest → isAsciiLetterOrDigit first = false) →
        escape string = others string
  | [], _ => rfl
  | first :: rest, h => by
    rw [escape, h first rest rfl]
    rfl

/-! ## The characters of a byte array -/

/-- The code unit at place `i`, as the programs read it. -/
def unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=
  input[i].toUInt16 + 256 * input[i + 1].toUInt16

/-- A trailing surrogate stands at place `i`, as the programs find it. -/
def trailingAt (input : ByteArray) (i : Nat) : Bool :=
  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false

/-- The bytes that the characters from place `i` on become. -/
def rest (input : ByteArray) (i : Nat) : List UInt8 :=
  bytes (others (unitsOf (input.data.toList.drop i)))

/-- `n` bytes from place `i` on. -/
def slice (input : ByteArray) (i n : Nat) : List UInt8 := (input.data.toList.drop i).take n

theorem slice_add (input : ByteArray) (i m n : Nat) :
    slice input i m ++ slice input (i + m) n = slice input i (m + n) := by
  rw [slice, slice, slice, List.take_add, List.drop_drop]

/-- One more slice after the bytes from place `start` to place `i`. -/
theorem slice_more (input : ByteArray) {start i : Nat} (h : start ≤ i) (n : Nat) :
    slice input start (i + n - start) = slice input start (i - start) ++ slice input i n := by
  have more := slice_add input start (i - start) n
  rw [Nat.add_sub_cancel' h] at more
  rw [more]
  congr 1
  omega

theorem slice_zero (input : ByteArray) (i : Nat) : slice input i 0 = [] := List.take_zero

theorem extract_eq (input : ByteArray) (i n : Nat) :
    (input.extract i (i + n)).data.toList = slice input i n := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, slice]

theorem drop_two (input : ByteArray) (i : Nat) (h : i + 1 < input.size) :
    input.data.toList.drop i = input[i] :: input[i + 1] :: input.data.toList.drop (i + 2) := by
  have h' : i + 1 < input.data.toList.length := h
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) h']
  rfl

theorem units_next (input : ByteArray) (i : Nat) (h : i + 1 < input.size) :
    unitsOf (input.data.toList.drop i) =
      unitAt input i h :: unitsOf (input.data.toList.drop (i + 2)) := by
  rw [drop_two input i h, unitsOf, unitAt]

theorem units_end {input : ByteArray} {i : Nat} (h : ¬i + 1 < input.size) :
    unitsOf (input.data.toList.drop i) = [] :=
  unitsOf_short
    (by
      have : input.data.toList.length = input.size := rfl
      rw [List.length_drop]
      omega)

theorem rest_end {input : ByteArray} {i : Nat} (h : ¬i + 1 < input.size) : rest input i = [] := by
  rw [rest, units_end h]
  rfl

/-- The bytes of the code unit at place `i` are the two bytes there. -/
theorem bytes_unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) :
    bytes [unitAt input i h] = slice input i 2 := by
  rw [unitAt, bytes_two, slice, drop_two input i h]
  rfl

/-- Two surrogates that are one character stay as they are. -/
theorem next_pair {input : ByteArray} {i : Nat} (h : i + 1 < input.size)
    (pair : (isLeading (unitAt input i h) && trailingAt input (i + 2)) = true) :
    rest input i = slice input i 4 ++ rest input (i + 4) := by
  rw [Bool.and_eq_true, trailingAt] at pair
  obtain ⟨leading, trailing⟩ := pair
  split at trailing
  · rename_i h'
    rw [rest, units_next input i h, units_next input (i + 2) h',
      others_pair _
        (by
          rw [leading, trailing]; rfl),
      ← slice_add input i 2 2, ← bytes_unitAt input i h, ← bytes_unitAt input (i + 2) h', rest, ←
      bytes_append, ← bytes_append]
    rfl
  · cases trailing

/-- Every other character is one code unit, and it becomes what `written` says. -/
theorem next_one {input : ByteArray} {i : Nat} (h : i + 1 < input.size)
    (one : (isLeading (unitAt input i h) && trailingAt input (i + 2)) = false) :
    rest input i = bytes (written [unitAt input i h]) ++ rest input (i + 2) := by
  have other :
    ∀ b tail,
      unitsOf (input.data.toList.drop (i + 2)) = b :: tail →
        (isLeading (unitAt input i h) && isTrailing b) = false := by
    intro b tail same
    by_cases h' : i + 2 + 1 < input.size
    · rw [units_next input (i + 2) h', List.cons.injEq] at same
      rw [trailingAt] at one
      simpa only [h', ↓reduceDIte, same.1] using one
    · rw [units_end h'] at same
      cases same
  rw [rest, units_next input i h, others_one other, bytes_append, rest]

/-- A string that starts with an ASCII letter or an ASCII digit. -/
theorem start_letter {input : ByteArray} (h : 0 + 1 < input.size)
    (letter : isAsciiLetterOrDigit (unitAt input 0 h) = true) :
    bytes (escape (unitsOf input.data.toList)) =
      bytes (code (unitAt input 0 h)) ++ rest input 2 := by
  have units := units_next input 0 h
  rw [List.drop_zero] at units
  rw [units, escape_letter _ letter, bytes_append]
  rfl

/-- Any other string. -/
theorem start_other {input : ByteArray}
    (other : ∀ h : 0 + 1 < input.size, isAsciiLetterOrDigit (unitAt input 0 h) = false) :
    bytes (escape (unitsOf input.data.toList)) = rest input 0 := by
  rw [rest, List.drop_zero, escape_other]
  intro first tail same
  by_cases h : 0 + 1 < input.size
  · have units := units_next input 0 h
    rw [List.drop_zero, same, List.cons.injEq] at units
    rw [units.1]
    exact other h
  · have units := units_end h
    rw [List.drop_zero, same] at units
    cases units

/-! ## The rules for one code unit -/

theorem ascii_leading {unit : UInt16} (small : unit.toNat < 128) : isLeading unit = false := by
  rw [isLeading, Bool.and_eq_false_iff]
  left
  rw [decide_eq_false_iff_not, UInt16.le_iff_toNat_le]
  simp
  omega

theorem not_small {unit : UInt16} (large : ¬unit.toNat < 128) : ¬unit < 128 := fun small =>
  large (UInt16.lt_iff_toNat_lt.mp small)

theorem letter_ascii {unit : UInt16} (letter : isAsciiLetterOrDigit unit = true) :
    unit.toNat < 128 := by
  simp only [isAsciiLetterOrDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt16.le_iff_toNat_le] at letter
  simp at letter
  omega

/-- The white space and the line ends that are not ASCII characters, as the programs find them. -/
def isWideSpace (unit : UInt16) : Bool :=
  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||
    unit == 0x2029 ||
    unit == 0x202F ||
    unit == 0x205F ||
    unit == 0x3000 ||
    unit == 0xFEFF

set_option maxRecDepth 20000 in
theorem syntaxSigns_eq :
    syntaxSigns = [94, 36, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124, 47] := by decide

set_option maxRecDepth 20000 in
theorem otherSigns_eq :
    otherSigns = [44, 45, 61, 60, 62, 35, 38, 33, 37, 58, 59, 64, 126, 39, 96, 34] := by decide

theorem signs_ascii {unit : UInt16}
    (m : unit ∈ syntaxSigns ++ controls.map Prod.fst ++ otherSigns) : unit < 128 := by
  have all :
    (syntaxSigns ++ controls.map Prod.fst ++ otherSigns).all (fun unit => unit < 128) = true := by
    rw [syntaxSigns_eq, otherSigns_eq]
    decide
  exact of_decide_eq_true (List.all_eq_true.mp all unit m)

theorem spaces_wide {unit : UInt16} (m : unit ∈ spaces) : unit < 128 ∨ isWideSpace unit = true := by
  have all : spaces.all (fun unit => unit < 128 || isWideSpace unit) = true := by decide
  simpa using List.all_eq_true.mp all unit m

theorem wide_spaces {unit : UInt16} (h : isWideSpace unit = true) : unit ∈ spaces := by
  have inside : 0x2000 ≤ unit → unit ≤ 0x200A → unit ∈ spaces := by
    intro low high
    have all : ∀ n : Fin 11, (0x2000 + n.val).toUInt16 ∈ spaces := by decide
    rw [UInt16.le_iff_toNat_le] at low high
    have small : unit.toNat - 0x2000 < 11 := by
      simp at low high
      omega
    have := all ⟨unit.toNat - 0x2000, small⟩
    have same : (0x2000 + (unit.toNat - 0x2000)).toUInt16 = unit := by
      apply UInt16.toNat_inj.mp
      have := unit.toNat_lt
      simp at low high ⊢
      omega
    rwa [same] at this
  simp only [isWideSpace, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((((((rfl | rfl) | ⟨low, high⟩) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  case inl.inl.inl.inl.inl.inl.inr => exact inside low high
  all_goals decide

theorem not_sign {unit : UInt16} (large : ¬unit < 128) :
    syntaxSigns.contains unit = false ∧
      controls.lookup unit = none ∧ otherSigns.contains unit = false := by
  have out : unit ∉ syntaxSigns ++ controls.map Prod.fst ++ otherSigns := fun m =>
    large (signs_ascii m)
  simp only [List.mem_append, not_or] at out
  obtain ⟨⟨h1, h2⟩, h3⟩ := out
  refine ⟨by simpa using h1, ?_, by simpa using h3⟩
  simp only [controls, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at h2
  simp [controls, List.lookup, h2, beq_eq_false_iff_ne.mpr]

/-- Of the code units from 128 on, white space, line ends and lone surrogates become their code. -/
theorem written_code {unit : UInt16} (large : ¬unit < 128)
    (coded : (isWideSpace unit || isSurrogate unit) = true) : written [unit] = code unit := by
  obtain ⟨h1, h2, h3⟩ := not_sign large
  have found : (spaces.contains unit || isSurrogate unit) = true := by
    rw [Bool.or_eq_true] at coded ⊢
    exact coded.imp_left fun h => by simpa using wide_spaces h
  simp only [written, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Bool.false_or, found]

/-- All others from 128 on stay as they are. -/
theorem written_same {unit : UInt16} (large : ¬unit < 128)
    (plain : (isWideSpace unit || isSurrogate unit) = false) : written [unit] = [unit] := by
  obtain ⟨h1, h2, h3⟩ := not_sign large
  rw [Bool.or_eq_false_iff] at plain
  have away : spaces.contains unit = false := by
    rw [List.contains_eq_mem, decide_eq_false_iff_not]
    intro m
    rcases spaces_wide m with h | h
    · exact large h
    · rw [plain.1] at h
      cases h
  simp only [written, h1, h2, h3, away, plain.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-! ## What the programs share -/

/-- Add a code unit to `out`, as the programs do it. -/
def push (out : ByteArray) (unit : UInt16) : ByteArray :=
  let out := out.push (unit % 256).toUInt8
  out.push (unit / 256).toUInt8

theorem pushes_eq (units : List UInt16) (out : ByteArray) :
    (units.foldl push out).data.toList = out.data.toList ++ bytes units := by
  induction units generalizing out with
  | nil => rw [List.foldl_nil, bytes_nil, List.append_nil]
  | cons unit units ih =>
    rw [List.foldl_cons, ih, bytes_cons]
    simp [push, ByteArray.data_push]

theorem empty_eq : ByteArray.empty.data.toList = [] := rfl

theorem reserved_eq (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl

/-- A table with an entry for each ASCII character: the entry of a code unit below 128. -/
theorem table_eq (f : UInt16 → ByteArray) {unit : UInt16} (small : unit.toNat < 128) :
    (Vector.ofFn fun n : Fin 128 => f n.val.toUInt16)[unit.toNat] = f unit := by
  rw [Vector.getElem_ofFn]
  exact congrArg f (UInt16.ofNat_toNat (x := unit))

/-- A byte read, without a range check, from a table that a function made. -/
theorem read_ofFn {size : Nat} (f : Fin size → UInt8) {n : Nat}
    (h : n < (ByteArray.mk (Array.ofFn f)).size) (h' : n < size) :
    (ByteArray.mk (Array.ofFn f))[n]'h = f ⟨n, h'⟩ := Array.getElem_ofFn h

theorem append_eq (a b : ByteArray) : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

end StepsProof.Regexp
