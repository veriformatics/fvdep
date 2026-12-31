import FvdepCore.Wasm.Build
import FvdepCore.Wasm.Number

/-! `fvdep-dev wasm numbers <Number.c>` (contract `docs/contracts/U27-numbers.md` C1): the runtime's
file `c/wasm/digits.c` from the C that Lake's build wrote for `FvdepCore.Wasm.Number`. What the
entries reach, picked by U21's slicer, functions alone, each definition verbatim but for the names.
-/

namespace FvdepDev.WasmNumbers

open FvdepCore.CLib (bytesOf)
open FvdepCore.Wasm FvdepCore.Wasm.CText FvdepCore.Wasm.Slice

/-- The functions over bytes that the rest of the runtime calls. -/
def digitEntries : List Lean.Name :=
  [``Number.of, ``Number.low, ``Number.compare, ``Number.add, ``Number.sub, ``Number.mul,
    ``Number.divide, ``Number.up, ``Number.down, ``Number.land, ``Number.lor, ``Number.xor,
    ``Number.log2, ``Number.trailing]

/-- Those over numbers, which use `Nat`'s operations. -/
def numberEntries : List Lean.Name :=
  [``Number.power, ``Number.gcd, ``Number.decimal, ``Number.iadd, ``Number.isub, ``Number.ineg,
    ``Number.imul, ``Number.itdiv, ``Number.itmod, ``Number.iediv, ``Number.iemod,
    ``Number.icompare, ``Number.ilow]

def entries : List Lean.Name := digitEntries ++ numberEntries

/-- N3: what the code over bytes may use of `lean.h` + of the runtime: machine words, byte arrays,
allocation, objects, a word as a small number. -/
def digitNames : List String :=
  ["lean_alloc_ctor", "lean_byte_array_copy_slice", "lean_byte_array_push", "lean_byte_array_uget",
      "lean_byte_array_uset", "lean_ctor_get", "lean_ctor_get_uint64", "lean_ctor_set",
      "lean_ctor_set_uint64", "lean_ctor_set_uint8", "lean_dec", "lean_dec_ref", "lean_inc",
      "lean_inc_ref", "lean_is_exclusive", "lean_mk_empty_byte_array", "lean_sarray_size",
      "lean_uint64_add", "lean_uint64_dec_eq", "lean_uint64_dec_lt", "lean_uint64_div",
      "lean_uint64_land", "lean_uint64_mod", "lean_uint64_mul", "lean_uint64_shift_left",
      "lean_uint64_shift_right", "lean_uint64_sub"] ++
    ["lean_uint64_to_uint8", "lean_uint64_to_usize", "lean_uint8_dec_eq", "lean_uint8_dec_lt",
      "lean_uint8_land", "lean_uint8_log2", "lean_uint8_lor", "lean_uint8_shift_right",
      "lean_uint8_sub", "lean_uint8_to_nat", "lean_uint8_to_uint64", "lean_uint8_xor",
      "lean_unsigned_to_nat", "lean_usize_add", "lean_usize_dec_eq", "lean_usize_dec_lt",
      "lean_usize_sub", "lean_usize_to_nat", "lean_usize_to_uint64"]

/-- N3: the code over numbers may use these too; never a power, a divisor or a shift of `Nat`: they
come back to it. -/
def numberNames : List String :=
  digitNames ++
    ["lean_nat_add", "lean_nat_dec_eq", "lean_nat_dec_lt", "lean_nat_div", "lean_nat_mod",
      "lean_nat_mul", "lean_nat_sub"]

/-- The one word of the emitter's that starts like a function + names a type. -/
def typeNames : List String := ["lean_object"]

def shown : String := "fv_num_"

/-- What Lean's compiler puts before a declaration's own name: the package, the namespace. -/
def stem : String := "lp_fvdeptool_FvdepCore_Wasm_Number_"

/-- C1's map, on each whole word: a name of the module → the file's. -/
def renamed (old new : Bytes) (text : Bytes) : Bytes :=
  let rec go : Bytes → Bytes → Bytes → Bytes
    | [], run, seen => (word run ++ seen).reverse
    | b :: t, run, seen =>
      if CText.word b then go t (b :: run) seen else go t [] (b :: (word run ++ seen))
  go text [] []
where
  /-- A run, its last byte first, + what it becomes, in the same order. -/
  word (run : Bytes) : Bytes :=
    let w := run.reverse
    if old.isPrefixOf w then (new ++ w.drop old.length).reverse else run

/-- What the entries of one level reach, or why the module cannot stand in the runtime. -/
def level (source : Source) (names : List String) (which : List Lean.Name) :
    Except String (List Def) := do
  let mut kept := []
  for n in which do
    let last := n.getString!
    let row : Row := ⟨last, last, bytesOf (stem ++ last), false, [source.path]⟩
    match program [source] row with
    | .error e =>
      throw s!"{last}: {repr e}"
    | .ok p =>
      if let some d := p.kept.find? fun d => d.item.kind != .function then
        throw s!"{last} reaches {nameText d.name}, which is no function"
      if let some u :=
          p.outside.find? fun u =>
            let u := nameText u
            (u.startsWith "lean_" || u.startsWith "l_" || u.startsWith "lp_") &&
              !(typeNames ++ names).contains u then
        throw s!"{last} uses {nameText u}"
      kept := kept ++ p.kept
  return firsts Def.name kept

/-- The whole file. -/
def text (file : ByteArray) : Except String Bytes := do
  let source ←
    match readSource ("Number.c", file) with
    | .ok s =>
      pure s
    | .error e =>
      throw (reprStr e)
  let digits ← level source digitNames digitEntries
  let numbers ← level source numberNames numberEntries
  let names := (digits ++ numbers).map Def.name
  let kept := source.defs.filter fun d => names.contains d.name
  let short (l : List Lean.Name) := " ".intercalate (l.map fun n => n.getString!)
  let head :=
    "/* The arithmetic on numbers past the small range: Lean's C of FvdepCore.Wasm.Number, " ++
      "proven\n   (contract docs/contracts/U27-numbers.md). Made by `fvdep-dev wasm numbers`, " ++
      "never edited.\n" ++
      s!"   Entries: {short digitEntries};\n   {short numberEntries}. */\n" ++
      "#pragma GCC diagnostic push\n#pragma GCC diagnostic ignored \"-Wunused-label\"\n" ++
      "#pragma push_macro(\"LEAN_EXPORT\")\n#undef LEAN_EXPORT\n#define LEAN_EXPORT static\n"
  let foot := "#pragma pop_macro(\"LEAN_EXPORT\")\n#pragma GCC diagnostic pop\n"
  return bytesOf head ++
      renamed (bytesOf stem) (bytesOf shown)
        (lined (kept.map headOf) ++ lined (kept.map Def.text)) ++
      bytesOf foot

def run (path : String) : IO UInt32 := do
  match text (← IO.FS.readBinFile path) with
  | .ok t =>
    (← IO.getStdout).write (packed t)
    return 0
  | .error why =>
    IO.eprintln why
    return 2

end FvdepDev.WasmNumbers
