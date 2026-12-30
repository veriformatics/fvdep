import FvdepCore.CLib
import Std.Data.HashSet

/-! Reading the C that Lean's emitter writes (contract `docs/contracts/U21-wasm.md` S1, S2, S4): a
file's top-level items, the constants that a module's initializer sets, the names a text uses. The
emitter's text is regular: a fixed set of words stands before an item's name, a value has one of
three shapes, code outside string literals holds a small alphabet, no comment, character literal or
directive among it, so counting braces reads its blocks; any other form = a refusal. Text = bytes,
one file at a time. -/

namespace FvdepCore.Wasm.CText

open FvdepCore.CLib (bytesOf)

abbrev Bytes := List UInt8

/-- A byte of a C name or number. -/
def word (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

/-- A byte of what an item starts with, up to its first `(`, `=` or `;`: words, spaces, `*`. -/
def headByte (b : UInt8) : Bool := word b || b == 32 || b == 42

/-- A byte between a function's parentheses. -/
def paramByte (b : UInt8) : Bool := headByte b || b == 44

/-- A byte the emitter writes outside string literals, quotes + braces apart: a parameter's, a line
end, `! & ( ) + . : ; < = [ ] |`. -/
def codeByte (b : UInt8) : Bool :=
  paramByte b || b == 10 || b == 33 || b == 38 || b == 40 || b == 41 || b == 43 || b == 46 ||
    b == 58 ||
    b == 59 ||
    b == 60 ||
    b == 61 ||
    b == 91 ||
    b == 93 ||
    b == 124

/-- The inside of a block up to the `}` that closes it, + what follows. `depth` = the blocks opened
since then, `quoted` = inside a string literal, `seen` = the text read, its last byte first. -/
def block : Nat → Bool → Bytes → Bytes → Option (Bytes × Bytes)
  | _, _, [], _ => none
  | depth, true, 92 :: b :: t, seen => if b < 32 then none else block depth true t (b :: 92 :: seen)
  | depth, true, b :: t, seen =>
    if b < 32 || b == 92 then none else block depth (b != 34) t (b :: seen)
  | depth, false, b :: t, seen =>
    if b == 34 then block depth true t (b :: seen)
    else
      if b == 123 then block (depth + 1) false t (b :: seen)
      else
        if b == 125 then
          match depth with
          | 0 => some (seen.reverse, t)
          | d + 1 => block d false t (b :: seen)
        else if codeByte b then block depth false t (b :: seen) else none

/-- What a top-level item is: a function with its body, a function's declaration, a constant with
its value, a variable without one, a declaration of another file's variable. -/
inductive Kind where
  | function
  | prototype
  | data
  | variable
  | imported
  deriving DecidableEq, Repr

structure Item where
  kind : Kind
  name : Bytes
  text : ByteArray
  deriving DecidableEq

/-- The item gives its name a meaning in this file. -/
def Item.defines (i : Item) : Bool :=
  match i.kind with
  | .function | .data | .variable => true
  | .prototype | .imported => false

/-- What stands before the type of a definition: `static`, or what the slice makes `static`. -/
def ownMarks : List String := ["LEAN_EXPORT ", "static ", "LEAN_EXPORT const ", "static const "]

/-- What stands before the type of a function's declaration. -/
def declaredMarks : List String := ["", "LEAN_EXPORT "]

def types : List String :=
  ["lean_object*", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double", "float",
    "void", "bool", "lean_ctor_object", "lean_string_object", "lean_closure_object",
    "lean_array_object", "lean_sarray_object", "lean_once_cell_t"]

/-- Everything that can stand before an item's name: a mark, a type, a space. -/
def leadsOf (marks : List String) : Std.HashSet Bytes :=
  Std.HashSet.ofList (marks.flatMap fun m => types.map fun t => bytesOf (m ++ t ++ " "))

def ownLeads : Std.HashSet Bytes := leadsOf ownMarks

def declaredLeads : Std.HashSet Bytes := leadsOf declaredMarks

def importedLeads : Std.HashSet Bytes := leadsOf ["extern "]

/-- `head` = one of `leads`, then a name: the name. -/
def nameOf (leads : Std.HashSet Bytes) (head : Bytes) : Option Bytes :=
  let r := head.reverse
  let name := (r.takeWhile word).reverse
  if !name.isEmpty && leads.contains (r.dropWhile word).reverse then some name else none

/-- What stands before the name of another constant in a value. -/
def placeOf : Bytes := bytesOf "(const lean_object*)&"

/-- A constant's value up to its `;`, + what follows that: a block, another constant's place, a
word. -/
def value (l : Bytes) : Option (Bytes × Bytes) :=
  match l with
  | 123 :: t =>
    match block 0 false t [] with
    | some (s, 59 :: rest) => some (123 :: s ++ [125], rest)
    | _ => none
  | _ =>
    let lead := if placeOf.isPrefixOf l then placeOf else []
    let t := l.drop lead.length
    match t.takeWhile word, t.dropWhile word with
    | b :: w, 59 :: rest => some (lead ++ b :: w, rest)
    | _, _ => none

def packed (l : Bytes) : ByteArray := ⟨l.toArray⟩

/-- A function's body + what follows it: `before` = its text up to the body. -/
def bodied (name before t : Bytes) : Option (Item × Bytes) :=
  (block 0 false t []).map fun p => (⟨.function, name, packed (before ++ p.1 ++ [125])⟩, p.2)

/-- The item that `l` starts with + what follows it. -/
def item (l : Bytes) : Option (Item × Bytes) :=
  let head := l.takeWhile headByte
  match l.dropWhile headByte with
  | 59 :: rest =>
    let text := packed (head ++ [59])
    match nameOf ownLeads head with
    | some name => some (⟨.variable, name, text⟩, rest)
    | none => (nameOf importedLeads head).map fun name => (⟨.imported, name, text⟩, rest)
  | 40 :: t =>
    let before := head ++ 40 :: t.takeWhile paramByte
    match t.dropWhile paramByte with
    | 41 :: 59 :: rest =>
      (nameOf declaredLeads head).map fun name =>
        (⟨.prototype, name, packed (before ++ [41, 59])⟩, rest)
    | 41 :: 123 :: t => (nameOf ownLeads head).bind fun name => bodied name (before ++ [41, 123]) t
    | 41 :: 32 :: 123 :: t =>
      (nameOf ownLeads head).bind fun name => bodied name (before ++ [41, 32, 123]) t
    | _ => none
  | 61 :: 32 :: t =>
    if head.getLast? == some 32 then
      (nameOf ownLeads head.dropLast).bind fun name =>
        (value t).map fun v => (⟨.data, name, packed (head ++ 61 :: 32 :: v.1 ++ [59])⟩, v.2)
    else none
  | _ => none

/-- The first line of a text, cut + made printable: what a refusal shows. -/
def shown (l : Bytes) : String :=
  String.ofList
    (((l.takeWhile (· != 10)).take 80).map fun b =>
      if 32 ≤ b && b ≤ 126 then Char.ofNat b.toNat else '?')

/-- The items of a text, line ends between them. -/
def items : Nat → Bytes → List Item → Except String (List Item)
  | fuel, l, seen =>
    match l.dropWhile (· == 10), fuel with
    | [], _ => .ok seen.reverse
    | l, 0 => .error (shown l)
    | l, fuel + 1 =>
      match item l with
      | none => .error (shown l)
      | some (i, rest) => items fuel rest (i :: seen)

/-! ## A whole file -/

/-- The lines between the file's comments + its items. -/
def opener : Bytes :=
  bytesOf
    ("#include <lean/lean.h>\n#if defined(__clang__)\n" ++
      "#pragma clang diagnostic ignored \"-Wunused-parameter\"\n" ++
      "#pragma clang diagnostic ignored \"-Wunused-label\"\n" ++
      "#elif defined(__GNUC__) && !defined(__CLANG__)\n" ++
      "#pragma GCC diagnostic ignored \"-Wunused-parameter\"\n" ++
      "#pragma GCC diagnostic ignored \"-Wunused-label\"\n" ++
      "#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n#endif\n" ++
      "#ifdef __cplusplus\nextern \"C\" {\n#endif\n")

def closer : Bytes := bytesOf "#ifdef __cplusplus\n}\n#endif\n"

/-- One line + the rest after its end. -/
def line (l : Bytes) : Bytes × Bytes := (l.takeWhile (· != 10), (l.dropWhile (· != 10)).drop 1)

/-- A line that is one comment: no byte below 32 (a carriage return ends a line too), no backslash
(at a line's end it takes the next line along). -/
def comment (l : Bytes) : Bool := (bytesOf "// ").isPrefixOf l && l.all fun b => 32 ≤ b && b != 92

/-- The items' part of a file: three lines of comments, `opener`, the items, `closer` (read loosely,
kept only when it prints back). -/
def body (file : Bytes) : Option Bytes :=
  let a := line file
  let b := line a.2
  let c := line b.2
  let inner := (c.2.drop opener.length).take (c.2.length - opener.length - closer.length)
  if
      comment a.1 && comment b.1 && comment c.1 &&
        file == a.1 ++ 10 :: b.1 ++ 10 :: c.1 ++ 10 :: opener ++ inner ++ closer then
    some inner
  else none

/-- S1: a file's items; a refusal names the first line that has another form. -/
def read (file : ByteArray) : Except String (List Item) :=
  match body file.data.toList with
  | none => .error "the first lines or the last ones"
  | some l => items l.length l []

/-! ## Names in a text -/

/-- Every maximal run of word bytes in `l`, string literals included; `run` = the present one, its
last byte first. -/
def runsFrom : Bytes → Bytes → List Bytes → List Bytes
  | [], run, seen => (if run.isEmpty then seen else run.reverse :: seen).reverse
  | b :: t, run, seen =>
    if word b then runsFrom t (b :: run) seen
    else runsFrom t [] (if run.isEmpty then seen else run.reverse :: seen)

def runs (l : Bytes) : List Bytes := runsFrom l [] []

/-! ## A module's initializer (S2 e) -/

/-- The line(s) that set a constant: `c.2` = it is marked as one too. -/
def setLines (c : Bytes × Bool) : Bytes :=
  c.1 ++ bytesOf " = _init_" ++ c.1 ++ bytesOf "();\n" ++
    if c.2 then bytesOf "lean_mark_persistent(" ++ c.1 ++ bytesOf ");\n" else []

/-- What an initializer holds: its name, its guard, the function that starts the runtime, the
initializers of its imports, the constants it sets with whether each is marked as one. -/
structure Init where
  name : Bytes
  guard : Bytes
  runtime : Bytes
  imports : List Bytes
  constants : List (Bytes × Bool)
  deriving DecidableEq

def done : Bytes := bytesOf "return lean_io_result_mk_ok(lean_box(0));\n"

/-- The emitter's text of it. -/
def Init.text (i : Init) : Bytes :=
  bytesOf "LEAN_EXPORT lean_object* " ++ i.name ++
    bytesOf "(uint8_t builtin) {\nlean_object * res;\nif (" ++
    i.guard ++
    bytesOf ") " ++
    done ++
    i.guard ++
    bytesOf " = true;\n" ++
    i.runtime ++
    bytesOf "();\n" ++
    (i.imports.flatMap fun m =>
      bytesOf "res = " ++ m ++
        bytesOf
          "(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n") ++
    i.constants.flatMap setLines ++
    done ++
    [125]

/-- The two forms of the initializer that sets a file's constants: how its name starts, as its
imports' do, + its guard. -/
def initForms : List (Bytes × Bytes) :=
  [(bytesOf "runtime_initialize_", bytesOf "_G_runtime_initialized"),
    (bytesOf "initialize_", bytesOf "_G_initialized")]

/-- The functions that start the runtime. -/
def runtimeStarts : List Bytes :=
  [bytesOf "lean_initialize_runtime_module", bytesOf "lean_initialize"]

def linesFrom : Bytes → Bytes → List Bytes → List Bytes
  | [], cur, seen => (cur.reverse :: seen).reverse
  | b :: t, cur, seen =>
    if b == 10 then linesFrom t [] (cur.reverse :: seen) else linesFrom t (b :: cur) seen

/-- The constants that a row of lines sets, each with whether the next line marks it. -/
def setsOf : List Bytes → List (Bytes × Bool)
  | [] => []
  | l :: t =>
    let name := l.takeWhile word
    if !name.isEmpty && (name ++ bytesOf " = _init_").isPrefixOf l then
      (name, (t.head?.getD []) == bytesOf "lean_mark_persistent(" ++ name ++ bytesOf ");") ::
        setsOf t
    else setsOf t

/-- The initializer has one of the two forms: its name, its guard, the runtime's start, its imports.
-/
def Init.formed (i : Init) : Bool :=
  runtimeStarts.contains i.runtime &&
    initForms.any fun f =>
      i.guard == f.2 && f.1.isPrefixOf i.name && i.imports.all fun m => f.1.isPrefixOf m

/-- The text of an initializer read (loosely, kept only when it prints back). -/
def readInit (text : Bytes) : Option Init :=
  let ls := linesFrom text [] []
  let calls :=
    ls.filterMap fun l =>
      if (bytesOf "res = ").isPrefixOf l then some ((l.drop 6).takeWhile word) else none
  let i : Init :=
    { name := ((ls.getD 0 []).drop 25).takeWhile word
      guard := ((ls.getD 2 []).drop 4).takeWhile word
      runtime := (ls.getD 4 []).takeWhile word
      imports := calls
      constants := setsOf (ls.drop 5) }
  if i.text == text && i.formed then some i else none

end FvdepCore.Wasm.CText
