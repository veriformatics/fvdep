import FvdepAudit.CLib.Spec
import FvdepCore.Wasm.CText

/-! The C that Lean's emitter writes, stated apart from the reader (contract
`docs/contracts/U21-wasm.md` S1, S2 c, S2 e, S4): the form of a file, of each top-level item, of a
module's initializer; when a name stands in a text. -/

namespace FvdepAudit.Wasm.CText.Spec

open FvdepAudit.CLib.Spec (utf8S StartS)
open FvdepCore.Wasm.CText (Bytes Item)

/-! ## Bytes -/

/-- A byte of a C word: an ASCII letter, a digit, `_`. -/
def WordS (b : UInt8) : Prop := StartS b ∨ (48 ≤ b.toNat ∧ b.toNat ≤ 57)

/-- What stands before an item's name: words, spaces, `*`. -/
def HeadByteS (b : UInt8) : Prop := WordS b ∨ b ∈ utf8S " *"

/-- What stands between a function's parentheses. -/
def ParamByteS (b : UInt8) : Prop := HeadByteS b ∨ b ∈ utf8S ","

/-- What stands in code outside string literals, quotes + braces apart: no `#`, no `/`, no `'`, no
backslash, so no directive, comment or character literal. -/
def CodeByteS (b : UInt8) : Prop := ParamByteS b ∨ b ∈ utf8S "\n!&()+.:;<=[]|"

/-! ## Code -/

/-- The inside of a string literal: no byte below 32, so no end of a line; a backslash takes the
byte after it along. -/
inductive LiteralS : Bytes → Prop
  | nil : LiteralS []
  | byte {b : UInt8} {t : Bytes} : 32 ≤ b.toNat → b ≠ 34 → b ≠ 92 → LiteralS t → LiteralS (b :: t)
  | escape {b : UInt8} {t : Bytes} : 32 ≤ b.toNat → LiteralS t → LiteralS (92 :: b :: t)

/-- Code whose string literals end + whose blocks close. -/
inductive CodeS : Bytes → Prop
  | nil : CodeS []
  | byte {b : UInt8} {t : Bytes} : CodeByteS b → CodeS t → CodeS (b :: t)
  | literal {s t : Bytes} : LiteralS s → CodeS t → CodeS (34 :: s ++ 34 :: t)
  | block {s t : Bytes} : CodeS s → CodeS t → CodeS (123 :: s ++ 125 :: t)

/-! ## Items -/

/-- A name (or a number): one whole word. -/
def IdentS (n : Bytes) : Prop := n ≠ [] ∧ ∀ b ∈ n, WordS b

/-- What stands before a definition's type: `static`, or what the slice's text makes `static`. -/
def ownS : List String := ["LEAN_EXPORT ", "static ", "LEAN_EXPORT const ", "static const "]

/-- What stands before the type in a function's declaration. -/
def declaredS : List String := ["", "LEAN_EXPORT "]

/-- All that stands before an item's name: one of `marks`, its type, a space after each. -/
def LeadS (marks : List String) (lead : Bytes) : Prop :=
  ∃ mark ∈ marks,
    ∃
      type ∈
        ["lean_object*", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double", "float",
          "void", "bool", "lean_ctor_object", "lean_string_object", "lean_closure_object",
          "lean_array_object", "lean_sarray_object", "lean_once_cell_t"],
      lead = utf8S (mark ++ type ++ " ")

/-- A constant's value: a block, the place of another constant, one word. -/
inductive DataS : Bytes → Prop
  | block {s : Bytes} : CodeS s → DataS (123 :: s ++ [125])
  | place {w : Bytes} : IdentS w → DataS (utf8S "(const lean_object*)&" ++ w)
  | word {w : Bytes} : IdentS w → DataS w

/-- One whole top-level item that names one thing: a function with its body, a function's
declaration, a constant with its value, a variable, another file's variable. A definition is
`static` or marked `LEAN_EXPORT`. -/
inductive ItemS : Item → Prop
  |
  function {lead name params gap body : Bytes} {text : ByteArray} :
    LeadS ownS lead →
      IdentS name →
      (∀ b ∈ params, ParamByteS b) →
      gap ∈ [[], [32]] →
      CodeS body →
      text.data.toList = lead ++ name ++ 40 :: params ++ 41 :: gap ++ 123 :: body ++ [125] →
      ItemS ⟨.function, name, text⟩
  |
  prototype {lead name params : Bytes} {text : ByteArray} :
    LeadS declaredS lead →
      IdentS name →
      (∀ b ∈ params, ParamByteS b) →
      text.data.toList = lead ++ name ++ 40 :: params ++ [41, 59] → ItemS ⟨.prototype, name, text⟩
  |
  data {lead name value : Bytes} {text : ByteArray} :
    LeadS ownS lead →
      IdentS name →
      DataS value →
      text.data.toList = lead ++ name ++ utf8S " = " ++ value ++ [59] → ItemS ⟨.data, name, text⟩
  |
  variable {lead name : Bytes} {text : ByteArray} :
    LeadS ownS lead →
      IdentS name → text.data.toList = lead ++ name ++ [59] → ItemS ⟨.variable, name, text⟩
  |
  imported {lead name : Bytes} {text : ByteArray} :
    LeadS ["extern "] lead →
      IdentS name → text.data.toList = lead ++ name ++ [59] → ItemS ⟨.imported, name, text⟩

/-- Items one after the other, line ends alone around them. -/
inductive ItemsS : List Item → Bytes → Prop
  | nil {gap : Bytes} : (∀ b ∈ gap, b = 10) → ItemsS [] gap
  |
  cons {gap rest : Bytes} {i : Item} {is : List Item} :
    (∀ b ∈ gap, b = 10) →
      ItemS i → ItemsS is rest → ItemsS (i :: is) (gap ++ i.text.data.toList ++ rest)

/-! ## A file -/

/-- The fixed lines before the items. -/
def openS : Bytes :=
  utf8S
    ("#include <lean/lean.h>\n#if defined(__clang__)\n" ++
      "#pragma clang diagnostic ignored \"-Wunused-parameter\"\n" ++
      "#pragma clang diagnostic ignored \"-Wunused-label\"\n" ++
      "#elif defined(__GNUC__) && !defined(__CLANG__)\n" ++
      "#pragma GCC diagnostic ignored \"-Wunused-parameter\"\n" ++
      "#pragma GCC diagnostic ignored \"-Wunused-label\"\n" ++
      "#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n#endif\n" ++
      "#ifdef __cplusplus\nextern \"C\" {\n#endif\n")

/-- The fixed lines after them. -/
def closeS : Bytes := utf8S "#ifdef __cplusplus\n}\n#endif\n"

/-- One line, without its end, that holds a comment alone: no byte below 32 (C ends a line at a
carriage return too), no backslash (one at the end takes the next line along). -/
def CommentS (l : Bytes) : Prop := utf8S "// " <+: l ∧ ∀ b ∈ l, 32 ≤ b.toNat ∧ b ≠ 92

/-- A whole emitted file: three comment lines, the fixed lines, the items, the fixed end. -/
def FileS (file : ByteArray) (is : List Item) : Prop :=
  ∃ a b c inner,
    CommentS a ∧
      CommentS b ∧
      CommentS c ∧
      ItemsS is inner ∧ file.data.toList = a ++ 10 :: b ++ 10 :: c ++ 10 :: openS ++ inner ++ closeS

/-! ## Names in a text -/

/-- `n` stands in `l` as a whole word, inside a string literal too: every use of a name, + more. -/
def OccursS (n l : Bytes) : Prop :=
  IdentS n ∧
    ∃ before after,
      l = before ++ n ++ after ∧ (∀ b ∈ before.getLast?, ¬WordS b) ∧ ∀ b ∈ after.head?, ¬WordS b

/-! ## A module's initializer (S2 e) -/

/-- The lines that call the initializer of an imported module + pass its error on. -/
def importS (m : Bytes) : Bytes :=
  utf8S "res = " ++ m ++
    utf8S "(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"

/-- The line that sets the constant `c.1`; where `c.2`, the line that marks it as one. -/
def setS (c : Bytes × Bool) : Bytes :=
  c.1 ++ utf8S " = _init_" ++ c.1 ++ utf8S "();\n" ++
    if c.2 then utf8S "lean_mark_persistent(" ++ c.1 ++ utf8S ");\n" else []

/-- The return without an error. -/
def doneS : Bytes := utf8S "return lean_io_result_mk_ok(lean_box(0));\n"

/-- The whole text of an initializer that does nothing but this: it returns when its guard is set,
sets it, starts the runtime, calls its imports' initializers (their names start as its own does),
sets its constants `sets`. -/
def InitS (text : Bytes) (sets : List (Bytes × Bool)) : Prop :=
  ∃ (form guard name starts : Bytes) (imports : List Bytes),
    (form, guard) ∈
        [(utf8S "runtime_initialize_", utf8S "_G_runtime_initialized"),
          (utf8S "initialize_", utf8S "_G_initialized")] ∧
      starts ∈ [utf8S "lean_initialize_runtime_module", utf8S "lean_initialize"] ∧
      (∀ m ∈ name :: imports, form <+: m ∧ IdentS m) ∧
      (∀ c ∈ sets, IdentS c.1) ∧
      text =
        utf8S "LEAN_EXPORT lean_object* " ++ name ++
          utf8S "(uint8_t builtin) {\nlean_object * res;\nif (" ++
          guard ++
          utf8S ") " ++
          doneS ++
          guard ++
          utf8S " = true;\n" ++
          starts ++
          utf8S "();\n" ++
          imports.flatMap importS ++
          sets.flatMap setS ++
          doneS ++
          utf8S "}"

end FvdepAudit.Wasm.CText.Spec
