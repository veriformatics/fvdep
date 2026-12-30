import FvdepAudit.CLib.Spec
import FvdepCore.Wasm.Module

/-! The form of a built module, as the WebAssembly specification's binary format writes it (contract
`docs/contracts/U21-wasm.md` M1; WebAssembly Core Specification, chapter "Binary Format"): numbers,
vectors, sections, the types, functions, memory + exports; what the module must hold. -/

namespace FvdepAudit.Wasm.Module.Spec

open FvdepAudit.CLib.Spec (utf8S)
open FvdepCore.Wasm.Module (Bytes Section FuncType Export)

/-- `uN`: `l` writes the number `n` of at most `bits` bits, seven bits a byte, the low ones first; a
byte from 128 on has one after it. -/
inductive UnsignedS : Nat → Nat → Bytes → Prop
  | last {bits : Nat} {b : UInt8} : b.toNat < 128 → b.toNat < 2 ^ bits → UnsignedS bits b.toNat [b]
  |
  more {bits n : Nat} {b : UInt8} {t : Bytes} :
    128 ≤ b.toNat →
      7 < bits → UnsignedS (bits - 7) n t → UnsignedS bits (128 * n + (b.toNat - 128)) (b :: t)

/-- Things one after the other, each written as `R` says. -/
inductive EachS {α : Type} (R : α → Bytes → Prop) : List α → Bytes → Prop
  | nil : EachS R [] []
  | cons {x : α} {xs : List α} {e es : Bytes} : R x e → EachS R xs es → EachS R (x :: xs) (e ++ es)

/-- `vec`: the count, then the things. -/
def VecS {α : Type} (R : α → Bytes → Prop) (xs : List α) (l : Bytes) : Prop :=
  ∃ c es, l = c ++ es ∧ UnsignedS 32 xs.length c ∧ EachS R xs es

/-- One section: its number, the size of its content, the content. -/
def SectionS (s : Section) (l : Bytes) : Prop :=
  ∃ size, l = s.id :: size ++ s.content ∧ UnsignedS 32 s.content.length size

def ByteS (b : UInt8) (l : Bytes) : Prop := l = [b]

/-- A value type: i32, i64, f32, f64, v128, funcref, externref. -/
def ValueTypeS (b : UInt8) (l : Bytes) : Prop :=
  l = [b] ∧ b ∈ ([0x7F, 0x7E, 0x7D, 0x7C, 0x7B, 0x70, 0x6F] : Bytes)

/-- A function type: 0x60, the parameters, the results. -/
def FuncTypeS (f : FuncType) (l : Bytes) : Prop :=
  ∃ a b, l = 0x60 :: a ++ b ∧ VecS ValueTypeS f.params a ∧ VecS ValueTypeS f.results b

/-- The limits of a 32-bit memory that is not shared + has a maximum: 0x01, the two page counts. -/
def LimitsS (x : Nat × Nat) (l : Bytes) : Prop :=
  ∃ a b, l = 0x01 :: a ++ b ∧ UnsignedS 32 x.1 a ∧ UnsignedS 32 x.2 b

/-- An export: its name, its kind (0x00 a function, 0x02 a memory), its index. -/
def ExportS (e : Export) (l : Bytes) : Prop :=
  ∃ a b, l = a ++ e.kind :: b ∧ VecS ByteS e.name a ∧ UnsignedS 32 e.index b

/-- The section `id` stands among `ss`; its whole content = the vector `xs`. -/
def HoldsS {α : Type} (ss : List Section) (id : UInt8) (R : α → Bytes → Prop) (xs : List α) :
    Prop := ∃ s ∈ ss, s.id = id ∧ VecS R xs s.content

/-- The two functions a host calls, by their types over i32: `fvdep_alloc` from one number to one,
every other export but the memory from two to one. The module has no import, so a function's index =
its place in the function section. -/
def RightS (types : List FuncType) (functions : List Nat) (e : Export) : Prop :=
  (e.name = utf8S "memory" → e.kind = 0x02 ∧ e.index = 0) ∧
    (e.name ≠ utf8S "memory" →
      e.kind = 0x00 ∧
        ∃ t,
          functions[e.index]? = some t ∧
            types[t]? =
              some
                { params := if e.name = utf8S "fvdep_alloc" then [0x7F] else [0x7F, 0x7F]
                  results := [0x7F] })

/-- M1: the module's first eight bytes; whole sections to the last byte: a part of type, function,
table, memory, global, export, element, data count, code, data, in this order, each at most once (so
no import, start, custom, tag or unknown one); one memory of at most 32,768 pages; the exports = the
memory, `fvdep_alloc` + the names `calls`, each once, of the right kind + type. Nothing is said of
what the table, global, element, data count, code + data sections hold: an engine reads them. -/
def ModuleS (calls : List String) (file : Bytes) : Prop :=
  ∃ ss body,
    file = utf8S "\x00asm" ++ [1, 0, 0, 0] ++ body ∧
      EachS SectionS ss body ∧
      (ss.map fun s => s.id).Sublist [1, 3, 4, 5, 6, 7, 9, 12, 10, 11] ∧
      (∃ least most, HoldsS ss 5 LimitsS [(least, most)] ∧ least ≤ most ∧ most ≤ 32768) ∧
      ∃ types functions exports,
        HoldsS ss 1 FuncTypeS types ∧
          HoldsS ss 3 (UnsignedS 32) functions ∧
          HoldsS ss 7 ExportS exports ∧
          (("memory" :: "fvdep_alloc" :: calls).Nodup ∧
            (exports.map fun e => e.name).Perm (("memory" :: "fvdep_alloc" :: calls).map utf8S)) ∧
          ∀ e ∈ exports, RightS types functions e

end FvdepAudit.Wasm.Module.Spec
