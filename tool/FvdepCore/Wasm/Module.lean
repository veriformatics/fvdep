import FvdepCore.CLib

/-! The module reader (contract `docs/contracts/U21-wasm.md` M): the linked bytes hold the sections
that fvdep's build makes, in the format's order, no import among them, one bounded 32-bit memory, +
export exactly the names of the contract with their types. It reads four sections whole (types,
functions, the memory, exports); what the others hold is the engine's to read + to validate. -/

namespace FvdepCore.Wasm.Module

open FvdepCore.CLib (bytesOf)

abbrev Bytes := List UInt8

/-- The format's unsigned number of `bits` bits: seven bits a byte, the low ones first. -/
def unsigned : Nat → Bytes → Option (Nat × Bytes)
  | _, [] => none
  | bits, b :: t =>
    if b < 128 then if b.toNat < 2 ^ bits then some (b.toNat, t) else none
    else
      if bits ≤ 7 then none
      else (unsigned (bits - 7) t).map fun p => (128 * p.1 + (b.toNat - 128), p.2)

def u32 : Bytes → Option (Nat × Bytes) := unsigned 32

/-- `n` things one after the other. -/
def times {α : Type} (one : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α × Bytes)
  | 0, l => some ([], l)
  | n + 1, l =>
    match one l with
    | none => none
    | some (a, t) => (times one n t).map fun p => (a :: p.1, p.2)

/-- The format's vector: a count, then so many things. -/
def vec {α : Type} (one : Bytes → Option (α × Bytes)) (l : Bytes) : Option (List α × Bytes) :=
  match u32 l with
  | none => none
  | some (n, t) => times one n t

/-- One thing + nothing after it. -/
def whole {α : Type} (one : Bytes → Option (α × Bytes)) (l : Bytes) : Option α :=
  match one l with
  | some (a, []) => some a
  | _ => none

structure Section where
  id : UInt8
  content : Bytes
  deriving DecidableEq

def sections : Nat → Bytes → Option (List Section)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, id :: t =>
    match u32 t with
    | none => none
    | some (size, t) =>
      if size ≤ t.length then (sections n (t.drop size)).map fun ss => ⟨id, t.take size⟩ :: ss
      else none

def magic : Bytes := [0, 97, 115, 109, 1, 0, 0, 0]

/-- The sections a built module can hold, in the format's order: type, function, table, memory,
global, export, element, data count, code, data. -/
def allowed : List UInt8 := [1, 3, 4, 5, 6, 7, 9, 12, 10, 11]

def byte : Bytes → Option (UInt8 × Bytes)
  | b :: t => some (b, t)
  | [] => none

/-- A value type: i32, i64, f32, f64, v128, funcref, externref. -/
def valueType : Bytes → Option (UInt8 × Bytes)
  | b :: t => if [127, 126, 125, 124, 123, 112, 111].contains b then some (b, t) else none
  | [] => none

structure FuncType where
  params : Bytes
  results : Bytes
  deriving DecidableEq

def funcType : Bytes → Option (FuncType × Bytes)
  | 96 :: t =>
    match vec valueType t with
    | none => none
    | some (ps, t) => (vec valueType t).map fun p => (⟨ps, p.1⟩, p.2)
  | _ => none

/-- A memory's bounds in pages: 32-bit, not shared, with a maximum. -/
def bounds : Bytes → Option ((Nat × Nat) × Bytes)
  | 1 :: t =>
    match u32 t with
    | none => none
    | some (least, t) => (u32 t).map fun p => ((least, p.1), p.2)
  | _ => none

structure Export where
  name : Bytes
  kind : UInt8
  index : Nat
  deriving DecidableEq

def oneExport (l : Bytes) : Option (Export × Bytes) :=
  match vec byte l with
  | some (name, kind :: t) => (u32 t).map fun p => (⟨name, kind, p.1⟩, p.2)
  | _ => none

/-- What the section `id` holds, read whole. -/
def held {α : Type} (ss : List Section) (id : UInt8) (one : Bytes → Option (α × Bytes)) :
    Option (List α) := (ss.find? (·.id == id)).bind fun s => whole (vec one) s.content

def memoryName : Bytes := bytesOf "memory"

def allocName : Bytes := bytesOf "fvdep_alloc"

/-- W2: an export of the kind, place + type that its name asks for: the memory; a function from one
i32 (`fvdep_alloc`) or two (every call) to one. -/
def right (types : List FuncType) (functions : List Nat) (e : Export) : Bool :=
  if e.name == memoryName then e.kind == 2 && e.index == 0
  else
    e.kind == 0 &&
      (functions[e.index]?.bind (types[·]?)) ==
        some ⟨if e.name == allocName then [127] else [127, 127], [127]⟩

/-- M1's largest memory: 32,768 pages = 2 GiB. -/
def mostPages : Nat := 32768

/-- W2: every export's name. -/
def namesOf (calls : List String) : List String := "memory" :: "fvdep_alloc" :: calls

/-- M1: `none` = a module that exports the memory, `fvdep_alloc` + the functions `calls`, each once;
else what is wrong with the bytes. -/
def stop (calls : List String) (file : Bytes) : Option String :=
  if file.take 8 != magic then some "does not start as a WebAssembly module of version 1"
  else
    match sections file.length (file.drop 8) with
    | none => some "ends inside a section"
    | some ss =>
      if !(ss.map (·.id)).isSublist allowed then
        some "holds a section that it must not have, twice or in another order"
      else
        match held ss 5 bounds, held ss 1 funcType, held ss 3 u32, held ss 7 oneExport with
        | some [(least, most)], some types, some functions, some exports =>
          if most < least || mostPages < most then some "has a memory with other bounds"
          else
            if
                !decide (namesOf calls).Nodup ||
                  !(exports.map (·.name)).isPerm ((namesOf calls).map bytesOf) then
              some "exports other names"
            else
              if !exports.all (right types functions) then
                some "exports a name with another kind or type"
              else none
        | _, _, _, _ => some "has a memory, types, functions or exports of another form"

end FvdepCore.Wasm.Module
