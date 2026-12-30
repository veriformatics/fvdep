import FvdepCore.Wasm.CText
import Std.Data.HashMap
import Std.Data.HashSet

/-! The slice (contract `docs/contracts/U21-wasm.md` R4, R5, S, T1, T3): what a set of proven
programs reaches in the C that Lean emitted, + nothing else. Each program resolves its names in its
own files; two programs that mean different things by one name = a refusal. `cut` = the whole
decision between the C files + the C text; each refusal names its cause. -/

namespace FvdepCore.Wasm.Slice

open FvdepCore.CLib (bytesOf)
open FvdepCore.Wasm.CText Std

/-- A file by its path below the C root. -/
abbrev File := String × ByteArray

/-- One program (one row from the symbol to the export): its module's id, the name in its export,
its C symbol, whether it can refuse its input, the files that its names are read in. -/
structure Row where
  id : String
  name : String
  symbol : Bytes
  refuses : Bool
  paths : List String
  deriving DecidableEq

/-- Why there is no slice: a name that the toolchain's C must define + does not (T3), a form of the
C that the slicer does not know (S4), two programs that define one name in two ways (R5: the later
one's id, the first one's), a function that fvdep's runtime lacks (S5). -/
inductive Stop where
  | missed (name : Bytes)
  | form (path what : String)
  | clash (id other : String) (name : Bytes)
  | lacks (id : String) (name : Bytes)
  deriving DecidableEq, Repr

/-- A C name as text: its bytes are ASCII. -/
def nameText (n : Bytes) : String := String.ofList (n.map fun b => Char.ofNat b.toNat)

/-- The first element of each key. -/
def firstsFrom {α : Type} (key : α → Bytes) : List α → HashSet Bytes → List α
  | [], _ => []
  | a :: t, seen =>
    if seen.contains (key a) then firstsFrom key t seen
    else a :: firstsFrom key t (seen.insert (key a))

def firsts {α : Type} (key : α → Bytes) (l : List α) : List α := firstsFrom key l ∅

/-! ## Definitions -/

/-- A C file read: its items, the constants that its initializer sets with whether it marks each
(none = an initializer of another form). -/
structure Source where
  path : String
  items : List Item
  sets : Option (List (Bytes × Bool))

/-- S2 (e): the initializer that sets a file's constants: `runtime_initialize_<M>` where the file
has one, else `initialize_<M>`. -/
def startOf (items : List Item) : Option Init :=
  let named (p : String) :=
    items.filter fun i => i.kind == .function && (bytesOf p).isPrefixOf i.name
  match named "runtime_initialize_", named "initialize_" with
  | [i], _ => readInit i.text.data.toList
  | [], [i] => readInit i.text.data.toList
  | _, _ => none

def readSource (file : File) : Except Stop Source :=
  match read file.2 with
  | .error what => .error (.form file.1 what)
  | .ok items => .ok ⟨file.1, items, (startOf items).map (·.constants)⟩

/-- A definition in its file; `sets` = the file's initializer gives this variable its value (+ marks
it as a constant, or not); `plain` = that initializer has the emitter's form. -/
structure Def where
  path : String
  item : Item
  sets : Option Bool
  plain : Bool
  deriving DecidableEq

def Def.name (d : Def) : Bytes := d.item.name

def Def.text (d : Def) : Bytes := d.item.text.data.toList

/-- What a definition means to the program that reads it: the whole item + what the start does with
it. -/
abbrev Form := Item × Option Bool

def Def.form (d : Def) : Form := (d.item, d.sets)

def Source.defs (s : Source) : List Def :=
  (s.items.filter Item.defines).map fun i =>
    ⟨s.path, i, (s.sets.getD []).lookup i.name, s.sets.isSome⟩

/-- The function that makes a constant's value. -/
def maker (n : Bytes) : Bytes := bytesOf "_init_" ++ n

/-- The cell of a constant that is made on first use, + the cell's whole text. -/
def cell (n : Bytes) : Bytes := n ++ bytesOf "_once"

def cellText (n : Bytes) : Bytes :=
  bytesOf "static lean_once_cell_t " ++ cell n ++ bytesOf " = LEAN_ONCE_CELL_INITIALIZER;"

/-- What a definition needs: every name in its text; for a constant that the start sets, its maker.
-/
def Def.uses (d : Def) : List Bytes := runs d.text ++ if d.sets.isSome then [maker d.name] else []

/-- The definitions in a program's own files. -/
def rowDefs (sources : List Source) (row : Row) : List Def :=
  (sources.filter fun s => row.paths.contains s.path).flatMap Source.defs

/-- The names that a program's own files declare, for the program or for another file. -/
def rowDeclared (sources : List Source) (row : Row) : List Bytes :=
  (sources.filter fun s => row.paths.contains s.path).flatMap fun s =>
    (s.items.filter fun i => i.kind == .prototype || i.kind == .imported).map (·.name)

/-! ## What a program reaches -/

/-- A name → the names that its definitions use, defined ones alone. -/
abbrev Graph := HashMap Bytes (List Bytes)

def graph (ds : List Def) : Graph :=
  let names := HashSet.ofList (ds.map Def.name)
  ds.foldr (fun d g => g.insert d.name (d.uses.filter names.contains ++ g.getD d.name [])) ∅

/-- One step on from the frontier: the names that are new, + every name known then. -/
def spread (g : Graph) (frontier : List Bytes) (known : HashSet Bytes) :
    List Bytes × HashSet Bytes :=
  (frontier.flatMap fun n => g.getD n []).foldl
    (fun s u => if s.2.contains u then s else (u :: s.1, s.2.insert u)) ([], known)

def close (g : Graph) : Nat → List Bytes → HashSet Bytes → Option (HashSet Bytes)
  | _, [], known => some known
  | 0, _ :: _, _ => none
  | n + 1, a :: t, known =>
    let s := spread g (a :: t) known
    close g n s.1 s.2

/-- Every name on a way from `a`, itself included; each step but the last adds a name → the fuel
lasts. -/
def reach (g : Graph) (a : Bytes) : Option (HashSet Bytes) :=
  close g (g.size + 1) [a] (HashSet.ofList [a])

/-! ## One program -/

/-- `kept` = what the program reaches, in its files' order, `start` = the constants among it in the
order in which they are set, `outside` = the names that its text uses + its files do not define. -/
structure Program where
  row : Row
  kept : List Def
  start : List (Bytes × Bool)
  outside : List Bytes

/-- What each name means among `kept`. -/
def forms (kept : List Def) : HashMap Bytes Form := kept.foldr (fun d m => m.insert d.name d.form) ∅

/-- The function that makes a constant's value is there. -/
def hasMaker (known : HashMap Bytes Form) (n : Bytes) : Bool :=
  known[maker n]?.any fun f => f.1.kind == .function

/-- A constant that is made on first use: its maker + its cell are there. -/
def isLazy (known : HashMap Bytes Form) (n : Bytes) : Bool :=
  hasMaker known n && known[cell n]?.any fun f => f.1.text.data.toList == cellText n

/-- S2 (b), (e): what is wrong with a definition that the program needs. -/
def fault (known : HashMap Bytes Form) (count : HashMap Bytes Nat) (d : Def) : Option String :=
  if count.getD d.name 0 != 1 then some ("a second definition of " ++ nameText d.name)
  else
    if !d.plain then some "its initializer"
    else
      if d.sets.isSome && !hasMaker known d.name then some ("no maker for " ++ nameText d.name)
      else
        if d.sets.isNone && d.item.kind == .variable && !isLazy known d.name then
          some ("no value for " ++ nameText d.name)
        else none

/-- How often each name is defined. -/
def counts (ds : List Def) : HashMap Bytes Nat :=
  ds.foldr (fun d m => m.insert d.name (m.getD d.name 0 + 1)) ∅

/-- A constant with the number of those that its maker's code reaches; its name where it is one of
them. -/
def rank (g : Graph) (constants : List (Bytes × Bool)) (c : Bytes × Bool) :
    Except Bytes (Nat × Bytes × Bool) :=
  match reach g (maker c.1) with
  | none => .error c.1
  | some r =>
    if r.contains c.1 then .error c.1
    else .ok ((constants.filter fun k => r.contains k.1).length, c)

/-- S2 (f): the constants, those first that need fewer; an error = one that needs itself: its name.
-/
def order (g : Graph) (constants : List (Bytes × Bool)) : Except Bytes (List (Bytes × Bool)) :=
  match constants.mapM (rank g constants) with
  | .error n => .error n
  | .ok ranked => .ok ((ranked.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2))

def constantsOf (kept : List Def) : List (Bytes × Bool) :=
  kept.filterMap fun d => d.sets.map fun m => (d.name, m)

/-- The first definition of `kept` with a fault: its file + the fault. -/
def firstFault (kept : List Def) (count : HashMap Bytes Nat) : Option (String × String) :=
  let known := forms kept
  kept.findSome? fun d => (fault known count d).map fun w => (d.path, w)

/-- The file that defines a name. -/
def pathOf (ds : List Def) (n : Bytes) : String := ((ds.find? (·.name == n)).map (·.path)).getD ""

/-- What the definitions use + none of `ds` defines, each name once. -/
def unknown (ds kept : List Def) : List Bytes :=
  let names := HashSet.ofList (ds.map Def.name)
  firsts id ((kept.flatMap Def.uses).filter fun u => !names.contains u)

/-- T3 + S4 for one program. -/
def program (sources : List Source) (row : Row) : Except Stop Program :=
  let ds := rowDefs sources row
  if !ds.any (·.name == row.symbol) then .error (.missed row.symbol)
  else
    let g := graph ds
    match reach g row.symbol with
    | none => .error (.form (pathOf ds row.symbol) "names without an end")
    | some mine =>
      let kept := ds.filter fun d => mine.contains d.name
      match firstFault kept (counts ds) with
      | some (path, what) => .error (.form path what)
      | none =>
        match order g (constantsOf kept) with
        | .error n => .error (.form (pathOf ds n) ("a constant that needs itself, " ++ nameText n))
        | .ok start => .ok ⟨row, kept, start, unknown ds kept⟩

/-! ## Several programs -/

/-- The first text by its bytes. -/
def least : List Bytes → Option Bytes
  | [] => none
  | a :: t =>
    match least t with
    | none => some a
    | some b => if a < b then some a else some b

/-- What a program understands by each name that it reaches. -/
def meanings (p : Program) : HashMap Bytes Form := forms p.kept

/-- R5 for one name: the first program that reaches it, the first after it that means another thing.
-/
def clashOf (ps : List (String × HashMap Bytes Form)) (n : Bytes) : Option (String × String) :=
  match ps.filterMap fun p => p.2[n]?.map fun m => (p.1, m) with
  | [] => none
  | (first, m) :: rest => (rest.find? fun q => q.2 != m).map fun q => (q.1, first)

/-- R5: the first name, by its bytes, that two programs define in two ways: the later one's id, the
first one's, the name. -/
def clash (ps : List Program) : Option (String × String × Bytes) :=
  let ms := ps.map fun p => (p.row.id, meanings p)
  let names := ps.flatMap fun p => (p.kept.map Def.name).filter fun n => (clashOf ms n).isSome
  match least names with
  | none => none
  | some n => (clashOf ms n).map fun c => (c.1, c.2, n)

/-- `c/wasm/functions.tsv`: a function → the missing one behind it, empty = none. -/
abbrev Table := HashMap Bytes Bytes

/-- S5: the missing function behind a name that no file of the program defines: the table's word, or
the name itself where a file declares it + the table does not know it. -/
def missing (table : Table) (declared : HashSet Bytes) (n : Bytes) : Option Bytes :=
  match table[n]? with
  | some [] => none
  | some m => some m
  | none => if declared.contains n then some n else none

/-- S5: the first function, by its name, that the program needs + fvdep's runtime lacks. -/
def lacks (table : Table) (sources : List Source) (p : Program) : Option Bytes :=
  least (p.outside.filterMap (missing table (HashSet.ofList (rowDeclared sources p.row))))

/-- S5 for every program, the first one that lacks a function. -/
def lacking (table : Table) (sources : List Source) (ps : List Program) : Option (String × Bytes) :=
  ps.findSome? fun p => (lacks table sources p).map fun n => (p.row.id, n)

/-! ## The slice -/

/-- `declared` = the runtime's functions that the kept text uses, as its files declare them, `kept`
= the definitions, `start` = the constants in the order in which they are set. -/
structure Cut where
  rows : List Row
  declared : List Bytes
  kept : List Def
  start : List (Bytes × Bool)

/-- The declarations of the names that the programs use + do not define, the first one of each. -/
def declarations (sources : List Source) (outside : HashSet Bytes) : List Bytes :=
  (firsts (·.name)
        (sources.flatMap fun s =>
          s.items.filter fun i => i.kind == .prototype && outside.contains i.name)).map
    fun i => i.text.data.toList

/-- The programs of a slice put together: the first definition of each name (R5 found no two that
differ), the constants in the order of the first program that holds them. -/
def joined (sources : List Source) (rows : List Row) (ps : List Program) : Cut :=
  { rows
    declared := declarations sources (HashSet.ofList (ps.flatMap (·.outside)))
    kept := firsts Def.name (ps.flatMap (·.kept))
    start := firsts (·.1) (ps.flatMap (·.start)) }

/-- S2 (d): a name that one program uses without a definition of its own + another one defines. -/
def stray (s : Cut) (ps : List Program) : Option Bytes :=
  let names := HashSet.ofList (s.kept.map Def.name)
  ps.findSome? fun p => p.outside.find? names.contains

/-- T3: a name that the toolchain's C must define + no file does. -/
def undefined (found : List Bytes) (sources : List Source) : Option Bytes :=
  let names := HashSet.ofList ((sources.flatMap Source.defs).map Def.name)
  found.find? fun n => !names.contains n

/-- T3, S4, R5, S5 in this order, then the slice: `found` = the names that the toolchain's C must
define, `files` = every C file, each path once. -/
def cut (table : Table) (found : List Bytes) (files : List File) (rows : List Row) :
    Except Stop Cut :=
  match files.mapM readSource with
  | .error e => .error e
  | .ok sources =>
    match undefined found sources with
    | some n => .error (.missed n)
    | none =>
      match rows.mapM (program sources) with
      | .error e => .error e
      | .ok ps =>
        match clash ps with
        | some (id, other, n) => .error (.clash id other n)
        | none =>
          match lacking table sources ps with
          | some (id, n) => .error (.lacks id n)
          | none =>
            let s := joined sources rows ps
            match stray s ps with
            | some n => .error (.form (pathOf s.kept n) ("a name of two programs, " ++ nameText n))
            | none => .ok s

/-- T1 for one program: the names that it uses, its files declare + none of them defines. -/
def wanted (sources : List Source) (row : Row) : Except Stop (List Bytes) :=
  let ds := rowDefs sources row
  match reach (graph ds) row.symbol with
  | none => .error (.form (pathOf ds row.symbol) "names without an end")
  | some mine =>
    let declared := HashSet.ofList (rowDeclared sources row)
    .ok ((unknown ds (ds.filter fun d => mine.contains d.name)).filter declared.contains)

/-- T1: the same for all programs, each name once. -/
def request (files : List File) (rows : List Row) : Except Stop (List Bytes) :=
  match files.mapM readSource with
  | .error e => .error e
  | .ok sources =>
    match rows.mapM (wanted sources) with
    | .error e => .error e
    | .ok names => .ok (firsts id names.flatten)

/-! ## Its text -/

def ofKind (k : Kind) (ds : List Def) : List Def := ds.filter fun d => d.item.kind == k

/-- A function's own declaration: its text up to its body. -/
def headOf (d : Def) : Bytes := d.text.takeWhile (· != 123) ++ [59]

def lined (ls : List Bytes) : Bytes := ls.flatMap (· ++ [10])

/-- S1: the C text. Every definition is `static`: `LEAN_EXPORT` stands for it. -/
def Cut.text (s : Cut) : Bytes :=
  bytesOf "#undef LEAN_EXPORT\n#define LEAN_EXPORT static\n" ++ lined s.declared ++
    lined ((ofKind .function s.kept).map headOf) ++
    lined ((ofKind .variable s.kept).map Def.text) ++
    lined ((ofKind .data s.kept).map Def.text) ++
    lined ((ofKind .function s.kept).map Def.text) ++
    bytesOf "static void fv_start_constants(void) {\n" ++
    s.start.flatMap setLines ++
    bytesOf "}\n"

/-- W: the lines after the entry's text, one for each program. -/
def Cut.entries (s : Cut) : Bytes :=
  s.rows.flatMap fun r =>
    bytesOf ("FV_PROGRAM(" ++ r.name ++ ", ") ++ r.symbol ++
      bytesOf (if r.refuses then ", 1)\n" else ", 0)\n")

end FvdepCore.Wasm.Slice
