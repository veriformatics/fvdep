import FvdepAudit.Wasm.CText.Spec
import FvdepCore.Wasm.Slice

/-! What the slicer promises, stated apart from it (contract `docs/contracts/U21-wasm.md` R5, S1,
S2, S5, T1, T3): which definitions a program sees, what it reaches, what the output holds, when the
slicer refuses. -/

namespace FvdepAudit.Wasm.Slice.Spec

open FvdepAudit.CLib.Spec (utf8S)
open FvdepAudit.Wasm.CText.Spec
open FvdepCore.Wasm.CText (Bytes Item Kind)
open FvdepCore.Wasm.Slice

/-! ## The files -/

/-- `i` = the function of a file that sets its constants: the only one named `runtime_initialize_…`,
or, where there is none, the only one named `initialize_…`. -/
def StarterS (is : List Item) (i : Item) : Prop :=
  let named (p : String) := is.filter fun j => j.kind == .function && (utf8S p).isPrefixOf j.name
  named "runtime_initialize_" = [i] ∨ named "runtime_initialize_" = [] ∧ named "initialize_" = [i]

/-- A C file as the slicer holds it: its path, its items; `sets` = the constants that its
initializer sets, where that does nothing else. -/
def SourceS (file : File) (s : Source) : Prop :=
  s.path = file.1 ∧
    FileS file.2 s.items ∧
    ∀ sets, s.sets = some sets → ∃ i, StarterS s.items i ∧ InitS i.text.data.toList sets

/-- Every file, in order. -/
def SourcesS (files : List File) (sources : List Source) : Prop :=
  files.length = sources.length ∧ ∀ x ∈ files.zip sources, SourceS x.1 x.2

/-- What a file defines: its functions, its constants, its variables, each with what the file's
initializer does with it. -/
def defsOfS (s : Source) : List Def :=
  (s.items.filter fun i => i.kind == .function || i.kind == .data || i.kind == .variable).map
    fun i => ⟨s.path, i, (s.sets.getD []).lookup i.name, s.sets.isSome⟩

/-- The files that a program's names are read in. -/
def mineS (sources : List Source) (r : Row) : List Source :=
  sources.filter fun s => decide (s.path ∈ r.paths)

/-- The definitions that a program sees. -/
def defsS (sources : List Source) (r : Row) : List Def := (mineS sources r).flatMap defsOfS

/-- A file of the program declares `n`, for the program or for another file. -/
def DeclaredS (sources : List Source) (r : Row) (n : Bytes) : Prop :=
  ∃ s ∈ mineS sources r, ∃ i ∈ s.items, (i.kind = .prototype ∨ i.kind = .imported) ∧ i.name = n

/-! ## Reaching -/

/-- The function that makes the constant `n`. -/
def makerS (n : Bytes) : Bytes := utf8S "_init_" ++ n

/-- `d` uses the name `m`: `m` stands in its text, or makes the value that the start gives it. -/
def UsesS (d : Def) (m : Bytes) : Prop :=
  OccursS m d.item.text.data.toList ∨ d.sets.isSome = true ∧ m = makerS d.item.name

/-- `m` is `a`, or a definition that is reached from `a` uses it + it is defined. -/
inductive ReachS (ds : List Def) (a : Bytes) : Bytes → Prop
  | start : ReachS ds a a
  |
  step {d e : Def} :
    ReachS ds a d.item.name → d ∈ ds → UsesS d e.item.name → e ∈ ds → ReachS ds a e.item.name

/-- The definitions that a program reaches from its symbol. -/
def ReachedS (sources : List Source) (r : Row) (d : Def) : Prop :=
  d ∈ defsS sources r ∧ ReachS (defsS sources r) r.symbol d.item.name

/-- `d` uses `m` + none of the program's files defines it. -/
def OutsideS (sources : List Source) (r : Row) (m : Bytes) : Prop :=
  (∃ d, ReachedS sources r d ∧ UsesS d m) ∧ ∀ e ∈ defsS sources r, e.item.name ≠ m

/-! ## The runtime's table (S5) -/

/-- `m` = the function that fvdep's runtime lacks behind the name `n`: the table's word, or `n`
itself where a file of the program declares it + the table does not know it (a name that nobody
declares = a word of C or a local variable; a function so called does not compile: C2). -/
def MissingS (table : Table) (sources : List Source) (r : Row) (n m : Bytes) : Prop :=
  table[n]? = some m ∧ m ≠ [] ∨ table[n]? = none ∧ DeclaredS sources r n ∧ m = n

/-- `n` = the first function by its name that the program needs + the runtime lacks. -/
def LacksS (table : Table) (sources : List Source) (r : Row) (n : Bytes) : Prop :=
  (∃ m, OutsideS sources r m ∧ MissingS table sources r m n) ∧
    ∀ m k, OutsideS sources r m → MissingS table sources r m k → ¬k < n

/-! ## Two programs (R5) -/

/-- The program reaches `n`, + `f` = its definition with what the start does with it. -/
def MeansS (sources : List Source) (r : Row) (n : Bytes) (f : Item × Option Bool) : Prop :=
  ∃ d, ReachedS sources r d ∧ d.item.name = n ∧ f = (d.item, d.sets)

/-- The program at `id` + the first one before it that reaches `n`, at `other`, define `n` in two
ways; those between them that reach it agree with the first. -/
def ClashS (sources : List Source) (rows : List Row) (id other : String) (n : Bytes) : Prop :=
  ∃ a p b q c f g,
    rows = a ++ p :: b ++ q :: c ∧
      p.id = other ∧
      q.id = id ∧
      (∀ r ∈ a, ∀ h, ¬MeansS sources r n h) ∧
      MeansS sources p n f ∧
      (∀ r ∈ b, ∀ h, MeansS sources r n h → h = f) ∧ MeansS sources q n g ∧ g ≠ f

/-! ## The output -/

/-- The whole text of the cell of a constant that is made on first use. -/
def cellTextS (n : Bytes) : Bytes :=
  utf8S "static lean_once_cell_t " ++ (n ++ utf8S "_once") ++ utf8S " = LEAN_ONCE_CELL_INITIALIZER;"

/-- S2 (e): where a definition has its value from, among those that `Has` holds. `d.plain`: its
file's initializer does nothing but what `InitS` lists. -/
structure ValueS (Has : Def → Prop) (d : Def) : Prop where
  plain : d.plain = true
  /-- The start sets it: the function that makes the value is there. -/
  set :
    d.sets.isSome = true → ∃ m, Has m ∧ m.item.kind = .function ∧ m.item.name = makerS d.item.name
  /-- A variable that the start does not set: made on first use, its cell + the function that makes
  the value are there (that the code reads it through the cell alone = the emitter's: S3). -/
  once :
    d.sets = none →
      d.item.kind = .variable →
      (∃ m, Has m ∧ m.item.kind = .function ∧ m.item.name = makerS d.item.name) ∧
        ∃ c,
          Has c ∧
            c.item.name = d.item.name ++ utf8S "_once" ∧
            c.item.text.data.toList = cellTextS d.item.name

/-- T3 + S4 for one program: its symbol is defined in its files; what it reaches is defined there
once, each with its value; no constant of the start needs itself. -/
structure ReadyS (sources : List Source) (r : Row) : Prop where
  symbol : ∃ d ∈ defsS sources r, d.item.name = r.symbol
  once :
    ∀ d, ReachedS sources r d → (defsS sources r).filter (fun e => e.item.name == d.item.name) = [d]
  values : ∀ d, ReachedS sources r d → ValueS (ReachedS sources r) d
  founded :
    ∀ d,
      ReachedS sources r d →
        d.sets.isSome = true → ¬ReachS (defsS sources r) (makerS d.item.name) d.item.name

/-- A file defines `n`. -/
def DefinedS (sources : List Source) (n : Bytes) : Prop :=
  ∃ s ∈ sources, ∃ d ∈ defsOfS s, d.item.name = n

/-- S1 + S2 + S5 for an accepted slice. -/
structure SliceS (table : Table) (found : List Bytes) (sources : List Source) (rows : List Row)
    (s : Cut) : Prop where
  /-- T3: every name that the toolchain's C must define is defined. -/
  found : ∀ n ∈ found, DefinedS sources n
  ready : ∀ r ∈ rows, ReadyS sources r
  /-- (a) Every row stands unchanged beside the slice. -/
  same : s.rows = rows
  /-- One definition of a name. -/
  once : (s.kept.map fun d => d.item.name).Nodup
  /-- (c) + nothing else: a kept definition = one that a program sees + reaches, unchanged. -/
  only : ∀ d ∈ s.kept, ∃ r ∈ rows, ReachedS sources r d
  /-- (b), (d): the slice holds what a program reaches, or, from a file of another program, the same
  item with the same place in the start. -/
  whole : ∀ r ∈ rows, ∀ d, ReachedS sources r d → ∃ k ∈ s.kept, k.item = d.item ∧ k.sets = d.sets
  /-- (d): a name that a program uses + its files do not define is no definition of the slice; the
  runtime has it, or no file declares it (a word of C, a local variable). -/
  outside :
    ∀ r ∈ rows,
      ∀ m,
        OutsideS sources r m → (∀ k ∈ s.kept, k.item.name ≠ m) ∧ ∀ n, ¬MissingS table sources r m n
  /-- (e): values. -/
  values : ∀ d ∈ s.kept, ValueS (· ∈ s.kept) d
  /-- (e): the start sets exactly the kept constants of the initializers, each once. -/
  start :
    (s.start.map fun c => c.1).Nodup ∧
      ∀ c, c ∈ s.start ↔ ∃ d ∈ s.kept, d.item.name = c.1 ∧ d.sets = some c.2

/-- (f): no constant of the start is reached by the code that makes it or an earlier one: each
stands after every one that its maker reaches through the slice's own definitions, those made on
first use included. (A cycle of such constants alone is not looked for: it would end in a trap.) -/
def OrderS (s : Cut) : Prop :=
  ∀ a c b, s.start = a ++ c :: b → ∀ k ∈ c :: b, ¬ReachS s.kept (makerS c.1) k.1

/-- What the refusals say, S6's order in each: T3 (the first such name; then the first program
without its symbol, those before it ready), R5 (every program ready; the first name by its bytes),
S5 (no two that differ; the first program that lacks one). A refusal of the C's form makes no claim.
-/
def StopS (table : Table) (found : List Bytes) (sources : List Source) (rows : List Row) :
    Stop → Prop
  | .missed n =>
    (∃ a b, found = a ++ n :: b ∧ (∀ m ∈ a, DefinedS sources m) ∧ ¬DefinedS sources n) ∨
      (∀ m ∈ found, DefinedS sources m) ∧
        ∃ a r b,
          rows = a ++ r :: b ∧
            (∀ q ∈ a, ReadyS sources q) ∧ r.symbol = n ∧ ∀ d ∈ defsS sources r, d.item.name ≠ n
  | .form _ _ => True
  | .clash id other n =>
    (∀ m ∈ found, DefinedS sources m) ∧
      (∀ r ∈ rows, ReadyS sources r) ∧
      ClashS sources rows id other n ∧ ∀ m i o, ClashS sources rows i o m → ¬m < n
  | .lacks id n =>
    (∀ m ∈ found, DefinedS sources m) ∧
      (∀ r ∈ rows, ReadyS sources r) ∧
      (∀ m i o, ¬ClashS sources rows i o m) ∧
      ∃ a r b,
        rows = a ++ r :: b ∧
          r.id = id ∧ LacksS table sources r n ∧ ∀ q ∈ a, ∀ m, ¬LacksS table sources q m

/-! ## The text -/

/-- Lines, each with its end. -/
def linesS (ls : List Bytes) : Bytes := ls.flatMap fun l => l ++ [10]

/-- A function's text up to its body, closed as a declaration. -/
def forwardS (d : Def) : Bytes := d.item.text.data.toList.takeWhile (fun b => b != 123) ++ utf8S ";"

/-- The kept texts of one kind. -/
def ofKindS (k : Kind) (ds : List Def) : List Def := ds.filter fun d => d.item.kind == k

/-- S1: the C text of a slice: `LEAN_EXPORT` made `static` (so every definition is: `ownS`), the
runtime's functions as the files declare them, the slice's functions declared, its variables, its
constants, its functions, each text verbatim, the start. -/
def textS (s : Cut) : Bytes :=
  let texts (k : Kind) := linesS ((ofKindS k s.kept).map fun d => d.item.text.data.toList)
  utf8S "#undef LEAN_EXPORT\n#define LEAN_EXPORT static\n" ++ linesS s.declared ++
    linesS ((ofKindS .function s.kept).map forwardS) ++
    texts .variable ++
    texts .data ++
    texts .function ++
    utf8S "static void fv_start_constants(void) {\n" ++
    s.start.flatMap setS ++
    utf8S "}\n"

/-- W: one line for each program: its name in the export, its C symbol, whether it can refuse. -/
def entriesS (s : Cut) : Bytes :=
  s.rows.flatMap fun r =>
    utf8S ("FV_PROGRAM(" ++ r.name ++ ", ") ++ r.symbol ++
      utf8S (if r.refuses then ", 1)\n" else ", 0)\n")

/-- What the slice declares = declarations of its input files, of names that a program uses + its
files do not define. -/
def DeclarationsS (sources : List Source) (rows : List Row) (s : Cut) : Prop :=
  ∀ t ∈ s.declared,
    ∃ f ∈ sources,
      ∃ i ∈ f.items,
        i.kind = .prototype ∧ t = i.text.data.toList ∧ ∃ r ∈ rows, OutsideS sources r i.name

/-! ## The toolchain's C (T1) -/

/-- The names asked for = those that a program's files declare + none of them defines, each once. -/
def RequestS (sources : List Source) (rows : List Row) (ns : List Bytes) : Prop :=
  ns.Nodup ∧
    ∀ n, n ∈ ns ↔ ∃ r ∈ rows, DeclaredS sources r n ∧ ∀ d ∈ defsS sources r, d.item.name ≠ n

end FvdepAudit.Wasm.Slice.Spec
