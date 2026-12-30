import FvdepCore.CLib

/-! The names of a WebAssembly build + its record (contract `docs/contracts/U21-wasm.md` B1, B2, Q2,
W2, H1). -/

namespace FvdepCore.Wasm

open Lean FvdepCore.Ids FvdepCore.CLib

/-- The step's recipe + the runtime's identity (C, W6). -/
def recipeId : String := "fvdep/wasm-build/1"

def runtimeId : String := "fvdep/wasm-runtime/1"

def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- A later character of a name: a letter, a digit, `_`, `-`. -/
def isLater (c : Char) : Bool := isLower c || ('0' ≤ c && c ≤ '9') || c == '_' || c == '-'

/-- B1: `[a-z][a-z0-9_-]*`, at most 64 characters. -/
def nameOk (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isLower c && cs.all isLater && cs.length < 64

/-- B1: the name of a build of one module without `--name`. -/
def defaultName (m : ModuleId) : String := "fvdep_" ++ stem m

/-- B1: the build's name; `none` = `--name` is needed. -/
def buildName (asked : Option String) (ids : List ModuleId) : Option String :=
  match asked, ids with
  | some n, _ => if nameOk n then some n else none
  | none, [m] => if nameOk (defaultName m) then some (defaultName m) else none
  | none, _ => none

/-- B2: the order of every stage after the membership: by the ids' texts. -/
def sorted (ids : List ModuleId) : List ModuleId :=
  ids.mergeSort fun a b => decide (toString a ≤ toString b)

/-- O2's files + the lock. -/
def moduleFile (n : String) : String := n ++ ".wasm"

def loaderFile (n : String) : String := n ++ ".mjs"

def typesFile (n : String) : String := n ++ ".d.mts"

def recordFile (n : String) : String := n ++ ".wasm.json"

def lockFile : String := ".fvdep-wasm.lock"

/-- Q2: the form of a program by its entry's ABI shape. -/
inductive Shape where
  | encoder
  | decoder
  | utf16le
  deriving DecidableEq, Repr

def shapeOf (abi : Name) : Option Shape :=
  if abi == `Fvdep.Abi.V1_0_0.encoder then some .encoder
  else
    if abi == `Fvdep.Abi.V1_0_0.decoder then some .decoder
    else if abi == `Fvdep.Abi.V1_1_0.utf16le then some .utf16le else none

/-- The program can refuse its input. -/
def Shape.refuses : Shape → Bool
  | .encoder => false
  | .decoder | .utf16le => true

/-! ## H1 the record -/

structure RecordModule where
  module : String
  receipt : String
  shape : String
  version : String
  deriving DecidableEq, Repr

structure Record where
  built : String
  fvdep : String
  libraryCommit : String
  loader : String
  modules : List RecordModule
  name : String
  types : String
  verificationProfile : String
  wasm : String
  deriving DecidableEq, Repr

def RecordModule.toJson (m : RecordModule) : FvdepCore.Json.Value :=
  .obj
    [("module", .str m.module), ("receipt", .str m.receipt), ("shape", .str m.shape),
      ("version", .str m.version)]

/-- Interface §6's object (members in key order). -/
def Record.toJson (r : Record) : FvdepCore.Json.Value :=
  .obj
    [("built", .str r.built), ("fvdep", .str r.fvdep), ("library_commit", .str r.libraryCommit),
      ("loader", .str r.loader), ("modules", .arr (r.modules.map RecordModule.toJson)),
      ("name", .str r.name), ("recipe", .str recipeId), ("runtime", .str runtimeId),
      ("schema", .int 1), ("types", .str r.types),
      ("verification_profile", .str r.verificationProfile), ("wasm", .str r.wasm)]

/-- H1: `<name>.wasm.json`'s bytes = the record's canonical J text + LF. -/
def encodeRecord (r : Record) : ByteArray := (FvdepCore.Json.print r.toJson).push 0x0A

end FvdepCore.Wasm
