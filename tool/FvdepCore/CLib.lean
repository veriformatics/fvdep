import FvdepCore.Ids
import FvdepCore.Judge.Profile
import FvdepCore.Manifest
import FvdepCore.Protocol
import Lean.Compiler.NameMangling

/-! The C library's pure core (contract `docs/contracts/U9-clib.md` S7, Q, H, P): the names
a module's C library takes, Q's reader of the phase-1 C (the bound symbol, its form, the
initializer), Q4's result class, H1's header text (presentation), H2's build record, P1's
fingerprint + P2's native-pin decisions. Names come from the toolchain's own routines
(`Lean.Compiler.NameMangling`); C text is read as bytes, line by line. -/

namespace FvdepCore.CLib

open Lean FvdepCore.Ids

/-! ## S7 names -/

/-- S7: `<m>` = the module id with `.` → `_` — its segments joined by `_` (no segment holds
`_` or `.`: injective). -/
def stemChars (m : ModuleId) : List Char := join '_' ((m.dep :: m.op₀ :: m.ops).map Seg.chars)

def stem (m : ModuleId) : String := String.ofList (stemChars m)

/-- S3 + S7: the three role names (the role word first keeps the roles disjoint across ids). -/
def callName (m : ModuleId) : String := "fvdep_call_" ++ stem m

def initName (m : ModuleId) : String := "fvdep_init_" ++ stem m

def freeName (m : ModuleId) : String := "fvdep_free_" ++ stem m

/-- O2's files: the header, the module library, the shim's helper, the record, the lock. -/
def headerFile (m : ModuleId) : String := s!"fvdep_{stem m}.h"

def libraryFile (m : ModuleId) : String := s!"libfvdep_{stem m}.so"

def helperFile : String := "libfvdep_shim.so.1"

def recordFile : String := "fvdep-build.json"

def lockFile : String := ".fvdep-build.lock"

/-- S: the shim's identity (its sources, the header template, recipe `fvdep/c-build/1` + P's
pins). -/
def shimId : String := "fvdep/c-shim/1"

/-- C: the C build's recipe. -/
def recipeId : String := "fvdep/c-build/1"

/-! ## Q binding the implementation -/

/-- A text's bytes (its UTF-8; the toolchain's C names are ASCII). -/
def bytesOf (s : String) : List UInt8 := s.toUTF8.data.toList

/-- `p` occurs in `l` (a contiguous run). -/
def occurs (p : List UInt8) : List UInt8 → Bool
  | [] => p.isEmpty
  | x :: t => p.isPrefixOf (x :: t) || occurs p t

/-- Q2's byte convention for the pinned emitter's output: `l` counts as a definition line of `s`
when it starts `LEAN_EXPORT `, ends `{` + holds ` s(` (no C declarator parse: an incidental match is
never itself the bound function — the selected line must be an exact form —, and a counted
candidate's reading rests on the pinned emitter: Q2). -/
def names (s l : List UInt8) : Bool :=
  (bytesOf "LEAN_EXPORT ").isPrefixOf l && [123].isSuffixOf l && occurs (32 :: s ++ [40]) l

/-- Q2: the lines of `ls` defining `s`. -/
def defs (s : List UInt8) (ls : List (List UInt8)) : List (List UInt8) := ls.filter (names s)

/-- A C identifier's first byte as Q2 spells it: an ASCII letter or `_`. -/
def identStart (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

/-- A C identifier's later byte: a letter, a digit or `_`. -/
def identByte (b : UInt8) : Bool := identStart b || (48 ≤ b && b ≤ 57)

def cIdent : List UInt8 → Bool
  | [] => false
  | b :: bs => identStart b && bs.all identByte

/-- Q2's direct + boxed form around its parameter's name:
`LEAN_EXPORT lean_object* <s>(lean_object* ` … `){`. -/
def objHead (s : List UInt8) : List UInt8 :=
  bytesOf "LEAN_EXPORT lean_object* " ++ s ++ bytesOf "(lean_object* "

def objTail : List UInt8 := bytesOf "){"

/-- Q2: `l` = `LEAN_EXPORT lean_object* <s>(lean_object* <v>){`, `<v>` a C identifier (read
loosely, kept only when it prints back to `l`). -/
def objForm (s l : List UInt8) : Bool :=
  let v := (l.drop (objHead s).length).take (l.length - (objHead s).length - objTail.length)
  cIdent v && l == objHead s ++ v ++ objTail

/-- Q2's initializer form. -/
def initLine (s : List UInt8) : List UInt8 :=
  bytesOf "LEAN_EXPORT lean_object* " ++ s ++ bytesOf "(uint8_t builtin) {"

/-- Q1: the toolchain's names — the `l_` mangling of the implementation constant, its boxed
name, a module's initializer (one `.all` initializer, no package). -/
def directName (impl : Name) : String := impl.mangle

def boxedName (impl : Name) : String := mkMangledBoxedName impl.mangle

def initializer (mod : Name) : String := mkModuleInitializationFunctionName mod

/-- R3 + C1: the components of the module a frozen `.c` path holds (`A/B.c` = `[A, B]`: the
phase-1 IR + K6 layout), each U3 T3's plain component (`[A-Za-z_][A-Za-z0-9_']*`); `none` for
another path. -/
def cModule (p : String) : Option (List String) :=
  if p.endsWith ".c" then
    let comps := (String.ofList p.toList.dropLast.dropLast).splitOn "/"
    if comps.all fun c => FvdepCore.Manifest.isComponent c.toList then some comps else none
  else none

/-- The lines of a C file (LF-separated; a final line without LF counts). -/
def linesOf (b : ByteArray) : List (List UInt8) := FvdepCore.Protocol.splitLines b.data.toList []

/-- Q3: how the bound symbol takes its argument — the boxed wrapper, or the direct function. Both
take it owned. -/
inductive Form where
  | direct
  | boxed
  deriving DecidableEq, Repr

/-- Q1–Q3: the declaring module, the bound symbol + its form, the declaring module's initializer. -/
structure Binding where
  module : Name
  symbol : String
  form : Form
  init : String
  deriving DecidableEq, Repr

/-- Q2 + Q3 + Q5 inside the declaring module `mod` (its C lines `ls`): the direct name defined
exactly once, the initializer exactly once in the initializer form, then the boxed wrapper when `ls`
defines the boxed name (exactly once, the boxed form), else the direct function (the direct form);
any other shape = Q5's `<what>`. -/
def qualifyIn (impl mod : Name) (ls : List (List UInt8)) : Except String Binding :=
  match defs (bytesOf (directName impl)) ls with
  | [dl] =>
    match defs (bytesOf (initializer mod)) ls with
    | [il] =>
      if il = initLine (bytesOf (initializer mod)) then
        match defs (bytesOf (boxedName impl)) ls with
        | [] =>
          if objForm (bytesOf (directName impl)) dl then
            .ok ⟨mod, directName impl, .direct, initializer mod⟩
          else .error s!"{directName impl} takes another parameter list"
        | [bl] =>
          if objForm (bytesOf (boxedName impl)) bl then
            .ok ⟨mod, boxedName impl, .boxed, initializer mod⟩
          else .error s!"{boxedName impl} takes another parameter list"
        | _ => .error s!"{boxedName impl} is defined more than once"
      else .error s!"the initializer {initializer mod} has another form"
    | [] => .error s!"{mod} defines no initializer {initializer mod}"
    | _ => .error s!"the initializer {initializer mod} is defined more than once"
  | _ => .error s!"{directName impl} is defined more than once"

/-- Q1–Q3 + Q5 over the implementation modules' phase-1 C (`(module, bytes)`): the one module
whose C defines the direct name (Q2: in exactly one file), then `qualifyIn` there. -/
def qualify (impl : Name) (files : List (Name × ByteArray)) : Except String Binding :=
  match files.filter fun f => !(defs (bytesOf (directName impl)) (linesOf f.2)).isEmpty with
  | [] => .error s!"{directName impl} has no definition"
  | [(mod, c)] => qualifyIn impl mod (linesOf c)
  | _ => .error s!"{directName impl} is defined in more than one module"

/-- Q4: the C result class of an ABI shape — `encoder` → `ByteArray`, `decoder` →
`Option ByteArray`; any other constant → none (`build-lib has no C binding for the shape
<constant>`). -/
inductive ResultClass where
  | bytes
  | optBytes
  deriving DecidableEq, Repr

def resultClass (abi : Name) : Option ResultClass :=
  if abi == `Fvdep.Abi.V1_0_0.encoder then some .bytes
  else if abi == `Fvdep.Abi.V1_0_0.decoder then some .optBytes else none

/-! ## H1 the header (presentation) -/

/-- H1: the C header of module `m` at `version` (ABI shape `shape`): an include guard,
`<stddef.h>` + `<stdint.h>`, the six status macros (identical in every header: two headers in
one translation unit compile), the three prototypes under `extern "C"`, a comment naming the
module, version, shape, shim + S2–S5's rules. -/
def headerText (m : ModuleId) (version shape : String) : String :=
  let g := s!"FVDEP_{(stem m).toUpper}_H"
  String.join
    (["/*", s!" * fvdep C library for {m} {version} (ABI shape {shape}); C shim {shimId}.",
          " * Generated by fvdep build-lib.", " *",
          s!" * int {callName m}(const uint8_t *in, size_t in_len, uint8_t **out, size_t *out_len)",
          " *   Copies in_len bytes from in (NULL with 0 is allowed), runs the proven",
          " *   implementation, returns the result in a new buffer: *out + *out_len.",
          s!" *   Release that buffer with {freeName m}. Any status but FVDEP_OK leaves",
          " *   *out NULL and *out_len 0 (where given). FVDEP_REJECTED = no result.",
          s!" * int {initName m}(void)",
          " *   Initializes the module alone (a call does it on first use).",
          s!" * void {freeName m}(uint8_t *p)",
          " *   Releases a buffer this module's call returned (NULL: no effect).", " *",
          " * Rules: call from any thread; the calls of a process run one at a time on",
          " * one fvdep thread. Keep in + in_len valid and unchanged until the call",
          " * returns; out and out_len must point to distinct writable places, apart",
          " * from in's buffer. Callbacks and reentrant calls are not supported; no",
          " * function is async-signal-safe. Once a process has called init, or made a",
          " * call with valid arguments, its fork child gets FVDEP_ERR_FORKED from a",
          " * call with valid arguments or an init, and free does nothing there: the",
          " * child may only exec. The library is never unloaded. The process must load",
          " * the exact Lean runtime fvdep built against and must use Lean nowhere else.",
          " * When memory runs out or the stack overflows inside a call, Lean's",
          " * runtime ends the process (FVDEP_ERR_NOMEM = only the result buffer's",
          " * allocation failed).", " */", s!"#ifndef {g}", s!"#define {g}", "",
          "#include <stddef.h>", "#include <stdint.h>", "", "#define FVDEP_OK 0",
          "#define FVDEP_REJECTED 1", "#define FVDEP_ERR_INIT 2", "#define FVDEP_ERR_ARG 3",
          "#define FVDEP_ERR_NOMEM 4", "#define FVDEP_ERR_FORKED 5", "", "#ifdef __cplusplus",
          "extern \"C\" {", "#endif", "",
          s!"int {callName m}(const uint8_t *in, size_t in_len, uint8_t **out, size_t *out_len);",
          s!"int {initName m}(void);", s!"void {freeName m}(uint8_t *p);", "", "#ifdef __cplusplus",
          "}", "#endif", "", "#endif"].map
      fun l => l ++ "\n")

/-! ## H2 the build record -/

/-- H2: what a schema-1 record attests (`shim` + `schema` are fixed). -/
structure Record where
  built : String
  header : String
  library : String
  module : String
  receipt : String
  shape : String
  verificationProfile : String
  version : String
  deriving DecidableEq, Repr

/-- Interface §6's build record object (members in key order). -/
def Record.toJson (r : Record) : FvdepCore.Json.Value :=
  .obj
    [("built", .str r.built), ("header", .str r.header), ("library", .str r.library),
      ("module", .str r.module), ("receipt", .str r.receipt), ("schema", .int 1),
      ("shape", .str r.shape), ("shim", .str shimId),
      ("verification_profile", .str r.verificationProfile), ("version", .str r.version)]

/-- H2: `fvdep-build.json`'s bytes = the record's canonical J text + LF. -/
def encodeRecord (r : Record) : ByteArray := (FvdepCore.Json.print r.toJson).push 0x0A

/-! ## P pins -/

/-- P1: T1's fingerprint = the verification profile's (U7 K4's comparison, the kernels aside);
else its `toolchain` refusal. -/
def fingerprintStop (p : FvdepCore.Judge.VProfile) (fp : String) : Option String :=
  if fp != p.fingerprint then
    some s!"the toolchain fingerprint is {fp}; the verification profile pins {p.fingerprint}"
  else none

/-- P2: one pinned toolchain file the C step may use — its path below the toolchain, SHA-256 (hex)
+ the staged copy's permission bits (fvdep's at staging, never observed: a link is staged as a
regular copy of its target). -/
structure NativeFile where
  path : String
  sha256 : String
  mode : Nat
  deriving DecidableEq, Repr

/-- P2: each pinned file's observation in pin order (`none` = absent or no regular file; else the
SHA-256 of the bytes read through its path) = its pin's digest; else the first differing pin's
path (`toolchain`); an observation beyond the pins = an interpreter fault, named as such. -/
def nativeStop : List NativeFile → List (Option String) → Option String
  | [], [] => none
  | w :: ws, o :: os => if o == some w.sha256 then nativeStop ws os else some w.path
  | w :: _, [] => some w.path
  | [], _ :: _ => some "an observation beyond the native manifest"

end FvdepCore.CLib
