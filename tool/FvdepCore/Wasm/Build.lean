import FvdepCore.CLib.Recipe
import FvdepCore.Hash.Frame
import FvdepCore.Phase
import FvdepCore.Wasm.Runtime
import FvdepCore.Wasm.Slice

/-! From the slice to one module (contract `docs/contracts/U21-wasm.md` T, S5, C; residue
`wasm-build`: tested): what step T is asked + what it answers, the runtime's table, the one C text,
recipe `fvdep/wasm-build/1`: the compile + the link command. -/

namespace FvdepCore.Wasm.Build

open FvdepCore.CLib (bytesOf)
open FvdepCore.Wasm.CText (Bytes)
open FvdepCore.Wasm.Slice

/-! ## T -/

/-- The request: one name a line. -/
def requestText (names : List Bytes) : ByteArray := (names.flatMap (· ++ [10])).toByteArray

/-- What step T answers: the names that the files must define + the files; or the module whose
source does not give the installed one, or has none. -/
inductive Answer where
  | made (found : List Bytes) (files : List File)
  | differs (module : String)
  | absent (module : String)

/-- The frame of `FvdepIO.Wasm.Emit.run` read; `none` = another form. -/
def readAnswer (b : ByteArray) : Option Answer :=
  match FvdepCore.Hash.unframe b with
  | some ("fvdep/wasm-c/1", [("stop", why)]) =>
    match ((String.fromUTF8? why).getD "").splitOn " " with
    | ["differs", m] => some (.differs m)
    | ["absent", m] => some (.absent m)
    | _ => none
  | some ("fvdep/wasm-c/1", files) =>
    match files.partition (·.1 == "found") with
    | ([(_, found)], rest) =>
      match String.fromUTF8? found with
      | some names =>
        if rest.all fun f => f.1.startsWith "c/" then
          some
            (.made (names.splitOn "\n" |>.filter (· != "") |>.map bytesOf)
              (rest.map fun f => ((f.1.drop 2).toString, f.2)))
        else none
      | none => none
    | _ => none
  | _ => none

/-- The C of Lean's own library stands among every program's files. -/
def withMade (made : List File) (rows : List Row) : List Row :=
  rows.map fun r => { r with paths := r.paths ++ made.map (·.1) }

/-! ## S5 -/

/-- A line of `functions.tsv`: a function, a tab, the missing one behind it. -/
def tableOf (s : String) : Table :=
  (s.splitOn "\n").foldl
    (fun t l =>
      match l.splitOn "\t" with
      | [n, m] => t.insert (bytesOf n) (bytesOf m)
      | _ => t)
    ∅

def table : Table := tableOf Runtime.functions

/-! ## C1 -/

/-- The emitter's C is not fvdep's own: every warning off but the ones that name a wrong call. -/
def quiet : String :=
  "#pragma clang diagnostic push\n#pragma clang diagnostic ignored \"-Weverything\"\n" ++
    "#pragma clang diagnostic error \"-Wint-conversion\"\n" ++
    "#pragma clang diagnostic error \"-Wincompatible-pointer-types\"\n" ++
    "#pragma clang diagnostic ignored \"-Wincompatible-pointer-types-discards-qualifiers\"\n" ++
    "#pragma clang diagnostic error \"-Wimplicit-function-declaration\"\n"

/-- The one file that is compiled: the runtime, the slice, the entry, a line for each program. -/
def text (s : Cut) : ByteArray :=
  (bytesOf (String.join (Runtime.before.map fun p => p.2 ++ "\n") ++ quiet) ++ s.text ++
      bytesOf "#pragma clang diagnostic pop\n" ++
      bytesOf Runtime.entry ++
      s.entries).toByteArray

/-! ## C2 -/

/-- The module that the step stages the text as: `c/fvdep_wasm.c`. -/
def unit : String := "fvdep_wasm"

def compile : List String :=
  ["/fvdep/sysroot/bin/clang", "--target=wasm32-unknown-unknown", "-Os", "-std=gnu11", "-DNDEBUG",
      "-fno-strict-aliasing", "-ffunction-sections", "-fdata-sections", "-fvisibility=hidden",
      "-mbulk-memory", "-mmutable-globals", "-msign-ext", "-mnontrapping-fptoint", "-fno-ident",
      "-nostdlibinc", "-Wall", "-Wextra", "-Werror", "-I", "/fvdep/sysroot/include", "-isystem",
      "/fvdep/sysroot/include/clang"] ++
    ["-c", FvdepCore.CLib.Recipe.source unit, "-o", FvdepCore.CLib.Recipe.obj unit]

/-- W5's limits: 1 MiB of stack at the low end, at most 2 GiB. -/
def link (file : String) : List String :=
  ["/fvdep/sysroot/bin/ld.lld", "-flavor", "wasm", "--no-entry", "--gc-sections", "--stack-first",
    "-O2", "-z", "stack-size=1048576", "--max-memory=2147483648", "--strip-all",
    FvdepCore.CLib.Recipe.obj unit, "-o", FvdepCore.CLib.Recipe.out file]

/-- C2's commands for the module file `file`. -/
def commands (file : String) : List (List String) := [compile, link file]

/-- W2: the export of each program, as the entry's lines name it. -/
def calls (rows : List Row) : List String := rows.map fun r => "fvdep_call_" ++ r.name

/-- C3: the step's verdict; none = it framed the module file alone. -/
def verdict (file : String) (framed : List String) (r : FvdepCore.Phase.StepResult) :
    Option FvdepCore.CLib.Recipe.Fault :=
  match FvdepCore.Phase.stepVerdict .exportStep r with
  | .pass =>
    if framed == [file] then none
    else
      some
        (.internal
          (s!"the WebAssembly build step framed {", ".intercalate framed}; " ++
            s!"expected {file}"))
  | .failed d => some (.failed d)
  | .infra code d => some (.infra code d)

end FvdepCore.Wasm.Build
