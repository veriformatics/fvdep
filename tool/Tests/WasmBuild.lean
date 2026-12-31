import FvdepCore.Wasm.Build
import FvdepCore.Wasm.Driver
import FvdepDev.WasmNumbers
import FvdepIO.Wasm.Emit
import Tests.Wasm

/-! U21's build steps on examples (contract `docs/contracts/U21-wasm.md` T, C, N1): what step T
answers in each form, what it makes from sources that do + do not give the installed module, the one
C text, the recipe's words, the step's verdict, the embedded texts. -/

namespace WasmBuildT

open FvdepCore.Wasm FvdepCore.Wasm.Build FvdepCore.Wasm.CText FvdepCore.Wasm.Slice
open WasmT (u)

/-! ## T: the answer -/

def answer (files : List (String × String)) (tag := "fvdep/wasm-c/1") : Option Answer :=
  readAnswer (FvdepCore.Hash.frame tag (files.map fun f => (f.1, f.2.toUTF8)))

def made : Option Answer → Option (List Bytes × List (String × Bytes))
  | some (.made found files) => some (found, files.map fun f => (f.1, f.2.data.toList))
  | _ => none

def stopped : Option Answer → String
  | some (.differs m) => "differs " ++ m
  | some (.absent m) => "absent " ++ m
  | some (.made ..) => "made"
  | none => "none"

def answers : List (String × (Unit → Bool)) :=
  [("wasm build: T is asked one name a line", fun _ =>
      (requestText [u "l_a", u "lean_b"]).data.toList == u "l_a\nlean_b\n" &&
        (requestText []).size == 0),
    ("wasm build: T's answer = the names, the files below their module's path", fun _ =>
      made (answer [("found", "l_a\nlean_b"), ("c/Init/B.c", "two"), ("c/Init/A.c", "one")]) ==
          some ([u "l_a", u "lean_b"], [("Init/A.c", u "one"), ("Init/B.c", u "two")]) &&
        made (answer [("found", "")]) == some ([], [])),
    ("wasm build: T's answer = the module that ended it", fun _ =>
      stopped (answer [("stop", "differs Init.A")]) == "differs Init.A" &&
        stopped (answer [("stop", "absent Init.A")]) == "absent Init.A"),
    ("wasm build: every other answer of T = none", fun _ =>
      [answer [("stop", "differs")], answer [("stop", "gone Init.A")],
          answer [("stop", "differs Init.A more")], answer [("c/Init/A.c", "one")], answer [],
          answer [("found", "l_a"), ("d/Init/A.c", "one")],
          answer [("found", "l_a"), ("stop", "differs Init.A")],
          answer [("found", "l_a")] (tag := "fvdep/wasm-c/2"), readAnswer ByteArray.empty,
          readAnswer (FvdepCore.Hash.frame "fvdep/wasm-c/1" [("found", ⟨#[255]⟩)]),
          readAnswer
            (FvdepCore.Hash.frame "fvdep/wasm-c/1" [("found", ByteArray.empty)] |>.push 0)] |>.all
        fun a => stopped a == "none"),
    ("wasm build: the toolchain's C stands among every program's files", fun _ =>
      (withMade [("Init/A.c", .empty)] [WasmT.row "a" "l_a" ["P/A.c"], WasmT.row "b" "l_b" []]).map
          (·.paths) ==
        [["P/A.c", "Init/A.c"], ["Init/A.c"]])]

/-! ## S5, C -/

def result (code : Nat) (diagnostic := "") : FvdepCore.Phase.StepResult :=
  { outcome := .exited code
    frame := .ok (.exited code) true
    exhausted := false
    diagnostic }

def kind : Option FvdepCore.CLib.Recipe.Fault → String
  | none => "built"
  | some (.failed d) => "failed " ++ d
  | some (.internal d) => "internal " ++ d
  | some (.toolchain _) => "toolchain"
  | some (.infra ..) => "infra"

def steps : List (String × (Unit → Bool)) :=
  [("wasm build: the runtime's table — a function to call, one that nobody has, one behind another",
      fun _ =>
      table[u "lean_string_length"]? == some [] &&
        table[u "lean_float32_add"]? == some (u "lean_float32_add") &&
        table[u "l_List_map"]? == none &&
        table.any (fun n m => m != [] && m != n)),
    ("wasm build: the compile command holds the flags of C2", fun _ =>
      ["--target=wasm32-unknown-unknown", "-Os", "-std=gnu11", "-DNDEBUG", "-fno-strict-aliasing",
              "-ffunction-sections", "-fdata-sections", "-fvisibility=hidden", "-fno-ident",
              "-mbulk-memory", "-mmutable-globals", "-msign-ext", "-mnontrapping-fptoint", "-Wall",
              "-Wextra", "-Werror"].all
          compile.contains &&
        compile.head? == some "/fvdep/sysroot/bin/clang" &&
        compile.contains "/fvdep/src/c/fvdep_wasm.c"),
    ("wasm build: the link command holds the flags of C2 + W5's limits, one module file", fun _ =>
      ["--no-entry", "--gc-sections", "--stack-first", "--strip-all", "stack-size=1048576",
              "--max-memory=2147483648"].all
          (link "a.wasm").contains &&
        (link "a.wasm").head? == some "/fvdep/sysroot/bin/ld.lld" &&
        (link "a.wasm").getLast? == some "/fvdep/work/out/a.wasm" &&
        commands "a.wasm" == [compile, link "a.wasm"]),
    ("wasm build: the step's verdict — the module file alone, else what it framed, or its line",
      fun _ =>
      kind (verdict "a.wasm" ["a.wasm"] (result 0)) == "built" &&
        kind (verdict "a.wasm" [] (result 0)) ==
          "internal the WebAssembly build step framed ; expected a.wasm" &&
        kind (verdict "a.wasm" ["a.wasm", "b"] (result 0)) ==
          "internal the WebAssembly build step framed a.wasm, b; expected a.wasm" &&
        kind (verdict "a.wasm" [] (result 1 "x.c:1:1: error: no")) == "failed x.c:1:1: error: no" &&
        kind (verdict "a.wasm" [] { result 0 with outcome := .timedOut }) == "infra")]

/-! ## Files -/

def runtimeFile (name : String) : IO String :=
  IO.FS.readFile (System.FilePath.mk ".." / "c" / "wasm" / name)

/-- Lean's C of the runtime's arithmetic, as this build made it. -/
def numberC : System.FilePath := ".lake" / "build" / "ir" / "FvdepCore" / "Wasm" / "Number.c"

/-- `digits.c` read back, without a word of its maker (contract U27 C2): between the lines that
change `LEAN_EXPORT` + those that give it back stand the heads of the functions, then the functions
in the same order, nothing else; with the package's names put back each function stands once in
Lean's C. -/
def standsIn (lean made : String) : Bool :=
  let mark := "LEAN_EXPORT "
  match made.splitOn "\n#define LEAN_EXPORT static\n" with
  | [_, rest] =>
    match rest.splitOn "#pragma pop_macro(\"LEAN_EXPORT\")\n" with
    | [body, _] =>
      let back := body.replace "fv_num_" "lp_fvdeptool_FvdepCore_Wasm_Number_"
      let (heads, whole) := ((back.splitOn mark).drop 1).partition (·.endsWith ");\n")
      heads.length > 0 && heads.length == whole.length &&
        back == String.join ((heads ++ whole).map (mark ++ ·)) &&
        (heads.zip whole).all (fun p => (p.2.splitOn "{").head?.map (· ++ ";\n") == some p.1) &&
        whole.all fun f => (lean.splitOn (mark ++ f)).length == 2
    | _ => false
  | _ => false

/-- The module `m` of the toolchain `sys` installed: its compiled form, from its source. -/
def install (sys : System.FilePath) (m : String) : IO Unit := do
  let (source, lib) := (sys / "src" / "lean", sys / "lib" / "lean")
  let _ ←
    IO.Process.run
        { cmd := (sys / "bin" / "lean").toString
          args :=
            #["-R", source.toString, "-o", (lib / (m ++ ".olean")).toString,
              (source / (m ++ ".lean")).toString] }

/-- A toolchain of two modules, `Toy` + `Abe`: the real `lean`, each source, its compiled form as
installed. -/
def withToy (f : System.FilePath → System.FilePath → IO Bool) : IO Bool := do
  let dir ← IO.FS.createTempDir
  try
    let sys := dir / "sys"
    let (source, lib) := (sys / "src" / "lean", sys / "lib" / "lean")
    for d in [sys / "bin", source, lib] do
      IO.FS.createDirAll d
    let real := (← Lean.findSysroot) / "bin" / "lean"
    IO.FS.writeFile (sys / "bin" / "lean") s!"#!/bin/sh\nexec {real} \"$@\"\n"
    IO.setAccessRights (sys / "bin" / "lean") { user := { read := true, execution := true } }
    for (m, def_) in [("Toy", "toy"), ("Abe", "abe")] do
      IO.FS.writeFile (source / (m ++ ".lean"))
          s!"module\npublic def {def_} (n : Nat) : Nat := n + 1\n"
      install sys m
    f sys (dir / "work")
  finally
    IO.FS.removeDirAll dir

def toy (sys work : System.FilePath) : IO String := do
  match ← FvdepIO.Wasm.Emit.make sys work `Toy with
  | .ok c =>
    return if ((String.fromUTF8! c).splitOn "l_toy(").length > 1 then "made" else "other"
  | .error why =>
    return why

def ioCases : List (String × IO Bool) :=
  [("wasm build: the embedded runtime = c/wasm byte for byte, no file left out", do
      let parts :=
        Runtime.before ++ [("entry.c", Runtime.entry), ("functions.tsv", Runtime.functions)]
      let there ← (System.FilePath.mk ".." / "c" / "wasm").readDir
      return (← parts.allM fun p => return p.2 == (← runtimeFile p.1)) &&
          (there.map (·.fileName)).toList.isPerm (parts.map (·.1))),
    ("wasm build: digits.c = what fvdep-dev makes of this build's C of the proven arithmetic", do
      match FvdepDev.WasmNumbers.text (← IO.FS.readBinFile numberC) with
      | .ok made =>
        return packed made == Runtime.digits.toUTF8
      | .error why =>
        IO.eprintln why
        return false),
    ("wasm build: digits.c with the package's names put back = functions of that C, byte for byte",
      do
      let lean ← IO.FS.readFile numberC
      let changed := Runtime.digits.replace "lean_uint64_add(" "lean_uint64_sub("
      return standsIn lean Runtime.digits && !standsIn lean changed),
    ("wasm build: one text — the runtime, the slice under its warnings, the entry, the programs", do
      let .ok s :=
        cut table [] [WasmT.fileA, WasmT.fileB] [WasmT.row "p.f" "l_P_A_f" WasmT.both true]
        | return false
      let parts ←
        ["head.c", "memory.c", "object.c", "array.c", "string.c", "digits.c", "number.c"].mapM
            runtimeFile
      let own := String.fromUTF8! (packed s.text)
      let whole := String.fromUTF8! (text s)
      let entry ← runtimeFile "entry.c"
      let front := String.join (parts.map (· ++ "\n"))
      let some middle := (whole.dropPrefix? front).map (·.toString) | return false
      let some rest :=
        (middle.dropSuffix? (entry ++ "FV_PROGRAM(p_f, l_P_A_f, 1)\n")).map (·.toString)
        | return false
      match rest.splitOn own with
      | [before, after] =>
        return before.startsWith "#pragma clang diagnostic push\n" &&
            after == "#pragma clang diagnostic pop\n"
      | _ =>
        return false),
    ("wasm build: T's program embeds the frame + the emitter exactly, + ends in its one call", do
      let same ←
        Driver.embedded.allM fun m =>
            return m.2 == (← IO.FS.readFile ⟨(m.1.toString.replace "." "/") ++ ".lean"⟩)
      return same && Driver.embedded.map (·.1) == [`FvdepCore.Hash.Frame, `FvdepIO.Wasm.Emit] &&
          Driver.driverText.startsWith "import Lean\n" &&
          (Driver.driverText.splitOn "\nimport ").length == 1 &&
          Driver.driverText.endsWith
            ("def main : IO UInt32 := «FvdepIO».«Wasm».«Emit».«run» \"requests.txt\" " ++
              "\"/fvdep/work/made\" \"/fvdep/work/out/replies.txt\"\n")),
    ("wasm build: T2 — a module's C is taken where its source gives the installed code alone",
      withToy fun sys work => do
        let source := sys / "src" / "lean" / "Toy.lean"
        let good ← toy sys work
        IO.FS.writeFile source "module\npublic def toy (n : Nat) : Nat := n + 2\n"
        let changed ← toy sys work
        IO.FS.writeFile source "module\npublic def toy (n : Nat) : Nat := m\n"
        let broken ← toy sys work
        IO.FS.removeFile source
        let gone ← toy sys work
        return good == "made" && changed == "differs Toy" && broken == "differs Toy" &&
            gone == "absent Toy"),
    ("wasm build: T2 — a source whose C Lean emits with a panic gives none, its code equal",
      withToy fun sys work => do
        IO.FS.writeFile (sys / "src" / "lean" / "Toy.lean")
            ("module\npublic def step (n : Nat) : Nat := n\n" ++
              "public unsafe def step._unsafe_rec (n : Nat) : Nat := n + 1\n" ++
              "public def toy (n : Nat) : Nat := step n\n")
        install sys "Toy"
        return (← toy sys work) == "differs Toy"),
    ("wasm build: T — the files in their modules' order; of several failures the first of them",
      withToy fun sys work => do
        let all (ms : List Lean.Name) := FvdepIO.Wasm.Emit.makeAll sys work ms
        let good :=
          match ← all [`Toy, `Abe] with
          | .ok files => files.map (·.1) == ["c/Toy.c", "c/Abe.c"]
          | .error _ => false
        let bad ← (List.range 4).mapM fun _ => all [`Toy, `Gone, `Abe, `Lost]
        return good && bad.all fun r => r matches .error "absent Gone"),
    ("wasm build: T2 — an installed module without its compiled form differs",
      withToy fun sys work => do
        IO.FS.removeFile (sys / "lib" / "lean" / "Toy.ir")
        return (← toy sys work) == "differs Toy"),
    ("wasm build: T follows a C name to the declaration that is exported by it", do
      Lean.initSearchPath (← Lean.findSysroot)
      let env ←
        Lean.importModules
            #[{ module := `Init.Data.String.Search, importAll := true, isMeta := true }] {}
      let all := FvdepIO.Wasm.Emit.compiled env
      let bySymbol := FvdepIO.Wasm.Emit.symbols env all
      let got := (FvdepIO.Wasm.Emit.reached env all bySymbol [`String.Internal.any]).map (·.1)
      return !all.contains `String.Internal.any && all.contains `String.Internal.any._boxed &&
          got.head?.any fun n => FvdepIO.Wasm.Emit.symbolOf env n == "lean_string_any")]

def cases : List (String × (Unit → Bool)) := answers ++ steps

end WasmBuildT
