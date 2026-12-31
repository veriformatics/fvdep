import FvdepIO.CLib
import FvdepIO.Step
import FvdepIO.Tools

namespace CLibT

open FvdepCore FvdepCore.CLib

def cfile (ls : List String) : ByteArray := (String.join (ls.map (· ++ "\n"))).toUTF8

def modN : Lean.Name := `Launch.Base64Abi

def initL : String := "LEAN_EXPORT lean_object* initialize_Launch_Base64Abi(uint8_t builtin) {"

def decL : String := "LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(lean_object* x_1){"

def encL : String := "LEAN_EXPORT lean_object* l_Launch_Base64Abi_encode(lean_object* x_1){"

def boxL : String := "LEAN_EXPORT lean_object* l_Launch_Base64Abi_encode___boxed(lean_object* x_1){"

/-- A phase-1 C file of `Launch.Base64Abi` around `body` (prototypes + braces as Lean emits
them). -/
def unit (body : List String) : ByteArray :=
  cfile
    (["// Lean compiler output", "// Module: Launch.Base64Abi", "#include <lean/lean.h>",
        "LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(lean_object*);",
        "LEAN_EXPORT lean_object* l_Launch_Base64Abi_encode___boxed(lean_object*);"] ++
      body)

def ok? (r : Except String Binding) (b : Binding) : Bool :=
  match r with
  | .ok x => x == b
  | .error _ => false

def refused (r : Except String Binding) :
    Bool := match r with
  | .ok _ => false
  | .error _ => true

def q (impl : Lean.Name) (fs : List (Lean.Name × ByteArray)) : Except String Binding :=
  qualify impl fs

def rec0 : Record :=
  { built := "2026-12-04T00:00:00Z"
    header := "aa"
    library := "bb"
    module := "base64.encode"
    receipt := "cc"
    shape := "encoder"
    verificationProfile := "fvdep/verification/1"
    version := "1.0.0" }

def pins : List NativeFile := [⟨"bin/leanc", "11", 493⟩, ⟨"bin/clang", "22", 493⟩]

def cases : List (String × (Unit → Bool)) :=
  [("clib: S7 names — stem, role names, files (U9 S7)", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.encode_url" with
      | some m =>
        stem m == "base64_encode_url" && callName m == "fvdep_call_base64_encode_url" &&
          initName m == "fvdep_init_base64_encode_url" &&
          freeName m == "fvdep_free_base64_encode_url" &&
          headerFile m == "fvdep_base64_encode_url.h" &&
          libraryFile m == "libfvdep_base64_encode_url.so" &&
          helperFile == "libfvdep_shim.so.1" &&
          recordFile == "fvdep-build.json" &&
          lockFile == ".fvdep-build.lock"
      | none => false),
    ("clib: S7 the stem tells two ids apart where `.` + `_` trade places (U9 S7)", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "demo.call",
        FvdepCore.Ids.ModuleId.parse "demo.call_init" with
      | some a, some b => stem a != stem b && callName a != initName b && callName b != initName a
      | _, _ => false),
    ("clib: Q1 the toolchain's names — direct, boxed (`___boxed` + after `__`), initializer",
      fun _ =>
      directName `Launch.Base64Abi.encode == "l_Launch_Base64Abi_encode" &&
        boxedName `Launch.Base64Abi.encode == "l_Launch_Base64Abi_encode___boxed" &&
        boxedName `Launch.Base64Abi.enc_ == "l_Launch_Base64Abi_enc___00__boxed" &&
        initializer modN == "initialize_Launch_Base64Abi"),
    ("clib: Q3 a direct definition alone = the direct function (owned)", fun _ =>
      ok? (q `Launch.Base64Abi.decode [(modN, unit [decL, "_start:", "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q3 a boxed wrapper beside it = the boxed wrapper", fun _ =>
      ok? (q `Launch.Base64Abi.encode [(modN, unit [encL, "}", boxL, "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_encode___boxed", .boxed, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q3 the boxed name after a stem ending in `__` (`_00__boxed`)", fun _ =>
      ok?
        (q `Launch.Base64Abi.enc_
          [(modN,
              unit
                ["LEAN_EXPORT lean_object* l_Launch_Base64Abi_enc__(lean_object* x_1){", "}",
                  "LEAN_EXPORT lean_object* l_Launch_Base64Abi_enc___00__boxed(lean_object* x_1){",
                  "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_enc___00__boxed", .boxed, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q3 the declaring module among others; another module's initializer ignored", fun _ =>
      ok?
        (q `Launch.Base64Abi.decode
          [(`Launch.Other,
              cfile
                ["LEAN_EXPORT lean_object* l_Launch_Other_f(lean_object* x_1){", "}",
                  "LEAN_EXPORT lean_object* initialize_Launch_Other(uint8_t builtin) {", "}"]),
            (modN, unit [decL, "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q2 a line naming the symbol as a suffix, or without LEAN_EXPORT, defines nothing",
      fun _ =>
      ok?
        (q `Launch.Base64Abi.decode
          [(modN,
              unit
                ["LEAN_EXPORT lean_object* xl_Launch_Base64Abi_decode(lean_object* x_1){", "}",
                  "lean_object* l_Launch_Base64Abi_decode(lean_object* x_9){", "}", decL, "}",
                  initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q5 no definition, a prototype alone, two files, a repeat → refused", fun _ =>
      refused (q `Launch.Base64Abi.decode [(modN, unit [initL, "}"])]) &&
        refused (q `Launch.Base64Abi.decode []) &&
        refused
          (q `Launch.Base64Abi.decode
            [(modN, unit [decL, "}", initL, "}"]), (`Launch.B, cfile [decL, "}"])]) &&
        refused (q `Launch.Base64Abi.decode [(modN, unit [decL, "}", decL, "}", initL, "}"])])),
    ("clib: Q5 another arity, a parameter that is no C identifier → refused", fun _ =>
      refused
          (q `Launch.Base64Abi.decode
            [(modN,
                unit
                  ["LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(lean_object* x_1, " ++
                      "lean_object* x_2){",
                    "}", initL, "}"])]) &&
        refused
          (q `Launch.Base64Abi.decode
            [(modN,
                unit
                  ["LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(uint8_t x_1){", "}", initL,
                    "}"])])),
    ("clib: Q5 a boxed name in another form or twice → refused (no fallback to the direct)",
      fun _ =>
      refused
          (q `Launch.Base64Abi.encode
            [(modN,
                unit
                  [encL, "}",
                    "LEAN_EXPORT uint8_t l_Launch_Base64Abi_encode___boxed(lean_object* x_1){", "}",
                    initL, "}"])]) &&
        refused
          (q `Launch.Base64Abi.encode
            [(modN, unit [encL, "}", boxL, "}", boxL, "}", initL, "}"])])),
    ("clib: Q5 the initializer absent, in another form or twice → refused", fun _ =>
      refused (q `Launch.Base64Abi.decode [(modN, unit [decL, "}"])]) &&
        refused
          (q `Launch.Base64Abi.decode
            [(modN,
                unit
                  [decL, "}",
                    "LEAN_EXPORT lean_object* initialize_Launch_Base64Abi(uint8_t builtin){",
                    "}"])]) &&
        refused (q `Launch.Base64Abi.decode [(modN, unit [decL, "}", initL, "}", initL, "}"])])),
    ("clib: Q4 the result class table", fun _ =>
      resultClass `Fvdep.Abi.V1_0_0.encoder == some .bytes &&
        resultClass `Fvdep.Abi.V1_0_0.decoder == some .optBytes &&
        resultClass `Fvdep.Abi.V1_0_0.text == none),
    ("clib: H2 the record's bytes = §6's canonical object + LF", fun _ =>
      encodeRecord rec0 ==
        ("{\"built\":\"2026-12-04T00:00:00Z\",\"header\":\"aa\",\"library\":\"bb\"," ++
            "\"module\":\"base64.encode\",\"receipt\":\"cc\",\"schema\":1,\"shape\":\"encoder\"," ++
            "\"shim\":\"fvdep/c-shim/2\",\"verification_profile\":\"fvdep/verification/1\"," ++
            "\"version\":\"1.0.0\"}\n").toUTF8),
    ("clib: H1 the header — guard, prototypes, the shared status macros", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.encode",
        FvdepCore.Ids.ModuleId.parse "base64.decode" with
      | some e, some d =>
        let he := headerText e "1.0.0" "encoder"
        let hd := headerText d "1.0.0" "decoder"
        let macros (h : String) :=
          (h.splitOn "\n").filter fun l =>
            l.startsWith "#define FVDEP_E" || l.startsWith "#define FVDEP_OK" ||
              l.startsWith "#define FVDEP_R"
        (he.splitOn "#ifndef FVDEP_BASE64_ENCODE_H\n#define FVDEP_BASE64_ENCODE_H\n").length == 2 &&
          (he.splitOn
                ("int fvdep_call_base64_encode(const uint8_t *in, size_t in_len, " ++
                  "uint8_t **out, size_t *out_len);\n")).length ==
            2 &&
          (he.splitOn "void fvdep_free_base64_encode(uint8_t *p);\n").length == 2 &&
          macros he == macros hd &&
          (macros he).length == 6
      | _, _ => false),
    ("clib: P1 the fingerprint refusal exactly on another fingerprint", fun _ =>
      fingerprintStop FvdepCore.Judge.verification FvdepCore.Judge.verification.fingerprint ==
          none &&
        (fingerprintStop FvdepCore.Judge.verification "00").isSome),
    ("clib: P2 the first differing pin (absent, another digest, a missing or surplus " ++
        "observation)",
      fun _ =>
      nativeStop pins [some "11", some "22"] == none &&
        nativeStop pins [none, some "22"] == some "bin/leanc" &&
        nativeStop pins [some "11", some "23"] == some "bin/clang" &&
        nativeStop pins [some "11"] == some "bin/clang" &&
        nativeStop pins [some "11", some "22", some "33"] ==
          some "an observation beyond the native manifest"),
    ("clib: P2 the native manifest — distinct paths ascending, 64-hex digests, executables " ++
        "under bin/ read-only (0555), the rest 0444",
      fun _ =>
      let m := FvdepCore.CLib.Native.manifest
      let ps := m.map (·.path)
      m.length == 58 && FvdepCore.CLib.Recipe.order ps == ps && ps.eraseDups.length == ps.length &&
        m.all fun w =>
          w.sha256.length == 64 && w.sha256.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
            w.mode == (if w.path.startsWith "bin/" then 365 else 292)),
    ("clib: C2 the recipe — closure modules by name, then the stub, the helper + the two links; " ++
        "the helper's arguments run every command but the last via --run (U5 R8)",
      fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.decode" with
      | none => false
      | some mid =>
        let b : Binding :=
          ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩
        let cmds :=
          FvdepCore.CLib.Recipe.commands ["Launch.Base64", "Fvdep.Abi.V1_0_0"] mid b .optBytes
            shimId
        let sources := cmds.filterMap fun c => c.find? (·.startsWith "/fvdep/src/")
        sources ==
            ["/fvdep/src/c/Fvdep/Abi/V1_0_0.c", "/fvdep/src/c/Launch/Base64.c",
              "/fvdep/src/shim/fvdep_stub.c", "/fvdep/src/shim/fvdep_shim.c"] &&
          (cmds[2]?.map fun c =>
              ["-DFVDEP_M=base64_decode", "-DFVDEP_FN=l_Launch_Base64Abi_decode",
                    "-DFVDEP_INIT=initialize_Launch_Base64Abi", "-DFVDEP_OPTION=1",
                    "-DFVDEP_SHIM_ID=\"fvdep/c-shim/2\"", "-Werror"].all
                c.contains) ==
            some true &&
          cmds.getLast? ==
            some
              ["/fvdep/sysroot/bin/leanc", "-shared", "-o",
                "/fvdep/work/out/libfvdep_base64_decode.so", "/fvdep/work/obj/0.o",
                "/fvdep/work/obj/1.o", "/fvdep/work/obj/stub.o", "-L/fvdep/work/out",
                "-l:libfvdep_shim.so.1", "-lleanshared", "-Wl,-soname,libfvdep_base64_decode.so",
                "-Wl,-z,defs", "-Wl,-z,nodelete", "-Wl,-rpath,$ORIGIN"] &&
          (match FvdepIO.Step.plan (FvdepCore.CLib.Recipe.helperArgs 4096 cmds) with
          | .ok r =>
            r.runs == cmds.dropLast && some r.argv == cmds.getLast? && r.mkdirs == ["obj", "out"] &&
              r.fileBytes == some 4096
          | .error _ => false) &&
          !(FvdepCore.CLib.Recipe.helperCommands shimId false).flatten.contains
              "-DFVDEP_SHIM_TEST" &&
          (FvdepCore.CLib.Recipe.helperCommands "x" true).flatten.contains "-DFVDEP_SHIM_TEST"),
    ("clib: C3 the step's verdict — exactly the wanted files = built; a nonzero exit = the C " ++
        "build step's failure + its first diagnostic; another frame = internal; a refused " ++
        "start, the deadline = U5's class",
      fun _ =>
      let res (o : FvdepCore.Sandbox.Outcome) (c : FvdepCore.Phase.Child) :
        FvdepCore.Phase.StepResult :=
        { outcome := o, frame := .ok c true, exhausted := false, diagnostic := "x.c:1:1: error: e" }
      let want := ["libfvdep_shim.so.1", "libfvdep_a_b.so"]
      let v := FvdepCore.CLib.Recipe.verdict
      v want want.reverse (res (.exited 0) (.exited 0)) == none &&
        v want want (res (.exited 1) (.exited 1)) == some (.failed "x.c:1:1: error: e") &&
        (v want (want ++ ["x"]) (res (.exited 0) (.exited 0)) matches some (.internal _)) &&
        (v want want (res (.setupFailed "s") (.exited 0)) matches some (.infra .sandboxSetup _)) &&
        (v want want (res .timedOut (.exited 0)) matches some (.infra .io _)))]

/-- A fresh directory under `/tmp` for `f`, removed after it. -/
def withTemp (f : System.FilePath → IO Bool) : IO Bool := do
  let dir : System.FilePath := s!"/tmp/fvdep-clib-test.{← IO.Process.getPID}.{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    f dir
  finally
    IO.FS.removeDirAll dir

def ioCases : List (String × IO Bool) :=
  [("clib: S the embedded shim sources = c/clib/ byte for byte", do
      FvdepCore.CLib.Shim.sources.allM fun s => do
          return s.2 == (← IO.FS.readFile (System.FilePath.mk ".." / "c" / "clib" / s.1))),
    ("clib: P2 the closed view — regular copies (a link's target), exactly the pins; an extra " ++
        "file or a link in it = invalid, restaged; a changed original = toolchain, named",
      withTemp fun dir => do
        let sys := dir / "sys"
        IO.FS.createDirAll (sys / "bin")
        IO.FS.createDirAll (sys / "lib")
        IO.FS.writeFile (sys / "bin" / "x") "a"
        IO.FS.writeFile (sys / "lib" / "y") "b"
        let _ ← IO.Process.run { cmd := "ln", args := #["-s", "y", (sys / "lib" / "z").toString] }
        let h (s : String) := FvdepIO.Hash.sha256Hex s.toUTF8
        let pins : List NativeFile :=
          [⟨"bin/x", h "a", 365⟩, ⟨"lib/y", h "b", 292⟩, ⟨"lib/z", h "b", 292⟩]
        let seen ← FvdepIO.CLib.observe sys pins
        let e ← FvdepIO.Tools.env (dir / "cache") (dir / "run") {}
        let regular (v : System.FilePath) : IO Bool :=
          (["bin/x", "lib/y", "lib/z"] : List String).allM fun (p : String) => do
            return (← (v / p).symlinkMetadata).type == .file
        let .ok v ← FvdepIO.CLib.resolve e sys pins | return false
        let first := (← regular v) && (← FvdepIO.CLib.valid v pins)
        IO.FS.writeFile (v / "extra") "x"
        let extra := !(← FvdepIO.CLib.valid v pins)
        let .ok v2 ← FvdepIO.CLib.resolve e sys pins | return false
        let restaged := v2 == v && (← FvdepIO.CLib.valid v2 pins) && !(← (v2 / "extra").pathExists)
        IO.FS.removeFile (v2 / "lib" / "y")
        let _ ← IO.Process.run { cmd := "ln", args := #["-s", "z", (v2 / "lib" / "y").toString] }
        let link := !(← FvdepIO.CLib.valid v2 pins)
        IO.FS.writeFile (sys / "lib" / "y") "c"
        let changed := nativeStop pins (← FvdepIO.CLib.observe sys pins) == some "lib/y"
        let refused ←
          match ← FvdepIO.CLib.resolve e sys pins with
          | .error (.toolchain d) =>
            pure (d == "lib/y differs from the pinned toolchain file")
          | _ =>
            pure false
        FvdepIO.Cache.unpinAll e
        return seen == [some (h "a"), some (h "b"), some (h "b")] && first && extra && restaged &&
            link &&
            changed &&
            refused)]

end CLibT
