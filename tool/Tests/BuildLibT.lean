import FvdepCore.Cli
import Tests.CheckT

open FvdepCore.Cli

namespace BuildLibT

open FvdepCore FvdepCore.Workflow

/-- A run's observable effects: the writes, the build-side + output effects named in order. -/
def trace (answer : FvdepCore.Eff → FvdepCore.Response) :
    Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .file _ name _ => ["read:" ++ name]
      | .workflow (.capture ..) => ["capture"]
      | .workflow (.tools _) => ["tools"]
      | .workflow .natives => ["natives"]
      | .workflow .sysview => ["sysview"]
      | .workflow (.barrier ..) => ["barrier"]
      | .workflow (.phase1 ..) => ["phase1"]
      | .workflow (.cbuild ..) => ["cbuild"]
      | .workflow .clock => ["clock"]
      | .workflow (.outDir ..) => ["outdir"]
      | .workflow (.outMake o) => ["mkdir:" ++ o]
      | .workflow (.outGuard o _) => ["guard:" ++ o]
      | .workflow (.outRemove o _) => ["remove:" ++ o]
      | .workflow (.outPut o n _) => [s!"put:{o}/{n}"]
      | .snapshot .. => ["snapshot"]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

def h : ByteArray → String := FvdepIO.Hash.sha256Hex

/-- The `base64.encode` proof entry of shape `abi` (implementation `Impl.encode`). -/
def entry : FvdepCore.Manifest.Entry :=
  ⟨{ CheckT.declOf
        .proof with
      module := (FvdepCore.Ids.ModuleId.parse "base64.encode").getD Core.modId
      shape := some .abi },
    ["Impl"], ["Proof"], none⟩

/-- A delivered module: its receipt's phase-1 export = `hexOf 'd'`. -/
def job : FvdepCore.Workflow.Deliver.Delivered :=
  let c := CheckT.ctxOf .required none
  { c :=
      { c with
        mf := { c.mf with modules := [entry] }
        entries := [entry] }
    e := entry
    receipt :=
      .proof
        ⟨{ CheckT.vkey.request with decl := entry.decl }, Core.commit,
          FvdepCore.Judge.verification.id, .required, "2026-12-04T00:00:00Z"⟩
        (CheckT.hexOf 'd') (CheckT.hexOf 'e')
    d1 := CheckT.hexOf 'd'
    srcs := []
    impl := [("Impl", "def x := 1\n".toUTF8)] }

/-- `Impl`'s phase-1 C: the direct form + the initializer (Q2), or `lines`. -/
def implC (lines : List String := ["LEAN_EXPORT lean_object* l_Impl_encode(lean_object* x_1){", "}",
    "LEAN_EXPORT lean_object* initialize_Impl(uint8_t builtin) {", "}"]) : ByteArray :=
  (String.join (lines.map (· ++ "\n"))).toUTF8

def cfile (path : String) (b : ByteArray) : CFile := ⟨⟨path, b.size, h b⟩, b⟩

def libC : CFile := cfile "Fvdep/Abi/V1_0_0.c" "// library\n".toUTF8

def p1 (d1 : String) (impl : List CFile := [cfile "Impl.c" implC]) :
    Except Oracle.Cause Phase1Out :=
  .ok ⟨.phase1 (.ok d1), impl, [libC]⟩

/-- Phase 1 with the receipt's export. -/
def good : Except Oracle.Cause Phase1Out := p1 (CheckT.hexOf 'd')

/-- The C step's observation: exit `code` with `framed` (the frame complete) + its diagnostic. -/
def built (code : Nat) (framed : List String) (diag : String := "") : FvdepCore.Response :=
  .workflow
    (.cbuild
      (.ok
        ⟨{ outcome := .exited code
           frame := .ok (.exited code) true
           exhausted := false
           diagnostic := diag }, framed.map fun p => (p, p.toUTF8)⟩))

def lib : String := "libfvdep_base64_encode.so"

/-- Every effect after phase 1 answered: the C step `cb`, the clock `t`, the guard `g`, the
removal `rm`, each replace by `put` (by file name). -/
def answer (cb : FvdepCore.Response) (t : String := "2026-12-04T00:00:00Z") (g : GuardObs := .held)
    (rm : Except String Unit := .ok ()) (put : String → Except String Unit := fun _ => .ok ()) :
    FvdepCore.Eff → FvdepCore.Response
  | .workflow (.cbuild ..) => cb
  | .workflow .clock => .workflow (.clock t)
  | .workflow (.outMake _) => .workflow (.written (.ok ()))
  | .workflow (.outGuard ..) => .workflow (.guard g)
  | .workflow (.outRemove ..) => .workflow (.written rm)
  | .workflow (.outPut _ n _) => .workflow (.written (put n))
  | _ => .done

/-- `afterPhase1` over phase 1's answer `r` (ABI shape `abi`), then `build-lib`'s C step into `/o`,
every later effect by `ans`. -/
def after (r : Except Oracle.Cause Phase1Out) (ans : FvdepCore.Eff → FvdepCore.Response)
    (abi : Lean.Name := `Fvdep.Abi.V1_0_0.encoder) : List String × Option UInt32 :=
  trace ans 40
    (Deliver.afterPhase1 h BuildLib.forms job "Impl.encode" abi
      (BuildLib.cStep h job "/o" ⟨"", "/sys", "/view"⟩) r)

def nb (reason : String) : String := s!"out:NOT BUILT base64.encode@1.0.0: {reason}\n"

def okC : FvdepCore.Response := built 0 ["libfvdep_shim.so.1", lib]

/-- The C step's observation at the deadline. -/
def timedOut : FvdepCore.Phase.StepResult :=
  { outcome := .timedOut, frame := .missing, exhausted := false, diagnostic := "" }

def cases : List (String × (Unit → Bool)) :=
  [("build-lib: e1 ≠ the receipt's phase1_export → NOT BUILT … the implementation changed, " ++
        "exit 1, no C step, no write (U9 R2, B2)",
      fun _ =>
      after (p1 (CheckT.hexOf 'x')) (answer okC) == ([nb "the implementation changed"], some 1)),
    ("build-lib: an ABI shape without a C result class → NOT BUILT … no C binding, exit 1, " ++
        "before R3, Q + C (U9 Q4)",
      fun _ =>
      after good (answer okC) `Fvdep.Abi.Trial.other ==
        ([nb "build-lib has no C binding for the shape Fvdep.Abi.Trial.other"], some 1)),
    ("build-lib: a frozen .c whose bytes differ from its record → internal naming it, exit 2, " ++
        "no C step (U9 R3)",
      fun _ =>
      let bad : CFile := ⟨⟨"Impl.c", implC.size, CheckT.hexOf '0'⟩, implC⟩
      after (p1 (CheckT.hexOf 'd') [bad]) (answer okC) ==
        (["err:infra internal: the C file Impl.c differs from its record\n"], some 2)),
    ("build-lib: a frozen C without the initializer → Q5's internal line, exit 2, no C step " ++
        "(U9 Q5)",
      fun _ =>
      let c := implC ["LEAN_EXPORT lean_object* l_Impl_encode(lean_object* x_1){", "}"]
      after (p1 (CheckT.hexOf 'd') [cfile "Impl.c" c]) (answer okC) ==
        (["err:infra internal: the compiled implementation Impl.encode has no form fvdep " ++
              "can bind: Impl defines no initializer initialize_Impl\n"], some 2)),
    ("build-lib: a compile failure → internal + its first diagnostic as a detail line, exit 2, " ++
        "no clock, no write (U9 C3)",
      fun _ =>
      after good (answer (built 1 [] "clang refused")) ==
        (["cbuild", "err:infra internal: the C build step failed\n" ++ "  detail: clang refused\n"],
          some 2)),
    ("build-lib: a frame other than the helper + the library → internal, exit 2 (U9 C1, C3)",
      fun _ =>
      match after good (answer (built 0 ["libfvdep_shim.so.1"])) with
      | (["cbuild", e], some 2) => e.startsWith "err:infra internal: the C build step framed "
      | _ => false),
    ("build-lib: the step's deadline → io, a refused start → sandbox_setup (U9 C3: U5's " ++
        "classes)",
      fun _ =>
      let dl : FvdepCore.Response := .workflow (.cbuild (.ok ⟨timedOut, []⟩))
      let ns : FvdepCore.Response := .workflow (.cbuild (.error ⟨.sandboxSetup, "bwrap refused"⟩))
      after good (answer dl) ==
          (["cbuild", "err:infra io: the C build step: the phase deadline was exceeded\n"],
            some 2) &&
        after good (answer ns) ==
          (["cbuild", "err:infra sandbox_setup: the C build step: bwrap refused\n"], some 2)),
    ("build-lib: a clock outside UTC → clockStop, exit 2, no O2 effect (U9 O2, U8 O2)",
      fun _ =>
      after good (answer okC (t := "")) ==
        (["cbuild", "clock", "err:infra io: the clock gave no UTC time\n"], some 2)),
    ("build-lib: built → mkdir, the lock, the old record removed, header, library, helper, " ++
        "record in order, then O5's six lines (S1's host line fifth), exit 0 (U9 O2, O5, S1)",
      fun _ =>
      match after good (answer okC) with
      | (["cbuild", "clock", "mkdir:/o", "guard:/o", "remove:/o", "put:/o/fvdep_base64_encode.h",
            "put:/o/libfvdep_base64_encode.so", "put:/o/libfvdep_shim.so.1",
            "put:/o/fvdep-build.json", o], some 0) =>
        let ls := o.splitOn "\n"
        let runtime :=
          "Loading needs the Lean runtime /sys/lib/lean/libleanshared.so beside the library " ++
            "or on the loader path"
        let host :=
          "Supported hosts: the normal loader only (no dlmopen, no replaced helper or runtime), " ++
            "exactly that runtime file, and no Lean code in the process except fvdep C libraries"
        ls.length == 7 &&
          ls[0]! == "out:Built /o/" ++ lib ++ " for base64.encode@1.0.0 (encoder)" &&
          ls[1]!.startsWith "Trusted base: " &&
          ls[2]! ==
            "C-ABI delivery also trusts: c-shim (fvdep/c-shim/2), c-build, your binding glue" &&
          ls[3]! == runtime &&
          ls[4]! == host &&
          ls[5]!.startsWith "Status as of library commit " &&
          ls[6]! == ""
      | _ => false),
    ("build-lib: another build-lib holds --out's lock → O2's busy line, exit 2, no removal or " ++
        "write; a link at the lock → io naming it (U9 O2)",
      fun _ =>
      after good (answer okC (g := .busy)) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o",
              "err:Another fvdep build-lib is writing /o. Wait for it to finish, then run the " ++
                "command again.\n"], some 2) &&
        after good (answer okC (g := .nonregular .link)) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o",
              "err:infra io: /o/.fvdep-build.lock is a link (never followed)\n"], some 2)),
    ("build-lib: a failed removal stops before every replace; a failed replace stops the rest, " ++
        "the record last (U9 O2's cuts)",
      fun _ =>
      after good (answer okC (rm := .error "EIO")) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o", "remove:/o",
              "err:infra io: /o/fvdep-build.json could not be removed: EIO\n"], some 2) &&
        after good (answer okC (put := fun n => if n == lib then .error "EIO" else .ok ())) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o", "remove:/o", "put:/o/fvdep_base64_encode.h",
              "put:/o/libfvdep_base64_encode.so",
              "err:infra io: /o/libfvdep_base64_encode.so could not be written: EIO\n"], some 2)),
    ("build-lib: the C step's own fault in another code → U5's class io, never that code " ++
        "(U9 C3; U8 stepCode)",
      fun _ =>
      let ad : FvdepCore.Response := .workflow (.cbuild (.error ⟨.adapter, "x"⟩))
      after good (answer ad) == (["cbuild", "err:infra io: the C build step: x\n"], some 2)),
    ("build-lib: a frozen .c whose path names no module (a component outside U3 T3: 9.c) → " ++
        "internal naming it, exit 2, no C step (U9 R3)",
      fun _ =>
      let odd := cfile "9.c" "// x\n".toUTF8
      after (p1 (CheckT.hexOf 'd') [cfile "Impl.c" implC, odd]) (answer okC) ==
        (["err:infra internal: the C file 9.c is no module's\n"], some 2)),
    ("build-lib: phase 1's failure → NOT BUILT with its reason + detail; its infrastructure → " ++
        "the module's line, exit 2 (U9 R2)",
      fun _ =>
      after (.ok ⟨.phase1 (.failed "implementation build failed (x)"), [], []⟩) (answer okC) ==
          ([nb "implementation build failed (x)" ++ "  detail: implementation build failed (x)\n"],
            some 1) &&
        after (.ok ⟨.infra .io "phase 1: boom", [], []⟩) (answer okC) ==
          (["err:infra io: base64.encode@1.0.0: phase 1: boom\n"], some 2)),
    ("build-lib: the grammar — the id once, --out <dir> once (nonempty, not starting with -), " ++
        "one --project (leading or command-local), any order; anything else = usage (U9 B1, " ++
        "U11 P1)",
      fun _ =>
      let e? := Ids.ModuleId.parse "base64.encode"
      let a (o p : Option String) : Option BuildLib.Args := e?.map fun e => ⟨e, o, p⟩
      let lines : List (List String × Option BuildLib.Args) :=
        [(["build-lib", "base64.encode"], a none none),
          (["build-lib", "--out", "o", "base64.encode"], a (some "o") none),
          (["build-lib", "base64.encode", "--out", "o"], a (some "o") none),
          (["build-lib", "base64.encode", "--project", "d", "--out", "o"], a (some "o") (some "d")),
          (["build-lib", "--project", "d", "base64.encode"], a none (some "d")),
          (["--project", "d", "build-lib", "--out", "o", "base64.encode"],
            a (some "o") (some "d")),
          (["--project", "d", "build-lib", "base64.encode"], a none (some "d")),
          (["--project", "d", "build-lib", "base64.encode", "--project", "e"], none),
          (["build-lib", "base64.encode", "--project", "d", "--project", "e"], none),
          (["build-lib"], none), (["build-lib", "base64.encode", "base64.decode"], none),
          (["build-lib", "base64.encode", "--out"], none),
          (["build-lib", "base64.encode", "--out", "-x"], none),
          (["build-lib", "base64.encode", "--out", ""], none),
          (["build-lib", "--out", "a", "--out", "b", "base64.encode"], none),
          (["build-lib", "base64.encode", "--project"], none),
          (["build-lib", "base64.encode@1.0.0"], none), (["build-lib", "--bogus"], none),
          (["build-lib", "base64.encode", "--json"], none)]
      e?.isSome && lines.all fun (args, want) => Cli.buildLibArgs args == want)]

end BuildLibT
