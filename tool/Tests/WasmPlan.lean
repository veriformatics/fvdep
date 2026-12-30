import FvdepCore.Workflow.BuildWasm
import Tests.Wasm

/-! `fvdep build-wasm`'s plan by scripted runs (contract `docs/contracts/U21-wasm.md` B3, R4, T, C3,
M1, O, E, N1): each stop that a public run cannot reach, its line + exit code, what ran before it,
nothing under `--out`; the whole way to O5's lines. The theorems say that a run = its relation; here
= what the relation says for one run of each kind. -/

namespace WasmPlanT

open FvdepCore FvdepCore.Ids FvdepCore.Workflow FvdepCore.Workflow.BuildWasm
open FvdepCore.Workflow.Deliver (Delivered)
open WasmT (cfile func declares left righthand)

/-! ## A build of two modules -/

def id (s : String) : ModuleId :=
  (ModuleId.parse s).getD ⟨⟨⟨0, by decide⟩, []⟩, ⟨⟨0, by decide⟩, []⟩, []⟩

def commit : Commit := ⟨List.replicate 40 ⟨0, by decide⟩, by decide⟩

def digits (c : Char) : String := String.ofList (List.replicate 64 c)

def entry (s : String) : FvdepCore.Manifest.Entry :=
  ⟨⟨id s, ⟨1, 0, 0⟩, some .abi, .proof, some "Impl.f", some "Proof.eq", none⟩, ["Impl"], ["Proof"],
    none⟩

def context (es : List FvdepCore.Manifest.Entry) : Check.Ctx :=
  { dir := "/p"
    mf := ⟨commit, .required, es⟩
    lock := none
    snap := ⟨toString commit, "/t", none, .empty, .empty⟩
    index := ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩
    entries := es }

def delivered (s : String) : Delivered :=
  { c := context [entry s]
    e := entry s
    receipt :=
      .proof
        ⟨⟨(entry s).decl, digits 'a', some (digits 'b'), some (digits 'c'), none⟩, commit,
          FvdepCore.Judge.verification.id, .required, "2026-12-31T00:00:00Z"⟩
        (digits 'd') (digits 'e')
    d1 := digits 'd'
    srcs := []
    impl := [] }

/-- The module `s` with the C files `files` (`P/A.c`: its bytes), its program at `symbol`. -/
def part (s : String) (files : List (String × ByteArray)) (symbol : String) : Part :=
  ⟨delivered s,
    { abi := `Fvdep.Abi.V1_0_0.encoder
      form := .encoder
      binding := ⟨`P.A, symbol, .direct, "initialize_P_A"⟩
      files := files.map fun f => ((f.1.splitOn ".c").headD "" |>.splitOn "/", f.2) }⟩

def two : List Part := [part "a.f" [left] "l_P_A_f", part "b.f" [righthand []] "l_P_B_f"]

/-- The bytes of a module that imports nothing + exports the calls of `names`. -/
def wasm (names : List String) : ByteArray :=
  let exports :=
    WasmT.export_ "memory" 2 0 ::
      WasmT.export_ "fvdep_alloc" 0 0 :: names.map fun n => WasmT.export_ ("fvdep_call_" ++ n) 0 1
  ⟨({ exports := WasmT.sec 7 (WasmT.leb exports.length ++ exports.flatten) } :
        WasmT.Parts).bytes.toArray⟩

/-! ## Answers -/

/-- What a run shows: its writes, the steps by name + place. -/
def trace (answer : FvdepCore.Eff → FvdepCore.Response) :
    Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .workflow (.capture ..) => ["capture"]
      | .workflow (.rows _) => ["rows"]
      | .workflow (.barrier i ..) => [s!"barrier:{i}"]
      | .workflow (.evaluate i v _ r t) => [s!"emit:{i}:{v}:{t}:{String.fromUTF8! r}"]
      | .workflow (.cbuild i v ..) => [s!"cbuild:{i}:{v}"]
      | .workflow .clock => ["clock"]
      | .workflow (.outMake o) => ["mkdir:" ++ o]
      | .workflow (.outGuard o l) => [s!"guard:{o}/{l}"]
      | .workflow (.outRemove o r) => [s!"remove:{o}/{r}"]
      | .workflow (.outPut o n _) => [s!"put:{o}/{n}"]
      | _ => ["other"]
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

/-- A digest that needs no foreign code. -/
def h (b : ByteArray) : String := toString (hash b)

/-- Step T's answer: the files + the names that they must define. -/
def emitted (found : String := "") (files : List (String × ByteArray) := []) :
    Except FvdepCore.Oracle.Cause ByteArray :=
  .ok (FvdepCore.Hash.frame "fvdep/wasm-c/1" (("found", found.toUTF8) :: files))

def ended (why : String) : Except FvdepCore.Oracle.Cause ByteArray :=
  .ok (FvdepCore.Hash.frame "fvdep/wasm-c/1" [("stop", why.toUTF8)])

/-- The C step's answer: exit `code`, the files that it framed, its first diagnostic. -/
def compiled (framed : List (String × ByteArray)) (code : Nat := 0) (diagnostic := "") :
    Except FvdepCore.Oracle.Cause CBuilt :=
  .ok ⟨{
        outcome := .exited code
        frame := .ok (.exited code) true
        exhausted := false
        diagnostic }, framed⟩

def good : Except FvdepCore.Oracle.Cause CBuilt := compiled [("x.wasm", wasm ["a_f", "b_f"])]

structure Script where
  emit : Except FvdepCore.Oracle.Cause ByteArray := emitted
  build : Except FvdepCore.Oracle.Cause CBuilt := good
  clock : String := "2026-12-31T00:00:00Z"
  make : Except String Unit := .ok ()
  guard : GuardObs := .held
  remove : Except String Unit := .ok ()
  put : String → Except String Unit := fun _ => .ok ()

def answer (s : Script) : FvdepCore.Eff → FvdepCore.Response
  | .workflow (.evaluate ..) => .workflow (.evaluate s.emit)
  | .workflow (.cbuild ..) => .workflow (.cbuild s.build)
  | .workflow .clock => .workflow (.clock s.clock)
  | .workflow (.outMake _) => .workflow (.written s.make)
  | .workflow (.outGuard ..) => .workflow (.guard s.guard)
  | .workflow (.outRemove ..) => .workflow (.written s.remove)
  | .workflow (.outPut _ n _) => .workflow (.written (s.put n))
  | .workflow (.rows _) => .workflow (.rows (.error "no rows"))
  | _ => .done

def after (s : Script) (parts : List Part := two) : List String × Option UInt32 :=
  trace (answer s) 40 (assemble h ⟨context [entry "a.f", entry "b.f"], "x", "/o", parts⟩ "/view")

/-! ## The steps of a whole run -/

def emit : String := "emit:2::600:"

def toBuild : List String := [emit, "cbuild:2:/view"]

def toClock : List String := toBuild ++ ["clock"]

def toLock : List String := toClock ++ ["mkdir:/o", "guard:/o/.fvdep-wasm.lock"]

def toFiles : List String := toLock ++ ["remove:/o/x.wasm.json"]

def infra (code detail : String) : String := s!"err:infra {code}: {detail}\n"

def notBuilt (s reason : String) : String := s!"out:NOT BUILT {s}@1.0.0: {reason}\n"

/-- The run ends in `line` with exit `code` after `before`. -/
def stops (s : Script) (before : List String) (line : String) (code : UInt32 := 2)
    (parts : List Part := two) : Bool := after s parts == (before ++ [line], some code)

def runs : List (String × (Unit → Bool)) :=
  [("build-wasm: two modules → T, C, the clock, O2 with the record last, O5's lines, exit 0",
      fun _ =>
      let (ws, r) := after {}
      r == some 0 &&
        ws.dropLast ==
          toFiles ++ ["put:/o/x.wasm", "put:/o/x.mjs", "put:/o/x.d.mts", "put:/o/x.wasm.json"] &&
        match ws.getLast? with
        | some l =>
          let ls := l.splitOn "\n"
          ls.length == 6 && ls.head? == some "out:Built /o/x.wasm for a.f@1.0.0, b.f@1.0.0" &&
            ls[1]?.any (fun x => x.startsWith "Trusted base: " && !(x.splitOn "wasm").length > 1) &&
            ls[2]? ==
              some
                ("WebAssembly delivery also trusts: wasm-build (fvdep/wasm-build/1: Lean's " ++
                  "compiler, clang, wasm-ld), wasm-runtime (fvdep/wasm-runtime/1: tested, not " ++
                  "proven), wasm-loader (tested, not proven), the engine that runs it") &&
            ls[3]? ==
              some
                ("The module imports nothing, so under WebAssembly's rules it reaches no file, " ++
                  "no network, no clock and no source of randomness")
        | none => false),
    ("build-wasm: T is asked the names that the programs use + do not define, one a line", fun _ =>
      let p := part "a.f" [cfile "A" [declares "l_Lean_g", func "l_P_A_f" ["l_Lean_g"]]] "l_P_A_f"
      (after {} [p]).1.head? == some "emit:1::600:l_Lean_g\n"),
    ("build-wasm: R4 — one path, two contents → its line, exit 2, no step", fun _ =>
      let q (b : List String) := cfile "Q" [func "l_Q_x" b]
      stops {} [] (infra "internal" "the C file P/Q.c differs between a.f and b.f") 2
          [part "a.f" [left, q []] "l_P_A_f", part "b.f" [righthand [], q ["l_Q_x"]] "l_P_B_f"] &&
        (after {}
              [part "a.f" [left, q []] "l_P_A_f", part "b.f" [righthand [], q []] "l_P_B_f"]).2 ==
          some 0),
    ("build-wasm: T — a step's own fault, an answer fvdep cannot read", fun _ =>
      stops { emit := .error ⟨.sandboxSetup, "bwrap refused"⟩ } [emit]
          (infra "sandbox_setup" "bwrap refused") &&
        stops { emit := .error ⟨.io, "the toolchain's C step failed: x"⟩ } [emit]
          (infra "io" "the toolchain's C step failed: x") &&
        stops { emit := .ok "x".toUTF8 } [emit]
          (infra "internal" "the toolchain C step gave an answer fvdep cannot read")),
    ("build-wasm: T2 — a source that gives another module, none at all", fun _ =>
      stops { emit := ended "differs Init.A" } [emit]
          (infra "toolchain" "the source of Init.A does not give the installed module") &&
        stops { emit := ended "absent Init.A" } [emit]
          (infra "toolchain" "the toolchain holds no source of Init.A")),
    ("build-wasm: S6 — T3 + S4 exit 2, a missing symbol + the module of a file by name", fun _ =>
      stops { emit := emitted "l_Gone" } [emit]
          (infra "internal" "the toolchain C step missed l_Gone") &&
        stops { emit := emitted "" [("c/Init/A.c", "x\n".toUTF8)] } [emit]
          (infra "internal"
            ("the C of Init.A has a form fvdep cannot slice: the first lines or the last ones"))),
    ("build-wasm: S6 — R5 + S5 = NOT BUILT, exit 1", fun _ =>
      stops {} [emit]
          (notBuilt "b.f"
            ("its compiled code and that of a.f both define l_Q_c; build the two as two modules"))
          1 [part "a.f" [left] "l_P_A_f", part "b.f" [righthand ["l_Q_b"]] "l_P_B_f"] &&
        stops {} ["emit:1::600:lean_not_there\n"]
          (notBuilt "a.f" "fvdep's WebAssembly runtime has no lean_not_there") 1
          [part "a.f" [cfile "A" [declares "lean_not_there", func "l_P_A_f" ["lean_not_there"]]]
              "l_P_A_f"]),
    ("build-wasm: C3 — a failure's line, another frame, a step's fault, the deadline", fun _ =>
      stops { build := compiled [] 1 "x.c:1:1: error: no" } toBuild
          (infra "internal" "the WebAssembly build step failed" ++
            "  detail: x.c:1:1: error: no\n") &&
        stops { build := compiled [("y.wasm", .empty)] } toBuild
          (infra "internal" "the WebAssembly build step framed y.wasm; expected x.wasm") &&
        stops { build := .error ⟨.sandboxSetup, "bwrap refused"⟩ } toBuild
          (infra "sandbox_setup" "the WebAssembly build step: bwrap refused") &&
        (after
              {
                build :=
                  .ok ⟨{
                        outcome := .timedOut
                        frame := .missing
                        exhausted := false
                        diagnostic := "" }, []⟩ }).2 ==
          some 2),
    ("build-wasm: M1 — bytes that are no module of ours, a call too few", fun _ =>
      stops { build := compiled [("x.wasm", "no".toUTF8)] } toBuild
          (infra "internal"
            "the built module does not start as a WebAssembly module of version 1") &&
        (after { build := compiled [("x.wasm", wasm ["a_f"])] }).2 == some 2 &&
        (after { build := compiled [("x.wasm", wasm ["a_f"])] }).1.dropLast == toBuild),
    ("build-wasm: a clock outside UTC → its line, nothing under --out", fun _ =>
      stops { clock := "" } toClock (infra "io" "the clock gave no UTC time"))]

/-! ## O2 -/

def outputs : List (String × (Unit → Bool)) :=
  [("build-wasm: O2 — the directory, its lock, the old record", fun _ =>
      stops { make := .error "no space" } (toClock ++ ["mkdir:/o"])
          (infra "io" "the output directory /o could not be created: no space") &&
        stops { guard := .busy } toLock
          ("err:Another fvdep build-wasm is writing /o. Wait for it to finish, then run the " ++
            "command again.\n") &&
        stops { guard := .nonregular .link } toLock
          (infra "io" "/o/.fvdep-wasm.lock is a link (never followed)") &&
        stops { guard := .fault "no lock" } toLock (infra "io" "no lock") &&
        stops { remove := .error "no" } toFiles
          (infra "io" "/o/x.wasm.json could not be removed: no")),
    ("build-wasm: O2 — each file's failed replace ends the run there, the record comes last",
      fun _ =>
      let files := ["x.wasm", "x.mjs", "x.d.mts", "x.wasm.json"]
      (List.range 4).all fun i =>
        let bad := files[i]?.getD ""
        stops { put := fun n => if n == bad then .error "no" else .ok () }
          (toFiles ++ (files.take (i + 1)).map ("put:/o/" ++ ·))
          (infra "io" s!"/o/{bad} could not be written: no"))]

/-! ## Every module in turn -/

def turns : List (String × (Unit → Bool)) :=
  [("build-wasm: B2 — the entries by their ids' texts, whatever order the manifest has", fun _ =>
      let want := ["base64.decode", "base64.encode", "regexp.escape"]
      let ordered (l : List String) :=
        (Deliver.byId (l.map entry)).map fun e => toString e.decl.module
      ordered ["regexp.escape", "base64.encode", "base64.decode"] == want && ordered want == want),
    ("build-wasm: D1 — this command's words", fun _ =>
      let e := entry "a.f"
      Deliver.entryRefusal word e == none &&
        Deliver.entryRefusal word { e with decl := { e.decl with shape := some .fn } } ==
          some "build-wasm builds a proof module of shape abi; fvdep.toml gives a.f shape fn"),
    ("build-wasm: D2 — the first module that is not delivered ends it", fun _ =>
      let es := [entry "a.f", entry "b.f"]
      trace (answer {}) 40 (deliveries h (context es) 0 es fun _ => .pure 7) ==
          ([notBuilt "a.f" "not delivered (no lock entry)"], some 1) &&
        trace (answer {}) 40 (deliveries h (context es) 0 [] fun _ => .pure 7) == ([], some 7)),
    ("build-wasm: the rebuilds start with the first module", fun _ =>
      trace (answer {}) 40
          (rebuilds h {} "" 0 [delivered "a.f", delivered "b.f"] fun _ => .pure 7) ==
        (["rows", infra "io" "no rows"], some 2))]

def cases : List (String × (Unit → Bool)) := runs ++ outputs ++ turns

end WasmPlanT
