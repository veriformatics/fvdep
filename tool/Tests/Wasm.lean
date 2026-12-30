import FvdepCore.Json.Decode
import FvdepCore.Wasm
import FvdepCore.Wasm.Module
import FvdepCore.Wasm.Slice

/-! U21's pure core on examples (contract `docs/contracts/U21-wasm.md` N1): the theorems say what an
accepted input holds, never that one is accepted → here = the inputs that must pass, + each refusal
by its cause. The C = the emitter's form in small. -/

namespace WasmT

open FvdepCore.Ids FvdepCore.Wasm FvdepCore.Wasm.CText FvdepCore.Wasm.Slice

def u (s : String) : Bytes := s.toUTF8.data.toList

/-! ## Emitted C -/

/-- The initializer of module `m`; `phase` = "" or "runtime_", `imports` = whole names. -/
def starter (m : String) (imports sets : List String) (phase := "")
    (run := "lean_initialize_runtime_module();\n") : String :=
  s!"LEAN_EXPORT lean_object* {phase}initialize_{m}(uint8_t builtin) " ++
    "{\nlean_object * res;\n" ++
    s!"if (_G_{phase}initialized) return lean_io_result_mk_ok(lean_box(0));\n" ++
    s!"_G_{phase}initialized = true;\n" ++
    run ++
    String.join
      (imports.map fun i =>
        s!"res = {i}(builtin);\n" ++
          "if (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n") ++
    String.join sets ++
    "return lean_io_result_mk_ok(lean_box(0));\n}"

def sets (x : String) (marked := true) : String :=
  s!"{x} = _init_{x}();\n" ++ if marked then s!"lean_mark_persistent({x});\n" else ""

def opening : String :=
  "#include <lean/lean.h>\n#if defined(__clang__)\n" ++
    "#pragma clang diagnostic ignored \"-Wunused-parameter\"\n" ++
    "#pragma clang diagnostic ignored \"-Wunused-label\"\n" ++
    "#elif defined(__GNUC__) && !defined(__CLANG__)\n" ++
    "#pragma GCC diagnostic ignored \"-Wunused-parameter\"\n" ++
    "#pragma GCC diagnostic ignored \"-Wunused-label\"\n" ++
    "#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n#endif\n" ++
    "#ifdef __cplusplus\nextern \"C\" {\n#endif\n"

def around (m : String) (body : String) : ByteArray :=
  (s!"// Lean compiler output\n// Module: {m}\n// Imports: public import Init\n" ++ opening ++
      body ++
      "#ifdef __cplusplus\n}\n#endif\n").toUTF8

/-- A file `P/<m>.c`: its items, then the initializer that sets the constants `consts`. -/
def cfile (m : String) (items : List String) (consts : List String := []) : File :=
  (s!"P/{m}.c",
    around s!"P.{m}"
      (String.join (items.map (· ++ "\n")) ++ "lean_object* initialize_Init(uint8_t builtin);\n" ++
        "static bool _G_initialized = false;\n" ++
        starter s!"P_{m}" ["initialize_Init"] consts ++
        "\n"))

/-- A function whose body calls or reads the names. -/
def func (f : String) (uses : List String) (head := "LEAN_EXPORT") : String :=
  s!"{head} lean_object* {f}(lean_object* x_1)" ++ "{\n_start:\n{\nlean_object* x_2; \n" ++
    String.join (uses.map fun g => s!"x_2 = {g}(x_1);\n") ++
    "return x_2;\n}\n}"

def making (x : String) (uses : List String) : String :=
  s!"static lean_object* _init_{x}(void)" ++ "{\n_start:\n{\nlean_object* x_1; \n" ++
    String.join (uses.map fun g => s!"x_1 = {g};\n") ++
    "return x_1;\n}\n}"

def declares (f : String) : String := s!"lean_object* {f}(lean_object*);"

def row (id symbol : String) (paths : List String) (refuses := false) : Row :=
  ⟨id, (id.toList.map fun c => if c == '.' then '_' else c) |> String.ofList, u symbol, refuses,
    paths⟩

/-- A table: these functions run, those need the missing one beside them. -/
def table (has : List String) (lacking : List (String × String) := []) : Table :=
  Std.HashMap.ofList (has.map (fun f => (u f, [])) ++ lacking.map fun p => (u p.1, u p.2))

def names (s : Cut) : List String := s.kept.map fun d => nameText d.name

def stopOf (r : Except Stop Cut) :
    Option Stop := match r with
  | .ok _ => none
  | .error e => some e

/-! ## One program -/

/-- A text whose literal holds braces, a semicolon, an escape + the name of another function. -/
def literal : String :=
  "static const lean_string_object l_P_A_s_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
    ".m_other = 0, .m_tag = 249}, .m_size = 9, .m_data = \"}{;\\\"l_P_A_named\"};"

def fileA : File :=
  cfile "A"
    [declares "lean_string_length", declares "l_P_B_g", "extern lean_object* l_P_B_late;", literal,
      "static const lean_object* l_P_A_s = (const lean_object*)&l_P_A_s_value;",
      func "l_P_A_named" [], func "l_P_A_unused" ["l_P_B_unused"],
      func "l_P_A_f" ["l_P_B_g", "lean_string_length", "l_P_A_s", "l_P_B_late"]]

/-- `late` needs `early` through `h`; the initializer names them the other way round. -/
def fileB : File :=
  cfile "B"
    ["LEAN_EXPORT lean_object* l_P_B_late;", "static uint8_t l_P_B_early;",
      "static lean_once_cell_t l_P_B_lazy_once = LEAN_ONCE_CELL_INITIALIZER;",
      "static lean_object* l_P_B_lazy;", making "l_P_B_lazy" [],
      func "l_P_B_h" ["l_P_B_early"] "static", making "l_P_B_late" ["l_P_B_h"],
      making "l_P_B_early" [], func "l_P_B_unused" [],
      func "l_P_B_g" ["lean_obj_once(&l_P_B_lazy, &l_P_B_lazy_once, _init_l_P_B_lazy)"]]
    [sets "l_P_B_late", sets "l_P_B_early" false]

def both : List String := ["P/A.c", "P/B.c"]

def runtime : Table := table ["lean_string_length", "lean_obj_once"]

def one : Except Stop Cut := cut runtime [] [fileA, fileB] [row "p.f" "l_P_A_f" both true]

/-- The text's part after the last function: the start + its lines. -/
def startLines (s : Cut) : String := nameText (s.start.flatMap setLines)

def holds (part : String) (whole : Bytes) : Bool := FvdepCore.CLib.occurs (u part) whole

def slices : List (String × (Unit → Bool)) :=
  [("wasm slice: what the program reaches, a name in a literal too, + nothing else", fun _ =>
      match one with
      | .ok s =>
        names s ==
          ["l_P_A_s_value", "l_P_A_s", "l_P_A_named", "l_P_A_f", "l_P_B_late", "l_P_B_early",
            "l_P_B_lazy_once", "l_P_B_lazy", "_init_l_P_B_lazy", "l_P_B_h", "_init_l_P_B_late",
            "_init_l_P_B_early", "l_P_B_g"]
      | .error _ => false),
    ("wasm slice: the start sets a constant after the one that its maker reaches", fun _ =>
      match one with
      | .ok s => startLines s == sets "l_P_B_early" false ++ sets "l_P_B_late"
      | .error _ => false),
    ("wasm slice: the text = the runtime's declarations, own ones, each text whole, the start",
      fun _ =>
      match one with
      | .ok s =>
        let t := s.text
        (s.declared.map nameText == [declares "lean_string_length"]) &&
          holds "#undef LEAN_EXPORT\n#define LEAN_EXPORT static\n" t &&
          holds "\nLEAN_EXPORT lean_object* l_P_A_f(lean_object* x_1);\n" t &&
          holds ("\n" ++ literal ++ "\n") t &&
          holds "\nstatic void fv_start_constants(void) {\nl_P_B_early = _init_l_P_B_early();\n"
            t &&
          !holds "unused" t &&
          !holds "initialize_" t &&
          s.entries == u "FV_PROGRAM(p_f, l_P_A_f, 1)\n"
      | .error _ => false),
    ("wasm slice: `runtime_initialize_` sets the constants where a file has it", fun _ =>
      let f : File :=
        ("P/C.c",
          around "P.C"
            ("static lean_object* l_P_C_x;\n" ++ making "l_P_C_x" [] ++ "\n" ++
              func "l_P_C_f" ["l_P_C_x"] ++
              "\n" ++
              starter "P_C" ["runtime_initialize_Init"] [sets "l_P_C_x"] "runtime_" ++
              "\n" ++
              "LEAN_EXPORT lean_object* initialize_P_C(uint8_t builtin) {\nreturn 0;\n}\n"))
      match cut ∅ [] [f] [row "p.f" "l_P_C_f" ["P/C.c"]] with
      | .ok s => startLines s == sets "l_P_C_x"
      | .error _ => false),
    ("wasm slice: an initializer of another form stops the programs that need its file alone",
      fun _ =>
      let ask (start : String) (symbol := "l_P_D_f") :=
        let odd : File := ("P/D.c", around "P.D" (func "l_P_D_f" [] ++ "\n" ++ start ++ "\n"))
        stopOf (cut runtime [] [fileA, fileB, odd] [row "p.f" symbol (both ++ ["P/D.c"])])
      let refused := some (Stop.form "P/D.c" "its initializer")
      let effect := starter "P_D" ["initialize_Init"] ["res = l_P_D_run();\nl_P_D_ref = res;\n"]
      ask (starter "P_D" ["initialize_Init"] []) == none &&
        ask (starter "P_D" [] [] "" "lean_initialize();\n") == none &&
        ask effect "l_P_A_f" == none &&
        [effect, starter "P_D" ["side_effect"] [], starter "P_D" ["runtime_initialize_Init"] [],
              starter "P_D" [] [] "" "", starter "P_D" [] [] "" "side_effect();\n",
              starter "P_D" [] [] "meta_", starter "P_D" [] [" = _init_();\n"]].all
          fun s => ask s == refused)]

/-! ## Refusals -/

def small (items : List String) (consts : List String := []) (symbol := "l_P_A_f")
    (t : Table := ∅) : Option Stop :=
  stopOf (cut t [] [cfile "A" items consts] [row "p.f" symbol ["P/A.c"]])

def refusals : List (String × (Unit → Bool)) :=
  [("wasm slice: other first lines → a refusal", fun _ =>
      stopOf (cut ∅ [] [("P/A.c", "int x;\n".toUTF8)] [row "p.f" "x" ["P/A.c"]]) ==
        some (.form "P/A.c" "the first lines or the last ones")),
    ("wasm slice: a byte outside the emitter's alphabet → a refusal with its line", fun _ =>
      small ["static uint8_t a; /* a comment */", func "l_P_A_f" []] ==
          some (.form "P/A.c" " /* a comment */") &&
        small ["#define l_P_A_f x"] == some (.form "P/A.c" "#define l_P_A_f x") &&
        small [func "l_P_A_f" ["'a'"]] ==
          some (.form "P/A.c" "LEAN_EXPORT lean_object* l_P_A_f(lean_object* x_1){")),
    ("wasm slice: a literal or a block without an end → a refusal", fun _ =>
      small ["static const lean_string_object l_P_A_s = {.m_data = \"a};", func "l_P_A_f" []] ==
          some (.form "P/A.c" "static const lean_string_object l_P_A_s = {.m_data = \"a};") &&
        (small ["static lean_object* l_P_A_f(lean_object* x_1){\n{\n}"]).isSome),
    ("wasm slice: what C reads as another item than its name says → a refusal with its line",
      fun _ =>
      ["static uint8_t (l_P_A_x);", "static uint8_t(l_P_A_x);", " extern uint8_t l_P_A_x;",
            "static uint8_t l_P_A_x = 1, l_P_A_y = 2;", "static uint8_t l_P_A_x, l_P_A_y;",
            "static int l_P_A_x;", "static uint8_t l_P_A_x=1;", "static uint8_t l_P_A_x = l_y + 1;",
            "static uint8_t l_P_A_g({}", "static uint8_t l_P_A_g(uint8_t (x)){return x;}",
            "uint8_t l_P_A_g(uint8_t x){return x;}", "uint8_t l_P_A_x = 1;", "uint8_t l_P_A_x;"].all
        fun s => small [s, func "l_P_A_f" []] == some (.form "P/A.c" s)),
    ("wasm slice: a line end of C where the emitter writes none → a refusal", fun _ =>
      let file (comment item : String) : File :=
        let (path, bytes) := cfile "A" [item, func "l_P_A_f" []]
        (path, ((String.fromUTF8! bytes).replace "// Lean compiler output" comment).toUTF8)
      let ask (comment : String) (item := declares "lean_a") :=
        stopOf (cut ∅ [] [file comment item] [row "p.f" "l_P_A_f" ["P/A.c"]])
      let first := some (Stop.form "P/A.c" "the first lines or the last ones")
      let text (s : String) :=
        "static const lean_string_object l_P_A_s = {.m_data = \"" ++ s ++ "\"};"
      ask "// a" == none && ask "// a\rint x;" == first && ask "// a\\" == first &&
        ask "// a" (text "a\\\"b") == none &&
        (ask "// a" (text "a\rb")).isSome &&
        (ask "// a" (text "a\\\nb")).isSome),
    ("wasm slice: one name in two files of one program → a refusal", fun _ =>
      let g := cfile "B" [func "l_P_A_f" []]
      stopOf (cut ∅ [] [cfile "A" [func "l_P_A_f" []], g] [row "p.f" "l_P_A_f" both]) ==
          some (.form "P/A.c" "a second definition of l_P_A_f") &&
        stopOf (cut ∅ [] [cfile "A" [func "l_P_A_f" []], g] [row "p.f" "l_P_A_f" ["P/A.c"]]) ==
          none),
    ("wasm slice: a constant without its maker, a variable without a value → refusals", fun _ =>
      small ["static lean_object* l_P_A_x;", func "l_P_A_f" ["l_P_A_x"]] [sets "l_P_A_x"] ==
          some (.form "P/A.c" "no maker for l_P_A_x") &&
        small ["static lean_object* l_P_A_x;", func "l_P_A_f" ["l_P_A_x"]] ==
          some (.form "P/A.c" "no value for l_P_A_x") &&
        small
            ["static lean_object* l_P_A_x;", making "l_P_A_x" [],
              func "l_P_A_f" ["l_P_A_x", "_init_l_P_A_x"]] ==
          some (.form "P/A.c" "no value for l_P_A_x") &&
        small
            ["static uint8_t l_P_A_x_once = 0;", "static lean_object* l_P_A_x;",
              making "l_P_A_x" [], func "l_P_A_f" ["l_P_A_x", "l_P_A_x_once", "_init_l_P_A_x"]] ==
          some (.form "P/A.c" "no value for l_P_A_x")),
    ("wasm slice: a maker that is no function makes no value → refusals", fun _ =>
      let items :=
        ["static lean_object* l_P_A_x;", "static uint8_t _init_l_P_A_x = 0;",
          "static lean_once_cell_t l_P_A_x_once = LEAN_ONCE_CELL_INITIALIZER;",
          func "l_P_A_f" ["l_P_A_x", "l_P_A_x_once", "_init_l_P_A_x"]]
      small items [sets "l_P_A_x"] == some (.form "P/A.c" "no maker for l_P_A_x") &&
        small items == some (.form "P/A.c" "no value for l_P_A_x")),
    ("wasm slice: a constant that needs itself, alone or through another → a refusal", fun _ =>
      small
            ["static lean_object* l_P_A_x;", making "l_P_A_x" ["l_P_A_x"],
              func "l_P_A_f" ["l_P_A_x"]]
            [sets "l_P_A_x"] ==
          some (.form "P/A.c" "a constant that needs itself, l_P_A_x") &&
        (small
            ["static lean_object* l_P_A_x;", "static lean_object* l_P_A_y;",
              making "l_P_A_x" ["l_P_A_y"], making "l_P_A_y" ["l_P_A_x"],
              func "l_P_A_f" ["l_P_A_x"]]
            [sets "l_P_A_x", sets "l_P_A_y"]).isSome),
    ("wasm slice: T3 — a name that no file defines, asked for or a program's own", fun _ =>
      stopOf
            (cut runtime [u "l_P_A_f", u "l_Std_gone"] [fileA, fileB] [row "p.f" "l_P_A_f" both]) ==
          some (.missed (u "l_Std_gone")) &&
        small [func "l_P_A_g" []] == some (.missed (u "l_P_A_f"))),
    ("wasm slice: S5 — a function that the runtime lacks, by its name or behind an inline one",
      fun _ =>
      let ask (t : Table) :=
        small [declares "lean_b", declares "lean_a", func "l_P_A_f" ["lean_b", "lean_a"]] []
          "l_P_A_f" t
      ask (table ["lean_a", "lean_b"]) == none && ask ∅ == some (.lacks "p.f" (u "lean_a")) &&
        ask (table ["lean_a"]) == some (.lacks "p.f" (u "lean_b")) &&
        ask (table [] [("lean_a", "lean_z"), ("lean_b", "lean_y")]) ==
          some (.lacks "p.f" (u "lean_y")) &&
        small [func "l_P_A_f" ["lean_inline"]] [] "l_P_A_f" (table [] [("lean_inline", "floor")]) ==
          some (.lacks "p.f" (u "floor")) &&
        small [func "l_P_A_f" ["lean_inline"]] [] "l_P_A_f" (table ["lean_inline"]) == none)]

/-! ## Several programs -/

def left : File :=
  cfile "A"
    [func "l_P_A_f" ["l_Q_z", "l_Q_c", "l_Q_b"], func "l_Q_b" [], func "l_Q_c" [], func "l_Q_z" []]

/-- `b` as in `left`, `c` + `z` in other forms. -/
def righthand (c : List String) : File :=
  cfile "B"
    [func "l_P_B_f" ["l_Q_z", "l_Q_c", "l_Q_b"], func "l_Q_b" [], func "l_Q_c" c, func "l_Q_z" c]

def two (f : File) : Except Stop Cut :=
  cut ∅ [] [left, f] [row "a.f" "l_P_A_f" ["P/A.c"], row "b.f" "l_P_B_f" ["P/B.c"]]

def several : List (String × (Unit → Bool)) :=
  [("wasm slice: two programs that mean one thing by a name share it, once", fun _ =>
      match two (righthand []) with
      | .ok s =>
        names s == ["l_P_A_f", "l_Q_b", "l_Q_c", "l_Q_z", "l_P_B_f"] &&
          s.entries == u "FV_PROGRAM(a_f, l_P_A_f, 0)\nFV_PROGRAM(b_f, l_P_B_f, 0)\n"
      | .error _ => false),
    ("wasm slice: R5 — two forms of a name: the first name by text, the later program, the first",
      fun _ => stopOf (two (righthand ["l_Q_b"])) == some (.clash "b.f" "a.f" (u "l_Q_c"))),
    ("wasm slice: a name that one program lacks + another defines → a refusal", fun _ =>
      let b := cfile "B" [declares "l_Q_b", func "l_P_B_f" ["l_Q_b"]]
      stopOf
          (cut (table ["l_Q_b"]) [] [left, b]
            [row "a.f" "l_P_A_f" ["P/A.c"], row "b.f" "l_P_B_f" ["P/B.c"]]) ==
        some (.form "P/A.c" "a name of two programs, l_Q_b")),
    ("wasm slice: the names asked of the toolchain = declared + defined in no file of the program",
      fun _ =>
      match request [fileA, fileB] [row "p.f" "l_P_A_f" both],
        request [fileA, fileB] [row "p.f" "l_P_A_f" ["P/A.c"]] with
      | .ok a, .ok b =>
        a.map nameText == ["lean_string_length", "initialize_Init"] &&
          b.map nameText == ["lean_string_length", "l_P_B_g", "l_P_B_late", "initialize_Init"]
      | _, _ => false)]

/-! ## Names -/

def ids (l : List String) : List ModuleId := l.filterMap ModuleId.parse

def nameCases : List (String × (Unit → Bool)) :=
  let long (n : Nat) := String.ofList ('a' :: List.replicate (n - 1) 'b')
  [("wasm names: the rule at its edges", fun _ =>
      ["a", "z9_-", "a-", long 64].all nameOk &&
        !["", "A", "9a", "_a", "-a", "a.b", "a b", "aé", "a/b", "a\n", long 65].any nameOk),
    ("wasm names: --name, the default for one id, none for several or a longer one", fun _ =>
      let far := "base64." ++ long 60
      buildName (some "x") (ids ["base64.encode", "base64.decode"]) == some "x" &&
        buildName (some "X") (ids ["base64.encode"]) == none &&
        buildName none (ids ["base64.encode"]) == some "fvdep_base64_encode" &&
        buildName none (ids ["base64.encode", "base64.decode"]) == none &&
        buildName none [] == none &&
        (ids [far]).length == 1 &&
        buildName none (ids [far]) == none),
    ("wasm names: the ids by their texts, in whatever order they come", fun _ =>
      let want := ["base64.decode", "base64.encode", "regexp.escape"]
      (sorted (ids ["regexp.escape", "base64.encode", "base64.decode"])).map toString == want &&
        (sorted (ids want)).map toString == want),
    ("wasm names: the forms of the ABI shapes", fun _ =>
      shapeOf `Fvdep.Abi.V1_0_0.encoder == some .encoder &&
        shapeOf `Fvdep.Abi.V1_0_0.decoder == some .decoder &&
        shapeOf `Fvdep.Abi.V1_1_0.utf16le == some .utf16le &&
        shapeOf `Fvdep.Abi.V1_1_0.decoder == none &&
        shapeOf .anonymous == none),
    ("wasm record: interface §6's bytes, read back", fun _ =>
      let r : Record :=
        { built := "2027-01-02T03:04:05Z"
          fvdep := "0.1.0"
          libraryCommit := "c"
          loader := "l"
          modules := [⟨"base64.encode", "r", "Fvdep.Abi.V1_0_0.encoder", "1.1.0"⟩]
          name := "b"
          types := "t"
          verificationProfile := "v"
          wasm := "w" }
      let want :=
        "{\"built\":\"2027-01-02T03:04:05Z\",\"fvdep\":\"0.1.0\",\"library_commit\":\"c\"," ++
          "\"loader\":\"l\",\"modules\":[{\"module\":\"base64.encode\",\"receipt\":\"r\"," ++
          "\"shape\":\"Fvdep.Abi.V1_0_0.encoder\",\"version\":\"1.1.0\"}],\"name\":\"b\"," ++
          "\"recipe\":\"fvdep/wasm-build/1\",\"runtime\":\"fvdep/wasm-runtime/1\"," ++
          "\"schema\":1,\"types\":\"t\",\"verification_profile\":\"v\",\"wasm\":\"w\"}\n"
      encodeRecord r == want.toUTF8 &&
        match FvdepCore.Json.decode (encodeRecord r) with
        | .ok v => v == r.toJson
        | .error _ => false)]

/-! ## The module reader -/

def leb (n : Nat) : Bytes :=
  if n < 128 then [n.toUInt8] else [(n % 128 + 128).toUInt8, (n / 128).toUInt8]

def sec (id : UInt8) (l : Bytes) : Bytes := id :: leb l.length ++ l

def export_ (name : String) (kind : UInt8) (i : Nat) : Bytes :=
  leb (u name).length ++ u name ++ kind :: leb i

/-- The parts of a module of one program: types, functions, memory, exports, code. -/
structure Parts where
  start : Bytes := [0, 97, 115, 109, 1, 0, 0, 0]
  types : Bytes := sec 1 [2, 96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127]
  functions : Bytes := sec 3 [2, 0, 1]
  memory : Bytes := sec 5 ([1, 1, 17] ++ [128, 128, 2])
  exports : Bytes :=
    sec 7 (3 :: export_ "memory" 2 0 ++ export_ "fvdep_alloc" 0 0 ++ export_ "fvdep_call_a" 0 1)
  code : Bytes := sec 10 [2, 2, 0, 11, 2, 0, 11]

def Parts.bytes (p : Parts) : Bytes :=
  p.start ++ p.types ++ p.functions ++ p.memory ++ p.exports ++ p.code

def says (b : Bytes) (calls : List String := ["fvdep_call_a"]) : Option String :=
  Module.stop calls b

def moduleCases : List (String × (Unit → Bool)) :=
  let ok : Parts := {}
  let form := some "has a memory, types, functions or exports of another form"
  let order := some "holds a section that it must not have, twice or in another order"
  let bounds := some "has a memory with other bounds"
  let others := some "exports other names"
  let kinds := some "exports a name with another kind or type"
  let ends := some "ends inside a section"
  let exporting (l : List Bytes) : Bytes :=
    ({ ok with exports := sec 7 (leb l.length ++ l.flatten) }).bytes
  let memory := export_ "memory" 2 0
  let alloc := export_ "fvdep_alloc" 0 0
  let call := export_ "fvdep_call_a" 0 1
  [("wasm module: the contract's module, with every section that it can have", fun _ =>
      says ok.bytes == none &&
        says
            (ok.start ++ ok.types ++ ok.functions ++ sec 4 [0] ++ ok.memory ++ sec 6 [0] ++
              ok.exports ++
              sec 9 [0] ++
              sec 12 [0] ++
              ok.code ++
              sec 11 [0]) ==
          none &&
        says (exporting [call, alloc, memory]) == none),
    ("wasm module: another start, a cut, bytes after the last section", fun _ =>
      says [] == some "does not start as a WebAssembly module of version 1" &&
        says ({ ok with start := [0, 97, 115, 109, 13, 0, 1, 0] }).bytes ==
          some "does not start as a WebAssembly module of version 1" &&
        (List.range ok.bytes.length).all
          (fun n => n + ok.code.length == ok.bytes.length || (says (ok.bytes.take n)).isSome) &&
        says (ok.bytes ++ [0]) == ends &&
        says (ok.bytes ++ [0, 0]) == order),
    ("wasm module: a section missing, twice, moved", fun _ =>
      says ({ ok with types := [] }).bytes == form &&
        says ({ ok with functions := [] }).bytes == form &&
        says ({ ok with memory := [] }).bytes == form &&
        says ({ ok with exports := [] }).bytes == form &&
        says ({ ok with memory := ok.memory ++ ok.memory }).bytes == order &&
        says (ok.start ++ ok.functions ++ ok.types ++ ok.memory ++ ok.exports ++ ok.code) ==
          order &&
        says
            (ok.start ++ ok.types ++ ok.functions ++ ok.memory ++ ok.exports ++ sec 11 [0] ++
              ok.code) ==
          order),
    ("wasm module: an import, a start, a custom, a tag, an unknown section", fun _ =>
      says ({ ok with types := ok.types ++ sec 2 [0] }).bytes == order &&
        says ({ ok with code := sec 8 [0] ++ ok.code }).bytes == order &&
        says ({ ok with code := ok.code ++ sec 0 [1, 97] }).bytes == order &&
        says ({ ok with memory := ok.memory ++ sec 13 [0] }).bytes == order &&
        says ({ ok with code := ok.code ++ sec 14 [0] }).bytes == order),
    ("wasm module: no memory's maximum, a shared, a 64-bit, a second or a larger memory", fun _ =>
      let mem (l : Bytes) := says ({ ok with memory := sec 5 l }).bytes
      mem [1, 0, 17] == form && mem ([1, 3, 17] ++ [128, 128, 2]) == form &&
        mem ([1, 5, 17] ++ [128, 128, 2]) == form &&
        mem [0] == form &&
        mem [2, 1, 1, 2, 1, 1, 2] == form &&
        mem ([1, 1, 17] ++ [129, 128, 2]) == bounds &&
        mem [1, 1, 17, 16] == bounds &&
        mem [1, 1, 17, 17] == none &&
        mem [1, 1, 17, 17, 0] == form),
    ("wasm module: numbers of more than 32 bits or five bytes", fun _ =>
      let mem (l : Bytes) := says ({ ok with memory := sec 5 (1 :: 1 :: 17 :: l) }).bytes
      mem [145, 128, 128, 128, 0] == none && mem [145, 128, 128, 128, 16] == form &&
        mem [145, 128, 128, 128, 128, 0] == form),
    ("wasm module: an export less, more, twice, of another kind, place or type", fun _ =>
      says (exporting [memory, alloc]) == others &&
        says (exporting [memory, alloc, call, export_ "more" 0 1]) == others &&
        says (exporting [memory, alloc, call, call]) == others &&
        says (exporting [memory, alloc, export_ "fvdep_call_b" 0 1]) == others &&
        says ok.bytes ["fvdep_call_a", "fvdep_call_b"] == others &&
        says (exporting [memory, alloc, call, call]) ["fvdep_call_a", "fvdep_call_a"] == others &&
        says (exporting [memory, alloc, memory]) ["memory"] == others &&
        says (exporting [export_ "memory" 0 0, alloc, call]) == kinds &&
        says (exporting [export_ "memory" 2 1, alloc, call]) == kinds &&
        says (exporting [memory, alloc, export_ "fvdep_call_a" 0 0]) == kinds &&
        says (exporting [memory, export_ "fvdep_alloc" 0 1, call]) == kinds &&
        says (exporting [memory, alloc, export_ "fvdep_call_a" 0 2]) == kinds &&
        says (exporting [memory, alloc, export_ "fvdep_call_a" 3 1]) == kinds &&
        says ({ ok with types := sec 1 [2, 96, 1, 127, 1, 127, 96, 2, 127, 126, 1, 127] }).bytes ==
          kinds)]

def cases : List (String × (Unit → Bool)) :=
  nameCases ++ slices ++ refusals ++ several ++ moduleCases

end WasmT
