import FvdepCore.Wasm

/-! The loader + its types (contract `docs/contracts/U21-wasm.md` L; residue `wasm-loader`: tested,
not proven). `loader.mjs` beside this module = the code, the same in every build; a build puts its
head + the list of its programs in the place of the file's first line. -/

namespace FvdepCore.Wasm.Loader

/-- What a build says of a program: its id + version, its export, its form. -/
structure Program where
  id : String
  version : String
  call : String
  shape : Shape

def shapeText : Shape → String
  | .encoder => "encoder"
  | .decoder => "decoder"
  | .utf16le => "utf16le"

def Program.line (p : Program) : String := s!"{p.id}@{p.version}, shape {shapeText p.shape}"

/-- `loader.mjs`; its first line = an empty list of programs. -/
def file : String := include_str "loader.mjs"

/-- The code after the first line. -/
def code : String := "\n".intercalate ((file.splitOn "\n").drop 1)

/-- The lines that a reader of the file needs first: the contracts, what is trusted, the record, how
a host gets the bytes, the licences. -/
def head (name : String) (ps : List Program) : List String :=
  ["// Made by \"fvdep build-wasm\" (https://github.com/veriformatics/fvdep).", "//",
      s!"// The programs of {moduleFile name}. A Lean implementation of each is proven against its",
      "// contract:"] ++
    ps.map (fun p => s!"//   {p.line}") ++
    ["// These parts stand between that proof and your call. They are trusted, not proven:",
      "// Lean's compiler, clang, wasm-ld, fvdep's WebAssembly runtime, this file, the engine.",
      "//", s!"// {recordFile name} names the proofs, holds the SHA-256 of this file, of",
      s!"// {moduleFile name} and of {typesFile name}, and says what built them.", "//",
      "// Node.js:   const programs = instantiate(readFileSync(\"" ++ moduleFile name ++ "\"));",
      "// A browser: const programs = instantiate(",
      "//              await " ++ "WebAssembly.compileStreaming(fetch(\"" ++ moduleFile name ++
        "\")));"] ++
    (ps.head?.map fun p => s!"// Then:      programs[\"{p.id}\"](input)").toList ++
    ["//",
      s!"// {moduleFile name} holds compiled parts of Lean's library (Apache-2.0) and of fvdep",
      "// (Apache-2.0 WITH LLVM-exception); the code of the programs' project has the licence that",
      "// its publisher gives.", ""]

/-- L1: `<name>.mjs`. -/
def loaderText (name : String) (ps : List Program) : String :=
  "\n".intercalate (head name ps) ++ "\nconst programs = [\n" ++
    String.join (ps.map fun p => s!"  [\"{p.id}\", \"{p.call}\", \"{shapeText p.shape}\"],\n") ++
    "];\n" ++
    code

/-- L2: a function's type. -/
def typeOf : Shape → String
  | .encoder => "(bytes: Uint8Array) => string"
  | .decoder => "(text: string) => Uint8Array | null"
  | .utf16le => "(text: string) => string"

/-- L5: `<name>.d.mts`. -/
def typesText (name : String) (ps : List Program) : String :=
  "/**\n" ++ s!" * The programs of {moduleFile name}, each under its contract's id.\n" ++
    s!" * `source`: a `WebAssembly.Module`, or the bytes of {moduleFile name} as an\n" ++
    " * `ArrayBuffer` or a `Uint8Array`.\n */\nexport function instantiate(source: object): {\n" ++
    String.join
      (ps.map fun p => s!"  /** {p.line} */\n  readonly \"{p.id}\": {typeOf p.shape};\n") ++
    "};\n"

end FvdepCore.Wasm.Loader
