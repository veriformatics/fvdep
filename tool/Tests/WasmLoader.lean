import FvdepCore.Wasm.Loader

/-! The loader + its types as texts (contract `docs/contracts/U21-wasm.md` L, N1): the code that
stands in every build = its file, the list of the programs in the place of the file's first line,
the head, the types. What the code does = the suite's (`tests/wasm`: it runs the written files). -/

namespace WasmLoaderT

open FvdepCore.Wasm FvdepCore.Wasm.Loader

def pair : List Program :=
  [⟨"base64.decode", "1.1.0", "fvdep_call_base64_decode", .decoder⟩,
    ⟨"regexp.escape", "2.0.0", "fvdep_call_regexp_escape", .utf16le⟩]

def one : List Program := [⟨"base64.encode", "1.0.0", "fvdep_call_base64_encode", .encoder⟩]

def pairHead : String :=
  "// Made by \"fvdep build-wasm\" (https://github.com/veriformatics/fvdep).\n" ++ "//\n" ++
    "// The programs of demo.wasm. A Lean implementation of each is proven against its\n" ++
    "// contract:\n" ++
    "//   base64.decode@1.1.0, shape decoder\n" ++
    "//   regexp.escape@2.0.0, shape utf16le\n" ++
    "// These parts stand between that proof and your call. They are trusted, not proven:\n" ++
    "// Lean's compiler, clang, wasm-ld, fvdep's WebAssembly runtime, this file, the engine.\n" ++
    "//\n" ++
    "// demo.wasm.json names the proofs, holds the SHA-256 of this file, of\n" ++
    "// demo.wasm and of demo.d.mts, and says what built them.\n" ++
    "//\n" ++
    "// Node.js:   const programs = instantiate(readFileSync(\"demo.wasm\"));\n" ++
    "// A browser: const programs = instantiate(\n" ++
    "//              await WebAssembly.compileStreaming(fetch(\"demo.wasm\")));\n" ++
    "// Then:      programs[\"base64.decode\"](input)\n" ++
    "//\n" ++
    "// demo.wasm holds compiled parts of Lean's library (Apache-2.0) and of fvdep\n" ++
    "// (Apache-2.0 WITH LLVM-exception); the code of the programs' project has the licence " ++
    "that\n" ++
    "// its publisher gives.\n\n"

def pairList : String :=
  "const programs = [\n" ++ "  [\"base64.decode\", \"fvdep_call_base64_decode\", \"decoder\"],\n" ++
    "  [\"regexp.escape\", \"fvdep_call_regexp_escape\", \"utf16le\"],\n" ++
    "];\n"

def pairTypes : String :=
  "/**\n" ++ " * The programs of demo.wasm, each under its contract's id.\n" ++
    " * `source`: a `WebAssembly.Module`, or the bytes of demo.wasm as an\n" ++
    " * `ArrayBuffer` or a `Uint8Array`.\n" ++
    " */\n" ++
    "export function instantiate(source: object): {\n" ++
    "  /** base64.decode@1.1.0, shape decoder */\n" ++
    "  readonly \"base64.decode\": (text: string) => Uint8Array | null;\n" ++
    "  /** regexp.escape@2.0.0, shape utf16le */\n" ++
    "  readonly \"regexp.escape\": (text: string) => string;\n" ++
    "};\n"

def cases : List (String × (Unit → Bool)) :=
  [("wasm loader: a build = its head, one line a program, the code of the file", fun _ =>
      loaderText "demo" pair == pairHead ++ pairList ++ code),
    ("wasm loader: an encoder's row", fun _ =>
      ((loaderText "x" one).splitOn
            ("\nconst programs = [\n  [\"base64.encode\", \"fvdep_call_base64_encode\", " ++
              "\"encoder\"],\n];\n")).length ==
        2),
    ("wasm loader: the types of a decoder + of a string function", fun _ =>
      typesText "demo" pair == pairTypes),
    ("wasm loader: the type of an encoder", fun _ =>
      ((typesText "x" one).splitOn
            ("  /** base64.encode@1.0.0, shape encoder */\n" ++
              "  readonly \"base64.encode\": (bytes: Uint8Array) => string;\n")).length ==
        2),
    ("wasm loader: the first line of the file is the empty list, the code names no other one",
      fun _ =>
      file == "const programs = [];\n" ++ code && (code.splitOn "const programs").length == 1 &&
        (code.splitOn "export function instantiate(source) {").length == 2)]

def ioCases : List (String × IO Bool) :=
  [("wasm loader: the embedded code = loader.mjs byte for byte", do
      return file == (← IO.FS.readFile ("FvdepCore" / "Wasm" / "loader.mjs")))]

end WasmLoaderT
