import FvdepCore.Wasm.Module
import FvdepCore.Wasm.Slice

/-! Fuzz targets of the WebAssembly delivery's two readers (contract `docs/contracts/U21-wasm.md` S,
M); a violation panics.

`wasm-text`: the bytes = the items of a C file, put between the emitter's fixed lines. An accepted
reading gives every byte back but the line ends between items; a slice of that file from its first
function holds each name once + every definition that a kept text names.

`wasm-module`: the bytes = a module behind its first eight, asked for the calls that it exports. An
accepted one is refused with a byte more, a byte less, a call more. -/

namespace FvdepFuzz

open FvdepCore.CLib (bytesOf)
open FvdepCore.Wasm

/-- `l` = the items' texts in their order, line ends alone around them. -/
def covers : List CText.Item → List UInt8 → Bool
  | [], l => l.all (· == 10)
  | i :: is, l =>
    let l := l.dropWhile (· == 10)
    let t := i.text.data.toList
    t.isPrefixOf l && covers is (l.drop t.length)

/-- Each name once; each definition of the file that a kept text names is kept. -/
def closed (is : List CText.Item) (s : Slice.Cut) : Bool :=
  let names (l : List CText.Item) := Std.HashSet.ofList (l.map (·.name))
  let defined := names (is.filter (·.defines))
  let kept := names (s.kept.map (·.item))
  kept.size == s.kept.length &&
    s.kept.all fun d => (CText.runs d.text).all fun w => !defined.contains w || kept.contains w

@[export fvdep_fuzz_wasm_text]
def wasmTextTarget (b : ByteArray) : UInt8 :=
  let l := b.data.toList
  let file := (bytesOf "// a\n// b\n// c\n" ++ CText.opener ++ l ++ CText.closer).toByteArray
  match CText.read file with
  | .error _ => 0
  | .ok is =>
    if !covers is l then panic! "wasm-text: the items do not give the text back"
    else
      match is.find? (·.kind == .function) with
      | none => 0
      | some f =>
        let table : Slice.Table :=
          is.foldl (fun t i => if i.defines then t else t.insert i.name []) ∅
        match Slice.cut table [] [("A.c", file)] [⟨"a", "a", f.name, false, ["A.c"]⟩] with
        | .error _ => 0
        | .ok s =>
          if closed is s then 0 else panic! "wasm-text: the slice lacks a name, or holds one twice"

@[export fvdep_fuzz_wasm_module]
def wasmModuleTarget (b : ByteArray) : UInt8 :=
  let l := Module.magic ++ b.data.toList
  let exports :=
    match Module.sections l.length (l.drop 8) with
    | none => []
    | some ss => (Module.held ss 7 Module.oneExport).getD []
  let names := exports.filterMap fun e => String.fromUTF8? e.name.toByteArray
  let calls := names.filter fun n => n != "memory" && n != "fvdep_alloc"
  if (Module.stop calls l).isSome then 0
  else
    if (Module.stop calls (l ++ [0])).isNone then panic! "wasm-module: accepted with a byte more"
    else
      if (Module.stop calls l.dropLast).isNone then panic! "wasm-module: accepted with a byte less"
      else
        if (Module.stop ("x" :: calls) l).isNone then
          panic! "wasm-module: accepted without a call it was asked for"
        else 0

end FvdepFuzz
