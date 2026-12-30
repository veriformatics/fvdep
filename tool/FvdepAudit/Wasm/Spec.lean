import FvdepAudit.CLib.Spec
import FvdepAudit.Json.Spec
import FvdepCore.Wasm

/-! The names of a WebAssembly build + its record, stated apart (contract
`docs/contracts/U21-wasm.md` B1, B2, Q2, H1). -/

namespace FvdepAudit.Wasm.Spec

open Lean FvdepCore.Ids FvdepCore.Wasm

/-! ## B1, B2 -/

/-- B1: `[a-z][a-z0-9_-]*`, at most 64 characters. -/
def NameS (s : String) : Prop :=
  s.length ≤ 64 ∧
    ∃ c cs,
      s.toList = c :: cs ∧
        ('a' ≤ c ∧ c ≤ 'z') ∧
        ∀ x ∈ cs, ('a' ≤ x ∧ x ≤ 'z') ∨ ('0' ≤ x ∧ x ≤ '9') ∨ x = '_' ∨ x = '-'

/-- B1: the build's name = `--name`'s, or, for one id without it, `fvdep_` + the id with `_` for
every `.`; a name that breaks the rule + several ids without one have none. -/
def BuildNameS (asked : Option String) (ids : List ModuleId) (n : String) : Prop :=
  NameS n ∧
    (asked = some n ∨ asked = none ∧ ∃ m, ids = [m] ∧ n = "fvdep_" ++ FvdepAudit.CLib.Spec.stemS m)

/-! ## Q2 -/

/-- The ABI constants that have a WebAssembly form + the form of each. -/
def shapesS : List (Name × Shape) :=
  [(`Fvdep.Abi.V1_0_0.encoder, .encoder), (`Fvdep.Abi.V1_0_0.decoder, .decoder),
    (`Fvdep.Abi.V1_1_0.utf16le, .utf16le)]

/-! ## H1 -/

/-- Interface §6's object: `built`, `fvdep`, `library_commit`, `loader`, `modules` (each `module`,
`receipt`, `shape`, `version`), `name`, `recipe`, `runtime`, `schema` 1, `types`,
`verification_profile`, `wasm`. -/
def recordLayout (r : Record) : FvdepCore.Json.Value :=
  .obj
    [("built", .str r.built), ("fvdep", .str r.fvdep), ("library_commit", .str r.libraryCommit),
      ("loader", .str r.loader),
      ("modules",
        .arr
          (r.modules.map fun m =>
            .obj
              [("module", .str m.module), ("receipt", .str m.receipt), ("shape", .str m.shape),
                ("version", .str m.version)])),
      ("name", .str r.name), ("recipe", .str "fvdep/wasm-build/1"),
      ("runtime", .str "fvdep/wasm-runtime/1"), ("schema", .int 1), ("types", .str r.types),
      ("verification_profile", .str r.verificationProfile), ("wasm", .str r.wasm)]

/-- Every field within J's string cap. -/
def RecordFitsS (r : Record) : Prop :=
  (∀
      s ∈
        [r.built, r.fvdep, r.libraryCommit, r.loader, r.name, r.types, r.verificationProfile,
          r.wasm],
      s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes) ∧
    ∀ m ∈ r.modules,
      ∀ s ∈ [m.module, m.receipt, m.shape, m.version],
        s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes

end FvdepAudit.Wasm.Spec
