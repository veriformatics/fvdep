import FvdepIO.Sys
import FvdepIO.Toml

/-! P2 for the drivers (contract `docs/contracts/U5b-oracle.md`; never shipped): the chosen
manifest read through U3's reader in one step. The commands read it as effects (U8 Q2). -/

namespace FvdepDev.Project

/-- A manifest refusal: U3's public code + detail, naming the file. -/
def refusal (file : String) (e : FvdepCore.Manifest.ReadError) : String :=
  s!"infra {e.code.spelling}: {file}: {e.detail}"

/-- P2: the chosen project's pin: its `fvdep.toml` read (at most `maxBytes` + 1 bytes: a larger one
is refused like the text stage's `too_large`), then U3's reader (text stage, Lake's parse,
`validate`) → `[library] commit`, or the refusal (exit 2). -/
def pin (dir : String) : IO (Except String String) := do
  let file := s!"{dir}/fvdep.toml"
  match FvdepIO.Sys.Path.ofString? dir, FvdepIO.Sys.Name.ofString? "fvdep.toml" with
  | some p, some n =>
    match ← FvdepIO.Sys.readFile p n (FvdepCore.Manifest.maxBytes + 1) with
    | .ok (some b) =>
      match ← FvdepIO.Toml.readManifest b with
      | .ok m =>
        return .ok (toString m.library)
      | .error e =>
        return .error (refusal file e)
    | .ok none =>
      return .error s!"No fvdep.toml found in {dir}."
    | .error e =>
      if e.cause matches .tooLarge then
        return .error (refusal file (.text .tooLarge))
      return .error s!"infra io: {file} could not be read: {e.reason}"
  | _, _ =>
    return .error s!"infra io: {file}: a path with NUL"

end FvdepDev.Project
