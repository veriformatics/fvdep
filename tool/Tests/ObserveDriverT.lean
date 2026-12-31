import FvdepCore.Index.Registry
import FvdepIO.Admit.Driver

/-! ## U7 B4a: the observation driver (residue `observe-driver`) -/

namespace ObserveDriverT

open Lean FvdepCore.Admit FvdepCore.Index.Registry

def withDir (f : System.FilePath → IO Bool) : IO Bool := do
  let d ← IO.FS.createTempDir
  try
    f d
  finally
    IO.FS.removeDirAll d

/-- A request over the built library: present + absent names, an ABI pair of each class, a compat
pair + one with a spec absent, the `notices` certificate, a structure + a non-structure. -/
def request : Questions :=
  { names :=
      [`Fvdep.Base64.Encode.V1_0_0.encode, `Fvdep.Registry.modules, `Nat.add, `No.Such,
        `Nat.toSuperDigitsAux]
    abi :=
      [(`Fvdep.Abi.V1_0_0.encoder, `Fvdep.Base64.Encode.V1_0_0.encode),
        (`Fvdep.Abi.V1_0_0.encoder, `Fvdep.Semver.Compare.V1_0_0.compare)]
    compat :=
      [(`Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl, `Fvdep.Base64.Encode.V1_0_0.encode),
        (`No.Such, `Nat.add)]
    certificate :=
      [(noticesName, (table (listLiteral noticeForm [])).getD []),
        (modulesName, (table (listLiteral moduleForm [])).getD [])]
    records := [`Fvdep.Registry.Types.V1.Module, `Nat] }

/-- A literal of `2 ^ (n + 1) - 1` nodes. -/
def full : Nat → Expr
  | 0 => .lit (.strVal "x")
  | n + 1 => .app (full n) (full n)

def ioCases : List (String × IO Bool) :=
  [("admit wire: a literal of 262,143 nodes becomes its table within 1 s, its last node on top", do
      let t0 ← IO.monoMsNow
      let ns ← IO.lazyPure fun _ => (table (full 17)).getD []
      let size := ns.length
      let ms := (← IO.monoMsNow) - t0
      return size == 262143 && ns.getLast? == some (.app 131070 262141) && ms ≤ 1000),
    ("observe driver: Q4 — the program embeds J's codec, Alpha, Wire, CompiledCode + Observe " ++
        "exactly",
      do
      let es := FvdepIO.Admit.Driver.embedded
      let same ←
        es.allM fun m => do
            return m.2 == (← IO.FS.readFile ⟨(m.1.toString.replace "." "/") ++ ".lean"⟩)
      return same &&
          es.map (·.1) ==
            [`FvdepCore.Json.Value, `FvdepCore.Json.Decode, `FvdepCore.Json.Print,
              `FvdepCore.Index.Alpha, `FvdepCore.Admit.Wire, `FvdepIO.CompiledCode,
              `FvdepIO.Observe]),
    ("observe: implemented_by = another constant's code; Lean's own constructor index of a " ++
        "library type is its definition's",
      do
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := `Fvdep }] {}
      let marked (n : Name) : Option Bool :=
        (FvdepIO.Observe.nameAnswer env (FvdepIO.CompiledCode.csimpReach env) n).map
          (·.implementedBy)
      let index := `Fvdep.Semver.Version.V1_0_0.Ident.ctorIdx
      return (Compiler.getImplementedBy? env index).isSome && marked index == some false &&
          marked ``Array.foldlM == some true &&
          marked ``List.map == some false),
    ("observe: an initializer's value, a csimp theorem's reach (declared, scoped, imported) → " ++
        "marked; a definition of the same modules' import without one → not",
      do
      initSearchPath (← findSysroot)
      let fixture (m : Name) := `FvdepLedgerFixtures ++ m
      let env ←
        importModules
            #[{ module := fixture `InitValue }, { module := fixture `CsimpOwned },
              { module := fixture `CsimpScoped }, { module := fixture `CsimpImported },
              { module := fixture `Clean }]
            {}
      let marked (n : Name) : Option Bool :=
        (FvdepIO.Observe.nameAnswer env (FvdepIO.CompiledCode.csimpReach env) (fixture n)).map
          (·.implementedBy)
      return [`InitValue.offset, `CsimpOwned.plan, `CsimpScoped.plan, `CsimpImported.plan].map
              marked ==
            [some true, some true, some true, some true] &&
          [`InitValue.act, `InitValue.plan, `Clean.plan].map marked ==
            [some false, some false, some false]),
    ("observe driver: `lean --run` of the program over the built library prints the bytes the " ++
        "same queries answer in process",
      do
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := `Fvdep }, { module := `FvdepPreview }] {}
      let a := FvdepIO.Observe.answers env request "d0"
      let expected := FvdepCore.Json.print a.toJson
      withDir fun dir => do
          IO.FS.writeBinFile (dir / "request.json") (FvdepCore.Json.print request.toJson)
          IO.FS.writeFile (dir / "Driver.lean")
              (FvdepIO.Admit.Driver.driverText "d0" (dir / "observe.json").toString)
          let out ←
            IO.Process.output { cmd := "lean", args := #["--run", "Driver.lean"], cwd := dir }
          let got ← IO.FS.readBinFile (dir / "observe.json")
          return out.exitCode == 0 && got.data == expected.data &&
              a.names.map Option.isSome == [true, true, true, false, true] &&
              (a.names.head?.bind id).any
                (fun x =>
                  x.module == `Fvdep.Base64.Encode.V1_0_0 && x.kind == .defn && x.safety == .safe &&
                    x.companion.isNone) &&
              ((a.names.getD 4 none).any fun x =>
                x.kind == .opaque &&
                  x.companion.any fun c => c.2.1 == .defn && c.2.2 == .partial) &&
              a.certificate == [true, false] &&
              a.abi == [.bytes, .illTyped] &&
              a.compat.map Option.isSome == [true, false] &&
              a.records.map Option.isSome == [true, false])]

end ObserveDriverT
