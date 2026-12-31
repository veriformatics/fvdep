import FvdepIO.Index

/-! ## U4 C5: `fvdep index`'s axiom walk (residue `lean-env`) -/

namespace AxiomWalkT

open Lean

def ioCases : List (String × IO Bool) :=
  [("index filler: every proof's axioms by the one walk = the toolchain's `collectAxioms`", do
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := `Fvdep }, { module := `FvdepProofs }] {}
      let lists := FvdepIO.Index.axiomLists env (FvdepIO.Index.decls env)
      let same ←
        lists.allM fun x => do
            let (axs, _) ←
              (collectAxioms x.1 : CoreM _).toIO { fileName := "<test>", fileMap := default }
                  { env }
            return x.2 == (axs.qsort Name.lt).toList
      return same && lists.length > 100 && lists.any fun x => x.2.contains ``propext)]

end AxiomWalkT
