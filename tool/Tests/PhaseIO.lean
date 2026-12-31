import FvdepIO.Phase

namespace PhaseIO

def ioCases : List (String × IO Bool) :=
  [("phase: a host I/O failure (the run directory or phase 1's sources a file) = infra io, " ++
        "never an " ++
        "exception",
      do
      let dir ← IO.FS.createTempDir
      try
        let run := dir / "run"
        IO.FS.writeFile run "a file where the run directory belongs"
        let e : FvdepIO.Cache.Env :=
          { root := dir / "cache"
            bwrap := "bwrap"
            sysroot := dir
            helper := dir
            recipe := FvdepCore.Build.library "r" "f"
            limits := {}
            step := {}
            trace := none
            run
            handles := ← IO.mkRef #[]
            counter := ← IO.mkRef 0 }
        let s : FvdepIO.Phase.Setup :=
          { cache := e
            recipe := FvdepCore.Build.consumer "r" "f"
            limits := {}
            library := dir }
        let r : FvdepIO.Phase.Request :=
          { impl := [("A", "def a := 1".toUTF8)]
            proof := []
            specModule := "S"
            spec := "S.s"
            abi := none
            roots1 := []
            roots2 := [] }
        let rep ← FvdepIO.Phase.check s r
        -- A run directory whose phase-1 sources directory is a file: the failure is phase 1's own.
        let run2 := dir / "run2"
        IO.FS.createDirAll run2
        IO.FS.writeFile (run2 / "sources1") "a file where phase 1's sources belong"
        let rep2 ← FvdepIO.Phase.check { s with cache := { e with run := run2 } } r
        return rep.runs.map (·.obs) matches [FvdepCore.Evidence.Obs.infra .io _] &&
            rep2.runs.map (·.obs) matches [FvdepCore.Evidence.Obs.infra .io _]
      finally
        IO.FS.removeDirAll dir)]

end PhaseIO
