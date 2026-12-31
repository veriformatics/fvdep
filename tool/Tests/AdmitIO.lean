import FvdepIO.Admit

/-! Admission's step runner guards stage `admit` cannot reach through a library (contract U7 Part
B; residues `cache-fs` + `sandbox-spawn`). -/

namespace AdmitIO

def ioCases : List (String × IO Bool) :=
  [("admit B6: an already-expired phase window starts no step (U5 P1: the phase deadline's own " ++
        "infrastructure, nothing staged)",
      do
      let dir ← IO.FS.createTempDir
      try
        let run := dir / "run"
        IO.FS.createDirAll run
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
        let o ←
          FvdepIO.Admit.step {} e run (dir / "view").toString (.compile "M") [] ["true"] [] [] {}
              (fun _ => pure ()) "" (some 0)
        let staged ← (run / "step-0").pathExists
        let expired :=
          match o with
          | .infra c => c.code == .io && c.detail == "the phase deadline was exceeded"
          | _ => false
        return expired && !staged
      finally
        IO.FS.removeDirAll dir)]

end AdmitIO
