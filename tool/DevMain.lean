import FvdepDev.Admit
import FvdepDev.CLib
import FvdepDev.Cache
import FvdepDev.Export
import FvdepDev.Grow
import FvdepDev.Index
import FvdepDev.Judge
import FvdepDev.Library
import FvdepDev.Oracle
import FvdepDev.Phase
import FvdepDev.Profile
import FvdepDev.Resources
import FvdepDev.Sandbox
import FvdepDev.Scan
import FvdepDev.Sys
import FvdepDev.Wasm

/-- `fvdep-dev sys run OP…` (contract U3 F6): the persistence API's dev driver; `fvdep-dev json
measure FAMILY N TASKS` (J5 resources: `tools/json-resources.sh`); `fvdep-dev spec <id>@<ver>`
(contract U4 B5: the launch specs over adapter protocol v1); `fvdep-dev oracle <target> …` (contract
U5b Q3: the shipped oracle under T overrides); `fvdep-dev index decode <file>`
(contract U4 C9); `fvdep-dev sandbox run …` (contract U5 D2); `fvdep-dev cache …` (contract U5
D3); `fvdep-dev phase check …` (contract U5 D1); `fvdep-dev export read …` (contract U5b X);
`fvdep-dev library tree|plan|batch|fetch …` (contract U5b L2–L7); `fvdep-dev profile kinds …`
(contract U6 Q); `fvdep-dev judge profile` (contract U7 V2); `fvdep-dev admit <dir> --candidate`
(contract U7 Part B G: B5's candidate index); `fvdep-dev grow --now <t>[,<t>…] …` (contract
U13 B6 + T2: the shipped growth plans + interpreter under a listed clock); `fvdep-dev wasm
slice|module …` (contract U21 N1); never shipped. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "sys" :: "run" :: ops => FvdepDev.Sys.run ops
  | "json" :: "measure" :: rest => FvdepDev.Resources.run rest
  | "spec" :: rest => FvdepDev.Oracle.runSpec rest
  | "oracle" :: rest => FvdepDev.Oracle.run rest
  | "index" :: rest => FvdepDev.Index.run rest
  | "sandbox" :: "run" :: rest => FvdepDev.Sandbox.run rest
  | "cache" :: rest => FvdepDev.Cache.run rest
  | "phase" :: rest => FvdepDev.Phase.run rest
  | "export" :: rest => FvdepDev.Export.run rest
  | "library" :: rest => FvdepDev.Library.run rest
  | "profile" :: rest => FvdepDev.Profile.run rest
  | "judge" :: rest => FvdepDev.Judge.run rest
  | "admit" :: rest => FvdepDev.Admit.run rest
  | "clib" :: rest => FvdepDev.CLib.run rest
  | "scan" :: rest => FvdepDev.Scan.run rest
  | "grow" :: rest => FvdepDev.Grow.run rest
  | "wasm" :: rest => FvdepDev.Wasm.run rest
  | _ => do
    IO.eprint
        (FvdepDev.Sys.usage ++ FvdepDev.Resources.usage ++ FvdepDev.Oracle.usage ++
          FvdepDev.Index.usage ++
          FvdepDev.Sandbox.usage ++
          FvdepDev.Cache.usage ++
          FvdepDev.Phase.usage ++
          FvdepDev.Export.usage ++
          FvdepDev.Library.usage ++
          FvdepDev.Profile.usage ++
          FvdepDev.Judge.usage ++
          FvdepDev.Admit.usage ++
          FvdepDev.Scan.usage ++
          FvdepDev.Grow.usage ++
          FvdepDev.Wasm.usage)
    return 2
