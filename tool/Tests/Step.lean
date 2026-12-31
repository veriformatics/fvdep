import FvdepDev.Resources
import FvdepIO.Step

/-! ## U5 R8: the step helper's arguments (`FvdepIO.Step.plan`) -/

namespace Step

def cases : List (String × (Unit → Bool)) :=
  [("measure: a /proc status field at every width (a number past eight columns touches the tab)",
      fun _ =>
      let field := FvdepDev.Resources.statusField
      field "Name:\tx\nVmHWM:\t 9999999 kB\nVmRSS:\t       1 kB\n" "VmHWM:" == 9999999 &&
        field "VmHWM:\t10000000 kB\nVmRSS:\t       1 kB\n" "VmHWM:" == 10000000 &&
        field "VmRSS:\t       1 kB\n" "VmHWM:" == 0),
    ("step: --file-bytes takes 1 … 2^64 − 2 (RLIMIT_FSIZE = n exactly; 2^64 − 1 = RLIM_INFINITY)",
      fun _ =>
      (FvdepIO.Step.plan ["--file-bytes", "18446744073709551614", "--", "true"]).toOption.map
            (·.fileBytes) ==
          some (some 18446744073709551614) &&
        ["0", "18446744073709551615", "18446744073709551616", "36893488147419103233"].all fun n =>
          FvdepIO.Step.plan ["--file-bytes", n, "--", "true"] matches .error _),
    ("step: --run <k> takes the next k arguments as a command before the final argv; k = 0, a " ++
        "k past the arguments or no number → refused; after -- every token is the argv (U9 C1)",
      fun _ =>
      (match FvdepIO.Step.plan ["--run", "2", "a", "b", "--run", "1", "c", "--", "d", "--run"] with
        | .ok r => r.runs == [["a", "b"], ["c"]] && r.argv == ["d", "--run"]
        | .error _ => false) &&
        [["--run", "0", "--", "b"], ["--run", "3", "a", "b", "--", "c"], ["--run", "x", "--", "c"],
              ["--run", "1"]].all
          fun a => FvdepIO.Step.plan a matches .error _),
    ("step R8: a status's peak comes back; no frame's length depends on it", fun _ =>
      let f (k : Nat) := FvdepCore.Step.frameOf ⟨.exited 0, false, true, k⟩ [("a", "x".toUTF8)]
      [0, 1, 999999, 25165824].all fun k =>
        (FvdepCore.Step.read (f k)).any (·.status == ⟨.exited 0, false, true, k⟩) &&
          (f k).size == (f 0).size)]

/-- U9 C1: the built `fvdep-step` outside a sandbox (no descriptor 4: no frame; its kill-all
refused off PID 2) — the exit code alone. -/
def stepExit (args : List String) : IO UInt32 := do
  let out ← IO.Process.output { cmd := ".lake/build/bin/fvdep-step", args := args.toArray }
  return out.exitCode

def ioCases : List (String × IO Bool) :=
  [("step: --run runs its commands in order before the final argv; the first nonzero exit ends " ++
        "the step with its code, no later command runs (U9 C1)",
      do
      let mark : System.FilePath := s!"/tmp/fvdep-step-run.{← IO.Process.getPID}"
      if ← mark.pathExists then
        IO.FS.removeFile mark
      let a ←
        stepExit
            ["--run", "3", "sh", "-c", "exit 3", "--run", "2", "touch", mark.toString, "--", "true"]
      let ranAfter ← mark.pathExists
      let b ←
        stepExit
            ["--run", "1", "true", "--run", "2", "touch", mark.toString, "--", "sh", "-c", "exit 5"]
      let ranBefore ← mark.pathExists
      if ranBefore then
        IO.FS.removeFile mark
      let c ← stepExit ["--run", "1", "true", "--", "true"]
      return a == 3 && !ranAfter && b == 5 && ranBefore && c == 0)]

end Step
