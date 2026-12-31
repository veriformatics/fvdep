import FvdepIO.Step
import FvdepIO.Workflow
import Tests.CheckT

/-! ## U8 C7 + C10: the differential arm's pure parts + the adapter's named files -/

namespace DiffT

open FvdepCore FvdepCore.Protocol FvdepCore.Evidence FvdepCore.Workflow
open FvdepCore.Workflow.Differential

def encodeSig : Sig := ⟨"encode", [.bytes], .plain .text⟩

/-- `s` occurs in `d`. -/
def has (d s : String) : Bool := (d.splitOn s).length > 1

/-- The adapter step's observation: frame `f`, the named files unchanged unless `after` says so. -/
def obs (out : String) (ended : AdapterEnd := .exited 0) (after : Option String := some "f")
    (diag : String := "") : AdapterObs := ⟨"f", after, ended, out.toUTF8, diag⟩

def reqs : List (List Val) := [[.bytes []], [.bytes [0]], [.bytes [1]]]

def oracle : List Reply := [.ok (.text []), .ok (.text "AA==".toList), .ok (.text "AQ==".toList)]

def good : String := "{\"ok\":\"\"}\n{\"ok\":\"AA==\"}\n{\"ok\":\"AQ==\"}\n"

def cmp (o : Obs) (c : Comparison) : Bool :=
  match o with
  | .compare "f" "encode" _ c' => c' == c
  | _ => false

def fault (o : Obs) (s : String) : Bool :=
  match o with
  | .infra .adapter d => has d "ad.py: " && has d s
  | _ => false

def run (o : AdapterObs) : List Obs := pair encodeSig ["ad.py", "x"] reqs oracle o

def lines (s : String) (whole : Bool) : List (List UInt8) :=
  (replyLines s.toUTF8 whole).map (·.toList)

def spec : FvdepCore.Sandbox.AdapterSpec :=
  { project := "/tmp/p"
    pathDirs := ["/tmp/bin", "/usr/bin"]
    requests := "/c/run/m0/adapter/requests"
    step := "/c/step"
    workBytes := limits.workBytes
    tmpBytes := limits.tmpBytes
    argv := helperArgs ["py", "a.py"] }

/-- The index of the first operation `p` holds of. -/
def at? (p : FvdepCore.Sandbox.Op → Bool) : Option Nat :=
  (FvdepCore.Sandbox.adapterOps spec).findIdx? p

def cases : List (String × (Unit → Bool)) :=
  [("differential: the helper reads its arguments — out/ made, stdin = the staged request " ++
        "lines, stdout = out/replies, the per-file cap one past 8 MiB, the adapter's argv (U8 C10)",
      fun _ =>
      (match FvdepIO.Step.plan (helperArgs ["py", "a.py"]) with
        | .ok r =>
          r.mkdirs == ["out"] && r.stdinPath == some "/fvdep/in/requests" &&
            r.stdoutPath == some "out/replies" &&
            r.fileBytes == some 8388609 &&
            r.argv == ["py", "a.py"]
        | .error _ => false) &&
        (match FvdepIO.Step.plan ["--stdin", "/etc/passwd", "--", "x"] with
        | .error _ => true
        | .ok _ => false) &&
        match
          FvdepIO.Step.plan ["--stdin", "/fvdep/in/requests", "--stdin", "/fvdep/in/requests"] with
        | .error _ => true
        | .ok _ => false),
    ("differential: the adapter step's limits pass T3's check (U8 C10)", fun _ =>
      limits.check == none && limits.fileCap == replyBytes + 1),
    ("differential: adapterArgs — both tmpfs before every host bind, the project + PATH " ++
        "directories read-only at their own paths, the requests at /fvdep/in/requests, cwd = " ++
        "the project, the environment = PATH + HOME (U8 C10)",
      fun _ =>
      let ops := FvdepCore.Sandbox.adapterOps spec
      let tmp := at? (· == .sizedTmpfs limits.tmpBytes "/tmp")
      let work := at? (· == .sizedTmpfs limits.workBytes "/fvdep/work")
      let proj := at? (· == .roBind "/tmp/p" "/tmp/p")
      let bin := at? (· == .roBind "/tmp/bin" "/tmp/bin")
      let args := FvdepCore.Sandbox.adapterArgs spec
      (match tmp, work, proj, bin with
        | some t, some w, some p, some b => t < p && t < b && w < p && w < b
        | _, _, _, _ => false) &&
        ops.contains (.roBind "/c/run/m0/adapter/requests" "/fvdep/in/requests") &&
        ops.contains (.roBind "/usr/bin" "/usr/bin") &&
        ops.contains (.chdir "/tmp/p") &&
        ops.contains (.setenv "PATH" "/tmp/bin:/usr/bin") &&
        ops.contains (.setenv "HOME" "/tmp") &&
        (ops.filter fun o => o matches .sizedTmpfs ..).length == 2 &&
        args.drop (args.length - (spec.argv.length + 2)) ==
          "--" :: FvdepCore.Sandbox.helper :: spec.argv),
    ("differential: PATH entries — absolute, plain components, outside /bin, /lib, /lib64, " ++
        "/tmp itself, /fvdep, /proc, /dev, /sys, not / (U8 C10)",
      fun _ =>
      ["/usr/bin", "/opt/tools/bin", "/bin2", "/usr/lib/x", "/tmp/a b"].all pathCandidate &&
        !(["", "/", "bin", "./x", "/bin", "/lib", "/lib64", "/usr/bin/", "/usr/./bin",
                "/usr/../bin", "//usr", "/fvdep", "/fvdep/step", "/tmp", "/proc", "/proc/self",
                "/dev", "/dev/shm", "/sys", "/sys/x"].any
            pathCandidate)),
    ("differential: an argv path names no file when absent, too long to exist, past a file, or " ++
        "a directory; a link, a special file, a cap, a fault = a refusal (U8 C10)",
      fun _ =>
      [FvdepCore.Phase.Refusal.unopened 2, .unopened 20, .unopened 36, .kind .directory,
              .kind .regular].all
          FvdepCore.Phase.unnamed &&
        !([FvdepCore.Phase.Refusal.unopened 40, .unopened 6, .unopened 13, .kind .fifo, .kind .link,
                .fileOver 2 1, .totalOver 2 1, .unread 5].any
            FvdepCore.Phase.unnamed)),
    ("differential: reply lines — LF-separated, a final LF ends the last line, a final fragment " ++
        "kept for a clean run alone (U8 C10)",
      fun _ =>
      lines "a\nb\n" true == ["a".toUTF8.toList, "b".toUTF8.toList] &&
        lines "a\nb" true == ["a".toUTF8.toList, "b".toUTF8.toList] &&
        lines "a\nb" false == ["a".toUTF8.toList] &&
        lines "" true == [] &&
        lines "\n" false == [[]]),
    ("differential: a clean run, every reply equal = one matched comparison per input, no fault " ++
        "(U8 C10, E7)",
      fun _ =>
      match run (obs good) with
      | [a, b, c] => cmp a .matched && cmp b .matched && cmp c .matched
      | _ => false),
    ("differential: a mismatch kept before a later invalid reply; the fault names that reply's " ++
        "input (U8 C10)",
      fun _ =>
      match run (obs "{\"ok\":\"x\"}\n{\"invalid\":\"no\"}\n") with
      | [a, b] => cmp a (.mismatch "\"x\"" "\"\"") && fault b "answered input [\"00\"] invalid (no)"
      | _ => false),
    ("differential: a clean run short of replies = the first unanswered input; one past = " ++
        "reply n+1 answers no request (U8 C10)",
      fun _ =>
      (match run (obs "{\"ok\":\"\"}\n") with
        | [a, b] => cmp a .matched && fault b "no reply to input [\"00\"]"
        | _ => false) &&
        match run (obs (good ++ "{\"ok\":\"\"}\n")) with
        | [_, _, _, d] => fault d "reply 4 answers no request"
        | _ => false),
    ("differential: a failed process = its end naming the first unanswered input (a cut last " ++
        "line dropped), + its stderr; after every input = its end alone (U8 C10)",
      fun _ =>
      (match run (obs "" (.exited 7) (diag := "boom")) with
        | [a] => fault a "exited with code 7 before replying to input [\"\"] (stderr: boom)"
        | _ => false) &&
        (match run (obs "{\"ok\":\"\"}\n{\"ok\":" .deadline) with
        | [a, b] =>
          cmp a .matched && fault b "passed its deadline of 60 seconds before replying to input"
        | _ => false) &&
        match run (obs good (.signaled 9)) with
        | [_, _, _, d] => fault d "was ended by signal 9 after replying to every input"
        | _ => false),
    ("differential: a failed process with every input answered + one more complete reply = its " ++
        "end after replying to every input (U8 C10)",
      fun _ =>
      match run (obs (good ++ "{\"ok\":\"\"}\n") (.exited 3)) with
      | [_, _, _, d] => fault d "exited with code 3 after replying to every input"
      | _ => false),
    ("differential: a fault of fvdep's own step (the oracle's evaluation, the adapter step) = " ++
        "sandbox_setup for a refused start, io for every other cause, never the effect's own " ++
        "code (U8 C7, C10)",
      fun _ =>
      let c := CheckT.ctxOf .development none
      let e : FvdepCore.Manifest.Entry := ⟨CheckT.declOf .differential, [], [], none⟩
      let stopOf : Check.E → Option FvdepCore.Workflow.Stop
        | .pure (.stop st) => some st
        | _ => none
      let ad (k : Infra) :=
        stopOf (Check.onAdapter c e "m@1" "x" ["ad.py"] encodeSig [] [] (.error ⟨k, "d"⟩))
      let ev (k : Infra) :=
        stopOf
          (Check.onEvaluate c 0 e "m@1" "x" ["ad.py"] encodeSig [] [] ByteArray.empty
            (.error ⟨k, "d"⟩))
      let io := FvdepCore.Workflow.Stop.infra .io "m@1: d"
      let setup := FvdepCore.Workflow.Stop.infra .sandboxSetup "m@1: d"
      [Infra.toolMissing, .adapter, .fetchFailed, .io].all
          (fun k => ad k == some io && ev k == some io) &&
        ad .sandboxSetup == some setup &&
        ev .sandboxSetup == some setup),
    ("differential: changed named files, replies past 8 MiB, a non-JSON line = their faults " ++
        "(U8 C10)",
      fun _ =>
      (match run (obs good (after := some "g")) with
        | [a] => fault a "the adapter's files changed during the check"
        | _ => false) &&
        (match run (obs good (after := none)) with
        | [a] => fault a "the adapter's files changed during the check"
        | _ => false) &&
        (match
          run
            ⟨"f", some "f", .exited 0, ByteArray.mk (Array.replicate (replyBytes + 1) 10), ""⟩ with
        | [a] => fault a "its replies passed 8388608 bytes"
        | _ => false) &&
        (match run (obs "not JSON\n") with
        | [a] => fault a "its reply to input [\"\"] is not JSON"
        | _ => false) &&
        match run (obs "not JSON\n" (diag := "noise")) with
        | [.infra .adapter d] => !has d "stderr"
        | _ => false),
    ("differential: every reply unsupported = the comparisons + the adapter's fault; an err " ++
        "against a value = a mismatch with a rejection; an ok value outside its encoding = a " ++
        "mismatch with its own J text (U8 C10, E7)",
      fun _ =>
      (match run (obs (String.join (List.replicate 3 "{\"unsupported\":true}\n"))) with
        | [a, b, c, d] =>
          cmp a .unsupported && cmp b .unsupported && cmp c .unsupported &&
            fault d "answered no input with a supported reply"
        | _ => false) &&
        (match run (obs "{\"err\":\"e\"}\n{\"ok\":\"AA==\"}\n{\"ok\":\"AQ==\"}\n") with
        | [a, b, c] => cmp a (.mismatch "a rejection" "\"\"") && cmp b .matched && cmp c .matched
        | _ => false) &&
        match run (obs "{\"ok\":5}\n{\"ok\":\"AA==\"}\n{\"ok\":\"AQ==\"}\n") with
        | [a, b, c] => cmp a (.mismatch "5" "\"\"") && cmp b .matched && cmp c .matched
        | _ => false)]

/-- `ln -s target path`. -/
def link (target : String) (path : System.FilePath) : IO Unit := do
  discard <| IO.Process.output { cmd := "ln", args := #["-s", target, path.toString] }

def ioCases : List (String × IO Bool) :=
  [("differential: the named files — normalized, the first capture of each path, absent + " ++
        "directories + escapes named none; a link at any component = a refusal naming it; the " ++
        "frame = H3's over argv + them (U8 C10)",
      do
      let dir ← IO.FS.createTempDir
      try
        IO.FS.createDirAll (dir / "inputs" / "walk")
        IO.FS.writeFile (dir / "a.py") "A"
        IO.FS.writeFile (dir / "inputs" / "x") "X"
        link "inputs" (dir / "lnk")
        link "a.py" (dir / "flink")
        let p := dir.toString
        let argv :=
          ["py", "a.py", "inputs/x", "inputs/./x", "inputs/walk/../x", "", "/abs", "../esc",
            "inputs", "a.py/x"]
        let ok ← FvdepIO.Snapshot.namedFiles p argv
        let viaLink ← FvdepIO.Snapshot.namedFiles p ["lnk/x"]
        let leafLink ← FvdepIO.Snapshot.namedFiles p ["flink"]
        let frame ← FvdepIO.Workflow.frameOf p argv
        let named : List (String × ByteArray) := [("a.py", "A".toUTF8), ("inputs/x", "X".toUTF8)]
        return (match ok with
            | .ok fs => fs.map (fun f => (f.1, f.2.toList)) == named.map fun f => (f.1, f.2.toList)
            | .error _ => false) &&
            (match viaLink with
            | .error d => has d "lnk" && has d "symbolic link"
            | .ok _ => false) &&
            (match leafLink with
            | .error d => has d "flink"
            | .ok _ => false) &&
            match frame with
            | .ok d => d == FvdepIO.Hash.digest .adapter (FvdepCore.Hash.adapterEntries argv named)
            | .error _ => false
      finally
        IO.FS.removeDirAll dir),
    ("differential: the usable PATH directories — each a directory reached through no link, the " ++
        "order kept, the rest left out (U8 C10)",
      do
      let dir ← IO.FS.createTempDir
      try
        IO.FS.createDirAll (dir / "bin")
        IO.FS.createDirAll (dir / "real")
        link "real" (dir / "lbin")
        IO.FS.writeFile (dir / "file") ""
        let d := dir.toString
        let got ←
          FvdepIO.Workflow.pathDirs
              (":".intercalate
                [d ++ "/bin", d ++ "/lbin", d ++ "/absent", d ++ "/file", d ++ "/lbin/x",
                  "/usr/bin", d ++ "/bin"])
        return got == [d ++ "/bin", "/usr/bin"]
      finally
        IO.FS.removeDirAll dir),
    ("differential: a named file over 1 MiB = a refusal naming it; at 1 MiB = captured (U8 C10)", do
      let dir ← IO.FS.createTempDir
      try
        IO.FS.writeBinFile (dir / "cap") (ByteArray.mk (Array.replicate 1048576 120))
        IO.FS.writeBinFile (dir / "over") (ByteArray.mk (Array.replicate 1048577 120))
        let cap ← FvdepIO.Snapshot.namedFiles dir.toString ["cap"]
        let over ← FvdepIO.Snapshot.namedFiles dir.toString ["over"]
        return (match cap with
            | .ok [(n, b)] => n == "cap" && b.size == 1048576
            | _ => false) &&
            match over with
            | .error d => has d "over" && has d "1048577"
            | .ok _ => false
      finally
        IO.FS.removeDirAll dir)]

end DiffT
