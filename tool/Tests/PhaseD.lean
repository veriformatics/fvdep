import FvdepIO.Phase
import FvdepIO.Step

namespace PhaseD

open FvdepCore.Phase FvdepCore.Bundle FvdepCore.Sandbox

def jsonLine : String :=
  "{\"caption\":\"\",\"data\":\"Unknown identifier `u5`\\nsecond\"," ++
    "\"endPos\":{\"column\":35,\"line\":3}," ++
    "\"fileName\":\"./A/B.lean\",\"isSilent\":false,\"keepFullRange\":false," ++
    "\"kind\":\"lean.unknownIdentifier._namedError\",\"pos\":{\"column\":14,\"line\":3}," ++
    "\"severity\":\"error\"}"

def scanAll (chunks : List String) (cap : Nat := 4096) : Option Diag :=
  let s :=
    chunks.foldl
      (fun s c => s.push cap ofJson FvdepIO.Sandbox.jsonMarker FvdepIO.Sandbox.jsonSkip c.toUTF8)
      ({} : FvdepIO.Sandbox.Scan)
  s.finish ofJson FvdepIO.Sandbox.jsonMarker FvdepIO.Sandbox.jsonSkip

def info : String := "{\"data\":\"x\",\"severity\":\"information\"}"

def cases : List (String × (Unit → Bool)) :=
  [("phase: P1's window = the compiles in order, the roots check, the export", fun _ =>
      steps ["A", "B.C"] == [.compile "A", .compile "B.C", .consumerRoots, .exportStep] &&
        steps [] == [.consumerRoots, .exportStep]),
    ("phase: an export of up to 1,024 roots names them on its command line; past that they are " ++
        "staged + its step takes as many bwrap arguments for 1,025 roots as for 20,000, under " ++
        "bwrap's 9,000 (U5 P4, R8)",
      fun _ =>
      let roots (n : Nat) := (List.range n).map fun i => s!"L.r{i}"
      let cmd (n : Nat) :=
        let (pre, argv, _) :=
          FvdepIO.Phase.stepCommand (FvdepCore.Build.consumer "v" "f") .exportStep ["M"] (roots n)
            false
        (pre, argv)
      let args (n : Nat) :=
        (FvdepCore.Sandbox.bwrapArgs
            { ro := [], env := [], workBytes := 1, tmpBytes := 1,
              argv := (cmd n).1 ++ ["--"] ++ (cmd n).2 }).length
      (cmd 1024).2 == ["leanexport", "M", "--"] ++ roots 1024 && args 1025 == args 20000 &&
        args 20000 < 9000 &&
        match FvdepIO.Step.plan ((cmd 1025).1 ++ ["--"] ++ (cmd 1025).2) with
        | .ok r => r.args == some FvdepCore.Step.argsPath && r.argv == ["leanexport", "M", "--"]
        | .error _ => false),
    ("step: --args names one path, once; the staged words come back in order, another file = " ++
        "none " ++
        "(U5 R8)",
      fun _ =>
      let bad (l : List String) := (FvdepIO.Step.plan (l ++ ["--", "x"])) matches .error _
      let ws := ["L.a", "", "«x y».\"q\"", "L.a"]
      bad ["--args", "/etc/passwd"] &&
        bad ["--args", FvdepCore.Step.argsPath, "--args", FvdepCore.Step.argsPath] &&
        FvdepCore.Step.readArgs (FvdepCore.Step.argsText ws) == some ws &&
        ["[1]", "{}", "[\"a\"", ""].all fun t => FvdepCore.Step.readArgs t.toUTF8 == none),
    ("phase: an import's class — listed, built, toolchain, library, else absent (first match)",
      fun _ =>
      let c := importClass ["P.A", "P.B"] ["Q.A"] (fun m => m == "Fvdep.X" || m == "P.A")
      c "P.A" == .listed && c "Q.A" == .built && c "Init.Data" == .toolchain &&
        c "Lean" == .toolchain &&
        c "Fvdep.X" == .library &&
        c "Fvdep.Y" == .absent &&
        c "External" == .absent),
    ("phase: the roots file puts root k on line imports + 1 + k; other lines name none", fun _ =>
      rootsSource ["A", "B"] ["x", "y"] == "import A\nimport B\n\n#check @x\n#check @y\n" &&
        rootAt ["A", "B"] ["x", "y"] 4 == some "x" &&
        rootAt ["A", "B"] ["x", "y"] 5 == some "y" &&
        (rootAt ["A", "B"] ["x", "y"] 3).isNone &&
        (rootAt ["A", "B"] ["x", "y"] 1).isNone &&
        (rootAt ["A", "B"] ["x", "y"] 6).isNone &&
        rootAt [] ["r"] 2 == some "r"),
    ("bundle: B1 reads Lean's JSON error line (file, line, message) + skips other severities",
      fun _ =>
      ofJson jsonLine ==
          some
            { file := some "./A/B.lean", line := some 3,
              message := "Unknown identifier `u5`\nsecond" } &&
        (ofJson info).isNone &&
        (ofJson "not json").isNone),
    ("bundle: B1 reads a marked stdout line nested to the capture cap (a step's bytes are " ++
        "untrusted) + returns, no diagnostic",
      fun _ =>
      let opens := String.ofList (List.replicate 65000 '[')
      let closes := String.ofList (List.replicate 65000 ']')
      (ofJson ("{\"severity\":\"error\",\"data\":" ++ opens)).isNone &&
        (ofJson ("{\"data\":" ++ opens ++ closes ++ ",\"severity\":\"error\"}")).isNone),
    ("bundle: B1 reads Lean's text-form error line (named error or not)", fun _ =>
      ofText "./A/B.lean:1:14: error(lean.unknownIdentifier): Unknown identifier `u5`" ==
          some
            { file := some "./A/B.lean", line := some 1, message := "Unknown identifier `u5`" } &&
        ofText "X.lean:7:0: error: a: b" ==
          some { file := some "X.lean", line := some 7, message := "a: b" } &&
        (ofText "plain text").isNone),
    ("bundle: B1's reason maps the path, keeps the first line, escapes controls last", fun _ =>
      reason "implementation" (ofJson jsonLine) "lean" 1 ==
          "implementation build failed (A/B.lean:3: Unknown identifier `u5`)" &&
        reason "proof" (some { file := some "/fvdep/src/P/Q.lean", line := some 2, message := "m" })
            "lean" 1 ==
          "proof build failed (P/Q.lean:2: m)" &&
        reason "proof"
            (some { file := some "/fvdep/lib/Fvdep/A/B.olean", line := some 1, message := "m" })
            "lean" 1 ==
          "proof build failed (Fvdep.A.B:1: m)" &&
        reason "proof" (some { file := none, line := none, message := "bare\nmore" }) "lean" 1 ==
          "proof build failed (bare)" &&
        reason "implementation" none "leanexport" 134 ==
          "implementation build failed (leanexport exited with code 134)" &&
        reason "proof" (some { file := none, line := none, message := "a\x1B\tb" }) "lean" 1 ==
          "proof build failed (a\\u001B\\tb)"),
    ("bundle: B2 omits the largest inputs first (ties by path) until the rest fits", fun _ =>
      omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 24 == [] &&
        omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 23 == ["b"] &&
        omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 6 == ["b", "c"] &&
        omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 0 == ["b", "c", "a", "d"]),
    ("bundle: B2 keeps the newest 16 by time, then name", fun _ =>
      let bs := (List.range 18).map fun i => (s!"n{i + 10}", if i < 2 then 0 else i)
      retainPick bs 16 == ["n10", "n11"] &&
        retainPick [("b", 1), ("a", 1), ("c", 2)] 1 == ["a", "b"] &&
        retainPick [("a", 1)] 16 == []),
    ("bundle: B2's record reads back from its canonical text alone (D4's intake; an input " ++
        "outside the roles src, lib, prior or at an unsafe path = no record)",
      fun _ =>
      let rc : Record :=
        { recipe := FvdepCore.Build.consumer "4.35.0+x" "fp"
          limits := { fileBytes := some 7, exportBytes := some 5 }
          phase := 2
          step := "compile"
          module := "A.B"
          imports := ["X"]
          roots := ["r"]
          presence := [("Y", "library")]
          inputs :=
            [{ role := "src", path := "A/B.lean", size := 3, sha256 := "ab", kept := true }] }
      let b := FvdepCore.Json.print rc.value
      let t := FvdepCore.Index.Command.textOfBytes b
      Record.ofBytes b == some rc &&
        (Record.ofBytes (t.replace "\"schema\":1" "\"schema\":2").toUTF8).isNone &&
        (Record.ofBytes (b ++ " ".toUTF8)).isNone &&
        (Record.ofBytes (t.replace "\"complete\":true" "\"complete\":false").toUTF8).isNone &&
        (Record.ofBytes (t.replace "\"phase\":2" "\"phase\": 2").toUTF8).isNone &&
        (Record.ofBytes
            (FvdepCore.Json.print
              { rc with
                  inputs :=
                    [{ role := "src", path := "../x", size := 3, sha256 := "ab",
                       kept := true }] }.value)).isNone &&
        (Record.ofBytes
            (FvdepCore.Json.print
              { rc with
                  inputs :=
                    [{ role := "etc", path := "x", size := 3, sha256 := "ab",
                       kept := true }] }.value)).isNone),
    ("sandbox: T3's zero bounds refused in order (deadline, /tmp, diagnostic, frame), each at 1 " ++
        "accepted; the defaults pass",
      fun _ =>
      ({} : Limits).check.isNone &&
        ({ deadline := 0 } : Limits).check == some "the step deadline is 0 s" &&
        ({ tmpBytes := 0 } : Limits).check == some "the /tmp size is 0" &&
        ({ diagnosticBytes := 0 } : Limits).check == some "the diagnostic cap is 0" &&
        ({ frameBytes := 0 } : Limits).check == some "the frame cap is 0" &&
        ({ deadline := 0, tmpBytes := 0, diagnosticBytes := 0, frameBytes := 0 } : Limits).check ==
          some "the step deadline is 0 s" &&
        ({ deadline := 1, tmpBytes := 1, diagnosticBytes := 1, frameBytes := 1 } :
            Limits).check.isNone),
    ("sandbox: T3's export cap ≥ 1 + ≤ the per-file cap (default = it)", fun _ =>
      ({} : Limits).exportCap == ({} : Limits).fileCap &&
        ({ exportBytes := some 0 } : Limits).check.isSome &&
        ({ fileBytes := some 100, exportBytes := some 101 } : Limits).check.isSome &&
        ({ fileBytes := some 100, exportBytes := some 100 } : Limits).check.isNone),
    ("sandbox: B1's scan finds the first error line across chunk boundaries, skipping the rest",
      fun _ =>
      let line := jsonLine ++ "\n"
      let n := line.length / 2
      let a := String.ofList (line.toList.take n)
      let b := String.ofList (line.toList.drop n)
      (scanAll [info ++ "\n" ++ a, b ++ info ++ "\n"]).map (·.line) == some (some 3) &&
        (scanAll [info ++ "\n", info]).isNone &&
        (scanAll [jsonLine]).map (·.line) == some (some 3) &&
        (scanAll
                (List.replicate 50 "x\nyy\n" ++
                  [jsonLine ++ "\n", jsonLine.replace "line\":3" "line\":9"])).map
            (·.line) ==
          some (some 3)),
    ("sandbox: an error line past the cap is never read; Horspool's search finds a marker exactly",
      fun _ =>
      (scanAll [jsonLine ++ "\n"] (cap := 20)).isNone &&
        (FvdepIO.Sandbox.find "abcab".toUTF8 "cab".toUTF8 (FvdepIO.Sandbox.skipOf "cab".toUTF8)
            0) ==
          some 2 &&
        (FvdepIO.Sandbox.find "ab".toUTF8 "abc".toUTF8 (FvdepIO.Sandbox.skipOf "abc".toUTF8)
            0).isNone &&
        (FvdepIO.Sandbox.find "zzbabb".toUTF8 "abb".toUTF8 (FvdepIO.Sandbox.skipOf "abb".toUTF8)
            0) ==
          some 3)]

end PhaseD
