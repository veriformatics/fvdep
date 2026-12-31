import FvdepCore.Cli
import Tests.ProfileReportT

open FvdepCore.Cli

namespace ProfileCheckT

open Lean FvdepCore FvdepCore.Protocol FvdepCore.Oracle FvdepCore.Workflow

def sigStep : Sig := ⟨"step", [.nat], .plain .nat⟩

def sigComb : Sig := ⟨"combine", [.nat, .nat], .plain .nat⟩

def sigRead : Sig := ⟨"read", [.utf16], .option .bytes⟩

def sigText : Sig := ⟨"t", [.text], .plain .text⟩

def nat (n : Nat) : Val := .nat n

/-- A sample step's output: the count line + each record's two lines. -/
def out (s : Nat) (recs : List (List Val × Reply)) : String :=
  toString s ++ "\n" ++
    String.join (recs.map fun r => Wire.encodeArgs r.1 ++ "\n" ++ Wire.resultLine r.2 ++ "\n")

def readOk (sig : Sig) (w : Nat) (b : String) (rs : List (List Val × Reply)) : Bool :=
  match SampleRead.read sig w b.toUTF8 with
  | .ok xs => xs == rs
  | .error _ => false

def readFault (sig : Sig) (w : Nat) (b : ByteArray) (f : SampleRead.Fault) : Bool :=
  match SampleRead.read sig w b with
  | .error g => g == f
  | .ok _ => false

def stepRecs : List (List Val × Reply) :=
  [([nat 0], .ok (nat 0)), ([nat 2], .ok (nat 22)), ([nat 1], .ok (nat 11))]

/-- A profile operation `name` with `devs` deviations (witness `M.w<j>`). -/
def opOf (name : String) (devs : Nat) : Index.Registry.ProfileOp :=
  { name
    api := ""
    contract := ""
    model := `M.model
    modelSays := ""
    domain := `M.domain
    domainSays := ""
    input := `M.input
    output := `M.output
    adapterSays := ""
    samples := `M.samples
    claim := `M.claim
    deviations :=
      (List.range devs).map fun j =>
        ⟨s!"d{j}", "", `M.guard, `M.behaviour, Name.str `M s!"w{j}", `M.dclaim⟩ }

def scope : String := ProfileCheck.scopeLine ++ "\n"

/-- The loop's effects as texts: each sample step's rank, each adapter step's rank + batch, the
writes. -/
def traceL (answer : FvdepCore.Eff → FvdepCore.Response) :
    Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .workflow (.evaluate i _ _ _ _) => [s!"eval:{i}"]
      | .workflow (.adapter i _ _ b) => [s!"adapter:{i}:" ++ Index.Command.textOfBytes b]
      | .workflow (.closure i _ rs) => [s!"closure:{i}:" ++ ",".intercalate rs]
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | _ => []
    let (ws, r) := traceL answer n (k (answer e))
    (w ++ ws, r)

def obs (replies : String) (ended : AdapterEnd := .exited 0) : AdapterObs :=
  ⟨"f", some "f", ended, replies.toUTF8, "fixture stopped"⟩

/-- Each step answers by its rank: the sample step's output, the adapter's observation. -/
def answerL (samples : Nat → Except Cause String) (adapter : Nat → Except Cause AdapterObs) :
    FvdepCore.Eff → FvdepCore.Response
  | .workflow (.evaluate i _ _ _ _) => .workflow (.evaluate ((samples i).map (·.toUTF8)))
  | .workflow (.adapter i _ _ _) => .workflow (.adapter (adapter i))
  | _ => .done

def ops2 : List (Index.Registry.ProfileOp × Part) :=
  [(opOf "step" 1, ⟨sigStep, `M.model, "evaluate step"⟩),
    (opOf "combine" 0, ⟨sigComb, `M.model, "evaluate combine"⟩)]

def samples2 : Nat → Except Cause String
  | 0 => .ok (out 2 stepRecs)
  | 1 => .ok (out 1 [([nat 1, nat 2], .ok (nat 5))])
  | _ => .error ⟨.io, "no such step"⟩

def loopRun (lim : Check.Limits) (samples : Nat → Except Cause String)
    (adapter : Nat → Except Cause AdapterObs) (ops : List (Index.Registry.ProfileOp × Part)) :
    List String × Option UInt32 :=
  traceL (answerL samples adapter) 40
    (ProfileCheck.loop ⟨false, Core.commit⟩ lim "p@1.0.0" `M "/v" "/d" ["python3", "a.py"] 0 {} ops)

def req (op : String) (args : List Nat) : String :=
  "{\"args\":[" ++ ",".intercalate (args.map toString) ++ "],\"op\":\"" ++ op ++ "\"}\n"

def stepBatch : String := req "step" [0] ++ req "step" [2] ++ req "step" [1]

/-- A plan run over ProfileReportT's snapshot (no project, the head), T1 + K2 answered. -/
def planRun (target : String) (argv : Option (List String)) : List String × Option UInt32 :=
  match ProfileReportT.snap2, Package.ProfileRef.parse target with
  | some s, some r =>
    traceL
      (fun
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .workflow (.closure _ _ _) => .workflow (.closure (.error "gone"))
        | _ => .done)
      20 (ProfileCheck.plan (fun _ => "") {} ⟨r, none, argv, false⟩)
  | _, _ => ([], none)

def targetOf (s : String) : Option Index.ProfileRow :=
  (Package.ProfileRef.parse s).bind (ProfileCheck.checkTarget ProfileReportT.rows)

def cases : List (String × (Unit → Bool)) :=
  [("profile check C6: the reader accepts the count + s + w records (unary, binary, optional)",
      fun _ =>
      readOk sigStep 1 (out 2 stepRecs) stepRecs &&
        readOk sigComb 0 (out 1 [([nat 1, nat 2], .ok (nat 5))]) [([nat 1, nat 2], .ok (nat 5))] &&
        readOk sigRead 0 (out 2 [([.utf16 [65]], .ok (.bytes [42])), ([.utf16 []], .err)])
          [([.utf16 [65]], .ok (.bytes [42])), ([.utf16 []], .err)]),
    ("profile check C6: the reader's refusals in reading order (count, ends, malformed, after)",
      fun _ =>
      readFault sigStep 0 (out 0 []).toUTF8 .count && readFault sigStep 0 "4097\n".toUTF8 .count &&
        readFault sigStep 0 "02\nn:0\nok n:0\n".toUTF8 .count &&
        readFault sigStep 0 "00001\n".toUTF8 .count &&
        readFault sigStep 0 "1".toUTF8 .count &&
        readFault sigStep 0 ByteArray.empty .count &&
        readFault sigStep 1 (out 2 (stepRecs.take 2)).toUTF8 (.ends 3) &&
        readFault sigStep 0 "1\nn:0".toUTF8 (.ends 1) &&
        readFault sigStep 0 "1\nn:0\nok n:0".toUTF8 (.ends 1) &&
        readFault sigStep 0 "1\nt:00\nok n:0\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "1\nt:00".toUTF8 (.ends 1) &&
        readFault sigStep 0 "1\nn:0\nmalformed\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "1\nn:0\nok n:0\n\n".toUTF8 .after &&
        readFault sigStep 0 (out 1 (stepRecs.take 2)).toUTF8 .after &&
        readFault sigStep 0 ⟨#[0x31, 0x0A, 0xFF, 0x0A, 0x6F, 0x6B, 0x0A]⟩ (.malformed 1) &&
        readFault sigComb 0 "1\nn:1\nok n:5\n".toUTF8 (.malformed 1) &&
        readFault sigRead 0 "1\nu:0041\nok n:1\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "1\nn:01\nok n:1\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "4096\n".toUTF8 (.ends 1)),
    ("profile check C6: emit = the count + per input its W1 line + the model's W2 line " ++
        "(samples, " ++
        "then witnesses; one value | a pair; optional results); the reader takes it back",
      fun _ =>
      Sample.emit (fun (x : Nat) => x + 1) [0, 2] [9] ==
          "2\nn:0\nok n:1\nn:2\nok n:3\nn:9\nok n:10\n" &&
        Sample.emit (fun (a b : Nat) => a + 2 * b) [(1, 2), (4, 0)] [(0, 3)] ==
          "2\nn:1 n:2\nok n:5\nn:4 n:0\nok n:4\nn:0 n:3\nok n:6\n" &&
        Sample.emit (fun (x : List UInt16) => if x == [65] then some ([42] : List UInt8) else none)
            ([[65], []] : List (List UInt16)) [] ==
          "2\nu:0041\nok b:2a\nu:\nerr\n" &&
        readOk sigComb 1 (Sample.emit (fun (a b : Nat) => a + 2 * b) [(1, 2), (4, 0)] [(0, 3)])
          [([nat 1, nat 2], .ok (nat 5)), ([nat 4, nat 0], .ok (nat 4)),
            ([nat 0, nat 3], .ok (nat 6))]),
    ("profile check C6: the driver names emit, the model, the samples + each witness in record " ++
        "order, quoted; sampleEmbedded = V3's modules + Sample",
      fun _ =>
      let t := Driver.sampleText `M.N `M.N.model `M.N.samples [`M.N.w1, `M.N.w0]
      (t.splitOn
              ("out.putStr («FvdepCore».«Oracle».«Sample».«emit» (@«M».«N».«model») " ++
                "(@«M».«N».«samples») [(@«M».«N».«w1»), (@«M».«N».«w0»)])")).length ==
          2 &&
        t.startsWith "import «M».«N»\nimport Fvdep.Semver.Version.V1_0_0\n" &&
        ((Driver.sampleText `M.N `M.N.model `M.N.samples []).splitOn
              "(@«M».«N».«samples») [])").length ==
          2 &&
        Driver.sampleEmbedded.map (·.1) ==
          [`FvdepCore.Protocol.Types, `FvdepCore.Oracle.Wire, `FvdepCore.Oracle.Sample]),
    ("profile check C1: one entry — a version = that row (either area), none = the current " ++
        "published, else the current preview (never past an emptied latest version)",
      fun _ =>
      ((targetOf "npm:a@1").map (toString ·.version)) == some "1.2.0" &&
        ((targetOf "npm:a@1").map (·.area)) == some .published &&
        ((targetOf "npm:a@1@1.1.0").map (·.area)) == some .preview &&
        (targetOf "npm:b@1").isNone &&
        ((targetOf "npm:b@1@1.0.0").map (toString ·.version)) == some "1.0.0" &&
        ((targetOf "npm:b@1@1.1.0").map (·.operations.length)) == some 0 &&
        (targetOf "npm:c@1").isNone),
    ("profile check C5: unknown, emptied + no adapter stop before any discovery; a known target " ++
        "with an adapter starts K2's discovery of [M, W's version module]",
      fun _ =>
      planRun "npm:zz@1" (some ["a"]) ==
          (["err:unknown target npm:zz@1: the library snapshot " ++ CheckT.pin ++
                " does not list it\n"],
            some 2) &&
        planRun "npm:b@1@1.1.0" (some ["a"]) ==
          (["err:npm:b@1@1.1.0 lists no operations\n"], some 2) &&
        planRun "npm:a@1" none == (["err:" ++ ProfileCheck.noAdapter ++ "\n"], some 2) &&
        planRun "npm:a@1" (some ["a"]) ==
          (["closure:0:Fvdep.Registry.Profiles.Npm.A.V1_2_0,Fvdep.Semver.Version.V1_0_0",
              "err:infra io: npm:a@1@1.2.0: the library: gone\n"],
            some 2)),
    ("profile check C5: every comparison matches = MODEL MATCHES with the supported count; the " ++
        "scope line once an adapter step was asked",
      fun _ =>
      loopRun {} samples2
          (fun
            | 0 => .ok (obs "{\"ok\":0}\n{\"ok\":22}\n{\"ok\":11}\n")
            | _ => .ok (obs "{\"ok\":5}\n"))
          ops2 ==
        (["eval:0", "adapter:0:" ++ stepBatch, "eval:1", "adapter:1:" ++ req "combine" [1, 2],
            "out:MODEL MATCHES p@1.0.0 (4 inputs)\n", "err:" ++ scope],
          some 0)),
    ("profile check C5: the first mismatch per operation, record order, exit 1; an unsupported " ++
        "reply = no comparison",
      fun _ =>
      loopRun {} samples2
            (fun
              | 0 => .ok (obs "{\"ok\":99}\n{\"ok\":98}\n{\"ok\":11}\n")
              | _ => .ok (obs "{\"ok\":7}\n"))
            ops2 ==
          (["eval:0", "adapter:0:" ++ stepBatch, "eval:1", "adapter:1:" ++ req "combine" [1, 2],
              "out:MODEL DIFFERS p@1.0.0 step: input [0]: package 99, model 0\n" ++
                "MODEL DIFFERS p@1.0.0 combine: input [1,2]: package 7, model 5\n",
              "err:" ++ scope],
            some 1) &&
        (loopRun {} samples2
              (fun
                | 0 => .ok (obs "{\"unsupported\":true}\n{\"ok\":22}\n{\"ok\":11}\n")
                | _ => .ok (obs "{\"ok\":5}\n"))
              ops2).1.contains
          "out:MODEL MATCHES p@1.0.0 (3 inputs)\n"),
    ("profile check C5: an adapter fault stops the run (exit 2), the earlier mismatch lines " ++
        "kept " ++
        "(this operation's too), no later step",
      fun _ =>
      loopRun {} samples2
            (fun
              | 0 => .ok (obs "{\"ok\":99}\n{\"ok\":22}\n{\"ok\":11}\n")
              | _ => .ok (obs "" (.exited 9)))
            (ops2 ++ [(opOf "later" 0, ⟨sigStep, `M.model, "evaluate later"⟩)]) ==
          (["eval:0", "adapter:0:" ++ stepBatch, "eval:1", "adapter:1:" ++ req "combine" [1, 2],
              "out:MODEL DIFFERS p@1.0.0 step: input [0]: package 99, model 0\n",
              "err:" ++ scope ++
                "infra adapter: p@1.0.0 combine: adapter python3: exited with code 9 before " ++
                "replying to input [1,2] (stderr: fixture stopped)\n"],
            some 2) &&
        loopRun {} samples2 (fun _ => .ok (obs "{\"ok\":99}\nnot JSON\n")) ops2 ==
          (["eval:0", "adapter:0:" ++ stepBatch,
              "out:MODEL DIFFERS p@1.0.0 step: input [0]: package 99, model 0\n",
              "err:" ++ scope ++
                "infra adapter: p@1.0.0 step: adapter python3: its reply to input [2] is not " ++
                "JSON\n"],
            some 2)),
    ("profile check C5: fvdep's own faults — the sample step's (no scope line, no adapter), the " ++
        "reader's, a request outside the profile, the batch cap, the adapter step's setup",
      fun _ =>
      loopRun {} (fun _ => .error ⟨.sandboxSetup, "bwrap refused"⟩) (fun _ => .ok (obs "")) ops2 ==
          (["eval:0", "err:infra sandbox_setup: p@1.0.0 step: bwrap refused\n"], some 2) &&
        loopRun {} (fun _ => .ok "0\n") (fun _ => .ok (obs "")) ops2 ==
          (["eval:0",
              "err:infra io: p@1.0.0 step: the sample step's output has no sample count " ++
                "from 1 to 4096\n"],
            some 2) &&
        loopRun {} (fun _ => .ok (out 1 [([.text (List.replicate 65537 'a')], .ok (.text ['b']))]))
            (fun _ => .ok (obs "")) [(opOf "t" 0, ⟨sigText, `M.model, "evaluate t"⟩)] ==
          (["eval:0",
              "err:infra io: p@1.0.0 t: sample input 1 is outside the adapter protocol's " ++
                "request profile\n"],
            some 2) &&
        loopRun { oracle := { requestBytes := 10 } } samples2 (fun _ => .ok (obs "")) ops2 ==
          (["eval:0", "err:infra io: p@1.0.0 step: the requests pass 10 bytes\n"], some 2) &&
        loopRun {} samples2 (fun _ => .error ⟨.sandboxSetup, "no userns"⟩) ops2 ==
          (["eval:0", "adapter:0:" ++ stepBatch,
              "err:" ++ scope ++ "infra sandbox_setup: p@1.0.0 step: no userns\n"],
            some 2)),
    ("profile check C6: the plain-name guard refuses a samples or witness name with a numeric " ++
        "component, an empty one or a non-name component",
      fun _ =>
      ProfileCheck.plainRefs [opOf "step" 2] &&
        !ProfileCheck.plainRefs [{ opOf "step" 0 with samples := .num `M 1 }] &&
        !ProfileCheck.plainRefs
            [{ opOf "step" 1 with deviations := [⟨"d", "", `M.g, `M.b, .anonymous, `M.c⟩] }] &&
        !ProfileCheck.plainRefs [{ opOf "step" 0 with samples := Name.str `M "a b" }]),
    ("profile check C5: the grammar — target, --check + --project in any order before --, argv " ++
        "verbatim after it; --check required, -- needs a token, one --project",
      fun _ =>
      let ok (args : List String) : Bool := (Cli.profileArgs args).isSome
      ok ["profile", "npm:a@1", "--check"] && ok ["profile", "--check", "npm:a@1"] &&
        ok ["profile", "npm:a@1", "--check", "--project", "d", "--", "x"] &&
        ok ["--project", "d", "profile", "npm:a@1", "--check", "--", "--check"] &&
        !ok ["profile", "npm:a@1"] &&
        !ok ["profile", "npm:a@1", "--check", "--"] &&
        !ok ["profile", "npm:a@1", "--check", "--project", "--"] &&
        !ok ["profile", "npm:a@1", "--check", "--project", "--", "--", "x"] &&
        ok ["profile", "npm:a@1", "--check", "--project", "./--", "--", "x"] &&
        !ok ["profile", "npm:a@1", "--check", "--check"] &&
        !ok ["--project", "d", "profile", "npm:a@1", "--check", "--project", "e"] &&
        !ok ["profile", "npm:p@1#A", "--check"] &&
        !ok ["profile", "--check"] &&
        ((Cli.profileArgs ["profile", "npm:a@1", "--check", "--", "x", "--project", "y"]).bind
            (·.argv)) ==
          some ["x", "--project", "y"] &&
        ((Cli.profileArgs ["profile", "npm:a@1", "--check", "--project", "d"]).bind (·.project)) ==
          some "d")]

/-- Q4: the sample driver's embedded list = V3's modules + Sample, each text = its file's bytes as
built. -/
def ioCases : List (String × IO Bool) :=
  [("profile check C6: Q4 — the sample driver embeds Types, Wire + Sample exactly", do
      let es := FvdepCore.Oracle.Driver.sampleEmbedded
      es.allM fun m => do
          return m.2 == (← IO.FS.readFile ⟨(m.1.toString.replace "." "/") ++ ".lean"⟩))]

end ProfileCheckT
