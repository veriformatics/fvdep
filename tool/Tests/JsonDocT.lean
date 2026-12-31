import Tests.GrowAdmitT
import Tests.GrowStatusT
import Tests.ProfileCheckT

namespace JsonDocT

open FvdepCore
open FvdepCore.Json (Value)

/-- A plan's document over scripted answers: its stderr writes, then the one `outBytes`, the last
write, + its exit; any other write on stdout = none. -/
def docOf (answer : Eff → Response) : Nat → Plan UInt32 → Option (List String × ByteArray × UInt32)
  | 0, _ | _, .pure _ => none
  | n + 1, .step e k =>
    match e with
    | .outBytes b =>
      match k .done with
      | .pure c => some ([], b, c)
      | _ => none
    | .err s => (docOf answer n (k .done)).map fun r => (s :: r.1, r.2)
    | .out _ => none
    | _ => docOf answer n (k (answer e))

def quiet : Eff → Response := fun _ => .done

/-- The document read back (interface §6 + U3 J4): canonical bytes + LF, the envelope's seven
members, the command, the exit (the plan's), a cause exactly on exit 2, the result's members →
the result. -/
def readBack (cmd : String) (code : Nat) (keys : List String)
    (r : Option (List String × ByteArray × UInt32)) : Option Value := do
  let (_, b, c) ← r
  let .ok v := FvdepCore.Json.decode (b.extract 0 (b.size - 1)) | none
  let .obj ms := v | none
  let .obj result ← ms.lookup "result" | none
  let ok :=
    b.data == ((FvdepCore.Json.print v).push 0x0A).data &&
      ms.map (·.1) == ["command", "error", "exit", "result", "schema", "status", "trusted"] &&
      ms.lookup "command" == some (.str cmd) &&
      ms.lookup "schema" == some (.int 1) &&
      ms.lookup "exit" == some (.int code) &&
      c.toNat == code &&
      (ms.lookup "error" == some .null) == (code != 2) &&
      result.map (·.1) == keys
  if ok then
    some (.obj result)
  else
    none

/-- The error's code of a document. -/
def causeOf (r : Option (List String × ByteArray × UInt32)) : Option Value := do
  let (_, b, _) ← r
  let .ok v := FvdepCore.Json.decode (b.extract 0 (b.size - 1)) | none
  (← v.get? "error").get? "code"

/-- The member at a path of keys. -/
def at? (v : Option Value) (path : List String) : Option Value :=
  path.foldl (fun v k => v.bind (·.get? k)) v

def lenAt (v : Option Value) (path : List String) : Option Nat :=
  match at? v path with
  | some (.arr xs) => some xs.length
  | _ => none

def showKeys : List String :=
  ["abi", "notices", "operation", "profiles", "removed", "spec", "versions"]

/-- `show --json` over the head snapshot `s`; T1 answers, the export's closure is refused. -/
def showDoc (target : String) (s : Option Oracle.Snap) :
    Option (List String × ByteArray × UInt32) :=
  s.bind fun s =>
    docOf
      (fun
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .workflow (.tools _) => .workflow (.tools (.ok "fp"))
        | .workflow (.closure _ _ _) => .workflow (.closure (.error "gone"))
        | _ => .done)
      40 (Workflow.Report.showPlan (fun _ => "") {} ⟨target, none, true⟩)

def profileKeys : List String := ["inputs", "matches", "mismatches", "profile"]

open ProfileCheckT in
/-- `profile --check --json`'s loop over scripted samples + adapter replies. -/
def loopDoc (adapter : Nat → Except Oracle.Cause Workflow.AdapterObs) :
    Option (List String × ByteArray × UInt32) :=
  docOf (answerL samples2 adapter) 40
    (Workflow.ProfileCheck.loop ⟨true, Core.commit⟩ {} "p@1.0.0" `M "/v" "/d" ["python3", "a.py"] 0
      {} ops2)

/-- `profile <target> --check --json` over ProfileReportT's snapshot, its library discovery
refused. -/
def profileStop (target : String) (argv : Option (List String)) :
    Option (List String × ByteArray × UInt32) :=
  match ProfileReportT.snap2, Package.ProfileRef.parse target with
  | some s, some r =>
    docOf
      (fun
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .workflow (.closure _ _ _) => .workflow (.closure (.error "gone"))
        | _ => .done)
      20 (Workflow.ProfileCheck.plan (fun _ => "") {} ⟨r, none, argv, true⟩)
  | _, _ => none

def stepReplies (x : Nat) : String := s!"\{\"ok\":{x}}\n\{\"ok\":22}\n\{\"ok\":11}\n"

def combReply : String := "{\"ok\":5}\n"

def admitKeys : List String := ["entries", "snapshot", "verification_profile"]

open GrowAdmitT in
/-- `admit --json` over typed outcomes. -/
def admitDoc (os : List Admit.Outcome) : Option (List String × ByteArray × UInt32) :=
  let j := res (lists [] [pub1] [pre1]) os
  docOf quiet 5 (Doc.Answer.document j.text.2.1 (Admit.Bridge.envelope "fvdep/verify/t" j))

def nextKeys : List String := ["expired", "next", "nothing", "skipped"]

/-- `next --json` over a decided selection. -/
def nextDoc (o : Grow.Out Grow.Registry.Doc) : Option (List String × ByteArray × UInt32) :=
  docOf quiet 5
    (Grow.emitAs (Grow.Next.asJson true) (Grow.Next.report GrowNextT.openSt 1800000301 o))

def cases : List (String × (Unit → Bool)) :=
  [("json: show — a removed version's record + notices, an operation's stop, a profile's " ++
        "entries, " ++
        "an unknown id (interface §6: canonical, seven members, the cause exactly on exit 2)",
      fun _ =>
      let gone := readBack "show" 0 showKeys (showDoc "base64.decode@1.0.0" ShowT.removedSnap)
      let stop := showDoc "base64.encode" (ListT.snapWith ListT.ops)
      let prof := readBack "show" 0 showKeys (showDoc "npm:a@1" ProfileReportT.snap2)
      let none' := showDoc "no.such" (ListT.snapWith ListT.ops)
      (at? gone ["removed"]).isSome && at? gone ["removed"] != some .null &&
        lenAt gone ["notices"] == some 1 &&
        at? gone ["operation"] == some .null &&
        (readBack "show" 2 showKeys stop).isSome &&
        (lenAt prof ["profiles"]).any (0 < ·) &&
        lenAt prof ["versions"] == some 0 &&
        (readBack "show" 2 showKeys none').isSome),
    ("json: show — a type past the string cap is cut by U3 D1's rule, the document stays an answer",
      fun _ =>
      let v := ShowT.ty `Fvdep.Semver.Version.V1_0_0.Version
      let ds : List Export.Decl :=
        [⟨`C.long, .defn, [], (List.range 1800).foldr (fun _ b => ShowT.arrow v b) v, none⟩]
      let r :=
        readBack "show" 0 showKeys
          (docOf quiet 5
            (Workflow.Report.showWrite true Core.commit []
              { spec := some (Workflow.Report.constJson ds `C.long) }))
      match Workflow.Report.constType ds `C.long with
      | some t =>
        decide (FvdepCore.Json.maxStringBytes < t.utf8ByteSize) &&
          at? r ["spec", "type"] == some (.str (FvdepCore.Doc.clip t))
      | none => false),
    ("json: profile --check — a stop past the target names its entry, an unknown target none",
      fun _ =>
      let early := profileStop "npm:a@1" none
      let gone := profileStop "npm:a@1" (some ["x"])
      let bad := profileStop "npm:zz@1" (some ["x"])
      let subject r := at? (readBack "profile" 2 profileKeys r) ["profile"]
      subject early == some (.str "npm:a@1@1.2.0") && causeOf early == some (.str "usage") &&
        subject gone == some (.str "npm:a@1@1.2.0") &&
        causeOf gone == some (.str "io") &&
        subject bad == some .null &&
        causeOf bad == some (.str "usage")),
    ("json: profile --check — a match, a mismatch (exit 1, no cause), an adapter's stop", fun _ =>
      let same :=
        readBack "profile" 0 profileKeys
          (loopDoc fun
            | 0 => .ok (ProfileCheckT.obs (stepReplies 0))
            | _ => .ok (ProfileCheckT.obs combReply))
      let differs :=
        readBack "profile" 1 profileKeys
          (loopDoc fun
            | 0 => .ok (ProfileCheckT.obs (stepReplies 99))
            | _ => .ok (ProfileCheckT.obs combReply))
      let stop := loopDoc fun _ => .error ⟨.sandboxSetup, "no userns"⟩
      at? same ["matches"] == some (.bool true) && at? same ["inputs"] == some (.int 4) &&
        lenAt same ["mismatches"] == some 0 &&
        at? same ["profile"] == some (.str "p@1.0.0") &&
        at? differs ["matches"] == some (.bool false) &&
        lenAt differs ["mismatches"] == some 1 &&
        (readBack "profile" 2 profileKeys stop).isSome &&
        causeOf stop == some (.str "sandbox_setup")),
    ("json: trust — the shipped verification profile's object + every residue", fun _ =>
      let r :=
        readBack "trust" 0 ["profile", "residues"]
          (docOf quiet 5 (Trust.jsonPlan FvdepCore.Judge.verification))
      at? r ["profile"] == some FvdepCore.Judge.verification.toJson &&
        lenAt r ["residues"] == some Trust.residues.length),
    ("json: admit — an entry per outcome, a refusal = exit 1, a stop = its cause; the global " ++
        "stage's refusal + stop",
      fun _ =>
      let ok :=
        readBack "admit" 0 admitKeys (admitDoc [.admitted "s", .preview "t" 2 [("C.b", "open")]])
      let no := readBack "admit" 1 admitKeys (admitDoc [.admitted "s", .refused "t" "r" ["d"]])
      let halt := admitDoc [.admitted "s", .infra "t" ⟨.toolMissing, "x"⟩ []]
      let answer : Admit.Eff → Admit.Response := AdmitT.early
      let early (rev : Option String) :=
        docOf
          (fun
            | .admit a => .admit (answer a)
            | _ => .done)
          100 (Admit.Bridge.jsonPlan AdmitT.sha {} FvdepCore.Judge.verification "/lib" rev)
      lenAt ok ["entries"] == some 2 && lenAt no ["entries"] == some 2 &&
        lenAt (readBack "admit" 2 admitKeys halt) ["entries"] == some 2 &&
        causeOf halt == some (.str "tool_missing") &&
        lenAt (readBack "admit" 1 admitKeys (early none)) ["entries"] == some 1 &&
        lenAt (readBack "admit" 2 admitKeys (early (some "main"))) ["entries"] == some 0 &&
        causeOf (early (some "main")) == some (.str "usage")),
    ("json: admit — an identifier stands whole; one past the string cap = the `internal` stop",
      fun _ =>
      let id (n : Nat) := "d." ++ String.ofList (List.replicate n 'a') ++ "@1.0.0"
      let whole := readBack "admit" 0 admitKeys (admitDoc [.admitted (id 65000)])
      let past := admitDoc [.refused (id 65534) "gone" []]
      let entry :=
        match at? whole ["entries"] with
        | some (.arr [x]) => x.get? "entry"
        | _ => none
      entry == some (.str (id 65000)) &&
        lenAt (readBack "admit" 2 admitKeys past) ["entries"] == some 0 &&
        causeOf past == some (.str "internal")),
    ("json: fvdep-grow queue list — the entries in order, an absent root = none, a damaged " ++
        "state = " ++
        "`io` (stderr's line first)",
      fun _ =>
      let doc (a : GrowQueueT.Ans) := docOf (GrowQueueT.answer a) 10 (Grow.Queue.listPlan true)
      let bad := doc { read := .bytes "{".toUTF8 }
      readBack "fvdep-grow queue list" 0 ["queue"]
            (doc { read := .bytes (GrowQueueT.bytesOf GrowQueueT.st1) }) ==
          some
            (.obj
              [("queue",
                  .arr
                    [.obj [("added", .str "1970-01-01T00:00:50Z"), ("target", .str "npm:a")]])]) &&
        lenAt (readBack "fvdep-grow queue list" 0 ["queue"] (doc { kind := .absent })) ["queue"] ==
          some 0 &&
        (readBack "fvdep-grow queue list" 2 ["queue"] bad).isSome &&
        causeOf bad == some (.str "io") &&
        bad.map (·.1.length) == some 1),
    ("json: fvdep-grow next — nothing to do (an absent root), an expired attempt, a choice with " ++
        "its skips in order, a fault past a skip = `fetch_failed` + no skip",
      fun _ =>
      let idle :=
        readBack "fvdep-grow next" 0 nextKeys
          (docOf (GrowQueueT.answer { kind := .absent }) 20 (Grow.Next.plan GrowRankT.sha true))
      let late := readBack "fvdep-grow next" 0 nextKeys (nextDoc ⟨[], .empty⟩)
      let skips : List (Grow.Cand × Grow.Skip) :=
        [(.queued ⟨5, 1, "npm:b@1.0.0"⟩ ⟨.npm, "b", some "1.0.0", none⟩, .declined 2),
          (.ranked "e", .unavailable)]
      let fault := nextDoc ⟨skips, .fault ⟨.npm, "a", none⟩ "curl: x"⟩
      let pick :=
        readBack "fvdep-grow next" 0 nextKeys
          (nextDoc ⟨skips, .pick (.ranked "c") "npm:c@2.0.0" 120 ⟨.empty, "", "", []⟩⟩)
      at? idle ["nothing"] == some (.str "no ranking snapshot and an empty queue") &&
        at? idle ["next"] == some .null &&
        lenAt late ["expired"] == some 1 &&
        at? pick ["next"] ==
          some
            (.obj
              [("cutoff", .str (Library.utcText (1800000301 + 7200))), ("minutes", .int 120),
                ("source", .str "ranking"), ("target", .str "npm:c@2.0.0")]) &&
        at? pick ["nothing"] == some .null &&
        at? pick ["skipped"] ==
          some
            (.arr
              [.obj [("reason", .str "declined at attempt 2"), ("target", .str "npm:b@1.0.0")],
                .obj
                  [("reason", .str "unavailable: no such version"), ("target", .str "npm:e")]]) &&
        lenAt (readBack "fvdep-grow next" 2 nextKeys fault) ["skipped"] == some 0 &&
        causeOf fault == some (.str "fetch_failed")),
    ("json: fvdep-grow status — the report + its root, an absent root = no report, a damaged " ++
        "record = the whole report + `io`",
      fun _ =>
      let doc (w : GrowStatusT.W) :=
        docOf (GrowStatusT.answer w) 4000 (Grow.Overview.plan GrowRankT.sha true)
      let k := "fvdep-grow status"
      let live := readBack k 0 ["report", "state"] (doc { state := GrowStatusT.openBytes })
      let gone := readBack k 0 ["report", "state"] (doc { root := .absent })
      let bad := doc { state := GrowStatusT.admBytes }
      let r := readBack k 2 ["report", "state"] bad
      at? live ["report", "open", "live"] == some (.bool true) &&
        at? live ["report", "repository"] == some .null &&
        at? gone ["report"] == some .null &&
        at? gone ["state"] == at? live ["state"] &&
        (at? live ["state"]).isSome &&
        at? live ["state"] != some .null &&
        lenAt r ["report", "damaged"] == some 1 &&
        lenAt r ["report", "ended"] == some 1 &&
        causeOf bad == some (.str "io"))]

end JsonDocT
