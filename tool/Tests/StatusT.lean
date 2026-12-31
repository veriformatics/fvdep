import FvdepCore.Workflow.Status
import Tests.LockT

namespace StatusT

open FvdepCore

/-- A run's observable effects: the writes, the project-file reads, the capture + discovery (their
absence = no source read), any build-side or write effect named. -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | .file _ name _ => ["read:" ++ name]
      | .workflow (.capture _ ms) => ["capture:" ++ ",".intercalate ms]
      | .workflow (.closure i _ _) => [s!"closure:{i}"]
      | .workflow (.tools _) => ["tools"]
      | .workflow (.rows _) => ["rows"]
      | .workflow .clock => ["clock"]
      | .workflow (.guard d) => ["guard:" ++ d]
      | .replace _ _ => ["replace"]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep status` over a project whose manifest is `toml` + whose lock is `lock`: Lake's parse
real, the pinned snapshot an empty library, the capture's answer `cap`. -/
def statusRun (a : FvdepCore.Workflow.Status.Args) (toml : String) (lock : Project.FileObs)
    (cap : Except String (List (String × ByteArray)) := .ok []) :
    IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
  | .error _ =>
    return ([], none)
  | .ok idx =>
    return trace
        (fun
          | .project _ => .project (.explicit "/p" .file)
          | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
          | .parse _ => .parse tree
          | .file _ "fvdep.lock" _ => .file lock
          | .file _ _ _ => .file .absent
          | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
          | .snapshot _ _ => .snapshot (.ok (CheckT.snapOf idx))
          | .workflow .store =>
            .workflow (.store (.ok ⟨"/l", String.ofList (List.replicate 64 'b'), "/s"⟩))
          | .workflow (.capture _ _) => .workflow (.capture cap)
          | _ => .done)
        60 (FvdepCore.Workflow.Status.plan (fun _ => "") {} a)

def proofToml : String :=
  CheckT.emptyToml ++ "\n[modules.\"base64.encode\"]\nversion = \"1.0.0\"\nshape = \"fn\"\n" ++
    "impl_modules = [\"Impl\"]\nproof_modules = [\"Proof\"]\nimpl = \"Impl.encode\"\n" ++
    "proof = \"Proof.encode_eq\"\n"

/-- The lock of `toml`'s manifest: its pin + one proof receipt per module under `profile`. -/
def lockOf (toml : String) (profile : String) : IO (Option ByteArray) := do
  let tree ← FvdepIO.Toml.parseTree toml
  match FvdepCore.Workflow.manifestOf "/p" tree with
  | .error _ =>
    return none
  | .ok mf =>
    let rs : List FvdepCore.Status.Receipt :=
      mf.modules.map fun e =>
        .proof
          ⟨⟨e.decl, LockT.hex 'a', some (LockT.hex 'b'), some (LockT.hex 'c'), none⟩, mf.library,
            profile, .required, "2026-12-01T00:00:00Z"⟩
          (LockT.hex 'd') (LockT.hex 'e')
    return some (FvdepCore.Doc.encodeLock ⟨mf.library, rs⟩)

def ref : String := "base64.encode@1.0.0"

/-- J2's status envelope bytes around a `result` + the status commit (`null` or a quoted pin). -/
def envText (error exit result commit : String) : String :=
  "{\"command\":\"status\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++ ",\"result\":" ++
    result ++
    ",\"schema\":1,\"status\":{\"commit\":" ++
    commit ++
    ",\"fetch_error\":null,\"fetched\":null},\"trusted\":[]}\n"

def moduleText (code detail : String) : String :=
  "{\"delivered\":false,\"impl\":\"Impl.encode\",\"module\":\"base64.encode\",\"reason\":" ++
    "{\"code\":\"" ++
    code ++
    "\",\"detail\":\"" ++
    detail ++
    "\"},\"version\":\"1.0.0\"}"

def pinQ : String := "\"" ++ CheckT.pin ++ "\""

def cases : List (String × (Unit → Bool)) :=
  [("status: the trusted base = the ledger's 35 residues in order but the differential arm's " ++
        "(oracle-driver, adapter-step), the C arm's (c-shim, c-build, bindings) + growth's " ++
        "(growth-io, http) + admission's (verdict-store), " ++
        "lock-receipts last; check's + lock's = its first 26 " ++
        "(U8 S2, S3, C8, J2)",
      fun _ =>
      let all :=
        ["interpreter", "profile-table", "lean-parser", "runtime", "os", "sha", "toml-parse",
          "sys-shim", "lean-env", "literal", "bwrap", "lean-toolchain", "cache-fs", "kernels",
          "export-parse", "toolchain-install", "kernel-steps", "recheck-runner", "sandbox-spawn",
          "step-helper", "project-snapshot", "failure-bundle", "git", "library-store",
          "oracle-driver", "observe-driver", "workflow-io", "lock-receipts", "adapter-step",
          "c-shim", "c-build", "bindings", "growth-io", "http", "verdict-store", "wasm-build",
          "wasm-runtime", "wasm-loader"]
      let delivery :=
        ["interpreter", "profile-table", "lean-parser", "runtime", "os", "sha", "toml-parse",
          "sys-shim", "lean-env", "literal", "bwrap", "lean-toolchain", "cache-fs", "kernels",
          "export-parse", "toolchain-install", "kernel-steps", "recheck-runner", "sandbox-spawn",
          "step-helper", "project-snapshot", "failure-bundle", "git", "library-store",
          "observe-driver", "workflow-io", "lock-receipts"]
      FvdepCore.Trust.residues.map (·.1) == all &&
        FvdepCore.Workflow.Status.trustedIds == delivery &&
        FvdepCore.Workflow.Check.trustedIds == delivery.take 26),
    ("status: a reason's detail = D1's clip of its composed text — a 65,537-byte retraction " ++
        "text → its first 65,520 bytes + ` [truncated]` inside the report's own envelope " ++
        "(exit 0, no internal fallback); a 65,536-byte one kept byte for byte (U8 J2, U3 D1)",
      fun _ =>
      let reason (n : Nat) : FvdepCore.Status.StatusReason :=
        .retracted ⟨String.ofList (List.replicate n 'a'), none⟩
      let env (n : Nat) : FvdepCore.Doc.Envelope :=
        FvdepCore.Workflow.Status.envelope
          { modules := [⟨CheckT.declOf .proof, some (reason n)⟩]
            errs := []
            disagreement := none
            delivered := false
            head := .pinned Core.commit
            exit := .ok }
      let json (n : Nat) : String :=
        FvdepCore.Index.Command.textOfBytes (FvdepCore.Doc.Answer.jsonLine (env n))
      let rt := FvdepCore.Workflow.Status.reasonText
      let as (k : Nat) : String := String.ofList (List.replicate k 'a')
      let field (s : String) : String := "\"detail\":\"" ++ s ++ "\""
      (rt (reason 65509)).utf8ByteSize == 65537 && (rt (reason 65508)).utf8ByteSize == 65536 &&
        (env 65509).exit == .ok &&
        (env 65509).error.isNone &&
        (env 65508).exit == .ok &&
        (env 65508).error.isNone &&
        ((json 65509).splitOn (field ("retracted (" ++ as 65509 ++ " [truncated]"))).length == 2 &&
        ((json 65508).splitOn (field ("retracted (" ++ as 65508 ++ "); no replacement"))).length ==
          2),
    ("status: the disagreement = D1's clip of its composed text (a 65,497-byte module id inside " ++
        "`fvdep.lock lists …`) → its first 65,520 bytes + ` [truncated]` inside the report's " ++
        "own envelope (U8 J2, U3 D1)",
      fun _ =>
      match FvdepCore.Ids.ModuleId.parse ("a." ++ String.ofList (List.replicate 65495 'x')) with
      | none => false
      | some m =>
        let env :=
          FvdepCore.Workflow.Status.envelope
            { modules := []
              errs := []
              disagreement := some (.extra m)
              delivered := false
              head := .pinned Core.commit
              exit := .negative }
        let json := FvdepCore.Index.Command.textOfBytes (FvdepCore.Doc.Answer.jsonLine env)
        let xs := String.ofList (List.replicate 65495 'x')
        let field := "\"disagreement\":\"fvdep.lock lists a." ++ xs ++ ", whic [truncated]\""
        (FvdepCore.Workflow.Check.disagreementText (.extra m)).utf8ByteSize > 65536 &&
          env.exit == .negative &&
          env.error.isNone &&
          (json.splitOn field).length == 2),
    ("status: §3's reason texts + §6's codes (U8 S2, J2)", fun _ =>
      let rt := FvdepCore.Workflow.Status.reasonText
      let rc := FvdepCore.Workflow.Status.reasonCode
      rt .noEntry == "no lock entry" &&
        rt .olderProfile == "the proof was checked under an older verification profile" &&
        rt (.stale [.implSources, .proofSources]) ==
          "lock entry is stale (the implementation sources, the proof sources)" &&
        rt .testEvidenceOnly == "test evidence only" &&
        rt (.disagree [.library]) ==
          "fvdep.lock and fvdep.toml disagree (the library commits differ)" &&
        rc .olderProfile == .staleReceipt &&
        rc (.stale []) == .staleReceipt &&
        rc .noEntry == .notDelivered &&
        rc .testEvidenceOnly == .notDelivered &&
        rc (.disagree []) == .notDelivered &&
        rc (.retracted ⟨"r", none⟩) == .retracted)]

def ioCases : List (String × IO Bool) :=
  [("status: no lock = every module `no lock entry`, exit 1, no source read (U8 S1)", do
      let r ← statusRun {} proofToml .absent
      return r ==
          (LockT.reads ++ ["out:NOT DELIVERED " ++ ref ++ ": no lock entry\n" ++ LockT.statusLine],
            some 1)),
    ("status: an empty manifest + no lock = the status line alone, exit 0 (U8 S1)", do
      let r ← statusRun {} CheckT.emptyToml .absent
      return r == (LockT.reads ++ ["out:" ++ LockT.statusLine], some 0)),
    ("status: a disagreement first = every module not delivered with it, exit 1, nothing else " ++
        "read (U8 S1, U2 P5)",
      do
      let other := "1123456789abcdef0123456789abcdef01234567"
      let r ← statusRun {} proofToml (.bytes (LockT.emptyLock other).toUTF8)
      let e ← statusRun {} CheckT.emptyToml (.bytes (LockT.emptyLock other).toUTF8)
      let d := "fvdep.lock and fvdep.toml disagree (the library commits differ)"
      return r ==
            (LockT.reads ++ ["out:NOT DELIVERED " ++ ref ++ ": " ++ d ++ "\n" ++ LockT.statusLine],
              some 1) &&
          e == (LockT.reads ++ ["out:" ++ d ++ "\n" ++ LockT.statusLine], some 1)),
    ("status: an older verification profile = its reason before any source read, exit 1 (U8 S1)", do
      match ← lockOf proofToml "fvdep/verification/0" with
      | none =>
        return false
      | some lk =>
        let r ← statusRun {} proofToml (.bytes lk)
        return r ==
            (LockT.reads ++
                ["out:NOT DELIVERED " ++ ref ++
                    ": the proof was checked under an older verification profile\n" ++
                    LockT.statusLine],
              some 1)),
    ("status: a current receipt = one capture of the modules, then C3's inputs (here: a module " ++
        "the pinned library lacks = exit 2, its line on stderr) (U8 S1)",
      do
      match ← lockOf proofToml FvdepCore.Judge.verification.id with
      | none =>
        return false
      | some lk =>
        let r ← statusRun {} proofToml (.bytes lk)
        return r ==
            (LockT.reads ++
                ["capture:Impl,Proof", "out:" ++ LockT.statusLine,
                  "err:infra schema: " ++ ref ++ " is no operation of library commit " ++
                    CheckT.pin ++
                    "\n"],
              some 2)),
    ("status: a failed capture = its stop, exit 2; --json: then the stop's envelope (U8 S1, J1)", do
      match ← lockOf proofToml FvdepCore.Judge.verification.id with
      | none =>
        return false
      | some lk =>
        let why := "Impl.lean is a link (never followed)"
        let r ← statusRun {} proofToml (.bytes lk) (.error why)
        let j ← statusRun { json := true } proofToml (.bytes lk) (.error why)
        return r ==
              (LockT.reads ++ ["capture:Impl,Proof", "err:infra io: " ++ why ++ "\n"], some 2) &&
            j ==
              (LockT.reads ++
                  ["capture:Impl,Proof", "err:infra io: " ++ why ++ "\n",
                    "bytes:" ++
                      envText ("{\"code\":\"io\",\"detail\":\"" ++ why ++ "\"}") "2"
                        "{\"disagreement\":null,\"modules\":[]}" "null"],
                some 2)),
    ("status --json: no lock + a disagreement = §6's status objects, the pin (U8 J2)", do
      let other := "1123456789abcdef0123456789abcdef01234567"
      let a ← statusRun { json := true } proofToml .absent
      let d ← statusRun { json := true } proofToml (.bytes (LockT.emptyLock other).toUTF8)
      let dt := "fvdep.lock and fvdep.toml disagree (the library commits differ)"
      return a ==
            (LockT.reads ++
                ["bytes:" ++
                    envText "null" "1"
                      ("{\"disagreement\":null,\"modules\":[" ++
                        moduleText "not_delivered" "no lock entry" ++
                        "]}")
                      pinQ],
              some 1) &&
          d ==
            (LockT.reads ++
                ["bytes:" ++
                    envText "null" "1"
                      ("{\"disagreement\":\"the library commits differ\",\"modules\":[" ++
                        moduleText "not_delivered" dt ++
                        "]}")
                      pinQ],
              some 1))]

end StatusT
