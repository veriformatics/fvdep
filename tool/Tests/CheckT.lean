import FvdepCore.Workflow.Check
import FvdepIO.Toml
import Tests.Core

/-! ## U5b E + V + O: entry resolution, staging, the driver text, the oracle plan -/

/-! ## U8-B2: `fvdep check`'s plan (scripted runs: each stop's line + the exit) -/

namespace CheckT

open FvdepCore FvdepCore.Workflow.Check

/-- A run's writes (`out:` / `err:` + the text, in order) + its exit, each effect answered by
`answer` (fuel-bounded). -/
def writes (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | _ => []
    let (ws, r) := writes answer n (k (answer e))
    (w ++ ws, r)

def runCheck (a : Args) (answer : Eff → Response) : List String × Option UInt32 :=
  writes answer 60 (FvdepCore.Workflow.Check.plan (fun _ => "") {} a)

def noProjectLine : String := "No fvdep.toml found. Run \"fvdep init\" in your project directory.\n"

/-- J2's envelope bytes around a `result` + status commit (`null` or a quoted pin). -/
def envText (error exit result commit trusted : String) : String :=
  "{\"command\":\"check\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++ ",\"result\":" ++
    result ++
    ",\"schema\":1,\"status\":{\"commit\":" ++
    commit ++
    ",\"fetch_error\":null,\"fetched\":null},\"trusted\":" ++
    trusted ++
    "}\n"

def emptyResultText : String := "{\"library\":null,\"modules\":[],\"wrote\":[]}"

def retr (v : Option String) : FvdepCore.Status.Retraction :=
  ⟨"r", v.bind FvdepCore.Ids.EntryVersion.parse⟩

def declOf (kind : FvdepCore.Evidence.Kind) : FvdepCore.Evidence.Decl :=
  { module := Core.modId
    version := ⟨1, 0, 0⟩
    shape := if kind == .proof then some .fn else none
    kind
    impl := if kind == .proof then some "Impl.encode" else none
    proof := if kind == .proof then some "Proof.encode_eq" else none
    adapter := if kind == .proof then none else some ["python3", "a.py"] }

/-- A check context over one proof entry (`Core.decl`): the saved policy, a lock, the pinned
snapshot's notices. -/
def ctxOf (policy : FvdepCore.Status.Policy) (lock : Option FvdepCore.Status.Lock)
    (notices : List FvdepCore.Index.Notice := []) : Ctx :=
  let e : FvdepCore.Manifest.Entry := ⟨Core.decl, ["Impl"], ["Proof"], none⟩
  { dir := "/p"
    mf := ⟨Core.commit, policy, [e]⟩
    lock
    snap := ⟨toString Core.commit, "/t", none, .empty, .empty⟩
    index := ⟨FvdepCore.Index.Command.toolchain, [], notices, [], none⟩
    entries := [e] }

/-- A digest-shaped value: 64 hex digits of one repeated digit (D2). -/
def hexOf (c : Char) : String := String.ofList (List.replicate 64 c)

/-- `Core.key` with D2-valid digests: a receipt over it + `hexOf` exports is within D3. -/
def vkey : FvdepCore.Evidence.ChallengeKey :=
  { Core.key with
    request :=
      { Core.request with
        specClosure := hexOf 'a'
        implSources := some (hexOf 'b')
        proofSources := some (hexOf 'c') } }

def cases : List (String × (Unit → Bool)) :=
  [("check: phase 2's pair counts after phase 1's ok handoff alone (U8 C6, " ++ "reviewer-29 R5.2)",
      fun _ =>
      let b := FvdepCore.Workflow.Check.built2
      b [.phase1 (.failed "x"), .phase2 "a" (.ok "b")] == none &&
        b [.phase1 (.ok "a"), .phase2 "a" (.ok "b")] == some ("a", "b") &&
        b [.phase1 (.ok "a"), .phase2 "c" (.ok "b")] == none &&
        b [.phase2 "a" (.ok "b")] == none),
    ("check: Q6's lakeRev = the first fvdep git entry with a 40-lowercase-hex rev " ++
        "(tested extraction, reviewer-29 R4)",
      fun _ =>
      let a := String.ofList (List.replicate 40 'a')
      let b := String.ofList (List.replicate 40 'b')
      let pkg (n t r : String) : FvdepCore.Json.Value :=
        .obj [("name", .str n), ("rev", .str r), ("type", .str t)]
      let doc (ps : List FvdepCore.Json.Value) : FvdepCore.Json.Value :=
        .obj [("packages", .arr ps)]
      let r := FvdepCore.Workflow.lakeRev
      r (doc [pkg "fvdep" "git" a, pkg "fvdep" "git" b]) == some a &&
        r (doc [pkg "other" "git" b, pkg "fvdep" "git" a]) == some a &&
        r (doc [pkg "fvdep" "path" a]) == none &&
        r (doc [pkg "fvdep" "git" (String.ofList (List.replicate 40 'A'))]) == none &&
        r (doc [pkg "fvdep" "git" "abc"]) == none &&
        r (.obj [("packages", .str "x")]) == none),
    ("check: no project (search or --project) = interface §1's line, exit 2 (U8 Q1)", fun _ =>
      runCheck {}
            (fun
              | .project _ => .project (.ancestors [("/a/b", .absent), ("/a", .absent)])
              | _ => .done) ==
          (["err:" ++ noProjectLine], some 2) &&
        runCheck { project := some "/p" }
            (fun
              | .project _ => .project (.explicit "/p" .absent)
              | _ => .done) ==
          (["err:" ++ noProjectLine], some 2)),
    ("check: a linked manifest + an lstat fault = io naming the file, exit 2 (U8 Q1)", fun _ =>
      runCheck { project := some "/p" }
            (fun
              | .project _ => .project (.explicit "/p" .link)
              | _ => .done) ==
          (["err:infra io: /p/fvdep.toml is a link (never followed)\n"], some 2) &&
        runCheck {}
            (fun
              | .project _ => .project (.ancestors [("/a", .fault "EACCES")])
              | _ => .done) ==
          (["err:infra io: /a/fvdep.toml could not be examined: EACCES\n"], some 2)),
    ("check --json: a stop = its line on stderr, then its envelope, the last write (U8 J1, J2)",
      fun _ =>
      runCheck { json := true }
          (fun
            | .project _ => .project (.ancestors [("/a", .absent)])
            | _ => .done) ==
        (["err:" ++ noProjectLine,
            "bytes:" ++
              envText
                ("{\"code\":\"no_project\",\"detail\":\"No fvdep.toml found. Run \\\"fvdep " ++
                  "init\\\" in your project directory.\"}")
                "2" emptyResultText "null" "[]"],
          some 2)),
    ("check: §5's policy reasons — required adds retracted (PROVEN, MATCHED) + proof " ++
        "(MATCHED); development adds none (U8 J2)",
      fun _ =>
      let pr := FvdepCore.Workflow.Check.policyReasons
      let r := retr none
      pr .required .proven (some r) == [.retracted r] && pr .required .proven none == [] &&
        pr .development .proven (some r) == [] &&
        pr .required .matched none == [.proofRequired] &&
        pr .required .matched (some r) == [.retracted r, .proofRequired] &&
        pr .development .matched (some r) == [] &&
        pr .required .notProven (some r) == [] &&
        pr .required .mismatch (some r) == []),
    ("check: §6's module object — keys ascending, codes, the policy reasons after the verdict's " ++
        "(U8 J2)",
      fun _ =>
      let m : ModReport :=
        { decl := declOf .proof
          verdict := .notProven
          reasons := [⟨.kernelReject, "kernel lean rejected the proof"⟩]
          policy := [.retracted (retr (some "1.1.0"))]
          policyMet := false
          retracted := some (retr (some "1.1.0"))
          lock := some (.outOfDate [.policy])
          receipt := none
          details := ["ignored"] }
      FvdepCore.Index.Command.textOfBytes (FvdepCore.Json.print m.toJson) ==
        "{\"evidence\":\"proof\",\"impl\":\"Impl.encode\",\"lock\":\"out_of_date\"," ++
          "\"module\":\"" ++
          toString Core.modId ++
          "\",\"policy_met\":false,\"reasons\":[{\"code\":\"kernel_reject\",\"detail\":" ++
          "\"kernel lean rejected the proof\"},{\"code\":\"retracted\",\"detail\":" ++
          "\"retracted (r); replacement 1.1.0\"}],\"receipt\":null,\"retracted\":" ++
          "{\"reason\":\"r\",\"replacement\":\"1.1.0\"},\"verdict\":\"not_proven\"," ++
          "\"version\":\"1.0.0\"}"),
    ("check: J2's layout check — an envelope outside schema 1 = internal, exit 2, the default " ++
        "result; a well-formed one passes unchanged (U8 J2)",
      fun _ =>
      let ok : FvdepCore.Doc.Envelope :=
        { command := .check
          exit := .ok
          error := none
          result := FvdepCore.Workflow.Check.emptyResult
          status := ⟨none, none, none⟩
          trusted := [] }
      let big := { ok with result := [("x", .str (String.ofList (List.replicate 70000 'a')))] }
      let c0 := FvdepCore.Workflow.Check.checked ok true
      let c := FvdepCore.Workflow.Check.checked big true
      let pinned := { ok with status := ⟨some Core.commit, none, some "e"⟩ }
      let r := FvdepCore.Workflow.Check.checked pinned false
      ok.wellFormed && c0.exit == .ok && c0.error.isNone &&
        c0.result == FvdepCore.Workflow.Check.emptyResult &&
        !big.wellFormed &&
        c.wellFormed &&
        c.exit == .failure &&
        (c.error.map (·.code)) == some .internal &&
        c.result == FvdepCore.Workflow.Check.emptyResult &&
        r.wellFormed &&
        r.exit == .failure &&
        (r.error.map (·.code)) == some .internal &&
        r.status.commit == some Core.commit &&
        r.status.fetched.isNone &&
        r.status.fetchError.isNone),
    ("check: J2's receipt check — a report whose receipt is outside D3 (a check time outside " ++
        "D2's UTC) = the internal fallback, the pin as its status; a D3 receipt passes " ++
        "(U8 J2, reviewer-30 M2)",
      fun _ =>
      let e : FvdepCore.Manifest.Entry := ⟨Core.decl, ["Impl"], ["Proof"], none⟩
      let proven : ModOut := .judged vkey (.verdict .proven []) [] (some (hexOf 'd', hexOf 'e'))
      let bad := envelope (report (ctxOf .required none) "" [(e, proven)])
      let good := envelope (report (ctxOf .required none) "2026-12-01T00:00:00Z" [(e, proven)])
      bad.exit == .failure && (bad.error.map (·.code)) == some .internal &&
        bad.result == FvdepCore.Workflow.Check.emptyResult &&
        bad.trusted.isEmpty &&
        bad.status.commit == some Core.commit &&
        bad.status.fetched.isNone &&
        bad.status.fetchError.isNone &&
        good.exit == .ok &&
        good.error.isNone),
    ("check: the report — a PROVEN module's receipt + lock state + trusted base, §5's clauses, " ++
        "an exit-2 module with negatives (block + cause) + without (cause alone), P5's " ++
        "disagreement (U8 C8, C11, J2)",
      fun _ =>
      let e : FvdepCore.Manifest.Entry := ⟨Core.decl, ["Impl"], ["Proof"], none⟩
      let t := "2026-12-01T00:00:00Z"
      let proven : ModOut := .judged vkey (.verdict .proven []) [] (some (hexOf 'd', hexOf 'e'))
      let common (p : FvdepCore.Status.Policy) (ts : String) : FvdepCore.Status.Common :=
        ⟨vkey.request, Core.commit, FvdepCore.Judge.verification.id, p, ts⟩
      let rc (p : FvdepCore.Status.Policy) : FvdepCore.Status.Receipt :=
        .proof (common p "2020-01-01T00:00:00Z") (hexOf 'd') (hexOf 'e')
      let one (c : Ctx) (o : ModOut) : Report := report c t [(e, o)]
      let first (r : Report) : Option ModReport := r.modules.head?
      let r0 := one (ctxOf .required none) proven
      let ok0 :=
        (first r0).any
            (fun m =>
              m.verdict == .proven && m.reasons.isEmpty && m.policy.isEmpty && m.policyMet &&
                m.retracted.isNone &&
                m.lock.isNone &&
                m.receipt == some (.proof (common .required t) (hexOf 'd') (hexOf 'e'))) &&
          r0.errs.isEmpty &&
          r0.disagreement.isNone &&
          r0.proven &&
          r0.exit == .ok &&
          (envelope r0).trusted == trustedIds &&
          (envelope r0).error.isNone &&
          (envelope r0).status.commit == some Core.commit
      let cur := one (ctxOf .required (some ⟨Core.commit, [rc .required]⟩)) proven
      let old := one (ctxOf .required (some ⟨Core.commit, [rc .development]⟩)) proven
      let noEntry := one (ctxOf .required (some ⟨Core.commit, []⟩)) proven
      let okLock :=
        (first cur).any (fun m => m.lock == some .current) && cur.disagreement.isNone &&
          (first old).any (fun m => m.lock == some (.outOfDate [.policy])) &&
          (first noEntry).any (fun m => m.lock == some .noEntry) &&
          noEntry.disagreement == some (.missing Core.modId)
      let n : FvdepCore.Index.Notice := ⟨.operation Core.modId, ⟨1, 0, 0⟩, "bad", none⟩
      let retReq := one (ctxOf .required none [n]) proven
      let retDev := one (ctxOf .development none [n]) proven
      let okRet :=
        (first retReq).any
            (fun m =>
              m.policy == [.retracted ⟨"bad", none⟩] && !m.policyMet &&
                m.retracted == some ⟨"bad", none⟩) &&
          retReq.exit == .negative &&
          retReq.proven &&
          (first retDev).any (fun m => m.policy.isEmpty && m.policyMet && m.retracted.isSome) &&
          retDev.exit == .ok
      let neg : FvdepCore.Evidence.Reason := ⟨.buildFailed, "proof build failed"⟩
      let infraNeg : ModOut := .judged Core.key (.infra ⟨.io, "disk"⟩ [neg]) ["cause"] none
      let infraBare : ModOut := .judged Core.key (.infra ⟨.io, "disk"⟩ []) [] none
      let st : FvdepCore.Workflow.Stop := .infra .schema "s"
      let subj := s!"{Core.modId}@1.0.0"
      let cause : FvdepCore.Workflow.Stop := ⟨.io, s!"{subj}: disk", s!"infra io: {subj}: disk"⟩
      let withNeg := one (ctxOf .required (some ⟨Core.commit, [rc .required]⟩)) infraNeg
      let bare := one (ctxOf .required none) infraBare
      let stopped := one (ctxOf .required none) (.stop st)
      let two := report (ctxOf .required none) t [(e, .stop st), (e, infraBare)]
      let okInfra :=
        (first withNeg).any
            (fun m =>
              m.verdict == .notProven && m.reasons == [neg] && !m.policyMet && m.lock.isNone &&
                m.receipt.isNone &&
                m.details == ["cause"]) &&
          withNeg.errs == [cause] &&
          withNeg.exit == .failure &&
          !withNeg.proven &&
          (envelope withNeg).error.map (·.code) == some .io &&
          (envelope withNeg).error.map (·.detail) == some s!"{subj}: disk" &&
          (envelope withNeg).wellFormed &&
          (envelope withNeg).trusted.isEmpty &&
          bare.modules.isEmpty &&
          bare.errs == [cause] &&
          bare.exit == .failure &&
          stopped.modules.isEmpty &&
          stopped.errs == [st] &&
          stopped.exit == .failure &&
          (envelope stopped).error.map (·.code) == some .schema &&
          two.errs == [st, cause] &&
          (envelope two).error.map (·.code) == some .schema
      ok0 && okLock && okRet && okInfra),
    ("check: C4's reason — an import the header may not name, a reserved module name, another " ++
        "rule's source fragment; the code by U6's rule (U8 C4)",
      fun _ =>
      let impl := [("Impl", "import Lean\nunsafe def f := 1\n".toUTF8)]
      let imp := refusedReason impl ⟨"Impl", 1, 0, "header", ["import", "Lean"]⟩
      let name := refusedReason [] ⟨"Fvdep.X", 1, 0, "header", ["name", "Fvdep.X"]⟩
      let other := refusedReason impl ⟨"Impl", 2, 0, "kind", ["Lean.Parser.Command.unsafe"]⟩
      imp ==
          (⟨.importNotAllowed, "implementation uses import Lean (Impl.lean:1)"⟩ :
            FvdepCore.Evidence.Reason) &&
        name ==
          (⟨.reservedModule, "implementation uses a reserved module name (Fvdep/X.lean:1)"⟩ :
            FvdepCore.Evidence.Reason) &&
        other ==
          (⟨.profileConstruct, "implementation uses unsafe (Impl.lean:2)"⟩ :
            FvdepCore.Evidence.Reason)),
    ("check: a manifest over 64 KiB = schema naming it, before any other read (U8 Q3)", fun _ =>
      match
        runCheck { project := some "/p" }
          (fun
            | .project _ => .project (.explicit "/p" .file)
            | .file _ _ _ => .file .tooLarge
            | _ => .done) with
      | ([w], some 2) => w.startsWith "err:infra schema: /p/fvdep.toml: "
      | _ => false)]

/-- `fvdep.toml` text → Lake's parse (IO), then a scripted run over it. -/
def manifestRun (a : Args) (toml : String) (lock : Project.FileObs) (snap : Oracle.Snap)
    (clock : String := "2026-11-30T00:00:00Z") : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  return runCheck a fun
      | .project _ => .project (.explicit "/p" .file)
      | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
      | .parse _ => .parse tree
      | .file _ "fvdep.lock" _ => .file lock
      | .file _ _ _ => .file .absent
      | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
      | .snapshot _ _ => .snapshot (.ok snap)
      | .workflow .store =>
        .workflow (.store (.ok ⟨"/l", String.ofList (List.replicate 64 'b'), "/s"⟩))
      | .workflow (.tools false) => .workflow (.tools (.ok "fp"))
      | .workflow .clock => .workflow (.clock clock)
      | _ => .done

def pin : String := "0123456789abcdef0123456789abcdef01234567"

def emptyToml : String := s!"schema = 1\n\n[library]\ncommit = \"{pin}\"\n"

def snapOf (idx : ByteArray) : Oracle.Snap :=
  ⟨pin, "/t", none, FvdepCore.Index.Command.toolchain.toUTF8, idx⟩

def ioCases : List (String × IO Bool) :=
  [("check: an empty manifest, no lock = the status line alone, exit 0 (U8 C2, C8)", do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let r ← manifestRun {} emptyToml .absent (snapOf idx)
        return r == ([s!"out:Status as of library commit {pin} (never fetched)\n"], some 0)),
    ("check: a clock answer outside D2's UTC (the interpreter's empty answer on a failing " ++
        "clock) = the clock's stop, exit 2, no receipt; --json: then the stop's envelope (U8 O2)",
      do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let r ← manifestRun {} emptyToml .absent (snapOf idx) ""
        let j ← manifestRun { json := true } emptyToml .absent (snapOf idx) "2026-13-01T00:00:00Z"
        let line := "err:infra io: the clock gave no UTC time\n"
        return r == ([line], some 2) &&
            match j with
            | ([l, b], some 2) => l == line && b.startsWith "bytes:"
            | _ => false),
    ("check --json: an empty manifest = the envelope alone, the pin as its status, exit 0 " ++
        "(U8 J1, J2)",
      do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let r ← manifestRun { json := true } emptyToml .absent (snapOf idx)
        return r == (["bytes:" ++ envText "null" "0" emptyResultText s!"\"{pin}\"" "[]"], some 0)),
    ("check: a requested id outside the manifest = usage naming it, exit 2 (U8 C1)", do
      match FvdepCore.Ids.ModuleId.parse "base64.decode" with
      | none =>
        return false
      | some m =>
        let r ← manifestRun { ids := [m] } emptyToml .absent (snapOf .empty)
        return r == (["err:base64.decode is not a module of fvdep.toml\n"], some 2)),
    ("check: a lock over its cap = schema too_large; another toolchain = §1's message (Q4, Q5)", do
      let r1 ← manifestRun {} emptyToml .tooLarge (snapOf .empty)
      let r2 ←
        manifestRun {} emptyToml .absent ⟨pin, "/t", none, "leanprover/lean4:v4.0.0".toUTF8, .empty⟩
      return r1 == (["err:infra schema: /p/fvdep.lock: too_large\n"], some 2) &&
          match r2 with
          | ([w], some 2) =>
            w.startsWith s!"err:Library commit {pin} uses Lean leanprover/lean4:v4.0.0"
          | _ => false)]

end CheckT
