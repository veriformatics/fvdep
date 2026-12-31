import FvdepCore.Workflow.Lock
import FvdepIO.Workflow
import Tests.CheckT

namespace LockT

open FvdepCore FvdepCore.Workflow.Check

/-- A `lock` run's trace: the guard, each project-file read, each replace + each write, in order;
its exit (each effect answered by `answer`, fuel-bounded). -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | .workflow (.guard d) => ["guard:" ++ d]
      | .file _ name _ => ["read:" ++ name]
      | .replace f b =>
        ["replace:" ++ FvdepCore.Status.fileName f ++ ":" ++ FvdepCore.Index.Command.textOfBytes b]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep lock` over a project whose manifest is `toml`: the guard's + the replace's answers
given, Lake's parse real, the pinned snapshot an empty library. -/
def lockRun (a : FvdepCore.Workflow.Lock.Args) (toml : String) (g : FvdepCore.Workflow.GuardObs)
    (rep : Except String Unit) (lock : Project.FileObs := .absent)
    (clock : String := "2026-12-01T00:00:00Z") : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
  | .error _ =>
    return ([], none)
  | .ok idx =>
    return trace
        (fun
          | .project _ => .project (.explicit "/p" .file)
          | .workflow (.guard _) => .workflow (.guard g)
          | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
          | .parse _ => .parse tree
          | .file _ "fvdep.lock" _ => .file lock
          | .file _ _ _ => .file .absent
          | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
          | .snapshot _ _ => .snapshot (.ok (CheckT.snapOf idx))
          | .workflow .store =>
            .workflow (.store (.ok ⟨"/l", String.ofList (List.replicate 64 'b'), "/s"⟩))
          | .workflow (.tools false) => .workflow (.tools (.ok "fp"))
          | .workflow .clock => .workflow (.clock clock)
          | .replace _ _ => .replace rep
          | _ => .done)
        60 (FvdepCore.Workflow.Lock.plan (fun _ => "") {} a)

def busy : String :=
  "Another fvdep command is writing this project. Wait for it to finish, then run the command " ++
    "again."

/-- The canonical lock of the empty manifest pinned at `p`. -/
def emptyLock (p : String) : String := "{\"library\":\"" ++ p ++ "\",\"modules\":[],\"schema\":1}"

/-- The reads of C2's chain after the guard, in order. -/
def reads : List String :=
  ["read:fvdep.toml", "read:fvdep.lock", "read:lifecycle.json", "read:lake-manifest.json"]

def statusLine : String := s!"Status as of library commit {CheckT.pin} (never fetched)\n"

/-- A 64-digit hex digest of one repeated digit. -/
def hex (c : Char) : String := String.ofList (List.replicate 64 c)

/-- A PROVEN outcome of module `m` with well-formed digests. -/
def provenOut (m : FvdepCore.Ids.ModuleId) : FvdepCore.Manifest.Entry × ModOut :=
  let d : FvdepCore.Evidence.Decl := { Core.decl with module := m }
  (⟨d, ["Impl"], ["Proof"], none⟩,
    .judged
      ⟨⟨d, hex 'a', some (hex 'b'), some (hex 'c'), none⟩, Core.commit, Core.profile, "statement"⟩
      (.verdict .proven []) [] (some (hex 'd', hex 'e')))

/-- The commit step alone (`Lock.commit`, text) over hand-built outcomes, each replace
acknowledged. -/
def commitRun (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
    List String × Option UInt32 :=
  trace
    (fun
      | .replace _ _ => .replace (.ok ())
      | _ => .done)
    10 (FvdepCore.Workflow.Lock.commit false c t outs)

/-- Module ids `a.x<c>` for the letters `cs`. -/
def idsOf (cs : List Char) : List FvdepCore.Ids.ModuleId :=
  cs.filterMap fun c => FvdepCore.Ids.ModuleId.parse ("a.x" ++ String.singleton c)

/-- J2's envelope bytes under `lock`. -/
def envText (error exit wrote commit : String) : String :=
  "{\"command\":\"lock\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++
    ",\"result\":{\"library\":null,\"modules\":[],\"wrote\":" ++
    wrote ++
    "},\"schema\":1,\"status\":{\"commit\":" ++
    commit ++
    ",\"fetch_error\":null,\"fetched\":null},\"trusted\":[]}\n"

def diffToml : String :=
  CheckT.emptyToml ++
    "\n[modules.\"base64.decode\"]\nversion = \"1.0.0\"\nevidence = \"differential\"\n" ++
    "adapter = [\"python3\", \"a.py\"]\n"

def ioCases : List (String × IO Bool) :=
  [("lock: the guard precedes every project-file read; another writer = §2's line, exit 2, no " ++
        "replace (U8 K1)",
      do
      let r ← lockRun {} CheckT.emptyToml .busy (.ok ())
      return r == (["guard:/p", "err:" ++ busy ++ "\n"], some 2)),
    ("lock: a node at the lock file that is no regular file = io naming it, nothing read (U8 K1)",
      do
      let fifo ← lockRun {} CheckT.emptyToml (.nonregular .fifo) (.ok ())
      let link ← lockRun {} CheckT.emptyToml (.nonregular .link) (.ok ())
      let fault ← lockRun {} CheckT.emptyToml (.fault "EIO") (.ok ())
      return fifo ==
            (["guard:/p", "err:infra io: /p/.fvdep-writer.lock is not a regular file\n"], some 2) &&
          link ==
            (["guard:/p", "err:infra io: /p/.fvdep-writer.lock is a link (never followed)\n"],
              some 2) &&
          fault == (["guard:/p", "err:infra io: /p/.fvdep-writer.lock: EIO\n"], some 2)),
    ("lock: an empty manifest commits the pinned empty lock before any output, then §3's line " ++
        "(U8 K1, K2)",
      do
      let r ← lockRun {} CheckT.emptyToml .held (.ok ())
      return r ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin,
                "out:" ++ statusLine ++ "Wrote fvdep.lock (0 modules)\n"],
            some 0)),
    ("lock: a clock answer outside D2's UTC = the clock's stop before any replace, exit 2 (U8 O2)",
      do
      let r ← lockRun {} CheckT.emptyToml .held (.ok ()) .absent ""
      return r ==
          (["guard:/p"] ++ reads ++ ["err:infra io: the clock gave no UTC time\n"], some 2)),
    ("check + lock: a clock answer outside D2's UTC after a module's exit-2 cause = that " ++
        "cause's line, then the clock's, exit 2, no replace; --json: the earliest cause = the " ++
        "envelope's error (U8 O2, J2; reviewer-30 M2)",
      do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let ct ← CheckT.manifestRun {} diffToml .absent (CheckT.snapOf idx) ""
        let cj ← CheckT.manifestRun { json := true } diffToml .absent (CheckT.snapOf idx) ""
        let lt ← lockRun {} diffToml .held (.ok ()) .absent ""
        let lj ← lockRun { json := true } diffToml .held (.ok ()) .absent ""
        let d := "base64.decode@1.0.0 is no operation of library commit " ++ CheckT.pin
        let errs := "err:infra schema: " ++ d ++ "\ninfra io: the clock gave no UTC time\n"
        let err := "{\"code\":\"schema\",\"detail\":\"" ++ d ++ "\"}"
        return ct == ([errs], some 2) &&
            cj ==
              ([errs, "bytes:" ++ CheckT.envText err "2" CheckT.emptyResultText "null" "[]"],
                some 2) &&
            lt == (["guard:/p"] ++ reads ++ [errs], some 2) &&
            lj ==
              (["guard:/p"] ++ reads ++ [errs, "bytes:" ++ envText err "2" "[]" "null"], some 2)),
    ("lock: the guard's lstat — absent or a regular file = none, another kind = its kind, any " ++
        "other fault = a fault, never taken for absent (U8 K1, reviewer-30 L11)",
      do
      let dir ← IO.FS.createTempDir
      try
        let g (d : System.FilePath) := FvdepIO.Workflow.guardNode d.toString FvdepIO.Sys.lockName
        let absent ← g dir
        IO.FS.writeFile (dir / ".fvdep-writer.lock") ""
        let regular ← g dir
        IO.FS.removeFile (dir / ".fvdep-writer.lock")
        IO.FS.createDirAll (dir / ".fvdep-writer.lock")
        let asDir ← g dir
        IO.FS.writeFile (dir / "file") ""
        let notDir ← g (dir / "file")
        return (match absent with
            | .ok none => true
            | _ => false) &&
            (match regular with
            | .ok none => true
            | _ => false) &&
            (match asDir with
            | .ok (some .directory) => true
            | _ => false) &&
            match notDir with
            | .error _ => true
            | _ => false
      finally
        IO.FS.removeDirAll dir),
    ("lock: a lock that disagrees with the manifest is rewritten whole (U8 K2)", do
      let old := emptyLock ("f" ++ (CheckT.pin.drop 1).toString)
      let r ← lockRun {} CheckT.emptyToml .held (.ok ()) (.bytes old.toUTF8)
      return r.1.contains ("replace:fvdep.lock:" ++ emptyLock CheckT.pin) && r.2 == some 0),
    ("lock: a failed replace = §2's line, exit 2, no Wrote line (U8 K2)", do
      let r ← lockRun {} CheckT.emptyToml .held (.error "EIO")
      return r ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin, "out:" ++ statusLine,
                "err:Could not finish writing fvdep.lock: EIO. Run \"fvdep status\" to see " ++
                  "the state.\n"],
            some 2)),
    ("lock: a module with an exit-2 cause (a differential entry outside the pinned index: C7's " ++
        "row) = its line, the exit, no replace (U8 K2)",
      do
      let r ← lockRun {} diffToml .held (.ok ())
      return r ==
          (["guard:/p"] ++ reads ++
              ["out:" ++ statusLine,
                "err:infra schema: base64.decode@1.0.0 is no operation of library commit " ++
                  CheckT.pin ++
                  "\n"],
            some 2)),
    ("lock --json: a commit = the envelope after the replace, wrote fvdep.lock (U8 J1, J2)", do
      let ok ← lockRun { json := true } CheckT.emptyToml .held (.ok ())
      return ok ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin,
                "bytes:" ++ envText "null" "0" "[\"fvdep.lock\"]" ("\"" ++ CheckT.pin ++ "\"")],
            some 0)),
    ("lock --json: a failed replace = its line, then commit_io with wrote empty (U8 J2, K2)", do
      let bad ← lockRun { json := true } CheckT.emptyToml .held (.error "EIO")
      return bad ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin,
                "err:Could not finish writing fvdep.lock: EIO. Run \"fvdep status\" to see " ++
                  "the state.\n",
                "bytes:" ++
                  envText "{\"code\":\"commit_io\",\"detail\":\"fvdep.lock: EIO\"}" "2" "[]"
                    ("\"" ++ CheckT.pin ++ "\"")],
            some 2)),
    ("lock --json: another writer = its line, then the busy stop's envelope (U8 J1, K1)", do
      let held ← lockRun { json := true } CheckT.emptyToml .busy (.ok ())
      return held ==
          (["guard:/p", "err:" ++ busy ++ "\n",
              "bytes:" ++
                envText ("{\"code\":\"busy\",\"detail\":\"" ++ busy ++ "\"}") "2" "[]" "null"],
            some 2)),
    ("lock: the commit writes each receipt with the clock's time, ids ascending; its blocks " ++
        "take no lock line (U8 K1)",
      do
      match idsOf ['a', 'b'] with
      | [a, b] =>
        let t := "2026-12-01T00:00:00Z"
        let old : FvdepCore.Status.Lock :=
          ⟨Core.commit,
            (freshOf (CheckT.ctxOf .required none) "2020-01-01T00:00:00Z" (provenOut a).2).toList⟩
        match commitRun (CheckT.ctxOf .required (some old)) t [provenOut b, provenOut a] with
        | ([rep, out], code) =>
          return code == some 0 && rep.startsWith "replace:fvdep.lock:" &&
              (((rep.splitOn "\"module\":\"a.xa\"").headD "").splitOn
                    "\"module\":\"a.xb\"").length ==
                1 &&
              (rep.splitOn "\"module\":\"a.xb\"").length == 2 &&
              (rep.splitOn ("\"checked\":\"" ++ t ++ "\"")).length == 3 &&
              (out.splitOn "fvdep.lock:").length == 1 &&
              out.endsWith "Wrote fvdep.lock (2 modules)\n"
        | _ =>
          return false
      | _ =>
        return false),
    ("lock: a lock that would pass 1 MiB = the schema stop, nothing replaced; one receipt fewer " ++
        "commits (U8 K1)",
      do
      -- D3 caps a module id at 64 KiB: 18 receipts with 60,000-byte ids pass 1 MiB, 17 stay under.
      let big := String.ofList (List.replicate 60000 'x')
      let outs :=
        ("abcdefghijklmnopqr".toList.filterMap fun c =>
              FvdepCore.Ids.ModuleId.parse ("a." ++ big ++ String.singleton c)).map
          provenOut
      let over := commitRun (CheckT.ctxOf .required none) "2026-12-01T00:00:00Z" outs
      let under := commitRun (CheckT.ctxOf .required none) "2026-12-01T00:00:00Z" (outs.drop 1)
      return outs.length == 18 && over.2 == some 2 &&
          !(over.1.any fun w => w.startsWith "replace:") &&
          over.1.getLast? == some "err:infra schema: fvdep.lock would pass 1 MiB\n" &&
          under.2 == some 0 &&
          (under.1.any fun w => w.startsWith "replace:fvdep.lock:"))]

end LockT
