import FvdepCore.Workflow.Scan
import Tests.ListT

namespace ScanCmdT

open FvdepCore

/-- E1's places of a run that passes them: the directory `/w`, the cache `/c`. -/
def place0 : Workflow.Place := ⟨"/w", "/c"⟩

/-- The store E2 reads. -/
def store0 : Workflow.StoreId := ⟨"/src", "k", "/c/library/v2/k"⟩

/-- `fvdep scan` over scripted answers: E1's `place`, no project (the head = ListT's snapshot),
the store, the lifecycle record `record`, each lock file's answer from `files` (absent unless
listed). -/
def scanRun (a : Workflow.Scan.Args) (place : Except Workflow.PlaceFault Workflow.Place)
    (files : List (String × Project.FileObs)) (record : Project.FileObs := .absent) :
    List String × Option UInt32 :=
  match ListT.snapWith ListT.ops with
  | none => ([], none)
  | some s =>
    StatusT.trace
      (fun
        | .workflow (.place _) => .workflow (.place place)
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .snapshot (some _) _ => .snapshot (.error (.never "pinned"))
        | .workflow .store => .workflow (.store (.ok store0))
        | .file _ "lifecycle.json" _ => .file record
        | .file _ n _ => .file ((files.lookup n).getD .absent)
        | _ => .done)
      40 (Workflow.Scan.plan {} a)

/-- A3's reads in their order, after E2's record read. -/
def reads : List String :=
  ["read:lifecycle.json", "read:pnpm-lock.yaml", "read:package-lock.json", "read:Cargo.lock",
    "read:uv.lock", "read:lake-manifest.json"]

def statusLine : String := s!"err:Status as of library commit {CheckT.pin} (never fetched)\n"

def noLock (shown : String) : String :=
  s!"err:No lock file in {shown}: scan reads pnpm-lock.yaml, package-lock.json, Cargo.lock, " ++
    "uv.lock or lake-manifest.json.\n"

/-- An npm lock: the root depends on `a` (installed, version 1, no `resolved` = registry). -/
def npmLock : ByteArray :=
  ("{\"lockfileVersion\":3,\"packages\":{\"\":{\"dependencies\":{\"a\":\"1\"}}," ++
      "\"node_modules/a\":{\"version\":\"1\"}}}").toUTF8

/-- O2's result of `npmLock` (no profile: `a` not covered). -/
def npmResult : String :=
  "\"result\":{\"dependencies\":[{\"assumes\":[],\"coverage\":\"not_covered\"," ++
    "\"ecosystem\":\"npm\",\"lockfile\":\"package-lock.json\",\"operations\":null," ++
    "\"package\":\"a\",\"range\":null,\"resolved\":\"1\",\"scope\":\"direct\"," ++
    "\"suggestions\":[]}]}"

/-- A resolved registry row of `npm:p@v` with the verdict `w`. -/
def row (p v : String) (cls : Scan.Class) (w : Scan.Verdict) (direct := true) : Scan.Row :=
  ⟨.npm, p, .resolved (some v) cls, direct, w, "package-lock.json"⟩

def cases : List (String × (Unit → Bool)) :=
  [("scan: O1's text of each verdict form", fun _ =>
      Workflow.Scan.lineOf (row "a" "1" .registry ⟨.covered, some (2, 3), [], []⟩) ==
          "npm:a@1  direct  covered 2/3 operations" &&
        Workflow.Scan.lineOf
            (row "a" "1" .registry ⟨.conditional, some (1, 3), ["artifact x", "runtime y"], []⟩
              (direct := false)) ==
          "npm:a@1  indirect  conditional 1/3 operations  assumes: artifact x; runtime y" &&
        Workflow.Scan.lineOf (row "a" "1" .registry ⟨.preview, none, ["runtime y"], []⟩) ==
          "npm:a@1  direct  preview  assumes: runtime y" &&
        Workflow.Scan.lineOf (row "a" "1" .registry ⟨.preview, none, [], []⟩) ==
          "npm:a@1  direct  preview" &&
        Workflow.Scan.lineOf
            (row "a" "1" .registry ⟨.notCovered, none, [], ["npm:a@2", "npm:a@3"]⟩) ==
          "npm:a@1  direct  not covered  suggestion: npm:a@2" &&
        Workflow.Scan.lineOf (row "a" "1" .registry ⟨.notCovered, none, [], []⟩) ==
          "npm:a@1  direct  not covered" &&
        Workflow.Scan.lineOf (row "a" "1" .git ⟨.notCovered, none, [], []⟩) ==
          "npm:a@1  direct  not covered (git)" &&
        Workflow.Scan.lineOf
            ⟨.crates, "c", .resolved none .registry, true, ⟨.notCovered, none, [], []⟩,
              "Cargo.lock"⟩ ==
          "crates:c  direct  not covered (no locked version)" &&
        Workflow.Scan.lineOf
            ⟨.npm, "m", .unresolved "^1", true, ⟨.unresolved, none, [], []⟩, "package-lock.json"⟩ ==
          "npm:m ^1  unresolved"),
    ("scan: no lock file = no_lockfile naming the resolved directory, after E2's record read, " ++
        "exit 2 (A3, O4)",
      fun _ => scanRun {} (.ok place0) [] == (reads ++ [noLock "/w"], some 2)),
    ("scan: no lock file names the operand as written (O4)", fun _ =>
      scanRun { dir := some "d" } (.ok place0) [] == (reads ++ [noLock "d"], some 2)),
    ("scan: E1 (a) = io naming the operand as written, before any fetch (E1)", fun _ =>
      scanRun { dir := some "x" } (.error .absent) [] ==
          (["err:Could not read the directory x: it does not exist.\n"], some 2) &&
        scanRun {} (.error .notDirectory) [] ==
          (["err:Could not read the directory .: it is not a directory.\n"], some 2) &&
        scanRun {} (.error .denied) [] ==
          (["err:Could not read the directory .: permission denied.\n"], some 2) &&
        scanRun {} (.error (.fault "boom")) [] ==
          (["err:Could not read the directory .: boom.\n"], some 2) &&
        scanRun {} (.error (.noCache "no cache directory")) [] ==
          (["err:infra io: no cache directory\n"], some 2)),
    ("scan: E1 (b) — the cache at or below <dir>/<name> (the first of A3's names) = io (E1)",
      fun _ =>
      scanRun {} (.ok ⟨"/w", "/w/uv.lock/c"⟩) [] ==
          (["err:The fvdep cache /w/uv.lock/c lies at or below /w/uv.lock.\n"], some 2) &&
        scanRun {} (.ok ⟨"/w", "/w/Cargo.lock"⟩) [] ==
          (["err:The fvdep cache /w/Cargo.lock lies at or below /w/Cargo.lock.\n"], some 2) &&
        scanRun {} (.ok ⟨"/", "/pnpm-lock.yaml"⟩) [] ==
          (["err:The fvdep cache /pnpm-lock.yaml lies at or below /pnpm-lock.yaml.\n"], some 2)),
    ("scan: E1 (c) — the directory at or below the cache = io; a cache beside the lock files " ++
        "inside the directory passes (E1)",
      fun _ =>
      scanRun {} (.ok ⟨"/c/d", "/c"⟩) [] ==
          (["err:/c/d lies inside the fvdep cache /c.\n"], some 2) &&
        scanRun {} (.ok ⟨"/c", "/c"⟩) [] ==
          (["err:/c lies inside the fvdep cache /c.\n"], some 2) &&
        scanRun {} (.ok ⟨"/w", "/w/store"⟩) [] == (reads ++ [noLock "/w"], some 2) &&
        scanRun {} (.ok ⟨"/w", "/w/uv.lockx"⟩) [] == (reads ++ [noLock "/w"], some 2)),
    ("scan: an npm lock = the status line on stderr, its row on stdout, exit 0 (A3, O1, O3)",
      fun _ =>
      scanRun {} (.ok place0) [("package-lock.json", .bytes npmLock)] ==
        (reads ++ [statusLine, "out:npm:a@1  direct  not covered\n"], some 0)),
    ("scan: a reader's refusal = lockfile naming the label (the operand as written); later " ++
        "files unread (A3, O4)",
      fun _ =>
      match scanRun { dir := some "d" } (.ok place0) [("pnpm-lock.yaml", .bytes "x".toUTF8)] with
      | ([r0, r1, e], some 2) =>
        r0 == "read:lifecycle.json" && r1 == "read:pnpm-lock.yaml" &&
          e.startsWith "err:d/pnpm-lock.yaml is outside the supported format: "
      | _ => false),
    ("scan: a link, special file, past B1 or fault = io naming the label (A3, B1, O4)", fun _ =>
      scanRun {} (.ok place0) [("package-lock.json", .nonregular .link)] ==
          (reads.take 3 ++
              ["err:Could not read package-lock.json: it is a link (never followed).\n"],
            some 2) &&
        scanRun {} (.ok place0) [("Cargo.lock", .nonregular .directory)] ==
          (reads.take 4 ++ ["err:Could not read Cargo.lock: it is not a regular file.\n"],
            some 2) &&
        scanRun {} (.ok place0) [("uv.lock", .tooLarge)] ==
          (reads.take 5 ++ ["err:Could not read uv.lock: it is larger than 16 MiB.\n"], some 2) &&
        scanRun {} (.ok place0) [("lake-manifest.json", .fault "EIO")] ==
          (reads ++ ["err:Could not read lake-manifest.json: EIO.\n"], some 2)),
    ("scan: a damaged record = io before any lock read (E2)", fun _ =>
      match scanRun {} (.ok place0) [("package-lock.json", .bytes npmLock)] (.bytes "x".toUTF8) with
      | ([r0, e], some 2) =>
        r0 == "read:lifecycle.json" && e.startsWith "err:infra io: the library store of " &&
          (e.splitOn "is damaged").length == 2
      | _ => false),
    ("scan: --json stop = its line, then an envelope with no rows + a null status (O2)", fun _ =>
      match scanRun { json := true } (.error .absent) [] with
      | ([e, w], some 2) =>
        e == "err:Could not read the directory .: it does not exist.\n" &&
          (w.splitOn "\"result\":{\"dependencies\":[]}").length == 2 &&
          (w.splitOn "\"status\":{\"commit\":null,\"fetch_error\":null,\"fetched\":null}").length ==
            2 &&
          (w.splitOn "\"code\":\"io\"").length == 2
      | _ => false),
    ("scan: --json report = the status line, then the envelope: the rows + the served head (O2)",
      fun _ =>
      match scanRun { json := true } (.ok place0) [("package-lock.json", .bytes npmLock)] with
      | (ws, some 0) =>
        ws.take 7 == reads ++ [statusLine] &&
          match ws.drop 7 with
          | [w] =>
            (w.splitOn npmResult).length == 2 &&
              (w.splitOn ("\"commit\":\"" ++ CheckT.pin ++ "\"")).length == 2
          | _ => false
      | _ => false),
    ("scan: B4 — a string past 64 KiB = report_too_large before any row is written (B4)", fun _ =>
      match Ids.Commit.parse CheckT.pin with
      | none => false
      | some c =>
        let idx : Index.IndexFile := ⟨Index.Command.toolchain, [], [], [], none⟩
        let big := String.ofList (List.replicate 65537 'a')
        let files := [("x", [Scan.Occurrence.resolved .npm big (some "1") .registry {} true])]
        StatusT.trace (fun _ => .done) 10 (Workflow.Scan.report false (.pinned c) [] idx files) ==
          (["err:The scan report would hold a string over 64 KiB.\n"], some 2))]

end ScanCmdT
