import FvdepCore.Workflow.Outdated
import FvdepIO.Run
import Tests.CheckT
import Tests.FetchT

/-! ## U11 O + T2: `fvdep outdated` — the classification, the rows, the lines + the plan over
scripted answers (the claims = `ClassifyClaims` + `OutdatedPlanClaims`) + the interpreter's
store-lock guards (L5) -/

namespace OutdatedT

open FvdepCore FvdepCore.Ids FvdepCore.Lifecycle LifecycleT RecordT
open FvdepCore.Workflow.Outdated (outdatedRow snapshotOf pinFeed)

/-- One id's versions: `1.1.0` + `1.4.0` proven on `1.0.0`, `1.2.0` proven on `1.1.0`, `1.3.0` open
on `1.0.0`, `2.0.0` proven on `1.2.0`, `2.1.0` alone, `1.5.0` proven on the unlisted `0.9.0`,
`1.6.0` proven on the higher `1.7.0`. -/
def forest : List FvdepCore.Lifecycle.Node :=
  [⟨ver "1.0.0", none⟩, ⟨ver "1.1.0", some (ver "1.0.0", .proven)⟩,
    ⟨ver "1.2.0", some (ver "1.1.0", .proven)⟩, ⟨ver "1.3.0", some (ver "1.0.0", .«open»)⟩,
    ⟨ver "1.4.0", some (ver "1.0.0", .proven)⟩, ⟨ver "2.0.0", some (ver "1.2.0", .proven)⟩,
    ⟨ver "2.1.0", none⟩, ⟨ver "1.5.0", some (ver "0.9.0", .proven)⟩,
    ⟨ver "1.6.0", some (ver "1.7.0", .proven)⟩, ⟨ver "1.7.0", none⟩]

/-- T2 over `forest`. -/
def rel (u v : String) : FvdepCore.Lifecycle.Relation :=
  FvdepCore.Lifecycle.classify forest (ver u) (ver v)

/-- The pinned snapshot's feed: `rich` without its retraction of `base64.encode@1.0.0`, with one of
its own (`base64.encode@1.2.0`; the removed records keep their notices: A1). -/
def pinDoc : Feed :=
  { rich with
    notices :=
      rich.notices.drop 1 ++ [⟨.operation (mod "base64.encode"), ver "1.2.0", "pin only", none⟩] }

def pinBytes :
    ByteArray := match encodeLifecycle pinDoc with
  | .ok b => b
  | .error _ => .empty

/-- An empty library's `index.json`. -/
def idx0 : ByteArray :=
  match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
  | .ok b => b
  | .error _ => .empty

def snap : FvdepCore.Oracle.Snap := CheckT.snapOf idx0

/-- `pinFeed`'s stop line (`ok` = a feed). -/
def stopLine : Except FvdepCore.Workflow.Stop Feed → String
  | .ok _ => "ok"
  | .error st => st.line

/-- A row as `<latest> <compat> <retraction reason>` (`-` = none). -/
def summary (r : FvdepCore.Workflow.Outdated.Row) : String :=
  (r.latest.map fun x => toString x.1).getD "-" ++ " " ++
    FvdepCore.Workflow.Outdated.compatWord r.latest ++
    " " ++
    (r.retracted.map (·.reason)).getD "-"

/-- A row of `base64.encode@1.0.0`. -/
def mk (l : Option (EntryVersion × FvdepCore.Workflow.Outdated.Kind))
    (x : Option FvdepCore.Status.Retraction) : FvdepCore.Workflow.Outdated.Row :=
  ⟨mod "base64.encode", ver "1.0.0", l, x⟩

/-- Two modules: `base64.decode` (differential) + `base64.encode` (a proof), each at `1.0.0`. -/
def toml : String :=
  CheckT.emptyToml ++
    "\n[modules.\"base64.decode\"]\nversion = \"1.0.0\"\nevidence = \"differential\"\n" ++
    "adapter = [\"python3\", \"a.py\"]\n" ++
    "\n[modules.\"base64.encode\"]\nversion = \"1.0.0\"\nshape = \"fn\"\n" ++
    "impl_modules = [\"Impl\"]\nproof_modules = [\"Proof\"]\nimpl = \"Impl.encode\"\n" ++
    "proof = \"Proof.encode_eq\"\n"

/-- A run's effects (`read:` + the file, `store`, `lock`, `feed`, `clock`, `put`, `unlock`,
`snapshot`, `out:` / `err:` / `bytes:` + the text) + its exit (fuel-bounded). -/
def otrace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | .file _ name _ => ["read:" ++ name]
      | .snapshot _ _ => ["snapshot"]
      | .workflow .store => ["store"]
      | .workflow (.storeLock _ _) => ["lock"]
      | .workflow (.storeUnlock _) => ["unlock"]
      | .workflow (.feed _ _) => ["feed"]
      | .workflow .clock => ["clock"]
      | .workflow (.recordPut _ _) => ["put"]
      | .workflow (.guard d) => ["guard:" ++ d]
      | .replace _ _ => ["replace"]
      | _ => []
    let (ws, r) := otrace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep outdated` over scripted answers (defaults: the project `/p` with `toml`, the cache
`/c`, the store `sid` + its lock, no record, the head `c1` holding `rich`, the clock `t0`, the
pin served with `pinDoc`). -/
def run (a : FvdepCore.Workflow.Outdated.Args) (seen : Project.Seen := .explicit "/p" .file)
    (dest : FvdepCore.Admit.Dest := ⟨"/p", ["/c"]⟩) (rec : Project.FileObs := .absent)
    (feed : Except String (String × ByteArray) := .ok (FetchT.pin, FetchT.feedBytes))
    (pin : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap := .ok snap)
    (pinObs : Project.FileObs := .bytes pinBytes) : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  return otrace
      (fun
        | .project _ => .project seen
        | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
        | .parse _ => .parse tree
        | .file _ "lifecycle.json" _ => .file rec
        | .file _ "lifecycle-v1.json" _ => .file pinObs
        | .file _ _ _ => .file .absent
        | .workflow (.dest _) => .workflow (.dest (.ok dest))
        | .workflow .store => .workflow (.store (.ok FetchT.sid))
        | .workflow (.storeLock _ _) => .workflow (.storeLock .held)
        | .workflow (.feed _ _) => .workflow (.feed feed)
        | .workflow .clock => .workflow (.clock t0)
        | .workflow (.recordPut _ _) => .workflow (.written (.ok ()))
        | .workflow (.storeUnlock _) => .workflow (.written (.ok ()))
        | .snapshot _ _ => .snapshot pin
        | _ => .done)
      40 (FvdepCore.Workflow.Outdated.plan {} a)

/-- The effects up to the feed's answer. -/
def lead : List String := ["read:fvdep.toml", "store", "lock", "read:lifecycle.json", "feed"]

/-- A successful refresh, then the pin's metadata. -/
def stored : List String := lead ++ ["clock", "put", "unlock", "snapshot", "read:lifecycle-v1.json"]

def headLine : String := "Status as of " ++ t0 ++ " (" ++ toString c1 ++ ")"

def pinLine : String := "Status as of library commit " ++ CheckT.pin ++ " (never fetched)"

def never : String := "Fetch failed: x. Last successful fetch: never."

def since : String := "Fetch failed: x. Last successful fetch: " ++ t0 ++ "."

def outOf (ls : List String) : String := "out:" ++ String.join (ls.map (· ++ "\n"))

def lineUp : String := "base64.decode  1.0.0  up to date"

def lineCached : String :=
  "base64.decode  1.0.0  no newer version in the last recorded status " ++ "(fetch failed)"

def lineSame : String := "base64.encode  1.0.0 → 1.1.0  same behaviour (proven)"

def lineSuperseded : String := "  not delivered: retracted (superseded); replacement 1.1.0"

def quoted (s : String) : String := "\"" ++ s ++ "\""

/-- J1's envelope under `outdated` (the trace's `bytes:` line). -/
def envJ (error exit rows status : String) : String :=
  "bytes:{\"command\":\"outdated\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++
    ",\"result\":{\"modules\":[" ++
    rows ++
    "]},\"schema\":1,\"status\":" ++
    status ++
    ",\"trusted\":[]}\n"

def stateJ (commit fetched err : String) : String :=
  "{\"commit\":" ++ commit ++ ",\"fetch_error\":" ++ err ++ ",\"fetched\":" ++ fetched ++ "}"

def failJ (code detail : String) : String :=
  "{\"code\":" ++ quoted code ++ ",\"detail\":" ++ quoted detail ++ "}"

def rowDec (c : String) : String :=
  "{\"compat\":" ++ quoted c ++ ",\"latest\":\"1.0.0\",\"module\":\"base64.decode\"," ++
    "\"pinned\":\"1.0.0\",\"retracted\":null}"

def rowEnc (r : String) : String :=
  "{\"compat\":\"same_behaviour\",\"latest\":\"1.1.0\",\"module\":\"base64.encode\"," ++
    "\"pinned\":\"1.0.0\",\"retracted\":" ++
    r ++
    "}"

def supersededJ : String := "{\"reason\":\"superseded\",\"replacement\":\"1.1.0\"}"

def cases : List (String × (Unit → Bool)) :=
  [("outdated: T2's classification — a proven path joins two versions (a chain, symmetric, " ++
        "siblings through their common version, across majors) = same; an open step, an edge " ++
        "to an unlisted or a higher version = no step; then one major = not stated, two = major",
      fun _ =>
      rel "1.0.0" "1.2.0" == .same && rel "1.2.0" "1.0.0" == .same &&
        rel "1.2.0" "1.4.0" == .same &&
        rel "1.0.0" "2.0.0" == .same &&
        rel "1.1.0" "1.1.0" == .same &&
        rel "1.0.0" "1.3.0" == .notStated &&
        rel "1.0.0" "2.1.0" == .major &&
        rel "1.5.0" "1.0.0" == .notStated &&
        rel "1.6.0" "1.7.0" == .notStated &&
        FvdepCore.Lifecycle.classify [] (ver "1.0.0") (ver "1.9.0") == .notStated &&
        FvdepCore.Lifecycle.classify [] (ver "1.0.0") (ver "2.0.0") == .major),
    ("outdated: O2's rows — P8 over the record's observed notices, then the pin's + V's: a " ++
        "retracted version is no candidate, the latest = the highest candidate + its relation; " ++
        "equal = up to date after a fresh refresh, cached after a failed one; no candidate = " ++
        "none; a rollback below the pin reported as is",
      fun _ =>
      let row := outdatedRow rich (snapshotOf (some first) pinDoc rich)
      let pinned := outdatedRow pinDoc (snapshotOf none pinDoc pinDoc) false
      summary (row true (mod "base64.encode") (ver "1.0.0")) == "1.1.0 same_behaviour superseded" &&
        summary (row true (mod "base64.decode") (ver "1.0.0")) == "1.0.0 up_to_date -" &&
        summary (row false (mod "base64.decode") (ver "1.0.0")) == "1.0.0 cached_equal -" &&
        summary (row true (mod "semver.parse") (ver "1.0.0")) == "- none -" &&
        summary (row true (mod "base64.encode") (ver "1.3.0")) == "1.1.0 not_stated -" &&
        summary (pinned (mod "base64.encode") (ver "1.0.0")) == "1.1.0 same_behaviour -"),
    ("outdated: O3's lines — the relation's words, P8's not-delivered line after its row, a " ++
        "failed refresh's equal never up to date (tester-14's texts)",
      fun _ =>
      (mk (some (ver "1.1.0", .related .same)) none).lines ==
          ["base64.encode  1.0.0 → 1.1.0  same behaviour (proven)"] &&
        (mk (some (ver "1.1.0", .related .notStated)) none).lines ==
          ["base64.encode  1.0.0 → 1.1.0  compatibility not stated"] &&
        (mk (some (ver "2.0.0", .related .major)) none).lines ==
          ["base64.encode  1.0.0 → 2.0.0  major version: prove again"] &&
        (mk (some (ver "1.0.0", .upToDate)) none).lines == ["base64.encode  1.0.0  up to date"] &&
        (mk (some (ver "1.0.0", .cachedEqual)) none).lines ==
          ["base64.encode  1.0.0  no newer version in the last recorded status " ++
              "(fetch failed)"] &&
        (mk none (some ⟨"withdrawn", none⟩)).lines ==
          ["base64.encode  1.0.0  no unretracted version",
            "  not delivered: retracted (withdrawn); no replacement"]),
    ("outdated: O1's pin metadata — its lifecycle-v1.json decoded; absent = the index's " ++
        "projection; a feed outside schema 1, an index outside schemas 1 and 2 or a feed over " ++
        "1 MiB = schema; a link or a fault = io, each naming it",
      fun _ =>
      let bad : FvdepCore.Oracle.Snap := CheckT.snapOf "{}\n".toUTF8
      let pre := "infra schema: the library snapshot " ++ CheckT.pin
      (match pinFeed snap (.bytes pinBytes) with
        | .ok f => f == pinDoc
        | .error _ => false) &&
        (match pinFeed snap .absent with
        | .ok f =>
          f.operations.isEmpty && f.notices.isEmpty &&
            f.toolchain == FvdepCore.Index.Command.toolchain
        | .error _ => false) &&
        (stopLine (pinFeed snap (.bytes "{".toUTF8))).startsWith
          (pre ++ " holds a lifecycle-v1.json outside schema 1: ") &&
        (stopLine (pinFeed bad .absent)).startsWith
          (pre ++ " holds an index.json outside schemas 1 and 2: ") &&
        stopLine (pinFeed snap .tooLarge) == pre ++ " holds a lifecycle-v1.json over 1 MiB" &&
        stopLine (pinFeed snap (.nonregular .link)) ==
          "infra io: /t/lifecycle-v1.json is a link (never followed)" &&
        stopLine (pinFeed snap (.fault "EIO")) ==
          "infra io: /t/lifecycle-v1.json could not be read: EIO")]

/-- A hand plan over the real interpreter: the store lock of `dir` (1 s), then `next`; any other
answer = exit 9. -/
def locked (dir : String) (next : Plan UInt32) : Plan UInt32 :=
  .step (.workflow (.storeLock dir 1)) fun
    | .workflow (.storeLock .held) => next
    | _ => .pure 9

/-- `e`'s answer = the refusal `m`, then `next`; another answer = exit 1. -/
def refusedThen (e : FvdepCore.Workflow.Eff) (m : String) (next : Plan UInt32) : Plan UInt32 :=
  .step (.workflow e) fun
    | .workflow (.written (.error m')) => if m' == m then next else .pure 1
    | _ => .pure 1

def ioCases : List (String × IO Bool) :=
  [("outdated: text — the refresh, the pin's metadata, one row per module (P8 over the " ++
        "record's notices + the pin's: the pin-only retraction skipped), the head's status " ++
        "line, " ++
        "exit 0 (U11 O1–O3, O5)",
      do
      let r ← run {}
      return r == (stored ++ [outOf [lineUp, lineSame, lineSuperseded, headLine]], some 0)),
    ("outdated: a failed refresh — F3's line first, then the rows over the pin (the prior " ++
        "record's view + head when one exists): an equal version cached, never up to date; " ++
        "exit 2 (U11 O2, O5)",
      do
      let n ← run {} (feed := .error "x")
      let p ← run {} (feed := .error "x") (rec := .bytes (bytesOf first))
      let tail := ["snapshot", "read:lifecycle-v1.json"]
      return n ==
            (lead ++ ["unlock", "err:" ++ never ++ "\n"] ++ tail ++
                [outOf [lineCached, lineSame, pinLine]],
              some 2) &&
          p ==
            (lead ++ ["unlock", "err:" ++ since ++ "\n"] ++ tail ++
                [outOf [lineCached, lineSame, lineSuperseded, headLine]],
              some 2)),
    ("outdated: --json — the rows' envelope (exit 0, the head's status); after a failed " ++
        "refresh F3's line, then the envelope: fetch_failed, exit 2, the pin's commit + the " ++
        "fetch error (U11 O4, O5)",
      do
      let ok ← run { json := true }
      let failed ← run { json := true } (feed := .error "x")
      return ok ==
            (stored ++
                [envJ "null" "0" (rowDec "up_to_date" ++ "," ++ rowEnc supersededJ)
                    (stateJ (quoted (toString c1)) (quoted t0) "null")],
              some 0) &&
          failed ==
            (lead ++
                ["unlock", "err:" ++ never ++ "\n", "snapshot", "read:lifecycle-v1.json",
                  envJ (failJ "fetch_failed" never) "2"
                    (rowDec "cached_equal" ++ "," ++ rowEnc "null")
                    (stateJ (quoted CheckT.pin) "null" (quoted "x"))],
              some 2)),
    ("outdated: a stop after the refresh — the pin refused: its line, exit 2, no rows; --json: " ++
        "the record's head + the stop's error; after a failed refresh F3's line first + its " ++
        "error, the prior record's head, else null (U11 O5)",
      do
      let st : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap := .error (.store "EIO")
      let io := "err:infra io: EIO\n"
      let t ← run {} (pin := st)
      let j ← run { json := true } (pin := st)
      let d ← run { json := true } (pin := st) (feed := .error "x")
      let dr ← run { json := true } (pin := st) (feed := .error "x") (rec := .bytes (bytesOf first))
      return t == (lead ++ ["clock", "put", "unlock", "snapshot", io], some 2) &&
          j ==
            (lead ++
                ["clock", "put", "unlock", "snapshot", io,
                  envJ (failJ "io" "EIO") "2" ""
                    (stateJ (quoted (toString c1)) (quoted t0) "null")],
              some 2) &&
          d ==
            (lead ++
                ["unlock", "err:" ++ never ++ "\n", "snapshot", io,
                  envJ (failJ "fetch_failed" never) "2" "" (stateJ "null" "null" (quoted "x"))],
              some 2) &&
          dr ==
            (lead ++
                ["unlock", "err:" ++ since ++ "\n", "snapshot", io,
                  envJ (failJ "fetch_failed" since) "2" ""
                    (stateJ (quoted (toString c1)) (quoted t0) (quoted "x"))],
              some 2)),
    ("outdated: the pin's lifecycle-v1.json outside schema 1 = schema, no rows (U11 O1, O5)", do
      let r ← run {} (pinObs := .bytes "{".toUTF8)
      return r.2 == some 2 && r.1.take 10 == stored && r.1.length == 11 &&
          (r.1.getLast?.getD "").startsWith
            ("err:infra schema: the library snapshot " ++ CheckT.pin ++
              " holds a lifecycle-v1.json outside schema 1: ")),
    ("outdated: stops before the refresh — no project, a cache at the manifest's path, a " ++
        "damaged record (its lock released): their line, exit 2, nothing fetched; --json: no " ++
        "status (U11 O1, O5, P1)",
      do
      let np ← run {} (seen := .ancestors [])
      let cache ← run {} (dest := ⟨"/p", ["/p/fvdep.toml/c"]⟩)
      let dam ← run {} (rec := .nonregular .link)
      let damJ ← run { json := true } (rec := .nonregular .link)
      let why := "the library store of " ++ FetchT.src ++ " is damaged: lifecycle.json is a link"
      let front := ["read:fvdep.toml", "store", "lock", "read:lifecycle.json", "unlock"]
      return np ==
            (["err:No fvdep.toml found. Run \"fvdep init\" in your project directory.\n"],
              some 2) &&
          cache ==
            (["read:fvdep.toml",
                "err:infra io: the cache directory /p/fvdep.toml/c lies at the path of " ++
                  "/p/fvdep.toml\n"],
              some 2) &&
          dam == (front ++ ["err:infra io: " ++ why ++ "\n"], some 2) &&
          damJ ==
            (front ++
                ["err:infra io: " ++ why ++ "\n",
                  envJ (failJ "io" why) "2" "" (stateJ "null" "null" "null")],
              some 2)),
    ("outdated: the interpreter's store lock — a snapshot while it is held = refused before any " ++
        "fetch; a second lock in one run refused; a run ending with it held leaves it free for " ++
        "the next; an unlock frees it within the run; storeUnlock + recordPut name the store " ++
        "they hold (U11 L5)",
      do
      let d ← IO.FS.createTempDir
      try
        let a := (d / "a").toString
        let b := (d / "b").toString
        let lim := ({} : FvdepCore.Workflow.Check.Limits).library
        let refused ←
          FvdepIO.executeWith none
              (locked a
                (.step (.snapshot none lim) fun
                  | .snapshot (.error (.store m)) =>
                    .pure (if m == "internal: the store lock is still held" then 0 else 1)
                  | _ => .pure 2))
        let again ← FvdepIO.executeWith none (locked a (.pure 0))
        let twice ←
          FvdepIO.executeWith none
              (locked a
                (.step (.workflow (.storeLock a 1)) fun
                  | .workflow (.storeLock (.fault m)) =>
                    .pure (if m == "the store lock is held already" then 0 else 1)
                  | _ => .pure 2))
        let relock ←
          FvdepIO.executeWith none
              (locked a
                (.step (.workflow (.storeUnlock a)) fun
                  | .workflow (.written (.ok ())) => locked a (.pure 0)
                  | _ => .pure 1))
        let noLock ←
          FvdepIO.executeWith none
              (refusedThen (.storeUnlock a) "no store lock is held"
                (refusedThen (.recordPut a "x".toUTF8) "no store lock is held" (.pure 0)))
        let other ←
          FvdepIO.executeWith none
              (locked a
                (refusedThen (.storeUnlock b) "the lock of that store is not held"
                  (refusedThen (.recordPut b "x".toUTF8) "the lock of that store is not held"
                    (.pure 0))))
        let put ←
          FvdepIO.executeWith none
              (locked a
                (.step (.workflow (.recordPut a "x".toUTF8)) fun
                  | .workflow (.written (.ok ())) => .pure 0
                  | _ => .pure 1))
        return refused == 0 && again == 0 && twice == 0 && relock == 0 && noLock == 0 &&
            other == 0 &&
            put == 0 &&
            (← IO.FS.readFile (d / "a" / "lifecycle.json")) == "x" &&
            !(← (d / "b" / "lifecycle.json").pathExists)
      finally
        IO.FS.removeDirAll d),
    ("outdated: the interpreter's store lock — a stale temp its cleanup cannot remove = a " ++
        "fault that holds nothing: the next unlock = no store lock is held (U11 L5: the unlock " ++
        "follows a held answer alone; the plant fires where permissions bind)",
      do
      let d ← IO.FS.createTempDir
      let stuck := d / "a" / "tmp" / "x"
      try
        IO.FS.createDirAll stuck
        IO.FS.writeFile (stuck / "y") "y"
        IO.setAccessRights stuck { user := { read := true, execution := true } }
        let planted ←
          tryCatch
              (do
                IO.FS.writeFile (stuck / "z") "z"
                pure false)
              fun _ => pure true
        let a := (d / "a").toString
        let r ←
          FvdepIO.executeWith none
              (.step (.workflow (.storeLock a 1)) fun
                | .workflow (.storeLock (.fault _)) =>
                  refusedThen (.storeUnlock a) "no store lock is held" (.pure 0)
                | _ => .pure 2)
        return planted && r == 0
      finally
        IO.setAccessRights stuck { user := { read := true, write := true, execution := true } }
        IO.FS.removeDirAll d)]

end OutdatedT
