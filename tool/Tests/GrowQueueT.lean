import FvdepCore.Grow.Cli

namespace GrowQueueT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Queue

/-- A run's effects + its value, each effect answered by `answer` (fuel-bounded). -/
def trace {α : Type} (answer : FvdepCore.Eff → FvdepCore.Response) :
    Nat → Plan α → List FvdepCore.Eff × Option α
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let (es, r) := trace answer n (k (answer e))
    (e :: es, r)

/-- An effect's kind (the trace's shape). -/
def name : FvdepCore.Eff → String
  | .grow .setting => "setting"
  | .grow (.examine _) => "examine"
  | .grow (.mkroot _) => "mkroot"
  | .grow .now => "now"
  | .grow (.lock p) => "lock " ++ p
  | .grow (.unlock p) => "unlock " ++ p
  | .grow (.putState _ _) => "put"
  | .file d n _ => "file " ++ d ++ "/" ++ n
  | .out s => "out " ++ s
  | .err s => "err " ++ s
  | _ => "other"

/-- The answers: the root's setting, its kind, the lock, the state read, the clock, the writes. -/
structure Ans where
  setting : Option String := some "/g"
  kind : RootKind := .dir
  made : Except String Unit := .ok ()
  lock : LockObs := .held
  read : FvdepCore.Project.FileObs := .absent
  now : Nat := 100
  put : Except String Unit := .ok ()

def answer (a : Ans) : FvdepCore.Eff → FvdepCore.Response
  | .grow .setting => .grow (.setting a.setting)
  | .grow (.examine _) => .grow (.examine a.kind)
  | .grow (.mkroot _) => .grow (.written a.made)
  | .grow .now => .grow (.now a.now)
  | .grow (.lock _) => .grow (.lock a.lock)
  | .grow (.putState _ _) => .grow (.written a.put)
  | .grow (.unlock _) => .grow (.written (.ok ()))
  | .file _ _ _ => .file a.read
  | _ => .done

def run (a : Ans) (p : Plan UInt32) : List String × Option UInt32 :=
  let (es, r) := trace (answer a) 64 p
  (es.map name, r)

/-- The bytes of a valid state (canonical J + LF). -/
def bytesOf (st : State) :
    ByteArray := match encodeState st with
  | .ok b => b
  | .error _ => .empty

def st1 :
    State := { State.empty with
    queue := [⟨50, 1, "npm:a"⟩], qnext := 2 }

/-- The replaced bytes of a run. -/
def putOf (a : Ans) (p : Plan UInt32) : Option ByteArray :=
  (trace (answer a) 64 p).1.findSome? fun
    | .grow (.putState _ b) => some b
    | _ => none

def lk : String := "/g/.fvdep-grow.lock"

def cases : List (String × (Unit → Bool)) :=
  [("grow queue: F2 — a failed replace = `io: the growth state <path> could not be written: " ++
        "<why>`, exit 2, stdout empty, the lock released",
      fun _ =>
      run { put := .error "disk full" } (addPlan "npm:a") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "put", "unlock " ++ lk,
            "err io: the growth state /g/state.json could not be written: disk full\n"],
          some 2)),
    ("grow queue: Q2 — an absent root is created, locked, read absent, the clock read, the " ++
        "entry written, unlocked, then the line",
      fun _ =>
      run { kind := .absent } (addPlan "npm:a") ==
          (["setting", "examine", "mkroot", "lock " ++ lk, "file /g/state.json", "now", "put",
              "unlock " ++ lk, "out Queued npm:a\n"],
            some 0) &&
        (putOf { kind := .absent } (addPlan "npm:a")).map (·.data) ==
          some
            (bytesOf
                { State.empty with
                  queue := [⟨100, 1, "npm:a"⟩], qnext := 2 }).data),
    ("grow queue: Q2 — an equal target = Already queued, nothing written, the lock released",
      fun _ =>
      run { read := .bytes (bytesOf st1) } (addPlan "npm:a") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
            "out Already queued npm:a\n"],
          some 0)),
    ("grow queue: S3 — the lock held elsewhere = busy naming it, no read; a lock fault = io",
      fun _ =>
      run { lock := .busy } (addPlan "npm:a") ==
          (["setting", "examine", "lock " ++ lk, "err busy: " ++ lk ++ "\n"], some 2) &&
        (run { lock := .fault "EACCES" } (addPlan "npm:a")).2 == some 2),
    ("grow queue: Q3 — removed / not queued (exit 2, nothing written)", fun _ =>
      run { read := .bytes (bytesOf st1) } (removePlan "npm:a") ==
          (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "put",
              "unlock " ++ lk, "out Removed npm:a\n"],
            some 0) &&
        run { read := .bytes (bytesOf st1) } (removePlan "npm:b") ==
          (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
              "err npm:b is not queued\n"],
            some 2)),
    ("grow queue: B6 — a reading before the state's latest time refuses, nothing written", fun _ =>
      run { read := .bytes (bytesOf st1), now := 49 } (addPlan "npm:b") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
            "err io: the clock reads 49, before the state's latest time 50\n"],
          some 2)),
    ("grow queue: S4 — a damaged state = io naming it, the lock released, nothing written", fun _ =>
      run { read := .bytes "{bad".toUTF8 } (addPlan "npm:b") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "unlock " ++ lk,
            "err io: the growth state /g/state.json is damaged: state.json is outside schema 1: " ++
              "malformed\n"],
          some 2)),
    ("grow queue: Q4 — list reads without a lock or a clock; an absent root = no output, " ++
        "nothing created",
      fun _ =>
      run { read := .bytes (bytesOf st1) } listPlan ==
          (["setting", "examine", "file /g/state.json", "out npm:a  queued 1970-01-01T00:00:50Z\n"],
            some 0) &&
        run { kind := .absent } listPlan == (["setting", "examine"], some 0)),
    ("grow queue: Q4 + S4 — list over a damaged state = io naming it, exit 2, stdout empty",
      fun _ =>
      match run { read := .bytes "{".toUTF8 } listPlan with
      | (["setting", "examine", "file /g/state.json", e], some 2) =>
        e.startsWith "err io: the growth state /g/state.json is damaged: "
      | _ => false),
    ("grow queue: Q4 — the lines follow the queue's order (ids ascending), not the targets'",
      fun _ =>
      run
          {
            read :=
              .bytes
                (bytesOf
                  { State.empty with
                    queue := [⟨60, 1, "npm:b"⟩, ⟨50, 2, "npm:a"⟩]
                    qnext := 3 }) }
          listPlan ==
        (["setting", "examine", "file /g/state.json",
            "out npm:b  queued 1970-01-01T00:01:00Z\nnpm:a  queued 1970-01-01T00:00:50Z\n"],
          some 0)),
    ("grow cli: C1 — plan runs each parsed command's own plan", fun _ =>
      let a : Ans := { read := .bytes (bytesOf st1) }
      run a (Grow.Cli.plan ["queue", "remove", "npm:a"]) == run a (removePlan "npm:a") &&
        run a (Grow.Cli.plan ["queue", "add", "npm:b"]) == run a (addPlan "npm:b") &&
        run a (Grow.Cli.plan ["queue", "list"]) == run a listPlan &&
        run a (Grow.Cli.plan ["status"]) == run a (Overview.plan Grow.Cli.sha) &&
        run a (Grow.Cli.plan ["start"]) == run a (Start.plan Grow.Cli.sha Grow.Cli.sha512) &&
        run a (Grow.Cli.plan ["input", "1", "https://example.org/x"]) ==
          run a (Download.plan Grow.Cli.sha 1 "https://example.org/x") &&
        run a (Grow.Cli.plan ["admit", "1"]) ==
          run a (Judging.plan Grow.Cli.sha Grow.Cli.sha512 1)),
    ("grow queue: Q2 — the queue ids exhausted (qnext = 2^31) = `queue ids are exhausted`, " ++
        "exit 2, nothing written, the lock released",
      fun _ =>
      run { read := .bytes (bytesOf { State.empty with qnext := 2147483648 }) } (addPlan "npm:a") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
            "err queue ids are exhausted\n"],
          some 2)),
    ("grow queue: S1 — a root outside its form = usage before any examination; a link or a " ++
        "file = io; a missing parent = io",
      fun _ =>
      ["", "rel", "/a/./b", "/a/../b", "/a//b", "/a/", "/"].all
          (fun r =>
            run { setting := some r } listPlan ==
              (["setting", "err " ++ rootUsage ++ "\n"], some 2)) &&
        run { kind := .other } (addPlan "npm:a") ==
          (["setting", "examine", "err io: /g is not a directory\n"], some 2) &&
        (run { kind := .absent, made := .error "ENOENT" } (addPlan "npm:a")).2 == some 2),
    ("grow root: S1 — rootOk: absolute, plain components, at most 1,024 bytes", fun _ =>
      ["/a", "/a/b", "/.x/y..", "/srv/data/fvdep/growth",
              "/" ++ String.ofList (List.replicate 1023 'p')].all
          rootOk &&
        !(["", "a", "/", "//", "/a//b", "/a/", "/./a", "/a/..",
                "/" ++ String.ofList (List.replicate 1024 'p')].any
            rootOk)),
    ("grow commit: S7 — the cap, then 1 MiB of headroom while an attempt stays open", fun _ =>
      match Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
      | none => false
      | some c =>
        let a : Attempt := ⟨c, none, [], [], 600, 1, some 1, none, 10, .queue, 0, [], "npm:a@1.0.0"⟩
        let open1 : State :=
          { State.empty with
            attempts := [a], next := 2 }
        capacityStop State.empty 16777216 == none &&
          capacityStop State.empty 16777217 == some overCapText &&
          capacityStop open1 15728640 == none &&
          capacityStop open1 15728641 == some (headroomText 1)),
    ("grow commit: B6 — clockStop: before the latest time, past 9999-12-31T23:59:59Z", fun _ =>
      clockStop st1 50 == none && clockStop st1 49 == some (beforeText 49 50) &&
        clockStop State.empty 253402300799 == none &&
        clockStop State.empty 253402300800 == some (pastText 253402300800))]

end GrowQueueT
