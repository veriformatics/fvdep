import Tests.GrowStartT
import Tests.GrowStatusT

namespace GrowInputT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Download

/-- The default input's URL (tester-16's form: its query kept whole in the record). -/
def stdU : String := "https://std.example.invalid/path/a:b,c!.txt?omit=query"

/-- An open attempt 1 for npm:a@1.0.0 (live until 1800000300) holding `ins` (+ an end `e`). -/
def stOf (ins : List Input := []) (e : Option End := none) : State :=
  { GrowNextT.openSt with
    attempts :=
      GrowNextT.openSt.attempts.map fun a =>
        { a with
          inputs := ins, ended := e } }

def sb (st : State := stOf) : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf st)

/-- A stored input of attempt 1 named `name`. -/
def inp (name : String) : Input :=
  .stored 1799999800 3 name (GrowRankT.sha "ABC".toUTF8) "https://x.example.invalid/a"

/-- `k` stored inputs named `1-x` … `k-x`. -/
def inps (k : Nat) : List Input := (List.range k).map fun i => inp s!"{i + 1}-x"

/-- An input run's scripted world: the state's reads (the preflight's, the commit's), the clock's
readings, each listing by its last component, the staging, the free space, the lock, a removal's
answer, the replace, the request's answer. -/
structure Iw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [sb, sb]
  nows : List Nat := [1800000000, 1800000100]
  inputs : Grow.Listing := .entries []
  record : Grow.Listing := .entries []
  files : Grow.Listing := .entries []
  staged : Except String String := .ok "7-0"
  free : Except String Nat := .ok 1099511627776
  lock : LockObs := .held
  removed : Except String Unit := .ok ()
  put : Except String Unit := .ok ()
  route : GrowRankT.Rt := GrowRankT.ok "STD"

/-- The trace's cursor: the next state read, the next clock reading. -/
structure Cur where
  st : Nat := 0
  now : Nat := 0

def answer (w : Iw) (c : Cur) : FvdepCore.Eff → FvdepCore.Response × Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.list _ rel _) =>
    let l :=
      match rel.getLast? with
      | some "inputs" => w.inputs
      | some "files" => w.files
      | _ => w.record
    (.grow (.listed l), c)
  | .grow (.stage _) => (.grow (.staged w.staged), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.lock _) => (.grow (.lock w.lock), c)
  | .grow (.remove _ _) => (.grow (.written w.removed), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow (.http _ _ _ _) =>
    (.grow (.http (.ran w.route.exit w.route.killed w.route.status.toUTF8 w.route.err.toUTF8)), c)
  | .grow _ => (.grow (.written (.ok ())), c)
  | .file _ "config.toml" _ => (.file w.config, c)
  | .file _ "state.json" _ => (.file (w.states.getD c.st .absent), { c with st := c.st + 1 })
  | .file _ "answer" _ =>
    (.file
        (if w.route.over then .tooLarge
        else
          match w.route.body with
          | some b => .bytes b
          | none => .absent),
      c)
  | .file _ _ _ => (.file .absent, c)
  | _ => (.done, c)

def traceS {α : Type} (w : Iw) : Nat → Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

/-- An effect's name (a listing: its path + cap). -/
def name : FvdepCore.Eff → String
  | .grow (.list r rel c) => "list " ++ "/".intercalate (r :: rel) ++ s!" {c}"
  | e => GrowStartT.name e

def run (w : Iw) (n : Nat := 1) (u : String := stdU) : List String × Option UInt32 :=
  let (es, r) := traceS w 400 {} (Download.plan GrowRankT.sha n u)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Iw) (n : Nat := 1) (u : String := stdU) : List String × Option UInt32 :=
  let (es, r) := run w n u
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Iw) (e : String) : Nat := ((run w).1.filter (· == e)).length

/-- The state the run replaced, decoded. -/
def written (w : Iw) : Option State :=
  ((traceS w 400 {} (Download.plan GrowRankT.sha 1 stdU)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def lk : String := "/g/.fvdep-grow.lock"

def dir : String := "/g/stage/7-0"

/-- The effects of a complete input over the default world. -/
def fullRun : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now",
    "list /g/attempts/1/inputs 4096", "list /g/attempts/1/record 4096",
    "list /g/attempts/1/record/files 4096", "free /g", "stage", s!"http {stdU} 67108864 300 {dir}",
    "file /g/stage/7-0/answer", "unstage " ++ dir, "lock " ++ lk, "file /g/state.json", "now",
    "free /g", "mkdir /g/attempts/1/inputs", "putf /g/attempts/1/inputs/1-abc.txt 3", "put",
    "sweep", "unlock " ++ lk,
    "out Input 1-abc.txt sha256 " ++ GrowRankT.sha "STD".toUTF8 ++ " (3 bytes)\n"]

/-- `input` stopped at the preflight: `line` on stderr (exit 2), no listing, staging or request. -/
def preStop (w : Iw) (line : String) (n : Nat := 1) : Bool :=
  writes w n == (["err " ++ line ++ "\n"], some 2) &&
    (run w n).1.all fun e => !e.startsWith "list " && e != "stage" && !e.startsWith "http "

/-- `input` stopped at the commit: `line` on stderr (exit 2), nothing written, the lock released. -/
def commitStop (w : Iw) (line : String) : Bool :=
  writes w == (["err " ++ line ++ "\n"], some 2) && count w "put" == 0 &&
    count w "mkdir /g/attempts/1/inputs" == 0 &&
    count w ("unlock " ++ lk) == 1 &&
    count w s!"http {stdU} 67108864 300 {dir}" == 1

def cases : List (String × (Unit → Bool)) :=
  [("grow input: A7 — the state, the settings, the clock, the fence + the slots, F3's listings, " ++
        "F1's floor, one staging, the request, the staging removed, A2's commit: the lock, the " ++
        "re-read state, the clock, the floor, inputs/, the input, the state, the sweep, the " ++
        "unlock, the line",
      fun _ => run {} == (fullRun, some 0)),
    ("grow input: A7 — the input appended at the commit's reading (its size, SHA-256, the URL " ++
        "whole), nothing else changed",
      fun _ =>
      match written {} with
      | some st => st == stOf [.stored 1800000100 3 "1-abc.txt" (GrowRankT.sha "STD".toUTF8) stdU]
      | none => false),
    ("grow input: A7 — the segment: the query + fragment stripped, the path's last segment, the " ++
        "name class, 100 bytes, `input` when empty",
      fun _ =>
      segOf stdU == "abc.txt" && segOf "https://h.example/x/" == "input" &&
        segOf "https://h.example" == "input" &&
        segOf "https://h.example?x=a/b" == "input" &&
        segOf "https://h.example/a.txt#f/g" == "a.txt" &&
        segOf ("https://h.example/" ++ String.ofList (List.replicate 101 'x')) ==
          String.ofList (List.replicate 100 'x') &&
        nameOf 4 stdU == "4-abc.txt"),
    ("grow input: A7 — the next position = the attempt's inputs + 1", fun _ =>
      let w : Iw := { states := [sb (stOf (inps 3)), sb (stOf (inps 3))] }
      (writes w).1 ==
        ["out Input 4-abc.txt sha256 " ++ GrowRankT.sha "STD".toUTF8 ++ " (3 bytes)\n"]),
    ("grow input: A7 — a 17th input at the preflight = its line (exit 2), no request", fun _ =>
      preStop { states := [sb (stOf (inps 16))] } "io: attempt 1 holds 16 inputs"),
    ("grow input: A7 — the 16 slots filled before the commit = its line, nothing written", fun _ =>
      commitStop { states := [sb (stOf (inps 15)), sb (stOf (inps 16))] }
        "io: attempt 1 holds 16 inputs"),
    ("grow input: A4 — an unknown attempt = `no attempt <n>` (exit 2), no request", fun _ =>
      preStop {} "no attempt 2" 2),
    ("grow input: A4 — an absent state (the root created) = `no attempt 1`", fun _ =>
      let w : Iw := { root := .absent, states := [.absent] }
      writes w == (["err no attempt 1\n"], some 2) && count w "mkroot" == 1),
    ("grow input: A4 — past the lease at the preflight = expired at the lease (exit 2), no " ++
        "request",
      fun _ =>
      preStop { nows := [1800000300] } "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"),
    ("grow input: A4 — the lease passing before the commit = expired, the fetch done, nothing " ++
        "written",
      fun _ =>
      commitStop { nows := [1800000000, 1800000300] }
        "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"),
    ("grow input: A4 — an ended attempt = ended <result>; a superseded one = superseded", fun _ =>
      preStop
          { states := [sb (stOf [] (some ⟨none, 1799999900, 5, some "why", .abandoned, none⟩))] }
          "attempt 1 is not live: ended abandoned" &&
        preStop
          { states := [sb (stOf [] (some ⟨none, 1800000300, 10, none, .superseded, none⟩))]
            nows := [1800000400, 1800000400] } "attempt 1 is not live: superseded"),
    ("grow input: I4 — HTTP 404 = the fetch line (exit 2), its answer never read, the staging " ++
        "removed, no commit",
      fun _ =>
      let w : Iw := { route := { status := "404" } }
      writes w == (["err fetch: " ++ stdU ++ ": HTTP 404\n"], some 2) &&
        count w ("file " ++ dir ++ "/answer") == 0 &&
        count w ("unstage " ++ dir) == 1 &&
        count w ("lock " ++ lk) == 0),
    ("grow input: I4 — an answer past 64 MiB = the fetch line, no commit", fun _ =>
      let w : Iw := { route := { over := true } }
      writes w == (["err fetch: " ++ stdU ++ ": the answer passes 67108864 bytes\n"], some 2) &&
        count w ("lock " ++ lk) == 0),
    ("grow input: I4 — the answer read at 64 MiB in the staging", fun _ =>
      ((traceS {} 400 {} (Download.plan GrowRankT.sha 1 stdU)).1.filter fun
            | .file d "answer" c => d == dir && c == 67108864
            | _ => false).length ==
        1),
    ("grow input: F3 — a listing past its cap or a fault = io before any request", fun _ =>
      let stops (w : Iw) (l : String) : Bool :=
        writes w == (["err " ++ l ++ "\n"], some 2) &&
          (run w).1.all fun e => e != "stage" && !e.startsWith "http " && !e.startsWith "free "
      stops { inputs := .over } "io: /g/attempts/1/inputs holds more than 4096 entries" &&
        stops { files := .fault "EIO" } "io: /g/attempts/1/record/files could not be listed: EIO"),
    ("grow input: F3 — the attempt's unnamed files removed at the commit (a name not UTF-8 + " ++
        "the new input's own name kept), before inputs/ + the input",
      fun _ =>
      let w : Iw :=
        { inputs :=
            .entries [GrowStatusT.ent "junk", ⟨[255], .regular, 1⟩, GrowStatusT.ent "1-abc.txt"]
          record := .entries [GrowStatusT.ent "files", GrowStatusT.ent "x"]
          files := .entries [GrowStatusT.ent "y"] }
      let es := (run w).1
      (writes w).2 == some 0 &&
        es.filter (fun e => e.startsWith "remove " || e.startsWith "mkdir ") ==
          ["remove /g/attempts/1/inputs/junk", "remove /g/attempts/1/record/x",
            "remove /g/attempts/1/record/files/y", "mkdir /g/attempts/1/inputs"]),
    ("grow input: F3 — a removal's fault = io naming the path (exit 2), the input not put", fun _ =>
      let w : Iw := { inputs := .entries [GrowStatusT.ent "junk"], removed := .error "is a link" }
      writes w ==
          (["err io: /g/attempts/1/inputs/junk could not be removed: is a link\n"], some 2) &&
        count w "put" == 0 &&
        count w ("unlock " ++ lk) == 1),
    ("grow input: A2 — another input landed before the commit = its position recomputed", fun _ =>
      let w : Iw := { states := [sb, sb (stOf [inp "1-other"])] }
      (writes w).1 ==
        ["out Input 2-abc.txt sha256 " ++ GrowRankT.sha "STD".toUTF8 ++ " (3 bytes)\n"]),
    ("grow input: A7 — the position counts attempt n's own inputs (another attempt's ignored)",
      fun _ =>
      let st0 := stOf (inps 3) (some ⟨none, 1799999900, 5, some "why", .abandoned, none⟩)
      let st : State :=
        { st0 with
          attempts := st0.attempts ++ (stOf []).attempts.map fun a => { a with n := 2 }
          next := 3 }
      match
        Download.decide Config.defaults 2 stdU "ABC".toUTF8 "h" ⟨.absent, .absent, .absent⟩ st
          1800000100 with
      | .write _ _ _ out => out == ["Input 1-abc.txt sha256 h (3 bytes)"]
      | _ => false),
    ("grow input: A7 — a name the attempt already holds = its line, nothing written", fun _ =>
      commitStop { states := [sb, sb (stOf [inp "2-abc.txt"])] }
        "io: attempt 1 already holds an input named 2-abc.txt"),
    ("grow input: S4 + B6 — a damaged state or a clock before the state's latest time = io, " ++
        "no listing",
      fun _ =>
      match readState (.bytes "x".toUTF8) with
      | .damaged why =>
        preStop { states := [.bytes "x".toUTF8] } (damagedText "/g" why) &&
          preStop { nows := [1799999000] }
            "io: the clock reads 1799999000, before the state's latest time 1799999700"
      | _ => false),
    ("grow input: F1 + F3 — the floor, the staging's fault + a busy lock", fun _ =>
      let (e1, c1) := writes { free := .ok 0 }
      let (e2, c2) := writes { staged := .error "EACCES" }
      c1 == some 2 && e1 == ["err io: /g has 0 MiB free, below the floor of 1024 MiB\n"] &&
        c2 == some 2 &&
        e2 == ["err io: a staging directory in /g/stage could not be created: EACCES\n"] &&
        writes { lock := .busy } == (["err busy: " ++ lk ++ "\n"], some 2) &&
        count { lock := .busy } ("unstage " ++ dir) == 1),
    ("grow input: F3 — a staging answer that is no plain name = internal (exit 2): no request, " ++
        "nothing removed",
      fun _ =>
      ["../x", "a/b", ".."].all fun s =>
        let w : Iw := { staged := .ok s }
        writes w == (["err internal: the staging answered outside its kind\n"], some 2) &&
          (run w).1.all fun e => !e.startsWith "http " && !e.startsWith "unstage ")]

end GrowInputT
