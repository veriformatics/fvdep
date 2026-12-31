import Tests.GrowInputT

namespace GrowFinishT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Finish

/-- Open attempt 1 of npm:a@1.0.0 (started 1799999700, live until 1800000300, queue entry 1)
holding the files `fs` (+ an end `e`). -/
def stOf (fs : List Rec := []) (e : Option End := none) : State :=
  { GrowNextT.openSt with
    attempts :=
      GrowNextT.openSt.attempts.map fun a =>
        { a with
          files := fs, ended := e } }

def sb (st : State := stOf) : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf st)

/-- A drop entry named `s` (its listed kind + size). -/
def de (s : String) (k : Nat := 3) (kind : FvdepCore.Phase.Kind := .regular) : DirEntry :=
  ⟨s.toUTF8.data.toList, kind, k⟩

/-- The file `s`'s record when its bytes are its name (the default world's reads). -/
def rc (s : String) : Rec := ⟨s.toUTF8.size, s, GrowRankT.sha s.toUTF8⟩

/-- A finish or attach run's scripted world: the state's reads (the preflight's, the commit's), the
clock's readings, each listing by its last component, each drop file's read by name (default: its
name's bytes), the free space, the lock, a removal's answer, the replace. -/
structure Fw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [sb, sb]
  nows : List Nat := [1800000000, 1800000100]
  inputs : Grow.Listing := .entries []
  record : Grow.Listing := .entries []
  files : Grow.Listing := .entries []
  drop : Grow.Listing := .entries [de "transcript.jsonl", de "help.md"]
  reads : String → FvdepCore.Project.FileObs := fun s => .bytes s.toUTF8
  free : Except String Nat := .ok 1099511627776
  lock : LockObs := .held
  removed : Except String Unit := .ok ()
  put : Except String Unit := .ok ()

def answer (w : Fw) (c : GrowInputT.Cur) : FvdepCore.Eff → FvdepCore.Response × GrowInputT.Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.list _ rel _) =>
    let l :=
      match rel.getLast? with
      | some "inputs" => w.inputs
      | some "files" => w.files
      | some "drop" => w.drop
      | _ => w.record
    (.grow (.listed l), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.lock _) => (.grow (.lock w.lock), c)
  | .grow (.remove _ _) => (.grow (.written w.removed), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow _ => (.grow (.written (.ok ())), c)
  | .file d n _ =>
    if d.endsWith "/drop" then (.file (w.reads n), c)
    else
      if n == "config.toml" then (.file w.config, c)
      else
        if n == "state.json" then (.file (w.states.getD c.st .absent), { c with st := c.st + 1 })
        else (.file .absent, c)
  | _ => (.done, c)

def traceS {α : Type} (w : Fw) : Nat → GrowInputT.Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

def decl : Mode := .decline "out of scope"

def run (w : Fw) (m : Mode := decl) (n : Nat := 1) : List String × Option UInt32 :=
  let (es, r) := traceS w 600 {} (Finish.plan GrowRankT.sha m n)
  (es.map GrowInputT.name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Fw) (m : Mode := decl) (n : Nat := 1) : List String × Option UInt32 :=
  let (es, r) := run w m n
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Fw) (e : String) (m : Mode := decl) : Nat := ((run w m).1.filter (· == e)).length

/-- The run's effects starting with `p`. -/
def countP (w : Fw) (p : String) (m : Mode := decl) : Nat :=
  ((run w m).1.filter (·.startsWith p)).length

/-- The state the run replaced, decoded. -/
def written (w : Fw) (m : Mode := decl) : Option State :=
  ((traceS w 600 {} (Finish.plan GrowRankT.sha m 1)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def lk : String := "/g/.fvdep-grow.lock"

def dd : String := "/g/attempts/1/drop"

/-- The effects of a complete `finish` over the default world (two new drop files). -/
def fullRun (out : String) : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now",
    "list /g/attempts/1/inputs 4096", "list /g/attempts/1/record 4096",
    "list /g/attempts/1/record/files 4096", "list /g/attempts/1/drop 4096",
    "file " ++ dd ++ "/help.md", "file " ++ dd ++ "/transcript.jsonl", "lock " ++ lk,
    "file /g/state.json", "now", "free /g", "mkdir /g/attempts/1/record/files",
    "putf /g/attempts/1/record/files/help.md 7",
    "putf /g/attempts/1/record/files/transcript.jsonl 16", "put", "sweep", "unlock " ++ lk, out]

/-- Stopped at the preflight: `line` on stderr (exit 2), no drop listing, no read, no lock. -/
def preStop (w : Fw) (line : String) (m : Mode := decl) (n : Nat := 1) : Bool :=
  writes w m n == (["err " ++ line ++ "\n"], some 2) &&
    (run w m n).1.all fun e =>
      !e.startsWith ("list " ++ dd) && !e.startsWith ("file " ++ dd) && !e.startsWith "lock "

/-- Stopped by R3 before the commit: `line` on stderr (exit 2), no lock, nothing written. -/
def dropStop (w : Fw) (line : String) (m : Mode := decl) : Bool :=
  writes w m == (["err " ++ line ++ "\n"], some 2) && countP w "lock " m == 0

/-- Stopped at the commit: `line` on stderr (exit 2), nothing written, the lock released. -/
def commitStop (w : Fw) (line : String) (m : Mode := decl) : Bool :=
  writes w m == (["err " ++ line ++ "\n"], some 2) && count w "put" m == 0 &&
    countP w "putf " m == 0 &&
    countP w "mkdir " m == 0 &&
    count w ("unlock " ++ lk) m == 1

def endAt (r : Grow.Result) (why : String) : End := ⟨none, 1800000100, 7, some why, r, none⟩

/-- `k` zero bytes (a push loop: no boxed array). -/
def zeros (k : Nat) : ByteArray :=
  Id.run do
    let mut b := ByteArray.empty
    for _ in [0:k] do
      b := b.push 0
    return b

def cases : List (String × (Unit → Bool)) :=
  [("grow finish: A6 — the state, the settings, the clock, the fence, F3's listings, R3's " ++
        "intake (the drop listed, each file read in name order), A2's commit: the lock, the " ++
        "re-read state, the clock, the floor, record/files/, the copies, the state, the sweep, " ++
        "the unlock, the line",
      fun _ => run {} == (fullRun "out ATTEMPT 1 npm:a@1.0.0 declined: out of scope\n", some 0)),
    ("grow finish: A6 + Q5 — decline ends the attempt at the commit's reading (7 minutes " ++
        "charged), the files recorded, its queue entry removed",
      fun _ =>
      written {} ==
        some
          { stOf [rc "help.md", rc "transcript.jsonl"] (some (endAt .declined "out of scope")) with
            queue := [] }),
    ("grow finish: A6 — abandon keeps the queue entry", fun _ =>
      writes {} (.abandon "later") == (["out ATTEMPT 1 npm:a@1.0.0 abandoned: later\n"], some 0) &&
        written {} (.abandon "later") ==
          some (stOf [rc "help.md", rc "transcript.jsonl"] (some (endAt .abandoned "later")))),
    ("grow attach: A8 — one line per new file in name order, the files appended, the attempt open",
      fun _ =>
      writes {} .attach ==
          (["out Attached help.md sha256 " ++ GrowRankT.sha "help.md".toUTF8 ++ "\n" ++
                "Attached transcript.jsonl sha256 " ++
                GrowRankT.sha "transcript.jsonl".toUTF8 ++
                "\n"],
            some 0) &&
        written {} .attach == some (stOf [rc "help.md", rc "transcript.jsonl"])),
    ("grow attach: A8 — nothing new (an empty drop, or every name recorded with equal bytes) = " ++
        "no write, no line, exit 0",
      fun _ =>
      let w1 : Fw := { drop := .entries [] }
      let st := stOf [rc "help.md", rc "transcript.jsonl"]
      let w2 : Fw := { states := [sb st, sb st] }
      writes w1 .attach == ([], some 0) && count w1 "put" .attach == 0 &&
        countP w1 "putf " .attach == 0 &&
        writes w2 .attach == ([], some 0) &&
        count w2 "put" .attach == 0 &&
        countP w2 "putf " .attach == 0 &&
        count w2 ("unlock " ++ lk) .attach == 1),
    ("grow attach: A8 — an ended attempt other than superseded: the files appended, its end kept",
      fun _ =>
      let e : End := ⟨none, 1799999900, 5, some "why", .abandoned, none⟩
      let w : Fw := { states := [sb (stOf [] (some e)), sb (stOf [] (some e))] }
      (writes w .attach).2 == some 0 &&
        written w .attach == some (stOf [rc "help.md", rc "transcript.jsonl"] (some e))),
    ("grow attach: A4 — a superseded attempt = its line (exit 2), no drop read", fun _ =>
      let e : End := ⟨none, 1800000300, 10, none, .superseded, none⟩
      preStop { states := [sb (stOf [] (some e))], nows := [1800000400] }
        "attempt 1 is not live: superseded" .attach),
    ("grow finish: A4 — an ended attempt = ended <result> (exit 2), no drop read", fun _ =>
      let e : End := ⟨none, 1799999900, 5, some "why", .abandoned, none⟩
      preStop { states := [sb (stOf [] (some e))] } "attempt 1 is not live: ended abandoned"),
    ("grow finish: A4 — an unknown attempt = `no attempt <n>`; an absent state = the root created",
      fun _ =>
      preStop {} "no attempt 2" decl 2 &&
        let w : Fw := { root := .absent, states := [.absent] }
        writes w == (["err no attempt 1\n"], some 2) && count w "mkroot" == 1),
    ("grow finish: A4 — past the lease at the preflight = expired at the lease, no drop read",
      fun _ =>
      preStop { nows := [1800000300] } "attempt 1 is not live: expired at 2027-01-15T08:05:00Z" &&
        preStop { nows := [1800000300] } "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"
          .attach),
    ("grow finish: A4 — the attempt ended between the preflight + the commit = the fence's " ++
        "line, before R3's comparison with its recorded files",
      fun _ =>
      commitStop
        {
          states :=
            [sb,
              sb (stOf [⟨2, "help.md", GrowRankT.sha "xx".toUTF8⟩] (some (endAt .abandoned "x")))] }
        "attempt 1 is not live: ended abandoned"),
    ("grow finish: A4 — the lease passing before the commit = expired, the drop read, nothing " ++
        "written",
      fun _ =>
      let w : Fw := { nows := [1800000000, 1800000300] }
      commitStop w "attempt 1 is not live: expired at 2027-01-15T08:05:00Z" &&
        commitStop w "attempt 1 is not live: expired at 2027-01-15T08:05:00Z" .attach &&
        count w ("file " ++ dd ++ "/help.md") == 1),
    ("grow attach: R3 — a recorded name with other bytes refuses the whole batch at the commit",
      fun _ =>
      let st := stOf [⟨3, "transcript.jsonl", GrowRankT.sha "old".toUTF8⟩]
      commitStop { states := [sb st, sb st] }
        "io: drop/transcript.jsonl changed since it was recorded" .attach),
    ("grow attach: R3 — the same size with another SHA-256, or the same SHA-256 with another " ++
        "size, = other bytes: the batch refused",
      fun _ =>
      let st1 := stOf [⟨16, "transcript.jsonl", GrowRankT.sha "old".toUTF8⟩]
      let st2 := stOf [⟨3, "transcript.jsonl", GrowRankT.sha "transcript.jsonl".toUTF8⟩]
      commitStop { states := [sb st1, sb st1] }
          "io: drop/transcript.jsonl changed since it was recorded" .attach &&
        commitStop { states := [sb st2, sb st2] }
          "io: drop/transcript.jsonl changed since it was recorded" .attach),
    ("grow attach: S7 + A8 — a 65th file = `io: attempt 1 holds 64 files`, nothing written",
      fun _ =>
      let st := stOf ((List.range 64).map fun i => rc s!"p{i}")
      commitStop { states := [sb st, sb st], drop := .entries [de "new"] }
        "io: attempt 1 holds 64 files" .attach),
    ("grow attach: R3 — an entry refused before any read: the reserved name, a link, a " ++
        "directory, a FIFO, a dot-led name, a name past 128 bytes, a file past 64 MiB",
      fun _ =>
      let one (e : DirEntry) (line : String) : Bool :=
        dropStop { drop := .entries [e, de "zz"] } line .attach &&
          countP { drop := .entries [e, de "zz"] } ("file " ++ dd) .attach == 0
      one (de "admission.txt")
          (s!"io: {dd}/admission.txt: is reserved for the admission's record") &&
        one (de "a" 3 .link) s!"io: {dd}/a: is a link" &&
        one (de "a" 3 .directory) s!"io: {dd}/a: is a directory" &&
        one (de "a" 3 .fifo) s!"io: {dd}/a: is not a regular file" &&
        one (de ".hidden")
          (s!"io: {dd}/.hidden: has a name outside [A-Za-z0-9._-] " ++
            "(1-128 characters, not led by .)") &&
        one (de (String.ofList (List.replicate 129 'z')))
          (s!"io: {dd}/" ++ String.ofList (List.replicate 129 'z') ++ ": " ++ Drop.nameCause) &&
        one (de "a" 67108865) s!"io: {dd}/a: holds more than 64 MiB"),
    ("grow attach: R3 — the first refused entry in name-byte order; a name outside UTF-8 shown " ++
        "with U+FFFD; a Unicode Cc escaped on stderr",
      fun _ =>
      dropStop { drop := .entries [de "b" 3 .link, de "a" 3 .directory] }
          s!"io: {dd}/a: is a directory" .attach &&
        dropStop { drop := .entries [⟨[0x61, 0xff], .regular, 3⟩] }
          (s!"io: {dd}/a\uFFFD: " ++ Drop.nameCause) .attach &&
        writes { drop := .entries [de "a\u0085b"] } .attach ==
          (["err io: " ++ dd ++ "/a\\u0085b: " ++ Drop.nameCause ++ "\n"], some 2)),
    ("grow attach: R3 — each drop file read once, at most 64 MiB (U5 S1's read)", fun _ =>
      ((traceS {} 600 {} (Finish.plan GrowRankT.sha .attach 1)).1.filterMap fun
          | .file d _ c => if d.endsWith "/drop" then some c else none
          | _ => none) ==
        [67108864, 67108864]),
    ("grow attach: R3 — 65 entries = the count line; 4 × 64 MiB + 1 byte listed = the batch line",
      fun _ =>
      dropStop { drop := .entries ((List.range 65).map fun i => de s!"n{i}") }
          s!"io: {dd}: holds more than 64 files" .attach &&
        dropStop
          { drop := .entries ((List.range 4).map (fun i => de s!"s{i}" 67108864) ++ [de "t" 1]) }
          s!"io: {dd}: holds more than 256 MiB" .attach),
    ("grow attach: R3 — a read that gives no bytes: gone, another kind, past 64 MiB, a fault; " ++
        "the read bytes past 256 MiB",
      fun _ =>
      let one (o : FvdepCore.Project.FileObs) (line : String) : Bool :=
        dropStop { reads := fun s => if s == "help.md" then o else .bytes s.toUTF8 } line .attach
      one .absent s!"io: {dd}/help.md: does not exist" &&
        one (.nonregular .link) s!"io: {dd}/help.md: is a link" &&
        one .tooLarge s!"io: {dd}/help.md: holds more than 64 MiB" &&
        one (.fault "input/output error")
          s!"io: {dd}/help.md could not be read: input/output error" &&
              let big := zeros 67108864
              dropStop
          { drop := .entries ((List.range 5).map fun i => de s!"s{i}")
            reads := fun _ => .bytes big } s!"io: {dd}: holds more than 256 MiB" .attach),
    ("grow finish: R3 — an absent drop = no files (finish ends the attempt); not a directory or " ++
        "past 4096 entries = io",
      fun _ =>
      written { drop := .absent } ==
          some { stOf [] (some (endAt .declined "out of scope")) with queue := [] } &&
        dropStop { drop := .notDir } s!"io: {dd} is not a directory" &&
        dropStop { drop := .over } s!"io: {dd} holds more than 4096 entries"),
    ("grow finish: F3 — the attempt's unnamed files removed at the commit (a leftover copy of a " ++
        "new file's name kept), before record/files/ + the copies",
      fun _ =>
      let w : Fw :=
        { inputs := .entries [GrowStatusT.ent "junk"]
          record := .entries [GrowStatusT.ent "files", GrowStatusT.ent "x"]
          files := .entries [GrowStatusT.ent "y", GrowStatusT.ent "help.md"] }
      (writes w).2 == some 0 &&
        (run w).1.filter (fun e => e.startsWith "remove " || e.startsWith "mkdir ") ==
          ["remove /g/attempts/1/inputs/junk", "remove /g/attempts/1/record/x",
            "remove /g/attempts/1/record/files/y", "mkdir /g/attempts/1/record/files"]),
    ("grow attach: A2 — a name another attach recorded with equal bytes before the commit is " ++
        "not copied again",
      fun _ =>
      let w : Fw := { states := [sb, sb (stOf [rc "help.md"])] }
      writes w .attach ==
          (["out Attached transcript.jsonl sha256 " ++ GrowRankT.sha "transcript.jsonl".toUTF8 ++
                "\n"],
            some 0) &&
        countP w "putf " .attach == 1),
    ("grow finish: S4 + B6 — a damaged state or a clock before the state's latest time = io, no " ++
        "listing",
      fun _ =>
      match readState (.bytes "x".toUTF8) with
      | .damaged why =>
        preStop { states := [.bytes "x".toUTF8] } (damagedText "/g" why) &&
          preStop { nows := [1799999000] }
            "io: the clock reads 1799999000, before the state's latest time 1799999700"
      | _ => false),
    ("grow finish: F1 + S3 — the floor at the commit + a busy lock = their lines, nothing written",
      fun _ =>
      commitStop { free := .ok 0 } "io: /g has 0 MiB free, below the floor of 1024 MiB" &&
        writes { lock := .busy } == (["err busy: " ++ lk ++ "\n"], some 2)),
    ("grow finish: A6 — a 1024-byte reason printed whole", fun _ =>
      let r := String.ofList (List.replicate 512 'é')
      writes {} (.decline r) == (["out ATTEMPT 1 npm:a@1.0.0 declined: " ++ r ++ "\n"], some 0))]

end GrowFinishT
