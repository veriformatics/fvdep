import Tests.GrowAdmitT
import Tests.GrowDeltaT
import Tests.GrowFinishT

namespace GrowJudgingT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Judging
open FvdepCore.Ids (Commit)

/-- Attempt 1's draft tip (40 hex digits). -/
def tip40 : String := String.ofList (List.replicate 40 'b')

/-- The stored registry document (its integrity = the tests' SHA-512, `GrowStartT.z128`). -/
def regB : ByteArray := (GrowNextT.doc "a" "1.0.0").toUTF8

def pkgB : ByteArray := "PKG".toUTF8

/-- Attempt 1's stored inputs: the registry document + the package. -/
def stored : List Input :=
  [.stored 1799999700 regB.size "registry.json" (GrowRankT.sha regB) GrowStartT.regU,
    .stored 1799999700 pkgB.size "package.tgz" (GrowRankT.sha pkgB) GrowStartT.tgz]

/-- Open attempt 1 of npm:a@1.0.0 (`GrowNextT.openSt`) holding the stored inputs `ins`, the stops
`ss`, the files `fs` (+ an end `e`). -/
def stOf (ss : List Stop := []) (fs : List Rec := []) (e : Option End := none)
    (ins : List Input := stored) : State :=
  { GrowNextT.openSt with
    attempts :=
      GrowNextT.openSt.attempts.map fun a =>
        { a with
          inputs := ins, stops := ss, files := fs, ended := e } }

def sb (st : State := stOf) : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf st)

/-- The stored inputs' reads by name. -/
def storedOf : String → FvdepCore.Project.FileObs
  | "registry.json" => .bytes regB
  | "package.tgz" => .bytes pkgB
  | _ => .absent

/-- An admit run's scripted world: the state's reads (the preflight's, the commit's), the clock's
readings, the admit lock + the state lock, the git runs by subcommand, the listings by their last
component, the stored inputs' + the drop files' reads by name, the free space, the admission
directory, the admission's cache + its first answer (its destinations), a removal's answer, the
replace. -/
structure Jw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [sb, sb]
  nows : List Nat := [1800000000, 1800000100]
  alock : LockObs := .held
  lock : LockObs := .held
  tip : Grow.GitObs := GrowNextT.ran 0 (tip40 ++ "\n")
  anc : Grow.GitObs := GrowNextT.ran 0
  delta : Grow.GitObs := GrowNextT.ran 0
  list : Grow.GitObs := GrowNextT.l0
  blob : Grow.GitObs := .ran (some 0) false GrowNextT.base1 false .empty
  clone : Grow.GitObs := GrowNextT.ran 0
  checkout : Grow.GitObs := GrowNextT.ran 0
  refs : Grow.GitObs := GrowNextT.ran 0
  update : Grow.GitObs := GrowNextT.ran 0
  inputs : Grow.Listing := .entries []
  record : Grow.Listing := .entries []
  files : Grow.Listing := .entries []
  drop : Grow.Listing := .absent
  reads : String → FvdepCore.Project.FileObs := fun s => .bytes s.toUTF8
  stored : String → FvdepCore.Project.FileObs := storedOf
  free : Except String Nat := .ok 1099511627776
  staged : Except String String := .ok "1-7-0"
  cache : Except String Unit := .ok ()
  dest : Except String Admit.Dest := .error "infra io: x"
  removed : Except String Unit := .ok ()
  put : Except String Unit := .ok ()

/-- A git run's answer by its subcommand. -/
def gitOf (w : Jw) (args : List String) : Grow.GitObs :=
  if args.contains "clone" then w.clone
  else
    if args.contains "checkout" then w.checkout
    else
      match args.drop 3 with
      | "rev-parse" :: _ => w.tip
      | "merge-base" :: _ => w.anc
      | "diff-tree" :: _ => w.delta
      | "ls-tree" :: _ => w.list
      | "cat-file" :: _ => w.blob
      | "for-each-ref" :: _ => w.refs
      | _ => w.update

/-- A file read's answer: a drop file's, a stored input's, the settings', the state's (the next
of `states`). -/
def fileOf (w : Jw) (c : GrowInputT.Cur) (d n : String) :
    FvdepCore.Project.FileObs × GrowInputT.Cur :=
  if d.endsWith "/drop" then (w.reads n, c)
  else
    if d.endsWith "/inputs" then (w.stored n, c)
    else
      if n == "config.toml" then (w.config, c)
      else
        if n == "state.json" then (w.states.getD c.st .absent, { c with st := c.st + 1 })
        else (.absent, c)

def answer (w : Jw) (c : GrowInputT.Cur) : FvdepCore.Eff → FvdepCore.Response × GrowInputT.Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.lock p) => (.grow (.lock (if p.endsWith ".admit.lock" then w.alock else w.lock)), c)
  | .grow (.git _ args _ _) => (.grow (.git (gitOf w args)), c)
  | .grow (.list _ rel _) =>
    let l :=
      match rel.getLast? with
      | some "inputs" => w.inputs
      | some "files" => w.files
      | some "drop" => w.drop
      | _ => w.record
    (.grow (.listed l), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.admitDir _ _) => (.grow (.staged w.staged), c)
  | .grow (.admitCache _) => (.grow (.written w.cache), c)
  | .grow (.remove _ _) => (.grow (.written w.removed), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow _ => (.grow (.written (.ok ())), c)
  | .admit (.dest _) => (.admit (.dest w.dest), c)
  | .admit _ => (.admit (.tools (.error ⟨.io, "unexpected"⟩)), c)
  | .file d n _ =>
    let (o, c') := fileOf w c d n
    (.file o, c')
  | _ => (.done, c)

def traceS {α : Type} (w : Jw) : Nat → GrowInputT.Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

def name : FvdepCore.Eff → String
  | .grow (.admitDir r n) => s!"admitDir {r} {n}"
  | .grow (.reclaim r n) => s!"reclaim {r} {n}"
  | .grow (.admitCache d) => "admitCache " ++ d
  | .admit (.dest d) => "admit dest " ++ d
  | .admit _ => "admit"
  | e => GrowInputT.name e

/-- The tests' SHA-512: the registry document's integrity digest for every input. -/
def z (_ : ByteArray) : String := GrowStartT.z128

def run (w : Jw) (sha512 : ByteArray → String := z) (n : Nat := 1) : List String × Option UInt32 :=
  let (es, r) := traceS w 800 {} (Judging.plan GrowRankT.sha sha512 n)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Jw) (sha512 : ByteArray → String := z) (n : Nat := 1) :
    List String × Option UInt32 :=
  let (es, r) := run w sha512 n
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Jw) (e : String) (sha512 : ByteArray → String := z) : Nat :=
  ((run w sha512).1.filter (· == e)).length

/-- The run's effects starting with `p`. -/
def countP (w : Jw) (p : String) (sha512 : ByteArray → String := z) : Nat :=
  ((run w sha512).1.filter (·.startsWith p)).length

/-- The state the run replaced, decoded. -/
def written (w : Jw) : Option State :=
  ((traceS w 800 {} (Judging.plan GrowRankT.sha z 1)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def lk : String := "/g/.fvdep-grow.lock"

def alk : String := "/g/attempts/1/.admit.lock"

def adir : String := "/g/admit/1-7-0"

def gP : String := GrowNextT.gitPre

def gTip : String :=
  gP ++ "rev-parse --verify --quiet --end-of-options refs/heads/attempt/1^{commit} 64 60"

def gAnc : String :=
  gP ++ "merge-base --is-ancestor " ++ GrowNextT.c40 ++ " " ++ tip40 ++ " 4096 60"

def gDelta : String :=
  gP ++ "diff-tree -r -z --no-renames --ignore-submodules=none --raw " ++ GrowNextT.c40 ++ " " ++
    tip40 ++
    " 16777216 60"

def gClone : String :=
  "git /g/repo.git -c core.hooksPath=/dev/null clone --quiet --no-checkout --no-hardlinks -- " ++
    "/g/repo.git " ++
    adir ++
    "/tree 4096 600"

def gCheckout : String :=
  "git /g/repo.git -c core.hooksPath=/dev/null --git-dir=" ++ adir ++ "/tree/.git --work-tree=" ++
    adir ++
    "/tree checkout --quiet --detach " ++
    tip40 ++
    " 4096 600"

/-- The effects through the admission's first answer over the default world. -/
def pre : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now", "lock " ++ alk,
    "reclaim /g 1", gTip, gAnc, gDelta, GrowNextT.gList, GrowNextT.gBlob GrowNextT.base1.size,
    "file /g/attempts/1/inputs/registry.json", "file /g/attempts/1/inputs/package.tgz",
    "list /g/attempts/1/inputs 4096", "list /g/attempts/1/record 4096",
    "list /g/attempts/1/record/files 4096", "list /g/attempts/1/drop 4096", "free /g",
    "admitDir /g 1", gClone, gCheckout, "admitCache /g/cache", "admit dest " ++ adir ++ "/tree"]

/-- A commit writing the state alone: the lock, the re-read, the clock, the floor, the replace,
the sweep, the unlock. -/
def stateOnly : List String :=
  ["lock " ++ lk, "file /g/state.json", "now", "free /g", "put", "sweep", "unlock " ++ lk]

/-- Stopped before the admit lock: `line` on stderr (exit 2), no lock, no git. -/
def preStop (w : Jw) (line : String) (n : Nat := 1) : Bool :=
  writes w z n == (["err " ++ line ++ "\n"], some 2) &&
    (run w z n).1.all fun e => !e.startsWith "lock " && !e.startsWith "git "

/-- Stopped under the admit lock before the commit: `line` on stderr (exit 2), no state lock, no
admission, nothing written, the admit lock released once. -/
def lockedStop (w : Jw) (line : String) (sha512 : ByteArray → String := z) : Bool :=
  writes w sha512 == (["err " ++ line ++ "\n"], some 2) && countP w ("lock " ++ lk) sha512 == 0 &&
    count w "admit" sha512 == 0 &&
    countP w "admit dest" sha512 == 0 &&
    count w "put" sha512 == 0 &&
    count w ("unlock " ++ alk) sha512 == 1

def cfg : Config := ⟨480, 240, 24, 768, 1024, 200, 50⟩

def none3 : Overview.Dirs := ⟨.entries [], .entries [], .entries []⟩

def recB : ByteArray := "REC".toUTF8

/-- `decide` for the class `c` over `st` at `now` (the admission's stdout `["OUT"]`, the record
`recB`, the drop items `items`). -/
def dec (c : Classify.Class) (st : State := stOf) (items : List Drop.Item := [])
    (now : Nat := 1800000100) : Option Choice :=
  (Commit.parse tip40).map fun t => Judging.decide cfg 1 t c ["OUT"] recB "rh" items none3 st now

def opName : Op → String
  | .pub _ => "pub"
  | .remove rel => "remove " ++ "/".intercalate rel
  | .mkdir rel => "mkdir " ++ "/".intercalate rel
  | .put rel n b => "put " ++ "/".intercalate (rel ++ [n]) ++ s!" {b.size}"

def refName : RefOp → String
  | .create n o => n ++ " " ++ o

/-- A write's ops, refs, lines + attempt 1's end + stops in the next state. -/
def wrote :
    Option Choice → Option (List String × List String × List String × Option End × List Stop)
  | some (.write next ops refs out) =>
    (next.attempts.find? (·.n == 1)).map fun a =>
      (ops.map opName, refs.map refName, out, a.ended, a.stops)
  | _ => none

/-- A stop's lines + code. -/
def stopped : Option Choice → Option (List String × UInt32)
  | some (.stop ls code) => some (ls, code)
  | _ => none

def tipC : Option Commit := Commit.parse tip40

def recR : Rec := ⟨3, "admission.txt", "rh"⟩

def expired : String := "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"

def ended : Option End := some ⟨none, 1800000000, 5, some "r", .abandoned, none⟩

/-- A drop item named `s` whose bytes are its name. -/
def item (s : String) : Drop.Item := ⟨s, s.toUTF8, GrowRankT.sha s.toUTF8⟩

def writtenRec : List String := ["mkdir attempts/1/record", "put attempts/1/record/admission.txt 3"]

def cases : List (String × (Unit → Bool)) :=
  [("grow admit: A5 — the preflight, the admit lock, the leftovers, R0, the ancestry, G3, the " ++
        "base's index, the re-hash, F3's listings, R3, F1, the admission directory, the clone + " ++
        "checkout, the cache, the admission (a global stop), its stderr line at once, the clone " ++
        "removed, A2's commit, both locks released, the A5 line, exit 2",
      fun _ =>
      run {} ==
          (pre ++ ["err infra io: x\n", "unstage " ++ adir] ++ stateOnly ++
              ["unlock " ++ alk, "out ATTEMPT 1 npm:a@1.0.0 not admitted: infra io: x\n"],
            some 2) &&
        match written {}, tipC with
        | some st, some t =>
          (st.attempts.find? (·.n == 1)).map (fun a => (a.ended, a.stops)) ==
            some (none, [⟨1800000100, "infra io: x", .infrastructure, t⟩])
        | _, _ => false),
    ("grow admit: A4 — the preflight's fence: no attempt, an ended attempt, a lease past = its " ++
        "line (exit 2), no lock, no git",
      fun _ =>
      preStop {} "no attempt 2" 2 &&
        preStop { states := [sb (stOf [] [] ended)] } "attempt 1 is not live: ended abandoned" &&
        preStop { nows := [1800000300] } expired),
    ("grow admit: S1 + S4 + B6 — an absent root is created, an absent state holds no attempt; a " ++
        "damaged state and a clock before the state's latest time = their lines; no lock, no git",
      fun _ =>
      let w : Jw := { root := .absent, states := [.absent] }
      let bad := FvdepCore.Project.FileObs.bytes "{}".toUTF8
      preStop w "no attempt 1" && count w "mkroot" == 1 &&
        preStop { nows := [1700000000] } (beforeText 1700000000 (latest stOf)) &&
        match readState bad with
        | .damaged why => preStop { states := [bad] } (damagedText "/g" why)
        | _ => false),
    ("grow admit: S3 — the admit lock held elsewhere = busy: <path>; a fault = its line; no git",
      fun _ =>
      writes { alock := .busy } == (["err busy: " ++ alk ++ "\n"], some 2) &&
        countP { alock := .busy } "git " == 0 &&
        writes { alock := .fault "EACCES" } ==
          (["err io: " ++ alk ++ " could not be locked: EACCES\n"], some 2)),
    ("grow admit: A5 — the leftovers reclaimed under the admit lock, before R0", fun _ =>
      let es := (run {}).1
      es.take 8 == pre.take 8),
    ("grow admit: R0 — no attempt/<n> (exit 1, nothing printed) = push the draft first; another " ++
        "exit or no commit line = the repository's read line; the admit lock released",
      fun _ =>
      lockedStop { tip := GrowNextT.ran 1 }
          "the growth repository has no attempt/1: push the draft first" &&
        lockedStop { tip := GrowNextT.ran 128 "" "fatal: bad\n" }
          "io: the growth repository /g/repo.git could not be read: fatal: bad" &&
        lockedStop { tip := GrowNextT.ran 0 "zz\n" }
          "io: the growth repository /g/repo.git could not be read: git printed no commit" &&
        countP { tip := GrowNextT.ran 1 } (gP ++ "merge-base") == 0),
    ("grow admit: A5 — the base not an ancestor of R0 (exit 1, nothing printed) = its line; " ++
        "another exit = the read line; no delta read",
      fun _ =>
      lockedStop { anc := GrowNextT.ran 1 }
          ("attempt/1 bbbbbbbbbbbb does not descend from the attempt's base " ++ GrowNextT.c12) &&
        lockedStop { anc := GrowNextT.ran 128 "" "fatal: x\n" }
          "io: the growth repository /g/repo.git could not be read: fatal: x" &&
        countP { anc := GrowNextT.ran 1 } (gP ++ "diff-tree") == 0),
    ("grow admit: G3 — a refused path = R2's growth stop at once (no base read, re-hash, " ++
        "clone or admission): the stop entry, stdout the A5 line alone, exit 1",
      fun _ =>
      let d := GrowDeltaT.bs [GrowDeltaT.addR "tests/check.py"]
      let w : Jw := { delta := .ran (some 0) false d false .empty }
      let t := "the draft changes tests/check.py outside the growth file set"
      run w ==
          (pre.take 10 ++ stateOnly ++
              ["unlock " ++ alk, "out ATTEMPT 1 npm:a@1.0.0 not admitted: " ++ t ++ "\n"],
            some 1) &&
        match written w, tipC with
        | some st, some tc =>
          (st.attempts.find? (·.n == 1)).map (·.stops) == some [⟨1800000100, t, .growth, tc⟩]
        | _, _ => false),
    ("grow admit: A5 — a merge-base that prints and exits 1 = the read line, never an answer; a " ++
        "refused path past the stop line's cap = the cut line",
      fun _ =>
      let long := "tests/" ++ String.ofList (List.replicate 1100 'p')
      let d := GrowDeltaT.bs [GrowDeltaT.addR long]
      let w : Jw := { delta := .ran (some 0) false d false .empty }
      let t := Classify.stopText (Delta.text long.toUTF8.toList)
      lockedStop { anc := GrowNextT.ran 1 "x" }
          "io: the growth repository /g/repo.git could not be read: git exited with 1" &&
        t.utf8ByteSize ≤ 1024 &&
        writes w == (["out ATTEMPT 1 npm:a@1.0.0 not admitted: " ++ t ++ "\n"], some 1)),
    ("grow admit: G3 — bytes outside git's layout = the read line (exit 2), nothing committed",
      fun _ =>
      lockedStop { delta := GrowNextT.ran 0 "junk" }
        "io: the growth repository /g/repo.git could not be read: git printed an unexpected delta"),
    ("grow admit: G2 — the base's index read at the attempt's base, its refusals named base",
      fun _ =>
      lockedStop { list := GrowNextT.ran 0 (GrowNextT.lsRec "12" (path := "other.json")) }
        ("io: the growth repository's base " ++ GrowNextT.c12 ++
          " lists other.json for index.json")),
    ("grow admit: I3 — the stored inputs re-hashed: registry.json's SHA-256, package.tgz's " ++
        "SHA-256 + SHA-512 = the document's integrity; else changed since start; an input the " ++
        "attempt lacks = its line; a read fault = its line; nothing cloned",
      fun _ =>
      let other (n : String) : String → FvdepCore.Project.FileObs := fun x =>
        if x == n then .bytes "other".toUTF8 else storedOf x
      let noSri : String → FvdepCore.Project.FileObs := fun x =>
        if x == "registry.json" then .bytes "{}".toUTF8 else storedOf x
      let bare : List Input :=
        .stored 1799999700 2 "registry.json" (GrowRankT.sha "{}".toUTF8) GrowStartT.regU ::
          stored.drop 1
      lockedStop { stored := other "registry.json" }
          "io: inputs/registry.json changed since start" &&
        lockedStop { stored := other "package.tgz" } "io: inputs/package.tgz changed since start" &&
        lockedStop {} "io: inputs/package.tgz changed since start" (fun _ => "bad") &&
        lockedStop { stored := fun _ => .absent } "io: inputs/registry.json changed since start" &&
        lockedStop { stored := fun _ => .fault "EIO" }
          "io: /g/attempts/1/inputs/registry.json could not be read: EIO" &&
        lockedStop { states := [sb (stOf [] [] none (stored.take 1)), sb] }
          "io: attempt 1 holds no stored inputs/package.tgz" &&
        lockedStop { stored := noSri } "io: inputs/registry.json changed since start" &&
        lockedStop { stored := noSri, states := [sb (stOf [] [] none bare), sb] }
          "io: inputs/registry.json changed since start"),
    ("grow admit: A5 + I2 — a stored document with the recorded SHA-256 + the archive's own " ++
        "integrity, for another version than the attempt's = changed since start, nothing cloned",
      fun _ =>
      let doc := (GrowNextT.doc "a" "1.0.1").toUTF8
      let later : String → FvdepCore.Project.FileObs := fun x =>
        if x == "registry.json" then .bytes doc else storedOf x
      let ins : List Input :=
        .stored 1799999700 doc.size "registry.json" (GrowRankT.sha doc) GrowStartT.regU ::
          stored.drop 1
      let w : Jw := { stored := later, states := [sb (stOf [] [] none ins), sb] }
      lockedStop w "io: inputs/registry.json changed since start" && countP w (gP ++ "clone") == 0),
    ("grow admit: I2 + I3 — the re-hash reads registry.json within 16 MiB, package.tgz within " ++
        "256 MiB",
      fun _ =>
      ((traceS {} 800 {} (Judging.plan GrowRankT.sha z 1)).1.filterMap fun
          | .file d n c => if d == "/g/attempts/1/inputs" then some (n, c) else none
          | _ => none) ==
        [("registry.json", 16777216), ("package.tgz", 268435456)]),
    ("grow admit: A5 — the admission directory: a fault = its line; an answer that is no plain " ++
        "name = internal; nothing cloned",
      fun _ =>
      lockedStop { staged := .error "EACCES" }
          "io: a directory in /g/admit could not be created: EACCES" &&
        lockedStop { staged := .ok "../x" }
          "internal: the admission directory answered outside its kind" &&
        countP { staged := .error "EACCES" } "git /g/repo.git -c core.hooksPath=/dev/null clone" ==
          0),
    ("grow admit: G2 — a failed clone or checkout = io: the draft could not be cloned (exit 2), " ++
        "the directory removed, no admission",
      fun _ =>
      let wc : Jw := { clone := GrowNextT.ran 128 "" "fatal: x\n" }
      let wk : Jw := { checkout := GrowNextT.ran 1 "" "error: y\n" }
      lockedStop wc "io: the draft could not be cloned: fatal: x" &&
        count wc ("unstage " ++ adir) == 1 &&
        lockedStop wk "io: the draft could not be cloned: error: y" &&
        count wk ("unstage " ++ adir) == 1 &&
        count wk "admitCache /g/cache" == 0),
    ("grow admit: A5 — a clone past its deadline or a checkout dead by a signal = that line, " ++
        "the directory removed, no admission",
      fun _ =>
      let wt : Jw := { clone := .ran none true .empty false .empty }
      let ws : Jw := { checkout := .ran none false .empty false .empty }
      lockedStop wt "io: the draft could not be cloned: git passed its deadline" &&
        count wt ("unstage " ++ adir) == 1 &&
        lockedStop ws "io: the draft could not be cloned: git died by a signal" &&
        count ws ("unstage " ++ adir) == 1 &&
        count ws "admitCache /g/cache" == 0),
    ("grow admit: A5 — the admission's cache not set = its io line (exit 2), the directory " ++
        "removed, no admission",
      fun _ =>
      let w : Jw := { cache := .error "EIO" }
      lockedStop w "io: the admission's cache /g/cache could not be set: EIO" &&
        count w ("unstage " ++ adir) == 1 &&
        count w "admitCache /g/cache" == 1),
    ("grow admit: F1 — below the floor = its line before the admission directory", fun _ =>
      lockedStop { free := .ok 0 } "io: /g has 0 MiB free, below the floor of 1024 MiB" &&
        count { free := .ok 0 } "admitDir /g 1" == 0),
    ("grow admit: A4 — the lease passing before the commit = expired: the admission's line " ++
        "kept, no stdout, nothing written, both locks released",
      fun _ =>
      let w : Jw := { nows := [1800000000, 1800000300] }
      writes w == (["err infra io: x\n", "err " ++ expired ++ "\n"], some 2) &&
        count w "put" == 0 &&
        count w ("unlock " ++ lk) == 1 &&
        count w ("unlock " ++ alk) == 1),
    ("grow admit: R1 + R4 — admitted: record/ + admission.txt, admitted/<n> = R0, the end " ++
        "(admission record, the tip, no reason), stdout the admission's lines + the A5 line",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec .admitted) ==
          some
            (writtenRec, ["refs/heads/admitted/1 " ++ tip40],
              ["OUT", "ATTEMPT 1 npm:a@1.0.0 admitted"],
              some ⟨some recR, 1800000100, 7, none, .admitted, some t⟩, [])),
    ("grow admit: R1 — drafted: the same writes, the end drafted", fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec .drafted) ==
          some
            (writtenRec, ["refs/heads/admitted/1 " ++ tip40],
              ["OUT", "ATTEMPT 1 npm:a@1.0.0 drafted"],
              some ⟨some recR, 1800000100, 7, none, .drafted, some t⟩, [])),
    ("grow admit: R1 — refused: the record, no ref, the end with its reason, the refused line",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec (.refused "REFUSED a@1.0.0: no")) ==
          some
            (writtenRec, [], ["OUT", "ATTEMPT 1 npm:a@1.0.0 refused: REFUSED a@1.0.0: no"],
              some ⟨some recR, 1800000100, 7, some "REFUSED a@1.0.0: no", .refused, some t⟩, [])),
    ("grow admit: R2 — a growth or an infrastructure stop: a stops entry, no file, no ref, the " ++
        "attempt open, the not-admitted line",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec (.growth "g")) ==
            some
              ([], [], ["OUT", "ATTEMPT 1 npm:a@1.0.0 not admitted: g"], none,
                [⟨1800000100, "g", .growth, t⟩]) &&
          wrote (dec (.infra "i")) ==
            some
              ([], [], ["OUT", "ATTEMPT 1 npm:a@1.0.0 not admitted: i"], none,
                [⟨1800000100, "i", .infrastructure, t⟩])),
    ("grow admit: S7 — a 65th stop = io: attempt 1 holds 64 stops; a 65th file = 64 files", fun _ =>
      match tipC with
      | none => false
      | some t =>
        let ss := (List.range 64).map fun _ => (⟨1800000000, "s", .growth, t⟩ : Stop)
        let fs := (List.range 64).map fun i => GrowFinishT.rc s!"f{i}"
        stopped (dec (.growth "g") (stOf ss)) ==
            some (["io: attempt 1 holds 64 stops: finish it"], 2) &&
          stopped (dec .admitted (stOf [] fs) [item "new"]) ==
            some (["io: attempt 1 holds 64 files"], 2)),
    ("grow admit: R3 — the drop's new files ride the end (copied, recorded); a recorded name " ++
        "with other bytes = io: drop/<name> changed since it was recorded",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec .admitted stOf [item "help.md"]) ==
            some
              (writtenRec ++
                  ["mkdir attempts/1/record/files", "put attempts/1/record/files/help.md 7"],
                ["refs/heads/admitted/1 " ++ tip40], ["OUT", "ATTEMPT 1 npm:a@1.0.0 admitted"],
                some ⟨some recR, 1800000100, 7, none, .admitted, some t⟩, []) &&
          stopped (dec .admitted (stOf [] [⟨2, "help.md", "00"⟩]) [item "help.md"]) ==
            some (["io: drop/help.md changed since it was recorded"], 2)),
    ("grow admit: F3 — an end's commit removes the attempt's unnamed files (its inputs, " ++
        "record/files, admission.txt + a new copy's name kept), before record/ + the copies; a " ++
        "stop's commit removes none",
      fun _ =>
      let d : Overview.Dirs :=
        ⟨.entries [GrowStatusT.ent "junk", GrowStatusT.ent "registry.json"],
          .entries [GrowStatusT.ent "admission.txt", GrowStatusT.ent "files", GrowStatusT.ent "x"],
          .entries [GrowStatusT.ent "help.md", GrowStatusT.ent "y"]⟩
      let ops (c : Classify.Class) : Option (List String) :=
        tipC.bind fun t =>
          match Judging.decide cfg 1 t c ["OUT"] recB "rh" [item "help.md"] d stOf 1800000100 with
          | .write _ ops _ _ => some (ops.map opName)
          | _ => none
      ops .admitted ==
          some
            (["remove attempts/1/inputs/junk", "remove attempts/1/record/x",
                "remove attempts/1/record/files/y"] ++
              writtenRec ++
              ["mkdir attempts/1/record/files", "put attempts/1/record/files/help.md 7"]) &&
        ops (.growth "g") == some []),
    ("grow admit: A4 — the fence at the commit: ended meanwhile, expired = the fence's line, " ++
        "before R3's comparison (a recorded name with other bytes)",
      fun _ =>
      let fs : List Rec := [⟨2, "help.md", "00"⟩]
      let is := [item "help.md"]
      let over := ["attempt 1 is not live: ended abandoned"]
      stopped (dec .admitted (now := 1800000300)) == some ([expired], 2) &&
        stopped (dec .admitted (stOf [] [] ended)) == some (over, 2) &&
        stopped (dec .admitted (stOf [] fs) is 1800000300) == some ([expired], 2) &&
        stopped (dec .admitted (stOf [] fs ended) is) == some (over, 2))]

/-- The plan past the admission, the command line's `admit`, the texts. -/
def judgedCases : List (String × (Unit → Bool)) :=
  [("grow admit: A10 — the admission judges the checked-out draft against the attempt's base",
      fun _ =>
      let w : Jw := { dest := .ok ⟨"/lib", ["/cache/runs"]⟩ }
      ((traceS w 800 {} (Judging.plan GrowRankT.sha z 1)).1.filterMap fun
          | .admit (.base d r) => some (d, r)
          | _ => none) ==
        [(adir ++ "/tree", GrowNextT.c40)]),
    ("grow admit: R2 + R4 — past the admission: the class over the attempt's target + the " ++
        "archive's SHA-512, stdout its lines then the A5 line, the record's size + SHA-256",
      fun _ =>
      match tipC, stOf.attempts.find? (·.n == 1) with
      | some t, some a =>
        let pe := GrowAdmitT.prof "1.0.0" [AdmitT.pop "op" `C.a] false (id := "npm:a@1.0.0")
        let j := GrowAdmitT.res (GrowAdmitT.lists [] [pe] []) [.admitted "s"]
        let b := recordOf j.text.1 j.text.2.1
        let p :=
          Judging.judged GrowRankT.sha "/g" cfg 1 a t GrowAdmitT.base0 GrowAdmitT.art [] none3 adir
            j
        let (es, o) := traceS { nows := [1800000100] } 800 {} p
        !j.text.1.isEmpty &&
          o == some ⟨j.text.1 ++ ["ATTEMPT 1 npm:a@1.0.0 admitted"], [], 0, []⟩ &&
          (es.filterMap fun
              | .grow (.putState _ s) =>
                match readState (.bytes s) with
                | .valid st => (st.attempts.find? (·.n == 1)).bind (·.ended)
                | _ => none
              | _ => none) ==
            [⟨some ⟨b.size, "admission.txt", GrowRankT.sha b⟩, 1800000100, 7, none, .admitted,
                some t⟩]
      | _, _ => false),
    ("grow cli: C1 — admit <n> runs attempt <n>'s plan with SHA-256 + SHA-512: a package whose " ++
        "SHA-512 is the document's integrity reaches the admission",
      fun _ =>
      let sri :=
        "sha" ++ "512-" ++ "RLDyUAiliXMMsZpLajMm6wMXqilLmkWFn+xsXSNvVDAQ" ++
          "rz05eZ2ZDNKGuzTweHfp3zltt018chKUss0GX9DfHg=="
      let d := (GrowNextT.doc "a" "1.0.0" (integrity := sri)).toUTF8
      let reg : Input := .stored 1799999700 d.size "registry.json" (GrowRankT.sha d) GrowStartT.regU
      let st := sb (stOf [] [] none (reg :: stored.drop 1))
      let w : Jw :=
        { states := [st, st]
          stored := fun x => if x == "registry.json" then .bytes d else storedOf x }
      ((traceS w 800 {} (Grow.Cli.plan ["admit", "1"])).1.map name).contains
        ("admit dest " ++ adir ++ "/tree")),
    ("grow admit: C2 — a written state exits with the class's code; a refusal keeps its own",
      fun _ =>
      let o : Grow.Outcome := ⟨["x"], [], 0, []⟩
      (exitAs (.growth "g") o).code == 1 && (exitAs (.infra "i") o).code == 2 &&
        (exitAs (.refused "r") o).code == 1 &&
        (exitAs .admitted o).code == 0 &&
        (exitAs .drafted o).code == 0 &&
        (exitAs .admitted (refusal ["busy"])).code == 2),
    ("grow admit: R4 — admission.txt = the stdout lines, --- stderr, the stderr lines (§1-escaped)",
      fun _ =>
      recordOf ["a", "b\u0007"] ["c"] == "a\nb\\u0007\n--- stderr\nc\n".toUTF8 &&
        recordOf [] [] == "--- stderr\n".toUTF8),
    ("grow admit: A2 — an admitted commit: record/, admission.txt, the ref (listed, then " ++
        "created at R0), the state, the sweep, the unlock; exit 0",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        let p := Judging.committed "/g" cfg 1 t .admitted ["OUT"] recB (GrowRankT.sha recB) [] none3
        let (es, r) := traceS {} 100 {} p
        let ns := es.map name
        ns.take 4 == ["lock " ++ lk, "file /g/state.json", "now", "free /g"] &&
          ns.contains "mkdir /g/attempts/1/record" &&
          ns.contains "putf /g/attempts/1/record/admission.txt 3" &&
          ns.any (·.startsWith (gP ++ "for-each-ref")) &&
          ns.any
            (fun e =>
              e.startsWith
                (gP ++ "update-ref --no-deref --end-of-options refs/heads/admitted/1 " ++ tip40)) &&
          ns.drop (ns.length - 3) == ["put", "sweep", "unlock " ++ lk] &&
          r.map (fun o => (o.out, o.code)) == some (["OUT", "ATTEMPT 1 npm:a@1.0.0 admitted"], 0))]

end GrowJudgingT
