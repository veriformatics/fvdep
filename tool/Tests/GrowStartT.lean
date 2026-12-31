import Tests.GrowNextT

namespace GrowStartT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Start

/-- The registry document's gitHead (40 hex digits). -/
def head40 : String := String.ofList (List.replicate 40 'a')

/-- The source archive's URL of repository o/r at `head40`. -/
def codeloadU : String := "https://codeload.github.com/o/r/tar.gz/" ++ head40

/-- A registry document of npm:fixture-grow@1.2.3 with a gitHead + the repository member `repo`
(its JSON text). -/
def gdoc (repo : String := "\"github:o/r\"") : String :=
  GrowNextT.doc "fixture-grow" "1.2.3" (extra :=
    ",\"gitHead\":\"" ++ head40 ++ "\",\"repository\":" ++ repo)

/-- The digest the tests' SHA-512 returns: the canonical token's (64 zero bytes). -/
def z128 : String := String.ofList (List.replicate 128 '0')

def tgz : String := GrowNextT.tgz "fixture-grow" "1.2.3"

def regU : String := GrowNextT.reg "fixture-grow/latest"

/-- The routes of a complete start: the document, the package (PKG), the source (SRC). -/
def routesOf (doc : String := gdoc) : List (String × GrowRankT.Rt) :=
  [(regU, GrowNextT.ok doc), (tgz, GrowNextT.ok "PKG"), (codeloadU, GrowNextT.ok "SRC")]

/-- The queue state of npm:fixture-grow (+ more targets), as its canonical bytes. -/
def qb (targets : List String := ["npm:fixture-grow"]) : FvdepCore.Project.FileObs :=
  .bytes (GrowQueueT.bytesOf (GrowNextT.qst targets))

/-- A start run's scripted world: the state's successive reads (each round's, each commit's), the
clock's successive readings, the three base reads, the ref listing, the ref updates, the staging,
the free space, the lock, the replace, the attempt's removal + its file writes, the registry's +
the archives' answers by URL. -/
structure Sw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [qb, qb]
  snap : FvdepCore.Project.FileObs := .absent
  nows : List Nat := [1800000000, 1800000000]
  main : Grow.GitObs := GrowNextT.m0
  list : Grow.GitObs := GrowNextT.l0
  blob : Grow.GitObs := .ran (some 0) false GrowNextT.base1 false .empty
  refs : Grow.GitObs := GrowNextT.ran 0
  update : Grow.GitObs := GrowNextT.ran 0
  staged : Except String String := .ok "7-0"
  free : Except String Nat := .ok 1099511627776
  lock : LockObs := .held
  put : Except String Unit := .ok ()
  removal : Except String Unit := .ok ()
  files : Except String Unit := .ok ()
  routes : List (String × GrowRankT.Rt) := routesOf

/-- The trace's cursor: the next state read, the next clock reading, the last URL requested. -/
structure Cur where
  st : Nat := 0
  now : Nat := 0
  url : String := ""

def answer (w : Sw) (c : Cur) : FvdepCore.Eff → FvdepCore.Response × Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.git _ args _ _) =>
    let o :=
      match args.drop 3 with
      | "rev-parse" :: _ => w.main
      | "ls-tree" :: _ => w.list
      | "cat-file" :: _ => w.blob
      | "for-each-ref" :: _ => w.refs
      | _ => w.update
    (.grow (.git o), c)
  | .grow (.stage _) => (.grow (.staged w.staged), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.lock _) => (.grow (.lock w.lock), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow (.remove _ _) => (.grow (.written w.removal), c)
  | .grow (.put _ _ _ _) => (.grow (.written w.files), c)
  | .grow (.http url _ _ _) =>
    match w.routes.lookup url with
    | some r =>
      (.grow (.http (.ran r.exit r.killed r.status.toUTF8 r.err.toUTF8)), { c with url := url })
    | none =>
      (.grow (.http (.ran (some 97) false "000".toUTF8 "no route".toUTF8)), { c with url := url })
  | .grow _ => (.grow (.written (.ok ())), c)
  | .file _ "config.toml" _ => (.file w.config, c)
  | .file _ "state.json" _ => (.file (w.states.getD c.st .absent), { c with st := c.st + 1 })
  | .file _ "answer" _ =>
    match w.routes.lookup c.url with
    | some r =>
      (.file
          (if r.over then .tooLarge
          else
            match r.body with
            | some b => .bytes b
            | none => .absent),
        c)
    | none => (.file .absent, c)
  | .file _ _ _ => (.file w.snap, c)
  | _ => (.done, c)

def traceS {α : Type} (w : Sw) : Nat → Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

/-- An effect's name (an attempt's file: its path; a put: + its size). -/
def name : FvdepCore.Eff → String
  | .grow (.remove r rel) => "remove " ++ "/".intercalate (r :: rel)
  | .grow (.mkdir r rel) => "mkdir " ++ "/".intercalate (r :: rel)
  | .grow (.put r rel n b) => "putf " ++ "/".intercalate (r :: rel ++ [n]) ++ s!" {b.size}"
  | e => GrowNextT.name e

/-- `start` over SHA-256 + `sha512` (by default the canonical token's digest, `z128`). -/
def plan (sha512 : ByteArray → String := fun _ => z128) : Plan UInt32 :=
  Start.plan GrowRankT.sha sha512

def run (w : Sw) (sha512 : ByteArray → String := fun _ => z128) : List String × Option UInt32 :=
  let (es, r) := traceS w 4000 {} (plan sha512)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Sw) (sha512 : ByteArray → String := fun _ => z128) : List String × Option UInt32 :=
  let (es, r) := run w sha512
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Sw) (e : String) : Nat := ((run w).1.filter (· == e)).length

/-- The state the run replaced, decoded. -/
def written (w : Sw) : Option State :=
  ((traceS w 4000 {} (plan)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def gitP : String := GrowNextT.gitPre

def zeros : String := String.ofList (List.replicate 40 '0')

def refList : String :=
  gitP ++ "for-each-ref --format=%(objectname) %(refname) --end-of-options refs/heads/attempt/1 " ++
    "16777216 60"

def refCreate : String :=
  gitP ++ "update-ref --no-deref --end-of-options refs/heads/attempt/1 " ++ GrowNextT.c40 ++ " " ++
    zeros ++
    " 4096 60"

def arch (u : String) : String := s!"http {u} 268435456 300 {GrowNextT.dir}"

/-- A3's lines for attempt 1 at the cutoff `t` (`r` minutes). -/
def attemptOut (t : String) (r : Nat) : String :=
  "out ATTEMPT 1 npm:fixture-grow@1.2.3\nbase " ++ GrowNextT.c40 ++
    "\nbranch refs/heads/attempt/1 in /g/repo.git\ninputs /g/attempts/1/inputs\n" ++
    s!"drop /g/attempts/1/drop\ncutoff {t} ({r} minutes)\n"

/-- The effects of a complete start over the default world (sizes: the document's, PKG, SRC). -/
def fullRun : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now", GrowNextT.gMain,
    GrowNextT.gList, GrowNextT.gBlob GrowNextT.base1.size, "free /g", "stage", GrowNextT.req regU,
    GrowNextT.ans, arch tgz, GrowNextT.ans, arch codeloadU, GrowNextT.ans,
    "unstage " ++ GrowNextT.dir, "lock /g/.fvdep-grow.lock", "file /g/state.json", "now", "free /g",
    "remove /g/attempts/1", "mkdir /g/attempts/1/inputs", "mkdir /g/attempts/1/drop",
    "mkdir /g/attempts/1/record", s!"putf /g/attempts/1/inputs/registry.json {gdoc.toUTF8.size}",
    "putf /g/attempts/1/inputs/package.tgz 3", "putf /g/attempts/1/inputs/source.tar.gz 3", refList,
    refCreate, "put", "sweep", "unlock /g/.fvdep-grow.lock", attemptOut "2027-01-15T12:00:00Z" 240]

/-- The S4 inputs a complete start records at the commit's reading `t` (the source: `src`). -/
def inputsAt (t : Nat) (src : Input) : List Input :=
  [.stored t gdoc.toUTF8.size "registry.json" (GrowRankT.sha gdoc.toUTF8) regU,
    .stored t 3 "package.tgz" (GrowRankT.sha "PKG".toUTF8) tgz, src]

def srcStored (t : Nat) : Input :=
  .stored t 3 "source.tar.gz" (GrowRankT.sha "SRC".toUTF8) codeloadU

/-- `s` holds `p` somewhere. -/
def has (s p : String) : Bool := (s.splitOn p).length > 1

/-- The repository forms (I3) as document members. -/
def urlFor (repo : FvdepCore.Json.Value) (head : String := head40) : Except String String :=
  Source.urlOf [("gitHead", .str head), ("repository", repo)]

def gives (e : Except String String) (u : String) : Bool :=
  match e with
  | .ok v => v == u
  | .error _ => false

def refuses (e : Except String String) (why : String) : Bool :=
  match e with
  | .ok _ => false
  | .error w => w == why

def cases : List (String × (Unit → Bool)) :=
  [("grow start: A3 — the state, the settings, the clock, G2's base, F1's floor, one staging, " ++
        "the request, the package + the source archive, the staging removed, A2's commit: the " ++
        "lock, the re-read state, the clock, the floor, the attempt's files, its ref, the " ++
        "state, the sweep, the unlock, the lines",
      fun _ => run {} == (fullRun, some 0)),
    ("grow start: A3 + I3 — the new attempt (queue, B2's reservation at the commit's reading), " ++
        "its stored inputs in I's order, next + 1, the queue kept",
      fun _ =>
      match written {} with
      | some st =>
        st.next == 2 && st.queue.length == 1 &&
          match st.attempts with
          | [a] =>
            a.n == 1 && a.reserved == 240 && a.lease == 1800014400 && a.started == 1800000000 &&
              a.queued == some 1 &&
              a.target == "npm:fixture-grow@1.2.3" &&
              a.ended == none &&
              a.inputs == inputsAt 1800000000 (srcStored 1800000000)
          | _ => false
      | none => false),
    ("grow start: E5 — a live open attempt = busy (exit 2), no base read, staging or request",
      fun _ =>
      let w : Sw := { states := [.bytes (GrowQueueT.bytesOf GrowNextT.openSt)] }
      writes w ==
          (["err busy: attempt 1 (npm:a@1.0.0) is live until 2027-01-15T08:05:00Z\n"], some 2) &&
        (run w).1.all fun e => !e.startsWith "git " && e != "stage" && !e.startsWith "http "),
    ("grow start: A3 — next = 2^31 = exhausted before any other effect (no settings read)", fun _ =>
      let w : Sw :=
        {
          states :=
            [.bytes (GrowQueueT.bytesOf { GrowNextT.qst ["npm:a"] with next := 2147483648 })] }
      run w ==
        (["setting", "examine", "file /g/state.json", "err attempt numbers are exhausted\n"],
          some 2)),
    ("grow start: E5 — an empty queue + no snapshot = its line, exit 0, no base read", fun _ =>
      let w : Sw := { states := [qb []] }
      writes w == (["out NOTHING TO DO: no ranking snapshot and an empty queue\n"], some 0) &&
        (run w).1.all fun e => !e.startsWith "git " && e != "stage"),
    ("grow start: E2 — the resolve limit = the skips + its line, the staging removed, no lock",
      fun _ =>
      let w : Sw :=
        { config := .bytes "schema = 1\nresolve_limit = 1\n".toUTF8
          states := [qb ["npm:gone@2.3", "npm:fixture-grow"]]
          routes := (GrowNextT.reg "gone/2.3", GrowNextT.gone) :: routesOf }
      let (out, code) := writes w
      code == some 0 &&
        (match out with
        | [o] => has o "NOTHING TO DO: resolve limit 1 reached"
        | _ => false) &&
        count w "unstage /g/stage/7-0" == 1 &&
        count w "lock /g/.fvdep-grow.lock" == 0 &&
        ((run w).1.filter (·.startsWith "http ")).length == 1),
    ("grow start: I3 — a package whose SHA-512 differs from the registry token = integrity " ++
        "mismatch (exit 2), the staging removed, no source request, no commit",
      fun _ =>
      writes {} (fun _ => "bad") == (["err fetch: " ++ tgz ++ ": integrity mismatch\n"], some 2) &&
        let es := (run {} (fun _ => "bad")).1
        es.contains ("unstage " ++ GrowNextT.dir) && !es.contains (arch codeloadU) &&
          !es.contains "lock /g/.fvdep-grow.lock"),
    ("grow start: I3 — a repository on another host = the source absent (why, no URL, no " ++
        "request); the attempt opens",
      fun _ =>
      let w : Sw := { routes := routesOf (gdoc "\"https://gitlab.com/o/r\"") }
      (writes w).2 == some 0 && !(run w).1.contains (arch codeloadU) &&
        match written w with
        | some st =>
          (st.attempts.map (·.inputs)).getLast? ==
            some
              ([.stored 1800000000 (gdoc "\"https://gitlab.com/o/r\"").toUTF8.size "registry.json"
                  (GrowRankT.sha (gdoc "\"https://gitlab.com/o/r\"").toUTF8) regU,
                .stored 1800000000 3 "package.tgz" (GrowRankT.sha "PKG".toUTF8) tgz,
                .absent Source.formText 1800000000 "source.tar.gz" none])
        | none => false),
    ("grow start: I3 — a source archive answered 302 = absent naming the fetch, the URL kept; " ++
        "the attempt opens",
      fun _ =>
      let w : Sw :=
        {
          routes :=
            [(regU, GrowNextT.ok gdoc), (tgz, GrowNextT.ok "PKG"),
              (codeloadU, { status := "302" })] }
      (writes w).2 == some 0 &&
        match written w with
        | some st =>
          match ((st.attempts.map (·.inputs)).getLast? : Option (List FvdepCore.Grow.Input)) with
          | some [_, _, .absent why 1800000000 "source.tar.gz" (some u)] =>
            u == codeloadU && has why "the source archive could not be fetched"
          | _ => false
        | none => false),
    ("grow start: A3 — the state changed under the commit = the lock released, a second round " ++
        "over fresh reads from the first one's answers (no second registry request); its commit " ++
        "opens the attempt",
      fun _ =>
      let x := qb ["npm:fixture-grow", "npm:other"]
      let w : Sw :=
        { states := [qb, x, x, x], nows := [1800000000, 1800000000, 1800000000, 1800000000] }
      (writes w).1 == [attemptOut "2027-01-15T12:00:00Z" 240] && (writes w).2 == some 0 &&
        count w (GrowNextT.req regU) == 1 &&
        count w (arch tgz) == 2 &&
        count w "lock /g/.fvdep-grow.lock" == 2 &&
        count w "unlock /g/.fvdep-grow.lock" == 2),
    ("grow start: A3 — a second change = busy: the state changed during start (exit 2), no " ++
        "write",
      fun _ =>
      let x := qb ["npm:fixture-grow", "npm:other"]
      let y := qb ["npm:fixture-grow", "npm:other", "npm:third"]
      let w : Sw :=
        { states := [qb, x, x, y], nows := [1800000000, 1800000000, 1800000000, 1800000000] }
      writes w == (["err busy: the state changed during start\n"], some 2) && count w "put" == 0 &&
        count w "unlock /g/.fvdep-grow.lock" == 2),
    ("grow start: A2 — a re-read state found damaged = io (exit 2), never a change", fun _ =>
      let w : Sw := { states := [qb, .tooLarge] }
      writes w ==
          (["err io: the growth state /g/state.json is damaged: state.json is over 16 MiB\n"],
            some 2) &&
        count w "stage" == 1 &&
        count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: G1 — a leftover ref at attempt/1 deleted at its listed value, then created " ++
        "with the expected old value none",
      fun _ =>
      let old := String.ofList (List.replicate 40 'd')
      let w : Sw := { refs := GrowNextT.ran 0 (old ++ " refs/heads/attempt/1\n") }
      let es := (run w).1
      let del :=
        gitP ++ "update-ref --no-deref -d --end-of-options refs/heads/attempt/1 " ++ old ++
          " 4096 60"
      (writes w).2 == some 0 && (es.dropWhile (· != refList)).take 3 == [refList, del, refCreate]),
    ("grow start: G1 — a listed ref of another name (below attempt/1) is no leftover: no " ++
        "delete, the create runs",
      fun _ =>
      let old := String.ofList (List.replicate 40 'd')
      let w : Sw := { refs := GrowNextT.ran 0 (old ++ " refs/heads/attempt/1/x\n") }
      let es := (run w).1
      (writes w).2 == some 0 && (es.dropWhile (· != refList)).take 2 == [refList, refCreate]),
    ("grow start: A2 — a failed removal of the leftover attempts/1 = io naming it (exit 2): no " ++
        "directory, file, ref or state written",
      fun _ =>
      let w : Sw := { removal := .error "busy" }
      writes w == (["err io: /g/attempts/1 could not be removed: busy\n"], some 2) &&
        count w "mkdir /g/attempts/1/inputs" == 0 &&
        count w refList == 0 &&
        count w "put" == 0 &&
        count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: A2 — a failed file write = io naming it (exit 2): no later file, ref or state",
      fun _ =>
      let w : Sw := { files := .error "full" }
      writes w ==
          (["err io: /g/attempts/1/inputs/registry.json could not be written: full\n"], some 2) &&
        count w "putf /g/attempts/1/inputs/package.tgz 3" == 0 &&
        count w refList == 0 &&
        count w "put" == 0 &&
        count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: A2 + B2 — the reservation is the commit's (B2 at its reading)", fun _ =>
      let w : Sw := { nows := [1800057500, 1800057540] }
      (writes w).1 == [attemptOut "2027-01-16T00:00:00Z" 1] &&
        match written w with
        | some st =>
          match st.attempts with
          | [a] => a.started == 1800057540 && a.reserved == 1 && a.lease == 1800057600
          | _ => false
        | none => false),
    ("grow start: A2 — B2 refusing at the commit's reading names the commit (exit 2)", fun _ =>
      let w : Sw := { nows := [1800057500, 1800057570] }
      writes w ==
        (["err start stopped at its commit: the UTC day ends in under a minute\n"], some 2)),
    ("grow start: A3 — a live open attempt at the commit's reading (the clock read below its " ++
        "lease after E5's takeover) = busy naming it (exit 2), nothing written",
      fun _ =>
      let ob := GrowQueueT.bytesOf GrowNextT.openSt
      let w : Sw :=
        { states := [.bytes ob, .bytes ob]
          nows := [1800000400, 1800000200]
          routes :=
            [(GrowNextT.reg "a/1.0.0", GrowNextT.ok (GrowNextT.doc "a" "1.0.0")),
              (GrowNextT.tgz "a" "1.0.0", GrowNextT.ok "PKG")] }
      writes w ==
          (["err busy: attempt 1 (npm:a@1.0.0) is live until 2027-01-15T08:05:00Z\n"], some 2) &&
        count w "put" == 0 &&
        count w "remove /g/attempts/2" == 0 &&
        count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: A3 + I3 — the archives' origin check refuses a tarball off the registry " ++
        "(no request)",
      fun _ =>
      let d : Registry.Doc := ⟨"x".toUTF8, "https://evil.example/x.tgz", "sha512:" ++ z128, []⟩
      let (es, r) :=
        traceS {} 100 {}
          (Start.archives GrowRankT.sha (fun _ => z128) "/d"
            { eco := .npm, pkg := "x", ver := none } d)
      es.isEmpty &&
        match r with
        | some (.error o) =>
          o == refusal [Rank.fetchLine "https://evil.example/x.tgz" (Start.originText .npm)]
        | _ => false),
    ("grow start: I3 — the repository forms → codeload at gitHead", fun _ =>
      gives (urlFor (.str "github:o/r")) codeloadU && gives (urlFor (.str "o/r")) codeloadU &&
        gives (urlFor (.str "https://github.com/o/r")) codeloadU &&
        gives (urlFor (.str "https://github.com/o/r.git")) codeloadU &&
        gives (urlFor (.str "git+https://github.com/o/r.git")) codeloadU &&
        gives (urlFor (.str "git://github.com/o/r.git")) codeloadU &&
        gives (urlFor (.obj [("url", .str "https://github.com/o/r")])) codeloadU),
    ("grow start: I3 — a final .git stays in <r> in the github: + <o>/<r> forms (the URL " ++
        "forms alone drop it)",
      fun _ =>
      let u := "https://codeload.github.com/o/r.git/tar.gz/" ++ head40
      gives (urlFor (.str "github:o/r.git")) u && gives (urlFor (.str "o/r.git")) u),
    ("grow start: I3 — no gitHead, a gitHead not 40 hex digits, no repository, another host, a " ++
        "dot-led owner, a URL past 2048 bytes = absent naming why",
      fun _ =>
      refuses (Source.urlOf [("repository", .str "o/r")]) Source.noHeadText &&
        refuses (urlFor (.str "o/r") (String.ofList (List.replicate 39 'a'))) Source.badHeadText &&
        refuses (Source.urlOf [("gitHead", .str head40)]) Source.noRepoText &&
        refuses (urlFor (.str "https://gitlab.com/o/r")) Source.formText &&
        refuses (urlFor (.str ".o/r")) Source.formText &&
        refuses (urlFor (.str (String.ofList (List.replicate 2100 'o') ++ "/r"))) Source.longText),
    ("grow start: A3 — the premise = the same read (absent again, or equal bytes)", fun _ =>
      sameObs .absent .absent && sameObs (.bytes "a".toUTF8) (.bytes "a".toUTF8) &&
        !sameObs (.bytes "a".toUTF8) (.bytes "b".toUTF8) &&
        !sameObs .absent (.bytes "a".toUTF8) &&
        !sameObs (.bytes "a".toUTF8) .absent &&
        !sameObs .tooLarge .tooLarge)]

end GrowStartT
