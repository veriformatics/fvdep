import Tests.Doc
import Tests.GrowRankT

namespace GrowNextT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next

/-- main's commit (40 lowercase hex), its first 12 characters, index.json's blob name. -/
def c40 : String := String.ofList (List.replicate 40 'c')

def c12 : String := String.ofList (List.replicate 12 'c')

def oid : String := String.ofList (List.replicate 40 'b')

/-- An index's canonical bytes (empty when the encoder refuses it: no case then passes). -/
def idxBytes (i : FvdepCore.Index.IndexFile) : ByteArray :=
  match FvdepCore.Index.encodeIndex i with
  | .ok b => b
  | .error _ => .empty

/-- The base index: schema 1, no entry. -/
def base1 : ByteArray := idxBytes ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩

/-- A schema-2 base index whose one removed record = profile npm:exists@1.2.3, named by its
notice (V9). -/
def base2 : ByteArray :=
  idxBytes
    ⟨FvdepCore.Index.Command.toolchain, [],
      [⟨.profile "npm:exists@1.2.3", Doc.ver, "withdrawn", none⟩],
      [⟨.profile "npm:exists@1.2.3", Doc.ver, Doc.d64 '1', Doc.cm,
          FvdepCore.Index.Command.toolchain⟩],
      some []⟩

/-- A git run that exited code, printing out (stdout) + err. -/
def ran (code : Nat) (out : String := "") (err : String := "") : Grow.GitObs :=
  .ran (some code) false out.toUTF8 false err.toUTF8

/-- ls-tree -l -z's record: its size column (right-aligned in 7), mode, kind + path. -/
def lsRec (size : String) (mode : String := "100644") (kind : String := "blob")
    (path : String := "index.json") : String :=
  mode ++ " " ++ kind ++ " " ++ oid ++ " " ++
    String.ofList (List.replicate (7 - size.length) ' ') ++
    size ++
    "\t" ++
    path ++
    String.singleton (Char.ofNat 0)

/-- A next run's scripted world: the root's kind, the files, the clock, the three git reads, the
staging, the registry's answers by URL. -/
structure Net where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  state : FvdepCore.Project.FileObs := .absent
  snap : FvdepCore.Project.FileObs := .absent
  now : Nat := 1800000000
  main : Grow.GitObs := ran 0 (c40 ++ "\n")
  list : Grow.GitObs := ran 0 (lsRec (toString base1.size))
  blob : Grow.GitObs := .ran (some 0) false base1 false .empty
  staged : Except String String := .ok "7-0"
  routes : List (String × GrowRankT.Rt) := []

def answer (n : Net) (u : String) : FvdepCore.Eff → FvdepCore.Response × String
  | .grow .setting => (.grow (.setting (some "/g")), u)
  | .grow (.examine _) => (.grow (.examine n.root), u)
  | .grow .now => (.grow (.now n.now), u)
  | .grow (.git _ args _ _) =>
    let o :=
      match args.drop 3 with
      | "rev-parse" :: _ => n.main
      | "ls-tree" :: _ => n.list
      | _ => n.blob
    (.grow (.git o), u)
  | .grow (.stage _) => (.grow (.staged n.staged), u)
  | .grow (.unstage _) => (.grow (.written (.ok ())), u)
  | .grow (.http url _ _ _) =>
    match n.routes.lookup url with
    | some r => (.grow (.http (.ran r.exit r.killed r.status.toUTF8 r.err.toUTF8)), url)
    | none => (.grow (.http (.ran (some 97) false "000".toUTF8 "no route".toUTF8)), url)
  | .file _ "config.toml" _ => (.file n.config, u)
  | .file _ "state.json" _ => (.file n.state, u)
  | .file _ "answer" _ =>
    match n.routes.lookup u with
    | some r =>
      (.file
          (if r.over then .tooLarge
          else
            match r.body with
            | some b => .bytes b
            | none => .absent),
        u)
    | none => (.file .absent, u)
  | .file _ _ _ => (.file n.snap, u)
  | _ => (.done, u)

def traceS {α : Type} (n : Net) : Nat → String → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, u, .step e c =>
    let (r, u') := answer n u e
    let (es, v) := traceS n k u' (c r)
    (e :: es, v)

/-- An effect's name (a git read: its repository, argv, cap + time). -/
def name : FvdepCore.Eff → String
  | .grow (.git r args c s) => "git " ++ r ++ " " ++ " ".intercalate args ++ s!" {c} {s}"
  | e => GrowRankT.name e

def run (n : Net) : List String × Option UInt32 :=
  let (es, r) := traceS n 4000 "" (Next.plan GrowRankT.sha)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (n : Net) : List String × Option UInt32 :=
  let (es, r) := run n
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run read no base, staged nothing + asked the registry nothing. -/
def baseFree (n : Net) : Bool :=
  (run n).1.all fun e => !e.startsWith "git " && e != "stage" && !e.startsWith "http "

def gitPre : String := "git /g/repo.git -c core.hooksPath=/dev/null --git-dir=/g/repo.git "

def gMain : String :=
  gitPre ++ "rev-parse --verify --quiet --end-of-options refs/heads/main^{commit} 64 60"

def gList : String := gitPre ++ "ls-tree -l -z " ++ c40 ++ " -- index.json 4096 60"

def gBlob (size : Nat) : String := gitPre ++ "cat-file blob " ++ oid ++ s!" {size} 60"

def reg (path : String) : String := "https://registry.npmjs.org/" ++ path

def dir : String := "/g/stage/7-0"

def req (url : String) : String := s!"http {url} 16777216 60 {dir}"

def ans : String := "file /g/stage/7-0/answer"

/-- A canonical sha512 token over 64 zero bytes (86 A + two =), built from parts. -/
def sri : String := "sha512-" ++ String.ofList (List.replicate 86 'A') ++ "=="

def tgz (pkg ver : String) : String := reg (pkg ++ "/-/" ++ pkg ++ "-" ++ ver ++ ".tgz")

/-- A registry document: dist (integrity, tarball), the extra members, name, version. -/
def doc (pkg ver : String) (tarball : String := tgz pkg ver) (integrity : String := sri)
    (extra : String := "") : String :=
  "{\"dist\":{\"integrity\":\"" ++ integrity ++ "\",\"tarball\":\"" ++ tarball ++ "\"}" ++ extra ++
    ",\"name\":\"" ++
    pkg ++
    "\",\"version\":\"" ++
    ver ++
    "\"}"

/-- A state over a queue of these targets (ids 1, 2, …, added at 1). -/
def qst (targets : List String) (ranking : Option String := none) : State :=
  ⟨[], 1, targets.length + 1,
    (List.range targets.length).zipWith (fun k t => ⟨1, k + 1, t⟩) targets, ranking⟩

/-- A world over a queue + the registry's answers (+ settings after schema = 1). -/
def world (targets : List String) (routes : List (String × GrowRankT.Rt)) (cfg : String := "")
    (ranking : Option String := none) : Net :=
  { config := if cfg.isEmpty then .absent else .bytes ("schema = 1\n" ++ cfg).toUTF8
    state := .bytes (GrowQueueT.bytesOf (qst targets ranking))
    routes := routes }

def ok (body : String) : GrowRankT.Rt := GrowRankT.ok body

def gone : GrowRankT.Rt := { status := "404" }

/-- The ranking snapshot (fixture-grow) + its digest. -/
def snapB : ByteArray :=
  match
    encodeSnapshot
      ⟨[⟨5, "fixture-grow"⟩], 1700000000, "2026-07-13", "2026-07-07",
        "ecosyste.ms npmjs.org package_names downloads 200"⟩ with
  | .ok b => b
  | .error _ => .empty

def snapD : String := GrowRankT.sha snapB

/-- An open attempt 1 for npm:a@1.0.0 from the queue (entry 1 kept), started 5 minutes before
1800000000, reserved 10 minutes: its lease 1800000300. -/
def openSt : State :=
  match FvdepCore.Ids.Commit.parse c40 with
  | none => State.empty
  | some cm =>
    ⟨[⟨cm, none, [], [], 1800000300, 1, some 1, none, 10, .queue, 1799999700, [], "npm:a@1.0.0"⟩],
      2, 2, [⟨1799999000, 1, "npm:a@1.0.0"⟩], none⟩

def m0 : Grow.GitObs := ran 0 (c40 ++ "\n")

def l0 : Grow.GitObs := ran 0 (lsRec (toString base1.size))

/-- A queue of npm:a whose base read answers m (rev-parse), l (ls-tree), b (cat-file): the stderr
line, exit 2, no staging + no request. -/
def baseFails (line : String) (m : Grow.GitObs := m0) (l : Grow.GitObs := l0)
    (b : Grow.GitObs := .ran (some 0) false base1 false .empty) : Bool :=
  let n : Net :=
    { world ["npm:a"] [(reg "a/latest",
            ok (doc "a" "1.0.0"))] with
      main := m
      list := l
      blob := b }
  writes n == (["err " ++ line ++ "\n"], some 2) &&
    (run n).1.all fun e => e != "stage" && !e.startsWith "http "

def rd (why : String) : String := "io: the growth repository /g/repo.git could not be read: " ++ why

def ix (why : String) : String := "io: the growth repository's main " ++ c12 ++ " " ++ why

/-- npm:fixture-grow (or target) answered body at path: skipped unsupported (cause), one request,
exit 0. -/
def skipsAs (body cause : String) (target : String := "npm:fixture-grow")
    (path : String := "fixture-grow/latest") : Bool :=
  let n := world [target] [(reg path, ok body)]
  writes n ==
      (["out skip " ++ target ++ ": unsupported: " ++ cause ++
            "\nNOTHING TO DO: no eligible candidate (1 queued, 0 ranked)\n"],
        some 0) &&
    ((run n).1.filter (·.startsWith "http ")) == [req (reg path)]

/-- npm:fixture-grow answered body: picked at 1.2.3. -/
def picks (body : String) : Bool :=
  writes (world ["npm:fixture-grow"] [(reg "fixture-grow/latest", ok body)]) ==
    (["out NEXT npm:fixture-grow@1.2.3 (queue, 240 minutes until 2027-01-15T12:00:00Z)\n"], some 0)

def jsonCause : String := "the registry document is outside fvdep's JSON profile"

def tokenCause : String := "dist.integrity is not one canonical sha512 token"

/-- A member nesting k arrays. -/
def nest (k : Nat) : String :=
  ",\"x\":" ++ String.ofList (List.replicate k '[') ++ String.ofList (List.replicate k ']')

def aChars (k : Nat) : String := String.ofList (List.replicate k 'A')

/-- An ended attempt 1 (abandoned; its lease 1799990600 long passed) + an open attempt 2 for
npm:a@1.0.0 from queue entry 3 (its lease 1800000300); the queue npm:gone@2.3, npm:a@1.0.0. -/
def mixedSt : State :=
  match FvdepCore.Ids.Commit.parse c40 with
  | none => State.empty
  | some cm =>
    ⟨[⟨cm, some ⟨none, 1799990100, 5, some "gave up", .abandoned, none⟩, [], [], 1799990600, 1,
          some 1, none, 10, .queue, 1799990000, [], "npm:old@1.0.0"⟩,
        ⟨cm, none, [], [], 1800000300, 2, some 3, none, 10, .queue, 1799999700, [], "npm:a@1.0.0"⟩],
      3, 4, [⟨1799999000, 2, "npm:gone@2.3"⟩, ⟨1799999000, 3, "npm:a@1.0.0"⟩], none⟩

/-- The caps of the run's reads of a staged answer. -/
def answerCaps (n : Net) : List Nat :=
  (traceS n 4000 "" (Next.plan GrowRankT.sha)).1.filterMap fun
    | .file d m c => if d == dir && m == "answer" then some c else none
    | _ => none

def cases : List (String × (Unit → Bool)) :=
  [("grow next: C3 + E5 + G2 + I5 — state, settings, snapshot, clock, main's index.json by " ++
        "three git reads, one staging, a 404 skipped, a pick; the staging removed; the lines",
      fun _ =>
      let n :=
        world ["npm:gone@2.3", "npm:fixture-grow#strict"]
          [(reg "gone/2.3", gone), (reg "fixture-grow/latest", ok (doc "fixture-grow" "1.2.3"))]
          "attempt_minutes = 10\n" (some snapD)
      run { n with snap := .bytes snapB } ==
        (["setting", "examine", "file /g/state.json", "file /g/config.toml",
            "file /g/rankings/" ++ snapD ++ ".json", "now", gMain, gList, gBlob base1.size, "stage",
            req (reg "gone/2.3"), ans, req (reg "fixture-grow/latest"), ans, "unstage " ++ dir,
            "out skip npm:gone@2.3: unavailable: no such version\n" ++
              "NEXT npm:fixture-grow@1.2.3#strict (queue, 10 minutes until " ++
              "2027-01-15T08:10:00Z)\n"],
          some 0)),
    ("grow next: S1 + S4 + S5 + S6 — no setting = the production root; the state, settings + " ++
        "snapshot read within their caps; settings past theirs = io, exit 2",
      fun _ =>
      let n : Net :=
        { world ["npm:q"] [(reg "q/latest", gone)] "" (some snapD) with snap := .bytes snapB }
      let reads :=
        (traceS n 4000 "" (Next.plan GrowRankT.sha)).1.filterMap fun
          | .file d m c => if d == dir then none else some (d, m, c)
          | _ => none
      reads ==
          [("/g", "state.json", 16777216), ("/g", "config.toml", 65536),
            ("/g/rankings", snapD ++ ".json", 16777216)] &&
        (match Next.plan GrowRankT.sha with
        | .step (.grow .setting) c =>
          match c (.grow (.setting none)) with
          | .step (.grow (.examine r)) _ => r == "/srv/data/fvdep/growth"
          | _ => false
        | _ => false) &&
        writes { n with config := .tooLarge } ==
          (["err io: /g/config.toml is over 64 KiB\n"], some 2)),
    ("grow next: E2 — the snapshot after the queue (a schema-1 index); the default reservation",
      fun _ =>
      let n :=
        world ["npm:q"]
          [(reg "q/latest", gone), (reg "fixture-grow/latest", ok (doc "fixture-grow" "1.2.3"))] ""
          (some snapD)
      writes { n with snap := .bytes snapB } ==
        (["out skip npm:q: unavailable: no such version\n" ++
              "NEXT npm:fixture-grow@1.2.3 (ranking, 240 minutes until 2027-01-15T12:00:00Z)\n"],
          some 0)),
    ("grow next: C3 — a fault after a skip: its fetch line on stderr alone (stdout empty), " ++
        "exit 2; the staging removed first",
      fun _ =>
      let n :=
        world ["npm:gone@2.3", "npm:fixture-grow"]
          [(reg "gone/2.3", gone), (reg "fixture-grow/latest", { status := "503" })]
      writes n ==
          (["err fetch: https://registry.npmjs.org/fixture-grow/latest: HTTP 503\n"], some 2) &&
        (run n).1.contains ("unstage " ++ dir)),
    ("grow next: E2 — the resolve limit per command: one request for a package + version, its " ++
        "answer reused; 2 candidates walked",
      fun _ =>
      let n := world ["npm:x", "npm:x#v", "npm:y"] [(reg "x/latest", gone)] "resolve_limit = 1\n"
      writes n ==
          (["out skip npm:x: unavailable: no such version\nskip npm:x#v: unavailable: no such " ++
                "version\nNOTHING TO DO: resolve limit 1 reached (2 candidates walked)\n"],
            some 0) &&
        ((run n).1.filter (·.startsWith "http ")) == [req (reg "x/latest")]),
    ("grow next: G2 + E4 — the base read reaches the walk: a key a schema-2 index lists (a " ++
        "removed profile record) = skipped",
      fun _ =>
      let n := world ["npm:exists"] [(reg "exists/latest", ok (doc "exists" "1.2.3"))]
      let m : Net :=
        { n with
          list := ran 0 (lsRec (toString base2.size))
          blob := .ran (some 0) false base2 false .empty }
      decide (0 < base2.size) &&
        writes m ==
          (["out skip npm:exists: listed: the library lists npm:exists@1.2.3\n" ++
                "NOTHING TO DO: no eligible candidate (1 queued, 0 ranked)\n"],
            some 0)),
    ("grow next: S1 — an absent root: the empty state + every default, nothing created, no read",
      fun _ =>
      run { root := .absent } ==
        (["setting", "examine", "now",
            "out NOTHING TO DO: no ranking snapshot and an empty queue\n"],
          some 0)),
    ("grow next: S1 — a root that is no directory = io, exit 2", fun _ =>
      writes { root := .other } == (["err io: /g is not a directory\n"], some 2)),
    ("grow next: E5 — an empty queue + no snapshot: decided before any base read", fun _ =>
      run {} ==
        (["setting", "examine", "file /g/state.json", "file /g/config.toml", "now",
            "out NOTHING TO DO: no ranking snapshot and an empty queue\n"],
          some 0)),
    ("grow next: E5 — a live attempt: decided before any base read or request", fun _ =>
      let n : Net := { state := .bytes (GrowQueueT.bytesOf openSt) }
      writes n ==
          (["out NOTHING TO DO: attempt 1 (npm:a@1.0.0) is live until 2027-01-15T08:05:00Z\n"],
            some 0) &&
        baseFree n),
    ("grow next: B2 — the UTC day ends in under a minute: decided before any base read", fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf (qst ["npm:a"]))
          now := 1800057570 }
      writes n == (["out NOTHING TO DO: the UTC day ends in under a minute\n"], some 0) &&
        baseFree n),
    ("grow next: A1 + C3 — an open attempt past its lease: its line first, then the walk (read " ++
        "as superseded: its key picked again)",
      fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf openSt)
          now := 1800000300
          routes := [(reg "a/1.0.0", ok (doc "a" "1.0.0"))] }
      writes n ==
        (["out attempt 1 (npm:a@1.0.0) passed its cutoff at 2027-01-15T08:05:00Z: the next " ++
              "committing start records it superseded\n" ++
              "NEXT npm:a@1.0.0 (queue, 240 minutes until 2027-01-15T12:05:00Z)\n"],
          some 0)),
    ("grow next: C3 + A1 — an exit-0 report = the expired open attempt's line, the skips, the " ++
        "result; an ended attempt past its lease prints no line",
      fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf mixedSt)
          now := 1800000300
          routes := [(reg "gone/2.3", gone), (reg "a/1.0.0", ok (doc "a" "1.0.0"))] }
      writes n ==
        (["out attempt 2 (npm:a@1.0.0) passed its cutoff at 2027-01-15T08:05:00Z: the next " ++
              "committing start records it superseded\n" ++
              "skip npm:gone@2.3: unavailable: no such version\n" ++
              "NEXT npm:a@1.0.0 (queue, 240 minutes until 2027-01-15T12:05:00Z)\n"],
          some 0)),
    ("grow next: C3 — an expired attempt + a fault = the fetch line alone (stdout empty, exit 2)",
      fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf openSt)
          now := 1800000300
          routes := [(reg "a/1.0.0", { status := "503" })] }
      writes n == (["err fetch: https://registry.npmjs.org/a/1.0.0: HTTP 503\n"], some 2)),
    ("grow next: B6 — a clock before the state's latest time = io before any base read; equal " ++
        "passes; past 9999-12-31T23:59:59Z = io",
      fun _ =>
      let st : State := ⟨[], 1, 2, [⟨1800000005, 1, "npm:a"⟩], none⟩
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf st)
          routes := [(reg "a/latest", gone)] }
      writes n ==
          (["err io: the clock reads 1800000000, before the state's latest time 1800000005\n"],
            some 2) &&
        baseFree n &&
        (writes { n with now := 1800000005 }).2 == some 0 &&
        writes { now := 253402300800 } ==
          (["err io: the clock reads 253402300800, past 9999-12-31T23:59:59Z\n"], some 2)),
    ("grow next: S6 — the named snapshot absent, a link, misnamed = io naming its path, before " ++
        "any base read",
      fun _ =>
      let p := "/g/rankings/" ++ snapD ++ ".json"
      let n : Net := { state := .bytes (GrowQueueT.bytesOf (qst [] (some snapD))) }
      writes n == (["err io: the ranking snapshot " ++ p ++ " does not exist\n"], some 2) &&
        writes { n with snap := .nonregular .link } ==
          (["err io: the ranking snapshot " ++ p ++ " is a link\n"], some 2) &&
        writes { n with snap := .bytes base1 } ==
          (["err io: the ranking snapshot " ++ p ++ " is not named by its SHA-256\n"], some 2) &&
        baseFree n),
    ("grow next: S4 + S5 — a damaged state.json = io before the settings; a refused " ++
        "config.toml = its config line",
      fun _ =>
      run { state := .tooLarge } ==
          (["setting", "examine", "file /g/state.json",
              "err io: the growth state /g/state.json is damaged: state.json is over 16 MiB\n"],
            some 2) &&
        writes { config := .bytes "schema = 2\n".toUTF8 } ==
          (["err config: /g/config.toml: schema: must be 1\n"], some 2)),
    ("grow next: G2 — no main (rev-parse exit 1, nothing printed) = its line, no prefix", fun _ =>
      baseFails "the growth repository has no main: push main first" (ran 1)),
    ("grow next: G2 — rev-parse's failures: no repository, could not start, its deadline, its " ++
        "output bound, a signal, an exit without stderr, no commit line",
      fun _ =>
      baseFails (rd "fatal: not a git repository: '/g/repo.git'")
          (ran 128 "" "fatal: not a git repository: '/g/repo.git'\n") &&
        baseFails (rd "git could not start: ENOENT") (.unstarted "git could not start: ENOENT") &&
        baseFails (rd "git passed its deadline") (.ran none true .empty false .empty) &&
        baseFails (rd "git printed more than its output bound")
          (.ran none false .empty true .empty) &&
        baseFails (rd "git died by a signal") (.ran none false .empty false .empty) &&
        baseFails (rd "git exited with 2") (ran 2) &&
        baseFails (rd "git exited with 1") (ran 1 "x") &&
        baseFails (rd "git printed no commit") (ran 0 "zz\n") &&
        baseFails (rd "git printed no commit")
          (ran 0 (String.ofList (List.replicate 40 'C') ++ "\n"))),
    ("grow next: G2 — rev-parse exit 1 with stderr = its reason (no main = nothing printed on " ++
        "either stream); a commit line of 39 or 41 hex = no commit",
      fun _ =>
      baseFails (rd "fatal: planted") (ran 1 "" "fatal: planted\n") &&
        [39, 41].all fun k =>
          baseFails (rd "git printed no commit")
            (ran 0 (String.ofList (List.replicate k 'c') ++ "\n"))),
    ("grow next: G2 — main's index.json: absent, a link, a tree, a submodule, mode 100755, over " ++
        "1 MiB, a listing outside ls-tree's format",
      fun _ =>
      baseFails (ix "holds no index.json") m0 (ran 0) &&
        baseFails (ix "holds index.json as a link") m0 (ran 0 (lsRec "12" "120000")) &&
        baseFails (ix "holds index.json as a tree") m0 (ran 0 (lsRec "-" "040000" "tree")) &&
        baseFails (ix "holds index.json as a submodule") m0 (ran 0 (lsRec "-" "160000" "commit")) &&
        baseFails (ix "holds index.json as an entry of mode 100755") m0
          (ran 0 (lsRec "12" "100755")) &&
        baseFails (ix "holds an index.json over 1 MiB") m0 (ran 0 (lsRec "1048577")) &&
        baseFails (ix "printed a tree listing outside git's ls-tree format") m0 (ran 0 "junk")),
    ("grow next: G2 — main's listing: another path, index.json twice; a blob record without a " ++
        "size (ls-tree's reader gives none: the entry rule alone)",
      fun _ =>
      baseFails (ix "lists other.json for index.json") m0
          (ran 0 (lsRec "12" (path := "other.json"))) &&
        baseFails (ix "lists index.json more than once") m0 (ran 0 (lsRec "12" ++ lsRec "12")) &&
        match Base.indexEntry "main" c40 [⟨Library.modeFile, .blob, [], none, "index.json"⟩] with
        | .error e => e == ix "lists index.json without a size"
        | .ok _ => false),
    ("grow next: G2 — a listing of exactly 1 MiB passes (cat-file asked for that size); a blob " ++
        "other than its listing; cat-file's failure; bytes outside schemas 1 + 2",
      fun _ =>
      let n : Net := { world ["npm:a"] [] with list := ran 0 (lsRec "1048576") }
      let bad := "fatal: git cat-file " ++ oid ++ ": bad file"
      let n2 : Net :=
        { world ["npm:a"] [] with
          list := ran 0 (lsRec "3")
          blob := ran 0 "{}\n" }
      (run n).1.contains (gBlob 1048576) &&
        baseFails (ix "holds an index.json other than its listing") m0 (ran 0 (lsRec "1048576")) &&
        baseFails (rd bad) m0 l0 (ran 128 "" (bad ++ "\n")) &&
        (match writes n2 with
        | ([e], some 2) =>
          e.startsWith ("err " ++ ix "holds an index.json outside schemas 1 and 2: ")
        | _ => false)),
    ("grow next: A2 + F3 — the staging refused = io after the base read; an answer that is no " ++
        "plain name = internal",
      fun _ =>
      let n := world ["npm:a"] [(reg "a/latest", ok (doc "a" "1.0.0"))]
      writes { n with staged := .error "EACCES" } ==
          (["err io: a staging directory in /g/stage could not be created: EACCES\n"], some 2) &&
        ["", ".", "..", "a/b", "../x"].all fun u =>
          writes { n with staged := .ok u } ==
            (["err internal: the staging answered outside its kind\n"], some 2)),
    ("grow next: I2 — the document's shape: not an object, no name, another name, no version, " ++
        "no dist object",
      fun _ =>
      skipsAs "[]" "the registry document is not a JSON object" &&
        skipsAs "{\"version\":\"1.2.3\"}" "the registry document has no name" &&
        skipsAs (doc "other" "1.2.3") "the registry document names another package" &&
        skipsAs "{\"name\":\"fixture-grow\"}" "the registry document has no version" &&
        skipsAs "{\"name\":\"fixture-grow\",\"version\":\"1.2.3\"}"
          "the registry document has no dist object" &&
        skipsAs "{\"dist\":[],\"name\":\"fixture-grow\",\"version\":\"1.2.3\"}"
          "the registry document has no dist object"),
    ("grow next: I1 + I2 — the version: outside I1's class; a pinned version answered another; " ++
        "a key past the profile id's 256 bytes",
      fun _ =>
      let long := String.ofList (List.replicate 250 '7')
      skipsAs (doc "fixture-grow" ".not-a-version")
          "the registry document's version is not an npm version" &&
        skipsAs (doc "fixture-grow" "7.0.0") "the registry names version 7.0.0"
          "npm:fixture-grow@1.2.3" "fixture-grow/1.2.3" &&
        skipsAs (doc "fixture-grow" long)
          ("npm:fixture-grow@" ++ long ++ " is not a valid profile id")),
    ("grow next: I2 — dist.tarball: absent, another host, http, a host that only begins alike",
      fun _ =>
      skipsAs
          ("{\"dist\":{\"integrity\":\"" ++ sri ++ "\"},\"name\":\"fixture-grow\"," ++
            "\"version\":\"1.2.3\"}")
          "the registry document has no dist.tarball" &&
        ["https://evil.example/f.tgz", "http://registry.npmjs.org/f.tgz",
              "https://registry.npmjs.org.evil/f.tgz"].all
          fun t =>
          skipsAs (doc "fixture-grow" "1.2.3" t)
            "dist.tarball is not under https://registry.npmjs.org/"),
    ("grow next: I2 — dist.integrity: absent, two tokens, no padding, non-canonical bits, one " ++
        "byte, another algorithm; the canonical token picks",
      fun _ =>
      let tok (i : String) : String := doc "fixture-grow" "1.2.3" (integrity := i)
      skipsAs
          ("{\"dist\":{\"tarball\":\"" ++ tgz "fixture-grow" "1.2.3" ++ "\"}," ++
            "\"name\":\"fixture-grow\",\"version\":\"1.2.3\"}")
          "the registry document has no dist.integrity" &&
        skipsAs (tok (sri ++ " " ++ sri)) tokenCause &&
        skipsAs (tok ("sha512-" ++ aChars 86)) tokenCause &&
        skipsAs (tok ("sha512-" ++ aChars 85 ++ "B==")) tokenCause &&
        skipsAs (tok ("sha512-" ++ aChars 2 ++ "==")) tokenCause &&
        skipsAs (tok ("sha256-" ++ aChars 43 ++ "=")) tokenCause &&
        picks (doc "fixture-grow" "1.2.3")),
    ("grow next: I2 — outside J's profile: a repeated member, a fraction, an exponent, 2^53, 32 " ++
        "arrays inside the object; 2^53 − 1, 31 arrays + a string past 64 KiB pass",
      fun _ =>
      skipsAs
          ("{\"name\":\"fixture-grow\"," ++
            String.ofList ((doc "fixture-grow" "1.2.3").toList.drop 1))
          jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := ",\"x\":1.5")) jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := ",\"x\":1e3")) jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := ",\"x\":9007199254740992")) jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := nest 32)) jsonCause &&
        picks (doc "fixture-grow" "1.2.3" (extra := ",\"x\":9007199254740991")) &&
        picks (doc "fixture-grow" "1.2.3" (extra := nest 31)) &&
        picks
          (doc "fixture-grow" "1.2.3" (extra :=
            ",\"readme\":\"" ++ String.ofList (List.replicate 65537 'x') ++ "\""))),
    ("grow next: I1 + I5 — crates.io's index file by name length + PyPI's document URLs", fun _ =>
      let at_ (n : String) : String := Registry.url ⟨.crates, n, some "1.0.0"⟩
      ["a", "io", "log", "Either"].map at_ ==
          ["1/a", "2/io", "3/l/log", "ei/th/either"].map ("https://index.crates.io/" ++ ·) &&
        Registry.url ⟨.pypi, "pyjwt", some "2.15.1"⟩ == "https://pypi.org/pypi/pyjwt/2.15.1/json" &&
        Registry.url ⟨.pypi, "pyjwt", none⟩ == "https://pypi.org/pypi/pyjwt/json"),
    ("grow next: I2 + I5 — crates.io's index: the pinned release; the latest = the greatest " ++
        "that is " ++
        "neither yanked nor a pre-release; a yanked, an absent + a malformed one",
      fun _ =>
      let hex (c : Char) : String := String.ofList (List.replicate 64 c)
      let rel (v : String) (c : Char) (y : String := "false") (n : String := "either") : String :=
        "{\"cksum\":\"" ++ hex c ++ "\",\"name\":\"" ++ n ++ "\",\"vers\":\"" ++ v ++
          "\",\"yanked\":" ++
          y ++
          "}\n"
      let file :=
        rel "1.9.0" 'a' ++ rel "1.10.0" 'b' ++ rel "2.0.0-rc.1" 'c' ++ rel "1.11.0" 'd' "true" ++
          rel "1.2.0+x" 'e'
      let ask (v : Option String) (f : String) : String :=
        match Registry.answerOf ⟨.crates, "either", v⟩ 200 f.toUTF8 with
        | .found w d => s!"{w} {d.tarball} {d.digest}"
        | .unsupported c => c
        | .unavailable => "unavailable"
        | .fault c => "fault " ++ c
      let url (f : String) : String :=
        "https://static.crates.io/crates/either/either-" ++ f ++ ".crate"
      ask none file == "1.10.0 " ++ url "1.10.0" ++ " sha256:" ++ hex 'b' &&
        ask (some "1.9.0") file == "1.9.0 " ++ url "1.9.0" ++ " sha256:" ++ hex 'a' &&
        ask (some "1.2.0+x") file == "1.2.0+x " ++ url "1.2.0%2Bx" ++ " sha256:" ++ hex 'e' &&
        ask (some "1.11.0") file == "the registry yanked version 1.11.0" &&
        ask (some "9.9.9") file == "unavailable" &&
        ask none (rel "1.0.0" 'a' "true" ++ rel "1.0.0-a" 'b') ==
          "the registry lists no release that is neither yanked nor a pre-release" &&
        ask none (rel "1.0.0" 'a' "false" "Either") ==
          "the registry document names another " ++ "package" &&
        ask none (rel "1.0.0" 'a' ++ "x") == jsonCause),
    ("grow next: I2 + I3 — PyPI's document: the pure-Python wheel by its SHA-256, the source " ++
        "distribution as the source; a native wheel alone, a yanked one, another host + name",
      fun _ =>
      let hex (c : Char) : String := String.ofList (List.replicate 64 c)
      let host : String := "https://files.pythonhosted.org/packages/"
      let f (kind name : String) (c : Char) (y : String := "false") (h : String := host) : String :=
        "{\"digests\":{\"sha256\":\"" ++ hex c ++ "\"},\"filename\":\"" ++ name ++
          "\",\"packagetype\":\"" ++
          kind ++
          "\",\"url\":\"" ++
          h ++
          name ++
          "\",\"yanked\":" ++
          y ++
          "}"
      let page (n : String) (fs : List String) : ByteArray :=
        ("{\"info\":{\"name\":\"" ++ n ++ "\",\"version\":\"2.15.1\"},\"urls\":[" ++
            ",".intercalate fs ++
            "]}").toUTF8
      let native := f "bdist_wheel" "p-2.15.1-cp314-cp314-linux_x86_64.whl" 'a'
      let wheel := f "bdist_wheel" "p-2.15.1-py3-none-any.whl" 'b'
      let sdist := f "sdist" "p-2.15.1.tar.gz" 'c'
      let ask (n : String) (fs : List String) : String :=
        match Registry.answerOf ⟨.pypi, "py-jwt", none⟩ 200 (page n fs) with
        | .found w d =>
          let src :=
            match Source.sourceOf .pypi d.members with
            | .ok u => u
            | .error c => c
          s!"{w} {d.tarball} {d.digest} {src}"
        | .unsupported c => c
        | .unavailable => "unavailable"
        | .fault c => "fault " ++ c
      let good := "2.15.1 " ++ host ++ "p-2.15.1-py3-none-any.whl sha256:" ++ hex 'b' ++ " "
      ask "Py_.JWT" [native, wheel, sdist] == good ++ host ++ "p-2.15.1.tar.gz" &&
        ask "py-jwt" [wheel] == good ++ Source.noSdistText &&
        ask "py-jwt" [native, sdist] == "the registry lists no pure-Python wheel of the version" &&
        ask "py-jwt" [f "bdist_wheel" "p-2.15.1-py3-none-any.whl" 'b' "true"] ==
          "the registry lists no pure-Python wheel of the version" &&
        ask "py-jwt"
            [f "bdist_wheel" "p-2.15.1-py3-none-any.whl" 'b' "false" "https://x.invalid/"] ==
          "the wheel is not under " ++ host &&
        ask "pyjwt" [wheel] == "the registry document names another package"),
    ("grow next: I1 + I5 + G1 + G2 — the registry URL, cap + time; the git argv + environment " ++
        "as the contract spells them",
      fun _ =>
      Registry.url ⟨.npm, "@s/p", some "1.0.0"⟩ == "https://registry.npmjs.org/@s%2fp/1.0.0" &&
        Registry.url ⟨.npm, "left-pad", none⟩ == "https://registry.npmjs.org/left-pad/latest" &&
        Registry.cap == 16777216 &&
        Registry.secs == 60 &&
        Registry.accepts == [200, 404] &&
        Base.args "/g" Base.mainArgs ==
          ["-c", "core.hooksPath=/dev/null", "--git-dir=/g/repo.git", "rev-parse", "--verify",
            "--quiet", "--end-of-options", "refs/heads/main^{commit}"] &&
        Base.listArgs "c" == ["ls-tree", "-l", "-z", "c", "--", "index.json"] &&
        Base.blobArgs "o" == ["cat-file", "blob", "o"] &&
        Base.env "/g/repo.git" (some "/usr/bin") ==
          ["PATH=/usr/bin", "LC_ALL=C", "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null",
            "GIT_TERMINAL_PROMPT=0", "GIT_ASKPASS=", "SSH_ASKPASS=", "HOME=/g/repo.git",
            "GIT_NO_REPLACE_OBJECTS=1"]),
    ("grow next: I5 + I7 — each staged answer read under the request's cap, 16,777,216 bytes",
      fun _ =>
      let n :=
        world ["npm:gone@2.3", "npm:fixture-grow"]
          [(reg "gone/2.3", gone), (reg "fixture-grow/latest", ok (doc "fixture-grow" "1.2.3"))]
      answerCaps n == [16777216, 16777216]),
    ("grow next: E4 + E5 — the skip + result lines the flows above do not reach", fun _ =>
      skipText (.admitted 3) == "admitted at attempt 3" &&
        skipText (.declined 4) == "declined at attempt 4" &&
        skipText (.backoff 1800000000) == "in backoff until 2027-01-15T08:00:00Z" &&
        resText 0 (.budget (.budget 2 4)) == "NOTHING TO DO: budget (2 of 4 minutes used today)" &&
        resText 0 (.none 0 2) == "NOTHING TO DO: no eligible candidate (0 queued, 2 ranked)")]

end GrowNextT
