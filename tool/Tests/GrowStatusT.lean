import Tests.GrowNextT

namespace GrowStatusT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Overview

/-- A commit of 40 equal hex digits + its text. -/
def cOf (d : Fin 16) : Ids.Commit := ⟨List.replicate 40 d, by simp⟩

def hx (d : Fin 16) : String := toString (cOf d)

/-- Attempt n (npm:p<n>@1.0.0), ended r at t with tip tip; started 1799990000, charged 5. -/
def endA (n : Nat) (r : Grow.Result) (t : Nat) (tip : Option Ids.Commit := some (cOf 10))
    (adm : Option Rec := none) (inputs : List Input := []) (files : List Rec := [])
    (started : Nat := 1799990000) : Attempt :=
  ⟨cOf 12, some ⟨adm, t, 5, none, r, tip⟩, files, inputs, started + 600, n, none, none, 10,
    .ranking, started, [], s!"npm:p{n}@1.0.0"⟩

/-- An open attempt n started at started, its lease lease, 10 minutes reserved. -/
def openA (n started lease : Nat) : Attempt :=
  ⟨cOf 12, none, [], [], lease, n, none, none, 10, .ranking, started, [], s!"npm:p{n}@1.0.0"⟩

def stOf (as : List Attempt) (next : Nat) : State := ⟨as, next, 1, [], none⟩

def refsOf (s : String) : List Refs.Ref := (Refs.read s.toUTF8).getD []

/-- One ref listing line: 40 hex digits d, then refs/heads/<name>. -/
def rl (d : Fin 16) (name : String) : String := hx d ++ " refs/heads/" ++ name ++ "\n"

def repoOf (main : Option String) (refs merged : String) : Repo :=
  .read main (refsOf refs) (refsOf merged)

def now0 : Nat := 1800000000

def seenOf (repo : Repo := .absent) (attempts : Dir := .absent) (dirs : List Dirs := [])
    (now : Nat := now0) : Seen := ⟨now, 1073741824, repo, attempts, dirs⟩

def outOf (st : State) (s : Seen) : List String :=
  (render "/g" (judge Config.defaults st none s)).out

def errOf (st : State) (s : Seen) : List String × UInt32 :=
  let o := render "/g" (judge Config.defaults st none s)
  (o.err, o.code)

def ent (name : String) (kind : Phase.Kind := .regular) (bytes : Nat := 0) : DirEntry :=
  ⟨name.toUTF8.data.toList, kind, bytes⟩

def dirsOf (inputs record files : Dir) : Dirs := ⟨inputs, record, files⟩

def e1 : Attempt := endA 1 .admitted 1799999000

def stored (name : String) (bytes : Nat) : Input := .stored 1799990000 bytes name (hx 0) "u"

/-- A status run's scripted world: the root's + repo.git's kinds, the files, the clock, the free
space, the three git reads, the listings by path (absent unless named). -/
structure W where
  root : RootKind := .dir
  repo : RootKind := .absent
  config : FvdepCore.Project.FileObs := .absent
  state : FvdepCore.Project.FileObs := .absent
  now : Nat := 1800000000
  free : Except String Nat := .ok 1073741824
  main : Grow.GitObs := GrowNextT.ran 1
  refs : Grow.GitObs := GrowNextT.ran 0
  merged : Grow.GitObs := GrowNextT.ran 0
  dirs : List (List String × Listing) := []

def answer (w : W) : FvdepCore.Eff → FvdepCore.Response
  | .grow .setting => .grow (.setting (some "/g"))
  | .grow (.examine p) => .grow (.examine (if p == "/g" then w.root else w.repo))
  | .grow .now => .grow (.now w.now)
  | .grow (.free _) => .grow (.free w.free)
  | .grow (.git _ args _ _) =>
    .grow
      (.git
        (match args.drop 3 with
        | "rev-parse" :: _ => w.main
        | "for-each-ref" :: m :: _ => if m.startsWith "--merged=" then w.merged else w.refs
        | _ => w.refs))
  | .grow (.list _ rel _) => .grow (.listed ((w.dirs.lookup rel).getD .absent))
  | .file _ "config.toml" _ => .file w.config
  | .file _ "state.json" _ => .file w.state
  | .file _ _ _ => .file .absent
  | _ => .done

def name : FvdepCore.Eff → String
  | .grow (.list r rel c) => "list " ++ r ++ " " ++ "/".intercalate rel ++ s!" {c}"
  | .grow (.examine p) => "examine " ++ p
  | e => GrowNextT.name e

def run (w : W) : List String × Option UInt32 :=
  let (es, r) := GrowQueueT.trace (answer w) 4000 (Overview.plan GrowRankT.sha)
  (es.map name, r)

def writes (w : W) : List String × Option UInt32 :=
  let (es, r) := run w
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run stopped on stderr's one line, stdout empty, exit 2. -/
def stops (w : W) (line : String) : Bool := writes w == (["err " ++ line ++ "\n"], some 2)

def gitP : String := GrowNextT.gitPre

def gRefs : String :=
  gitP ++ "for-each-ref --format=%(objectname) %(refname) --end-of-options refs/heads/attempt/ " ++
    "refs/heads/admitted/ 16777216 60"

def gMerged (h : String) : String :=
  gitP ++ "for-each-ref --merged=" ++ h ++ " --format=%(objectname) %(refname) --end-of-options " ++
    "refs/heads/admitted/ 16777216 60"

def openBytes : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf GrowNextT.openSt)

/-- S4-valid: attempt 1 ended `admitted` at 1799999761 (started 1799999700 from queue entry 1), its
admission recorded (7 bytes); next 2, the queue empty. -/
def admBytes : FvdepCore.Project.FileObs :=
  match FvdepCore.Ids.Commit.parse GrowNextT.c40 with
  | none => .absent
  | some cm =>
    .bytes
      (GrowQueueT.bytesOf
        ⟨[⟨cm,
              some
                ⟨some ⟨7, "admission.txt", String.ofList (List.replicate 64 'a')⟩, 1799999761, 2,
                  none, .admitted, some cm⟩,
              [], [], 1800000300, 1, some 1, none, 10, .queue, 1799999700, [], "npm:a@1.0.0"⟩],
          2, 2, [], none⟩)

def rd (why : String) : String := "io: the growth repository /g/repo.git could not be read: " ++ why

def cases : List (String × (Unit → Bool)) :=
  [("grow status: G4 — a verdict per reading: no repository, admitted/<n> absent or at another " ++
        "object = lost; no main = unmerged; the merged listing at the tip = merged, at another " ++
        "object = lost, without it = unmerged; no recorded tip = lost; admitted/01 ≠ admitted/1",
      fun _ =>
      let t := rl 10 "admitted/1"
      verdict .absent now0 e1 == .lost && verdict (repoOf none "" "") now0 e1 == .lost &&
        verdict (repoOf none (rl 11 "admitted/1") "") now0 e1 == .lost &&
        verdict (repoOf none t "") now0 e1 == .unmerged 1000 &&
        verdict (repoOf (some (hx 13)) t t) now0 e1 == .merged (hx 13) &&
        verdict (repoOf (some (hx 13)) t (rl 11 "admitted/1")) now0 e1 == .lost &&
        verdict (repoOf (some (hx 13)) t "") now0 e1 == .unmerged 1000 &&
        verdict (repoOf none t "") now0 (endA 1 .admitted 1799999000 (tip := none)) == .lost &&
        verdict (repoOf none (rl 10 "admitted/01") "") now0 e1 == .lost),
    ("grow status: C4 — the lines in order: the budget (the live attempt's reservation named), " ++
        "the open attempt, the latest ends, the repository, G4's lines, the queue, " ++
        "the snapshot, " ++
        "the free space",
      fun _ =>
      let st :=
        stOf
          [endA 1 .admitted 1799999000, endA 2 .refused 1799999500, openA 3 1799999700 1800000300] 4
      let s :=
        seenOf
          (repoOf (some (hx 13)) (rl 10 "admitted/1" ++ rl 12 "attempt/3") (rl 10 "admitted/1"))
      outOf st s ==
        ["budget 20/480 minutes today (10 reserved by attempt 3)",
          "attempt 3 (npm:p3@1.0.0) is live until 2027-01-15T08:05:00Z",
          "attempt 2 (npm:p2@1.0.0) refused, started 2027-01-15T05:13:20Z, charged 5 minutes",
          "attempt 1 (npm:p1@1.0.0) admitted, started 2027-01-15T05:13:20Z, charged 5 minutes",
          "growth repository /g/repo.git at main dddddddddddd",
          "attempt 1 (npm:p1@1.0.0) merged into main dddddddddddd", "queue 0 entries",
          "no ranking snapshot", "free 1024 MiB on /g"]),
    ("grow status: C4 + F2 — an expired open attempt: its cutoff line, its reservation counted " ++
        "unnamed; a live one without attempt/<n>: the missing line; no main; no repository",
      fun _ =>
      let expired :=
        outOf (stOf [openA 1 1799999000 1799999600] 2) (seenOf (repoOf none (rl 12 "attempt/1") ""))
      let missing := outOf (stOf [openA 1 1799999700 1800000300] 2) (seenOf)
      expired.take 3 ==
          ["budget 10/480 minutes today",
            "attempt 1 (npm:p1@1.0.0) passed its cutoff at 2027-01-15T07:53:20Z: the next " ++
              "committing start records it superseded",
            "growth repository /g/repo.git has no main"] &&
        missing.take 4 ==
          ["budget 10/480 minutes today (10 reserved by attempt 1)",
            "attempt 1 (npm:p1@1.0.0) is live until 2027-01-15T08:05:00Z", "attempt/1 is missing",
            "no growth repository at /g/repo.git"]),
    ("grow status: C4 + G4 — the 10 latest ends, newest first; G4's lines = those + an older " ++
        "unmerged one (an older merged one omitted); drafted = merged (preview); the oldest " ++
        "unmerged age",
      fun _ =>
      let as :=
        (List.range 12).map fun k =>
          endA (k + 1) (if k == 11 then .drafted else .admitted) (1799990000 + 100 * (k + 1))
      let all := String.join ((List.range 12).map fun k => rl 10 s!"admitted/{k + 1}")
      let merged := rl 10 "admitted/1" ++ rl 10 "admitted/12"
      let o := outOf (stOf as 13) (seenOf (repoOf (some (hx 13)) all merged))
      let ends := o.filter fun l => l.endsWith "charged 5 minutes"
      let marks := o.filter fun l => l.startsWith "attempt " && (l.splitOn "merged").length > 1
      ends.length == 10 &&
        ends.head? ==
          some
            ("attempt 12 (npm:p12@1.0.0) drafted, started 2027-01-15T05:13:20Z, " ++
              "charged 5 minutes") &&
        marks.length == 11 &&
        marks.head? ==
          some ("attempt 12 (npm:p12@1.0.0) merged (preview) into main " ++ "dddddddddddd") &&
        marks.getLast? == some "attempt 2 (npm:p2@1.0.0) not merged, admitted 2 hours ago" &&
        mergeLine (endA 3 .drafted 1799999000, .unmerged 1000) ==
          "attempt 3 (npm:p3@1.0.0) not merged, admitted 16 minutes ago" &&
        o.contains "oldest unmerged 2 hours"),
    ("grow status: F3 — orphans: attempts/<n> ≥ next (canonical, any kind, ascending n); " ++
        "unnamed inputs/, record/ + record/files/ entries (name byte order); refs attempt/<n> ≥ " ++
        "next, then admitted/<n> not ended admitted or drafted (ascending n)",
      fun _ =>
      let a1 :=
        endA 1 .admitted 1799999000 (adm := some ⟨0, "admission.txt", hx 0⟩) (inputs :=
          [stored "registry.json" 3, .absent "gone" 1799990000 "source.tar.gz" none]) (files :=
          [⟨4, "transcript.jsonl", hx 0⟩])
      let a2 := endA 2 .declined 1799999500 (tip := none)
      let attempts :=
        Dir.entries
          [ent "1" .directory, ent "10" .directory, ent "07", ent "x", ent ".tmp", ent "5",
            ent "4" .link, ent "2" .directory]
      let d1 :=
        dirsOf
          (.entries [ent "zzz", ent "registry.json" .regular 3, ent "source.tar.gz", ent "aaa"])
          (.entries [ent "files" .directory, ent "admission.txt", ent "extra"])
          (.entries [ent "transcript.jsonl" .regular 4, ent "help.md"])
      let d2 := dirsOf (.entries []) (.entries [ent "admission.txt"]) .absent
      let refs :=
        rl 10 "attempt/1" ++ rl 10 "attempt/10" ++ rl 10 "attempt/5" ++ rl 10 "attempt/04" ++
          rl 10 "attempt/4" ++
          rl 10 "admitted/1" ++
          rl 10 "admitted/2" ++
          rl 10 "admitted/9" ++
          rl 10 "admitted/x"
      let o := outOf (stOf [a1, a2] 4) (seenOf (repoOf none refs "") attempts [d1, d2])
      o.filter (·.startsWith "orphan") ==
          ["orphan /g/attempts/4", "orphan /g/attempts/5", "orphan /g/attempts/10",
            "orphan /g/attempts/1/inputs/aaa", "orphan /g/attempts/1/inputs/source.tar.gz",
            "orphan /g/attempts/1/inputs/zzz", "orphan /g/attempts/1/record/extra",
            "orphan /g/attempts/1/record/files/help.md",
            "orphan /g/attempts/2/record/admission.txt", "orphan ref refs/heads/attempt/4",
            "orphan ref refs/heads/attempt/5", "orphan ref refs/heads/attempt/10",
            "orphan ref refs/heads/admitted/2", "orphan ref refs/heads/admitted/9"] &&
        (errOf (stOf [a1, a2] 4) (seenOf (repoOf none refs "") attempts [d1, d2])).2 == 0),
    ("grow status: F3 — a damaged record per cause: another size, a link, missing, below a " ++
        "non-directory, a directory, a special file; its directory absent; stderr lines, exit 2",
      fun _ =>
      let a :=
        endA 1 .admitted 1799999000 (adm := some ⟨7, "admission.txt", hx 0⟩) (inputs :=
          [stored "registry.json" 3, stored "package.tgz" 3, stored "x" 3]) (files :=
          [⟨4, "t", hx 0⟩, ⟨4, "u", hx 0⟩, ⟨4, "v", hx 0⟩])
      let d :=
        dirsOf (.entries [ent "registry.json" .regular 4, ent "package.tgz" .link]) .notDir
          (.entries [ent "t" .directory, ent "u" .fifo, ent "v" .regular 4])
      let pre := "damaged record: /g/attempts/1/"
      errOf (stOf [a] 2) (seenOf .absent (.entries []) [d]) ==
          ([pre ++ "inputs/registry.json: holds 4 bytes, the state records 3",
              pre ++ "inputs/package.tgz: is a link", pre ++ "inputs/x: does not exist",
              pre ++ "record/admission.txt: lies below a link or a non-directory",
              pre ++ "record/files/t: is a directory",
              pre ++ "record/files/u: is not a regular file"],
            2) &&
        (errOf (stOf [a] 2)
              (seenOf .absent (.entries []) [dirsOf .absent .absent .absent])).1.head? ==
          some (pre ++ "inputs/registry.json: does not exist")),
    ("grow status: C4 — ages: minutes below 2 hours, hours below 48, then days; one = singular",
      fun _ =>
      ageText 59 == "0 minutes" && ageText 60 == "1 minute" && ageText 7199 == "119 minutes" &&
        ageText 7200 == "2 hours" &&
        ageText 172799 == "47 hours" &&
        ageText 172800 == "2 days"),
    ("grow status: G4 — the ref listing read exactly: lines of 40 lowercase hex, SP, a " ++
        "refs/heads/ name of bytes above the space but DEL; anything else refused",
      fun _ =>
      let rd (s : String) := Refs.read s.toUTF8
      let raw (bs : Array UInt8) := Refs.read ((hx 10 ++ " refs/heads/").toUTF8 ++ ⟨bs⟩)
      Refs.read ByteArray.empty == some [] &&
        (rd (rl 10 "attempt/1" ++ rl 11 "admitted/2")).map (·.length) == some 2 &&
        rd (hx 10 ++ " refs/heads/attempt/1") == none &&
        rd (String.ofList (List.replicate 40 'A') ++ " refs/heads/x\n") == none &&
        rd (String.ofList (List.replicate 39 'a') ++ " refs/heads/x\n") == none &&
        rd (hx 10 ++ " refs/tags/x\n") == none &&
        rd (hx 10 ++ " refs/heads/a b\n") == none &&
        rd (hx 10 ++ " refs/heads/a\tb\n") == none &&
        rd (hx 10 ++ " refs/heads/a\r\n") == none &&
        rd (hx 10 ++ "  refs/heads/a\n") == none &&
        rd (hx 10 ++ "\trefs/heads/a\n") == none &&
        raw #[0x61, 0x7f, 10] == none &&
        (raw #[0xc3, 0xa9, 10]).isSome &&
        (raw #[0xff, 10]).isSome),
    ("grow status: F3 + G4 — growth's names: canonical decimals ≥ 1, attempt/ + admitted/ alone",
      fun _ =>
      let b (s : String) := s.toUTF8.data.toList
      Refs.decimal (b "1") == some 1 && Refs.decimal (b "10") == some 10 &&
        Refs.decimal (b "0") == none &&
        Refs.decimal (b "01") == none &&
        Refs.decimal (b "") == none &&
        Refs.decimal (b "1a") == none &&
        Refs.ours (b "refs/heads/attempt/12") == some (.attempt, 12) &&
        Refs.ours (b "refs/heads/admitted/3") == some (.admitted, 3) &&
        Refs.ours (b "refs/heads/attempt/0") == none &&
        Refs.ours (b "refs/heads/attempt/3/x") == none &&
        Refs.ours (b "refs/heads/attemptx/3") == none &&
        Refs.ours (b "refs/heads/main") == none),
    ("grow status: F3 — an orphan's name that is no UTF-8 text shows U+FFFD per byte ≥ 128",
      fun _ =>
      orphanLine "/g" (.path ["attempts", "1", "inputs"] [0xff, 0x41]) ==
          "orphan /g/attempts/1/inputs/�A" &&
        orphanLine "/g" (.ref [0x72, 0xc3, 0xa9]) == "orphan ref ré"),
    ("grow status: C4 — the oldest unmerged age = the largest; at its lease an open attempt " ++
        "has passed its cutoff; the snapshot line names its digest, count, period + fetch",
      fun _ =>
      let as :=
        [endA 1 .admitted (now0 - 3 * 3600), endA 2 .admitted (now0 - 3600),
          openA 3 (now0 - 600) now0]
      let o :=
        outOf (stOf as 4)
          (seenOf (repoOf none (rl 10 "admitted/1" ++ rl 10 "admitted/2" ++ rl 12 "attempt/3") ""))
      let snap : Snapshot :=
        ⟨[⟨5, "a"⟩, ⟨3, "b"⟩], 1700000000, "2026-07-13", "2026-07-07", "ecosyste.ms"⟩
      let withSnap :=
        (render "/g"
            (judge Config.defaults { stOf [] 1 with ranking := some (hx 14) } (some snap)
              (seenOf))).out
      o.contains "oldest unmerged 3 hours" &&
        o.contains
          ("attempt 3 (npm:p3@1.0.0) passed its cutoff at 2027-01-15T08:00:00Z: the next " ++
            "committing start records it superseded") &&
        o.head? == some "budget 20/480 minutes today" &&
        withSnap.contains
          "snapshot eeeeeeeeeeee: 2 ranked, 2026-07-07..2026-07-13, fetched 2023-11-14T22:13:20Z"),
    ("grow status: S1 — an absent root = its one line, exit 0, nothing created (the setting + " ++
        "one lstat)",
      fun _ =>
      run { root := .absent } ==
        (["setting", "examine /g", "out no growth state at /g\n"], some 0)),
    ("grow status: C4 — the empty state, no repository: the reads in order, the report, exit 0",
      fun _ =>
      run {} ==
        (["setting", "examine /g", "file /g/state.json", "file /g/config.toml", "now", "free /g",
            "examine /g/repo.git", "list /g attempts 1048576",
            "out budget 0/480 minutes today\nno growth repository at /g/repo.git\n" ++
              "queue 0 entries\nno ranking snapshot\nfree 1024 MiB on /g\n"],
          some 0)),
    ("grow status: G4 — no main: rev-parse + the ref listing alone; main: + the merged listing " ++
        "(argv as G4 spells them)",
      fun _ =>
      let gits (w : W) := (run w).1.filter (·.startsWith "git ")
      gits { repo := .dir } == [GrowNextT.gMain, gRefs] &&
        gits { repo := .dir, main := GrowNextT.ran 0 (hx 13 ++ "\n") } ==
          [GrowNextT.gMain, gRefs, gMerged (hx 13)] &&
        gits { repo := .other } == [GrowNextT.gMain, gRefs]),
    ("grow status: C4 — every unread fact stops the run: stderr's line, stdout empty, exit 2",
      fun _ =>
      let main := GrowNextT.ran 0 (hx 13 ++ "\n")
      stops { free := .error "EIO" } "io: the free space of /g could not be read: EIO" &&
        stops { repo := .dir, main := GrowNextT.ran 128 "" "fatal: bad\n" } (rd "fatal: bad") &&
        stops { repo := .dir, refs := GrowNextT.ran 0 "junk\n" }
          (rd "git printed an unexpected ref listing") &&
        stops { repo := .dir, refs := .ran (some 0) false .empty true .empty }
          (rd "git printed more than its output bound") &&
        stops { repo := .dir, main, merged := GrowNextT.ran 129 "" "error: not a commit\n" }
          (rd "error: not a commit") &&
        stops { repo := .dir, refs := GrowNextT.ran 2 "" "" } (rd "git exited with 2") &&
        stops { dirs := [(["attempts"], .over)] }
          "io: /g/attempts holds more than 1048576 entries" &&
        stops { dirs := [(["attempts"], .fault "EACCES")] }
          "io: /g/attempts could not be listed: EACCES" &&
        stops { state := openBytes, dirs := [(["attempts", "1", "inputs"], .over)] }
          "io: /g/attempts/1/inputs holds more than 4096 entries" &&
        stops { state := openBytes, now := 1799999000 }
          "io: the clock reads 1799999000, before the state's latest time 1799999700" &&
        match readState (.bytes "{}".toUTF8) with
        | .damaged why => stops { state := .bytes "{}".toUTF8 } (damagedText "/g" why)
        | _ => false),
    ("grow status: F3 — each state attempt's three listings, in order, after attempts/", fun _ =>
      (run { state := openBytes }).1.filter (·.startsWith "list ") ==
        ["list /g attempts 1048576", "list /g attempts/1/inputs 4096",
          "list /g attempts/1/record 4096", "list /g attempts/1/record/files 4096"]),
    ("grow status: F3 — a listing answering not-a-directory stays apart from an absent one: " ++
        "the recorded file below it lies below one (exit 2), else it does not exist",
      fun _ =>
      let w (d : Listing) : W := { state := admBytes, dirs := [(["attempts", "1", "record"], d)] }
      let pre := "err damaged record: /g/attempts/1/record/admission.txt: "
      (match admBytes with
        | .bytes b => !b.isEmpty
        | _ => false) &&
        (writes (w .notDir)).1.contains (pre ++ "lies below a link or a non-directory\n") &&
        (writes (w .notDir)).2 == some 2 &&
        (writes (w .absent)).1.contains (pre ++ "does not exist\n"))]

end GrowStatusT
