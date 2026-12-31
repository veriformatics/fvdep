import Tests.GrowQueueT

namespace GrowRankT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Rank

/-- One URL's scripted answer: curl's exit (`none` = a signal), the backstop, the written status,
stderr, the body (`none` = curl wrote none) + whether its read passes the cap. -/
structure Rt where
  exit : Option Nat := some 0
  killed : Bool := false
  status : String := "200"
  err : String := ""
  body : Option ByteArray := some .empty
  over : Bool := false

/-- A rank run's scripted world. -/
structure Net where
  config : FvdepCore.Project.FileObs := .absent
  cand : FvdepCore.Project.FileObs := .absent
  state : FvdepCore.Project.FileObs := .absent
  frees : List (Except String Nat) := [.ok 4294967296]
  staged : Except String String := .ok "7-0"
  monos : List Nat := [0]
  routes : List (String × Rt) := []
  pub : PubObs := .created
  put : Except String Unit := .ok ()
  now : Nat := 1800000000

/-- The moving parts of a run: the last request's URL, the clocks + free figures left. -/
structure Sc where
  url : String := ""
  monos : List Nat
  frees : List (Except String Nat)

/-- A list's next answer (the last repeating). -/
def pop {β : Type} (d : β) : List β → β × List β
  | [x] => (x, [x])
  | x :: xs => (x, xs)
  | [] => (d, [])

def answer (n : Net) (s : Sc) : FvdepCore.Eff → FvdepCore.Response × Sc
  | .grow .setting => (.grow (.setting (some "/g")), s)
  | .grow (.examine _) => (.grow (.examine .dir), s)
  | .grow (.mkroot _) => (.grow (.written (.ok ())), s)
  | .grow .now => (.grow (.now n.now), s)
  | .grow (.lock _) => (.grow (.lock .held), s)
  | .grow (.unlock _) => (.grow (.written (.ok ())), s)
  | .grow (.putState _ _) => (.grow (.written n.put), s)
  | .grow (.free _) =>
    let (f, fs) := pop (.ok 0) s.frees
    (.grow (.free f), { s with frees := fs })
  | .grow (.stage _) => (.grow (.staged n.staged), s)
  | .grow (.unstage _) => (.grow (.written (.ok ())), s)
  | .grow (.sweep _) => (.grow (.written (.ok ())), s)
  | .grow .mono =>
    let (t, ts) := pop 0 s.monos
    (.grow (.mono t), { s with monos := ts })
  | .grow (.publish _ _ _) => (.grow (.published n.pub), s)
  | .grow (.http url _ _ _) =>
    match n.routes.lookup url with
    | some r => (.grow (.http (.ran r.exit r.killed r.status.toUTF8 r.err.toUTF8)), { s with url })
    | none => (.grow (.http (.ran (some 97) false "000".toUTF8 "no route".toUTF8)), { s with url })
  | .file _ "config.toml" _ => (.file n.config, s)
  | .file _ "state.json" _ => (.file n.state, s)
  | .file _ "answer" _ =>
    match n.routes.lookup s.url with
    | some r =>
      (.file
          (if r.over then .tooLarge
          else
            match r.body with
            | some b => .bytes b
            | none => .absent),
        s)
    | none => (.file .absent, s)
  | .file _ _ _ => (.file n.cand, s)
  | _ => (.done, s)

def traceS {α : Type} (n : Net) : Nat → Sc → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, s, .step e c =>
    let (r, s') := answer n s e
    let (es, v) := traceS n k s' (c r)
    (e :: es, v)

def name : FvdepCore.Eff → String
  | .grow (.free p) => "free " ++ p
  | .grow (.stage _) => "stage"
  | .grow (.unstage d) => "unstage " ++ d
  | .grow (.http u c s d) => s!"http {u} {c} {s} {d}"
  | .grow .mono => "mono"
  | .grow (.publish d f _) => "publish " ++ d ++ "/" ++ f
  | .grow (.sweep _) => "sweep"
  | e => GrowQueueT.name e

def sha (b : ByteArray) : String := FvdepIO.Hash.sha256Hex b

def effects (n : Net) (file : Option String := none) : List FvdepCore.Eff × Option UInt32 :=
  traceS n 4000 { monos := n.monos, frees := n.frees } (Rank.plan sha file)

def run (n : Net) (file : Option String := none) : List String × Option UInt32 :=
  let (es, r) := effects n file
  (es.map name, r)

/-- The run's stderr lines + exit. -/
def errOf (n : Net) (file : Option String := none) : List String × Option UInt32 :=
  let (es, r) := run n file
  (es.filter (·.startsWith "err "), r)

/-- The run touched no request (`http`) and wrote no state, no snapshot. -/
def quiet (n : Net) (file : Option String := none) : Bool :=
  (run n file).1.all fun e => !e.startsWith "http" && !e.startsWith "publish" && e != "put"

/-- The run's published + replaced bytes. -/
def pubOf (n : Net) (file : Option String := none) : Option (String × String × ByteArray) :=
  (effects n file).1.findSome? fun
    | .grow (.publish d f b) => some (d, f, b)
    | _ => none

def putOf (n : Net) (file : Option String := none) : Option ByteArray :=
  (effects n file).1.findSome? fun
    | .grow (.putState _ b) => some b
    | _ => none

def W0 : String := "2026-07-07"

def W1 : String := "2026-07-13"

def window : String := "{\"downloads\":123,\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}"

def count (p : String) (d : Int) (stop : String := W1) : String :=
  "{\"downloads\":" ++ toString d ++ ",\"end\":\"" ++ stop ++ "\",\"package\":\"" ++ p ++
    "\",\"start\":\"2026-07-07\"}"

/-- A count request's URL for the transport names `names`. -/
def cu (names : String) : String := pointPrefix ++ W0 ++ ":" ++ W1 ++ "/" ++ names

def ok (body : String) : Rt := { body := some body.toUTF8 }

/-- A world whose page (`ranking_size` 200) is `page`, the window answered, + `counts`. -/
def world (page : String) (counts : List (String × Rt)) : Net :=
  { routes := [(pageUrl 200, ok page), (windowUrl, ok window)] ++ counts }

/-- A world from the candidate file `c`, the window answered, + `counts`. -/
def fileWorld (c : String) (counts : List (String × Rt)) : Net :=
  { cand := .bytes c.toUTF8
    routes := [(windowUrl, ok window)] ++ counts }

def lk : String := "/g/.fvdep-grow.lock"

def dir : String := "/g/stage/7-0"

def ans : String := "file /g/stage/7-0/answer"

def req (u : String) (cap : Nat := 1048576) : String := s!"http {u} {cap} 60 {dir}"

/-- The one-good-candidate world, its count request answered by `r`. -/
def good (r : Rt) : Net := world "[\"good\"]" [(cu "good", r)]

/-- `good r`'s stderr = exactly the line `fetch: <cu good>: <cause>`, exit 2, no write. -/
def goodFails (r : Rt) (cause : String) : Bool :=
  errOf (good r) == (["err fetch: " ++ cu "good" ++ ": " ++ cause ++ "\n"], some 2) &&
    (run (good r)).1.all (fun e => !e.startsWith "publish" && e != "put")

/-- The page `page`'s refusal = `fetch: <page URL>: <cause>`, the staging removed first, no
other request. -/
def pageFails (page cause : String) : Bool :=
  let (es, r) := run (world page [])
  r == some 2 && es.getLast? == some ("err fetch: " ++ pageUrl 200 ++ ": " ++ cause ++ "\n") &&
    es.contains ("unstage " ++ dir) &&
    (es.filter (·.startsWith "http")).length == 1

/-- The window `w`'s refusal = `fetch: <window URL>: <cause>`, before any count request. -/
def windowFails (w cause : String) : Bool :=
  let n : Net := { routes := [(pageUrl 200, ok "[\"good\"]"), (windowUrl, ok w)] }
  let (es, r) := run n
  r == some 2 && es.getLast? == some ("err fetch: " ++ windowUrl ++ ": " ++ cause ++ "\n") &&
    (es.filter (·.startsWith "http")).length == 2

/-- The candidate file `c`'s refusal line, no request, nothing written. -/
def fileFails (c line : String) : Bool :=
  errOf { cand := .bytes c.toUTF8 } (some "/w/c") == (["err " ++ line ++ "\n"], some 2) &&
    quiet { cand := .bytes c.toUTF8 } (some "/w/c")

def obsFails (o : FvdepCore.Project.FileObs) (line : String) : Bool :=
  errOf { cand := o } (some "/w/c") == (["err " ++ line ++ "\n"], some 2) &&
    quiet { cand := o } (some "/w/c")

/-- The expected snapshot's bytes + digest. -/
def snapOf (entries : List Entry) (source : String) : ByteArray :=
  match encodeSnapshot ⟨entries, 1800000000, W1, W0, source⟩ with
  | .ok b => b
  | .error _ => .empty

def stOf (d : String) : ByteArray := GrowQueueT.bytesOf { State.empty with ranking := some d }

def defaultWorld : Net :=
  { config := .bytes "schema = 1\nranking_size = 2\n".toUTF8
    routes :=
      [(pageUrl 2, ok "[\"u\",\"bad/name\",\"z\",\"@sc/pkg\"]"), (windowUrl, ok window),
        (cu "u,z", ok ("{\"u\":" ++ count "u" 30 ++ ",\"z\":" ++ count "z" 30 ++ "}")),
        (cu "@sc%2fpkg", ok (count "@sc/pkg" 30))] }

/-- 129 shuffled names: z000..z128 in a fixed scramble; two unknown. -/
def manyNames : List String :=
  (List.range 129).map fun i =>
    let k := (i * 37) % 129
    "z" ++ (if k < 10 then "00" else if k < 100 then "0" else "") ++ toString k

def manyCount (s : String) : Option Nat :=
  let k := (String.ofList (s.toList.drop 1)).toNat?.getD 0
  if k == 2 || k == 8 then none else some ((k * 7) % 4)

def manyWorld : Net :=
  let first := manyNames.take 128
  let last := manyNames.drop 128
  let body :=
    "{" ++
      ",".intercalate
        (first.mergeSort (fun a b => decide (a ≤ b)) |>.map fun s =>
          "\"" ++ s ++ "\":" ++
            match manyCount s with
            | some d => count s d
            | none => "null") ++
      "}"
  { config := .bytes "schema = 1\nranking_size = 5\n".toUTF8
    cand := .bytes (String.join (manyNames.map (· ++ "\n"))).toUTF8
    routes :=
      [(windowUrl, ok window), (cu (",".intercalate first), ok body)] ++
        last.map fun s =>
          (cu s,
            match manyCount s with
            | some d => ok (count s d)
            | none => { status := "404", body := some "{\"error\":\"not found\"}".toUTF8 }) }

/-- The cap of the run's first file read of `dir`/`name` (`none` = no such read). -/
def readCap (n : Net) (file dir name : String) : Option Nat :=
  (effects n (some file)).1.findSome? fun
    | .file d m c => if d == dir && m == name then some c else none
    | _ => none

/-- S7's headroom at a commit: an open attempt + `n` queue entries of 200-character names (66,000 =
an encoding between 15 MiB and 16 MiB less 1 KiB); `none` = refused or outside that window. -/
def nearCap (n : Nat) : Option ByteArray :=
  match FvdepCore.Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
  | none => none
  | some c =>
    let a : Attempt := ⟨c, none, [], [], 600, 1, some 1, none, 10, .queue, 0, [], "npm:a@1.0.0"⟩
    let pad := String.ofList (List.replicate 200 'x')
    let q : List QEntry :=
      ⟨0, 1, "npm:a@1.0.0"⟩ :: (List.range n).map fun i => ⟨0, i + 2, s!"npm:q{i}{pad}"⟩
    match encodeState ⟨[a], 2, n + 2, q, none⟩ with
    | .ok b => if 15728640 < b.size && b.size + 1024 < 16777216 then some b else none
    | .error _ => none

/-- A rank whose commit meets S7's headroom (`nearCap n`): io, exit 2, no publish, no replace. The
unit argument keeps the 16 MiB state out of the program's closed terms (built per call). -/
@[noinline]
def capRefuses (_ : Unit) (n : Nat) : Bool :=
  match nearCap n with
  | none => false
  | some b =>
    let res := run { good (ok (count "good" 1)) with state := .bytes b }
    res.2 == some 2 &&
      res.1.getLast? == some "err io: the growth state keeps 1 MiB for attempt 1's end\n" &&
      !res.1.any fun e => e.startsWith "publish" || e == "put"

def cases : List (String × (Unit → Bool)) :=
  [("grow rank: K1–K3 + A2 — the page, the window, a batch + a scoped name alone; the staging " ++
        "removed; the commit's lock, read, clock, floor, publish, replace, sweep, unlock in order",
      fun _ =>
      let b := snapOf [⟨30, "@sc/pkg"⟩, ⟨30, "u"⟩] "ecosyste.ms npmjs.org package_names downloads 2"
      let d := sha b
      run defaultWorld ==
          (["setting", "examine", "file /g/config.toml", "free /g", "stage", "mono", "mono",
              req (pageUrl 2) 16777216, ans, "mono", req windowUrl, ans, "mono", req (cu "u,z"),
              ans, "mono", req (cu "@sc%2fpkg"), ans, "unstage " ++ dir, "lock " ++ lk,
              "file /g/state.json", "now", "free /g", "publish /g/rankings/" ++ d ++ ".json", "put",
              "sweep", "unlock " ++ lk,
              "out Ranked 2 npm packages by downloads 2026-07-07..2026-07-13 (snapshot " ++
                String.ofList (d.toList.take 12) ++
                ")\n"],
            some 0) &&
        (pubOf defaultWorld).map (fun p => p.2.2.data) == some b.data &&
        (putOf defaultWorld).map (·.data) == some (stOf d).data),
    ("grow rank: K1 — a candidate file: its digest names the source; one count object of zero",
      fun _ =>
      let n := fileWorld "single\n" [(cu "single", ok (count "single" 0))]
      let b := snapOf [⟨0, "single"⟩] ("file " ++ sha "single\n".toUTF8)
      (run n (some "/w/c")).2 == some 0 && (run n (some "/w/c")).1.contains "file /w/c" &&
        (pubOf n (some "/w/c")).map (fun p => p.2.2.data) == some b.data),
    ("grow rank: K2 + K3 — 129 scrambled names: one batch of 128 in candidate order + one " ++
        "alone; " ++
        "unknown names left out; downloads descending, names ascending, the first 5",
      fun _ =>
      let kept := manyNames.filterMap fun s => (manyCount s).map fun d => (⟨d, s⟩ : Entry)
      let expect :=
        (kept.mergeSort fun a b =>
              b.downloads < a.downloads ||
                (a.downloads == b.downloads && decide (a.pkg < b.pkg))).take
          5
      let b := snapOf expect ("file " ++ sha (String.join (manyNames.map (· ++ "\n"))).toUTF8)
      (run manyWorld (some "/w/c")).2 == some 0 &&
        (pubOf manyWorld (some "/w/c")).map (fun p => p.2.2.data) == some b.data),
    ("grow rank: K2 — the batches first, then each scoped name alone in candidate order; a lone " ++
        "name's 404 without a body = unknown",
      fun _ =>
      let gone : Rt := { status := "404", body := none }
      let n :=
        fileWorld "@b/two\na\n@a/one\nb\n"
          [(cu "a,b", ok ("{\"a\":" ++ count "a" 1 ++ ",\"b\":" ++ count "b" 2 ++ "}")),
            (cu "@b%2ftwo", ok (count "@b/two" 3)), (cu "@a%2fone", gone)]
      (run n (some "/w/c")).1.filter (·.startsWith "http") ==
          [req windowUrl, req (cu "a,b"), req (cu "@b%2ftwo"), req (cu "@a%2fone")] &&
        (run n (some "/w/c")).2 == some 0),
    ("grow rank: K3 — every count null = no candidate has a download count, nothing written",
      fun _ =>
      errOf (fileWorld "a\nb\n" [(cu "a,b", ok "{\"a\":null,\"b\":null}")]) (some "/w/c") ==
        (["err no candidate has a download count\n"], some 2)),
    ("grow rank: K2 — a lone scoped name answered 404 = unknown; none kept = the refusal", fun _ =>
      errOf (fileWorld "@s/only\n" [(cu "@s%2fonly", { status := "404" })]) (some "/w/c") ==
        (["err no candidate has a download count\n"], some 2)),
    ("grow rank: K1 — a candidate file without its final line break = line 1", fun _ =>
      fileFails "one" "candidates: /w/c: line 1: no final line break"),
    ("grow rank: K1 — a repeated name = its line + the first", fun _ =>
      fileFails "one\none\n" "candidates: /w/c: line 2: repeats line 1"),
    ("grow rank: K1 — an empty line", fun _ =>
      fileFails "one\n\n" "candidates: /w/c: line 2: an empty line"),
    ("grow rank: K1 — a name outside I1 (@g/x/y; a CR before the LF)", fun _ =>
      fileFails "@g/x/y\n" "candidates: /w/c: line 1: not an npm package name" &&
        fileFails "one\r\n" "candidates: /w/c: line 1: not an npm package name"),
    ("grow rank: K1 — an empty file = no package names", fun _ =>
      fileFails "" "candidates: /w/c: no package names"),
    ("grow rank: K1 — 10,001 names = line 10001; 10,000 pass the count", fun _ =>
      let names (k : Nat) := String.join ((List.range k).map fun i => s!"a{i}\n")
      fileFails (names 10001) "candidates: /w/c: line 10001: more than 10000 names" &&
        (fileNames (names 10000).toUTF8).toBool),
    ("grow rank: K1 + U5 S1 — the candidate file over 1 MiB, a link, a special file, absent",
      fun _ =>
      obsFails .tooLarge "io: the candidate file /w/c is larger than 1 MiB" &&
        obsFails (.nonregular .link) "io: the candidate file /w/c is a link" &&
        obsFails (.nonregular .fifo) "io: the candidate file /w/c is not a regular file" &&
        obsFails .absent "io: the candidate file /w/c does not exist" &&
        obsFails (.fault "EIO") "io: the candidate file /w/c could not be read: EIO"),
    ("grow rank: K1 — the page not an array", fun _ =>
      pageFails "{}" "the answer is not a JSON array"),
    ("grow rank: K1 — a page element not a string", fun _ =>
      pageFails "[1,\"good\"]" "element 0 is not a string"),
    ("grow rank: K1 — a page element repeated", fun _ =>
      pageFails "[\"good\",\"good\"]" "element 1 repeats an earlier element"),
    ("grow rank: K1 — no page element is an npm name (non-I1 strings left out)", fun _ =>
      pageFails "[\"-bad\",\"@bad\"]" "no element is an npm package name"),
    ("grow rank: K1 — a fraction = outside J's profile", fun _ =>
      pageFails "[\"good\",1.2]" jsonCause),
    ("grow rank: K2 — the window's dates: an invalid date, not six days apart", fun _ =>
      windowFails "{\"downloads\":123,\"end\":\"2026-02-29\",\"start\":\"2026-07-07\"}"
          "the window 2026-07-07..2026-02-29 is not seven days of the calendar" &&
        windowFails "{\"downloads\":123,\"end\":\"2026-07-15\",\"start\":\"2026-07-07\"}"
          "the window 2026-07-07..2026-07-15 is not seven days of the calendar"),
    ("grow rank: K2 — the window's downloads negative or a string", fun _ =>
      windowFails "{\"downloads\":-1,\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}"
          "the window's downloads is negative" &&
        windowFails "{\"downloads\":\"5\",\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}"
          "the answer is not a downloads window (downloads, end, start)"),
    ("grow rank: K2 — a count naming another package, another window, a negative count", fun _ =>
      goodFails (ok (count "other" 3)) "good: the count names other" &&
        goodFails (ok (count "good" 3 "2026-07-15"))
          "good: the count covers 2026-07-07..2026-07-15, not 2026-07-07..2026-07-13" &&
        goodFails (ok (count "good" (-1))) "good: a negative count"),
    ("grow rank: K2 — 2^53 = outside J; the map form for a lone name = not a count", fun _ =>
      goodFails (ok (count "good" 9007199254740992)) jsonCause &&
        goodFails (ok ("{\"good\":" ++ count "good" 1 ++ "}")) "good: not a download count"),
    ("grow rank: K2 — a batch answer naming other packages; a batch answer not an object", fun _ =>
      errOf (fileWorld "a\nb\n" [(cu "a,b", ok ("{\"a\":" ++ count "a" 1 ++ "}"))]) (some "/w/c") ==
          (["err fetch: " ++ cu "a,b" ++ ": the answer names other packages than the request\n"],
            some 2) &&
        errOf (fileWorld "a\nb\n" [(cu "a,b", ok "[]")]) (some "/w/c") ==
          (["err fetch: " ++ cu "a,b" ++ ": the answer is not a JSON object\n"], some 2)),
    ("grow rank: I7 — HTTP 302, 429, 503 = refused once (no follow, no retry)", fun _ =>
      ["302", "429", "503"].all fun c =>
        goodFails { status := c } s!"HTTP {c}" &&
          ((run (good { status := c })).1.filter (· == req (cu "good"))).length == 1),
    ("grow rank: I7 — a lone name accepts 404 alone besides 200; a batch accepts 200 alone",
      fun _ =>
      errOf (fileWorld "a\nb\n" [(cu "a,b", { status := "404" })]) (some "/w/c") ==
        (["err fetch: " ++ cu "a,b" ++ ": HTTP 404\n"], some 2)),
    ("grow rank: I7 — curl's nonzero exit = its first stderr line, escaped; no retry", fun _ =>
      errOf
          (good
            { exit := some 28
              status := "000"
              err := "timed\t" ++ "\x1b" ++ "out\nnot a result\n" }) ==
        (["err fetch: " ++ cu "good" ++ ": timed\\t\\u001Bout\n"], some 2)),
    ("grow rank: I7 — a written status other than three digits (200X) = no status", fun _ =>
      goodFails { status := "200X", body := some (count "good" 1).toUTF8 }
        "curl wrote no HTTP status"),
    ("grow rank: I7 — an answer past its cap after curl's 200 = refused", fun _ =>
      goodFails { over := true } "the answer passes 1048576 bytes"),
    ("grow rank: I7 — a signal, the backstop, a nonzero exit without stderr", fun _ =>
      goodFails { exit := none } "curl was ended by a signal" &&
        goodFails { killed := true } "curl passed its time or output bound" &&
        goodFails { exit := some 7, status := "000" } "curl exited with code 7"),
    ("grow rank: K2 — the deadline: checked before each request against the fetch's first " ++
        "reading; 3,600,000 ms after it = stop, 1 ms less = on",
      fun _ =>
      let n := { good (ok (count "good" 1)) with monos := [0, 0, 3600000] }
      let n' := { good (ok (count "good" 1)) with monos := [0, 0, 3599999] }
      errOf n == (["err fetch: rank passed its 3600 s deadline\n"], some 2) &&
        ((run n).1.filter (·.startsWith "http")).length == 1 &&
        (run n').2 == some 0),
    ("grow rank: F1 — the floor before any staging: below it = io, no staging, no request", fun _ =>
      let n := { good (ok (count "good" 1)) with frees := [.ok (1023 * 1048576)] }
      errOf n == (["err io: /g has 1023 MiB free, below the floor of 1024 MiB\n"], some 2) &&
        !(run n).1.contains "stage" &&
        quiet n),
    ("grow rank: F1 — the floor again at the commit: below it = io under the lock, no publish",
      fun _ =>
      let n := { good (ok (count "good" 1)) with frees := [.ok 4294967296, .ok 0] }
      errOf n == (["err io: /g has 0 MiB free, below the floor of 1024 MiB\n"], some 2) &&
        (run n).1.contains ("unlock " ++ lk) &&
        quiet n = false &&
        (run n).1.all fun e => !e.startsWith "publish" && e != "put"),
    ("grow rank: F1 — an unread figure = io; min_free_mib 0 passes 0 bytes", fun _ =>
      errOf { good (ok (count "good" 1)) with frees := [.error "EIO"] } ==
          (["err io: the free space of /g could not be read: EIO\n"], some 2) &&
        (run
              { good
                  (ok
                    (count "good"
                      1)) with
                config := .bytes "schema = 1\nmin_free_mib = 0\n".toUTF8
                frees := [.ok 0] }).2 ==
          some 0),
    ("grow rank: A2 + K3 — a snapshot file present with the same bytes = kept (the replace " ++
        "follows); other bytes = io, no replace; a fault = io",
      fun _ =>
      let b := snapOf [⟨1, "good"⟩] "ecosyste.ms npmjs.org package_names downloads 200"
      let d := sha b
      let base := good (ok (count "good" 1))
      (run { base with pub := .present (.bytes b) }).2 == some 0 &&
        (putOf { base with pub := .present (.bytes b) }).isSome &&
        errOf { base with pub := .present (.bytes .empty) } ==
          (["err io: /g/rankings/" ++ d ++ ".json holds other bytes\n"], some 2) &&
        (putOf { base with pub := .present (.bytes .empty) }).isNone &&
        errOf { base with pub := .fault "EROFS" } ==
          (["err io: /g/rankings/" ++ d ++ ".json could not be written: EROFS\n"], some 2)),
    ("grow rank: K + I7 — K's URLs + the candidate file's cap, as the contract spells them",
      fun _ =>
      pageUrl 200 ==
          "https://packages.ecosyste.ms/api/v1/registries/npmjs.org/package_names" ++
            "?sort=downloads&order=desc&per_page=200" &&
        windowUrl == "https://api.npmjs.org/downloads/point/last-week" &&
        (Req.batch ["a", "b"]).url W0 W1 ==
          "https://api.npmjs.org/downloads/point/2026-07-07:2026-07-13/a,b" &&
        (Req.single "@s/p").url W0 W1 ==
          "https://api.npmjs.org/downloads/point/2026-07-07:2026-07-13/@s%2fp" &&
        readCap (fileWorld "good\n" [(cu "good", ok (count "good" 1))]) "/w/c" "/w" "c" ==
          some 1048576),
    ("grow rank: A2 + S7 — a commit past S7's headroom = io before any publish or replace", fun u =>
      capRefuses u 66000),
    ("grow rank: A2 — the staging refused = io; an answer that is no plain name = internal",
      fun _ =>
      errOf { good (ok (count "good" 1)) with staged := .error "EACCES" } ==
          (["err io: a staging directory in /g/stage could not be created: EACCES\n"], some 2) &&
        ["", ".", "..", "a/b", "../x"].all fun u =>
          errOf { good (ok (count "good" 1)) with staged := .ok u } ==
            (["err internal: the staging answered outside its kind\n"], some 2)),
    ("grow rank: S5 — config.toml refused = its config line, before any read of the candidates",
      fun _ =>
      errOf { config := .bytes "schema = 2\n".toUTF8 } ==
          (["err config: /g/config.toml: schema: must be 1\n"], some 2) &&
        quiet { config := .bytes "schema = 2\n".toUTF8 }),
    ("grow rank: K1 — a candidate path's directory + name (bare, under the root, nested)", fun _ =>
      splitPath "c" == (".", "c") && splitPath "/c" == ("/", "c") &&
        splitPath "a/b/c" == ("a/b", "c") &&
        splitPath "/a/" == ("/a", ""))]

end GrowRankT
