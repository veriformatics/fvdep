import FvdepCore.Grow.Ranking
import FvdepCore.Grow.Run
import Std.Data.HashMap

/-! `fvdep-grow rank [--candidates <file>]` (contract `docs/contracts/U13-growth.md` K1–K3, I7, F1,
A2): S1's root, S5's settings, K1's candidates (a file's names, else the page fetched below), F1's
floor, one staging directory, the requests in order — each after K2's deadline check: the page, the
window, the counts —, the staging's removal issued, then A2's commit (F1 again, the snapshot
published once, the state's `ranking`, F3's sweep). Tiers: the readers, the requests + the ranking =
data (S6's encoder re-checks the snapshot; every reader of it decodes it again); the effect order +
the commit = kernel (`GrowRankClaims`). -/

namespace FvdepCore.Grow.Rank

open FvdepCore FvdepCore.Grow FvdepCore.Json

/-! ## K's bounds + URLs -/

/-- K1: the candidate page's cap (16 MiB). -/
def pageCap : Nat := 16777216

/-- K2: every other answer's cap (1 MiB). -/
def answerCap : Nat := 1048576

/-- K2: each request's time, in seconds. -/
def requestSecs : Nat := 60

/-- K2: the whole rank's deadline, in milliseconds of the monotonic clock. -/
def deadlineMs : Nat := 3600000

/-- K2: the unscoped names one count request holds at most. -/
def batchMax : Nat := 128

/-- K1: the candidate file's cap (1 MiB) + its most lines. -/
def fileCap : Nat := 1048576

def fileMax : Nat := 10000

/-- K1: the candidate page's prefix (I7: every URL is built from a fixed host prefix). -/
def pagePrefix : String := "https://packages.ecosyste.ms/api/v1/registries/npmjs.org/package_names"

/-- K1: the candidate page of `n` names. -/
def pageUrl (n : Nat) : String := pagePrefix ++ s!"?sort=downloads&order=desc&per_page={n}"

/-- K2: the download API's prefix (the window + the counts). -/
def pointPrefix : String := "https://api.npmjs.org/downloads/point/"

/-- K2: the window's request. -/
def windowUrl : String := pointPrefix ++ "last-week"

/-- K2: a name in a count URL (a scoped name's `/` as `%2f`). -/
def transport (n : String) : String :=
  String.ofList (n.toList.flatMap fun c => if c == '/' then ['%', '2', 'f'] else [c])

/-- K2: one count request — 2–128 unscoped names, or one name alone (unscoped or scoped). -/
inductive Req where
  | batch (names : List String)
  | single (name : String)

def Req.names : Req → List String
  | .batch ns => ns
  | .single n => [n]

/-- K2: the request's URL over the window `start..stop`. -/
def Req.url (start stop : String) (r : Req) : String :=
  pointPrefix ++ (start ++ ":" ++ stop ++ "/" ++ ",".intercalate (r.names.map transport))

/-- K2: the statuses a request accepts — a lone name may be unknown (404). -/
def Req.accepts : Req → List Nat
  | .batch _ => [200]
  | .single _ => [200, 404]

/-- `xs` in chunks of `k + 1` (the last one shorter). -/
def chunks (k : Nat) : List String → List (List String)
  | [] => []
  | x :: xs => (x :: xs.take k) :: chunks k (xs.drop k)
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- K2: a scoped name (`@<scope>/<name>`). -/
def isScoped (n : String) : Bool := n.toList.head? == some '@'

/-- K2: the count requests — the unscoped names in batches of up to 128 in candidate order (a
batch of one = a lone request), then each scoped name alone, in candidate order. -/
def requestsOf (names : List String) : List Req :=
  (chunks (batchMax - 1) (names.filter fun n => !isScoped n)).map
      (fun c =>
        match c with
        | [n] => .single n
        | ns => .batch ns) ++
    (names.filter isScoped).map .single

/-! ## The readers (data) -/

def jsonCause : String := "the answer is outside fvdep's JSON profile"

/-- K1: the page's elements from index `i` — each a string seen once; the npm transport names
(I1) kept in page order. -/
def pageGo : List Value → Nat → Std.HashSet String → List String → Except String (List String)
  | [], _, _, kept => .ok kept.reverse
  | .str s :: vs, i, seen, kept =>
    if seen.contains s then .error s!"element {i} repeats an earlier element"
    else pageGo vs (i + 1) (seen.insert s) (if Text.isTransportName s then s :: kept else kept)
  | _ :: _, i, _, _ => .error s!"element {i} is not a string"

/-- K1: the candidate page — a J array of strings, each once; its npm transport names (I1) in page
order, at least one. -/
def pageNames (b : ByteArray) : Except String (List String) :=
  match decode b with
  | .error _ => .error jsonCause
  | .ok (.arr vs) =>
    match pageGo vs 0 {} [] with
    | .error c => .error c
    | .ok [] => .error "no element is an npm package name"
    | .ok names => .ok names
  | .ok _ => .error "the answer is not a JSON array"

/-- K2: the last-week window — `{"downloads": <int ≥ 0>, "end": <date>, "start": <date>}`
exactly, the dates S6's (Gregorian, six days apart) → `(start, end)`. -/
def windowOf (b : ByteArray) : Except String (String × String) :=
  match decode b with
  | .error _ => .error jsonCause
  | .ok (.obj [("downloads", .int d), ("end", .str e), ("start", .str s)]) =>
    if d < 0 then .error "the window's downloads is negative"
    else
      if Text.sixDays s e then .ok (s, e)
      else .error s!"the window {s}..{e} is not seven days of the calendar"
  | .ok _ => .error "the answer is not a downloads window (downloads, end, start)"

/-- K2: one count object for `name` over `start..stop` — exactly `{"downloads": <int ≥ 0>, "end":
stop, "package": name, "start": start}` → its downloads. -/
def countOf (start stop name : String) (v : Value) : Except String Nat :=
  match v with
  | .obj [("downloads", .int d), ("end", .str e), ("package", .str p), ("start", .str s)] =>
    if d < 0 then .error s!"{name}: a negative count"
    else
      if p != name then .error s!"{name}: the count names {p}"
      else
        if s != start || e != stop then
          .error s!"{name}: the count covers {s}..{e}, not {start}..{stop}"
        else .ok d.toNat
  | _ => .error s!"{name}: not a download count"

/-- K2: a batch answer's members — `null` = unknown (left out), else a count. -/
def batchGo (start stop : String) :
    List (String × Value) → List (String × Nat) → Except String (List (String × Nat))
  | [], acc => .ok acc.reverse
  | (_, .null) :: ms, acc => batchGo start stop ms acc
  | (k, v) :: ms, acc =>
    match countOf start stop k v with
    | .error c => .error c
    | .ok d => batchGo start stop ms ((k, d) :: acc)

/-- K2: a count request's answer (its status `code`, its bytes) → the kept counts: a lone name
answered 404 = unknown; a batch = an object whose keys are exactly its names. -/
def countsOf (start stop : String) (r : Req) (code : Nat) (b : ByteArray) :
    Except String (List (String × Nat)) :=
  match r with
  | .single n =>
    if code == 404 then .ok []
    else
      match decode b with
      | .error _ => .error jsonCause
      | .ok v => (countOf start stop n v).map fun d => [(n, d)]
  | .batch ns =>
    match decode b with
    | .error _ => .error jsonCause
    | .ok (.obj ms) =>
      if ms.map (·.1) != ns.mergeSort fun a b => decide (a ≤ b) then
        .error "the answer names other packages than the request"
      else batchGo start stop ms []
    | .ok _ => .error "the answer is not a JSON object"

/-- K3: the kept counts as S6's entries — downloads descending, then the name ascending — the
first `size`. -/
def entriesOf (size : Nat) (kept : List (String × Nat)) : List Entry :=
  ((kept.map fun p => (⟨p.2, p.1⟩ : Entry)).mergeSort entryBefore).take size

/-- The bytes' LF-separated pieces, the last = what follows the last LF. -/
def pieces (bs : List UInt8) : List (List UInt8) := go bs [] []
where go : List UInt8 → List UInt8 → List (List UInt8) → List (List UInt8)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | x :: rest, cur, acc =>
      if x == 10 then go rest [] (cur.reverse :: acc) else go rest (x :: cur) acc

/-- K1: a candidate file's lines from line `i` — each nonempty, an npm transport name (I1), not
seen before, at most 10,000. -/
def fileGo :
    List (List UInt8) → Nat → Std.HashMap String Nat → List String → Except String (List String)
  | [], _, _, acc => .ok acc.reverse
  | l :: ls, i, seen, acc =>
    if fileMax < i then .error s!"line {i}: more than {fileMax} names"
    else
      if l.isEmpty then .error s!"line {i}: an empty line"
      else
        match String.fromUTF8? ⟨l.toArray⟩ with
        | some s =>
          if !Text.isTransportName s then .error s!"line {i}: not an npm package name"
          else
            match seen.get? s with
            | some k => .error s!"line {i}: repeats line {k}"
            | none => fileGo ls (i + 1) (seen.insert s i) (s :: acc)
        | none => .error s!"line {i}: not an npm package name"

/-- K1: a candidate file — one npm transport name (I1) per LF-ended line, each once, 1–10,000 —
else the first offending line's number + its cause. -/
def fileNames (b : ByteArray) : Except String (List String) :=
  let ps := pieces b.data.toList
  match fileGo ps.dropLast 1 {} [] with
  | .error c => .error c
  | .ok names =>
    if ps.getLast?.any (!·.isEmpty) then .error s!"line {ps.length}: no final line break"
    else if names.isEmpty then .error "no package names" else .ok names

/-! ## One request (I7 + K2) -/

def fetchLine (url cause : String) : String := s!"fetch: {url}: {cause}"

def deadlineLine : String := "fetch: rank passed its 3600 s deadline"

/-- An ASCII digit's value. -/
def digitOf (x : UInt8) : Option Nat :=
  if 48 ≤ x.toNat ∧ x.toNat ≤ 57 then some (x.toNat - 48) else none

/-- I7: curl's written status — exactly three ASCII digits → its value + its text. -/
def statusOf (b : ByteArray) : Option (Nat × String) :=
  match b.data.toList with
  | [x, y, z] =>
    match digitOf x, digitOf y, digitOf z with
    | some a, some c, some d =>
      some (100 * a + 10 * c + d, String.ofList ([x, y, z].map fun u => Char.ofNat u.toNat))
    | _, _, _ => none
  | _ => none

/-- I7: curl's stderr — its first line, when nonempty. -/
def firstLine (err : ByteArray) : Option String :=
  match (Index.Command.textOfBytes err).splitOn "\n" with
  | l :: _ => if l.isEmpty then none else some l
  | [] => none

/-- I7 + K2: curl's run → the status when `accept` holds it, else the cause: a start failure, the
backstop (time or output), a signal, a nonzero exit (curl's first stderr line, else its exit
code), no three-digit status, or another status (`HTTP <code>`). -/
def statusCause (accept : List Nat) : HttpObs → Except String Nat
  | .unstarted why => .error s!"curl could not start: {why}"
  | .ran exit killed out err =>
    if killed then .error "curl passed its time or output bound"
    else
      match exit with
      | none => .error "curl was ended by a signal"
      | some 0 =>
        match statusOf out with
        | none => .error "curl wrote no HTTP status"
        | some (c, t) => if accept.contains c then .ok c else .error s!"HTTP {t}"
      | some n =>
        match firstLine err with
        | some l => .error l
        | none => .error s!"curl exited with code {n}"

/-- I7: the staged answer's read (U5 S1, at most `cap` bytes) → its bytes (absent = curl wrote no
body), else the cause. -/
def bodyCause (cap : Nat) : FvdepCore.Project.FileObs → Except String ByteArray
  | .bytes b => .ok b
  | .absent => .ok .empty
  | .tooLarge => .error s!"the answer passes {cap} bytes"
  | .nonregular _ => .error "the staged answer is not a regular file"
  | .fault why => .error s!"the staged answer could not be read: {why}"

/-- I7: the staged answer's name in the staging directory. -/
def answerName : String := "answer"

/-- I3 + I4 + I7: one request in the staging `dir` — curl (`secs` seconds, at most `cap` bytes,
the accepted statuses `accepts`), the answer's read (at most `cap` bytes) → its bytes, else the
cause. -/
def request (cap secs : Nat) (accepts : List Nat) (dir url : String) :
    Plan (Except String ByteArray) :=
  ask (.http url cap secs dir) Response.http? (.pure (.error (internalText "curl"))) fun o =>
    match statusCause accepts o with
    | .error c => .pure (.error c)
    | .ok _ =>
      .step (.file dir answerName cap) fun
        | .file fo => .pure (bodyCause cap fo)
        | _ => .pure (.error (internalText "the answer's read"))

/-- One request (K2 + I7): K2's deadline (`mono` against `t0`), curl into `<dir>/answer`, its
status (`accept`), the answer's read (at most `cap` bytes), then `k` with the status + bytes. -/
def get {α : Type} (dir : String) (t0 : Nat) (url : String) (cap : Nat) (accept : List Nat)
    (k : Nat → ByteArray → Plan (Except Outcome α)) : Plan (Except Outcome α) :=
  ask .mono Response.mono? (.pure (.error (refusal [internalText "the monotonic clock"]))) fun t =>
    if t0 + deadlineMs ≤ t then .pure (.error (refusal [deadlineLine]))
    else
      ask (.http url cap requestSecs dir) Response.http?
        (.pure (.error (refusal [internalText "curl"]))) fun o =>
        match statusCause accept o with
        | .error c => .pure (.error (refusal [fetchLine url c]))
        | .ok code =>
          .step (.file dir answerName cap) fun
            | .file fo =>
              match bodyCause cap fo with
              | .error c => .pure (.error (refusal [fetchLine url c]))
              | .ok b => k code b
            | _ => .pure (.error (refusal [internalText "the answer's read"]))

/-! ## The fetch -/

/-- K2: each count request in order, its kept counts appended. -/
def counts (dir : String) (t0 : Nat) (start stop : String) :
    List Req → List (String × Nat) → Plan (Except Outcome (List (String × Nat)))
  | [], acc => .pure (.ok acc)
  | r :: rs, acc =>
    get dir t0 (r.url start stop) answerCap r.accepts fun code b =>
      match countsOf start stop r code b with
      | .error c => .pure (.error (refusal [fetchLine (r.url start stop) c]))
      | .ok ks => counts dir t0 start stop rs (acc ++ ks)

/-- K's fetched data: the window + the kept counts (name, downloads). -/
structure Fetched where
  start : String
  stop : String
  kept : List (String × Nat)

/-- K2: the window, then the counts of `names`. -/
def window (dir : String) (t0 : Nat) (names : List String) : Plan (Except Outcome Fetched) :=
  get dir t0 windowUrl answerCap [200] fun _ b =>
    match windowOf b with
    | .error c => .pure (.error (refusal [fetchLine windowUrl c]))
    | .ok (s, e) =>
      (counts dir t0 s e (requestsOf names) []).bind fun
        | .error o => .pure (.error o)
        | .ok kept => .pure (.ok ⟨s, e, kept⟩)

/-- K1's candidates: the page (fetched in the staging) or a file's names + its bytes' SHA-256. -/
inductive Cands where
  | page
  | file (names : List String) (digest : String)

/-- K1: the snapshot's `source` text. -/
def Cands.text (size : Nat) : Cands → String
  | .page => s!"ecosyste.ms npmjs.org package_names downloads {size}"
  | .file _ d => s!"file {d}"

/-- K1 + K2 in the staging directory `dir`: the monotonic clock read first (`t0`), the page (when
the candidates are not a file's), the window, the counts. -/
def fetch (dir : String) (size : Nat) (src : Cands) : Plan (Except Outcome Fetched) :=
  ask .mono Response.mono? (.pure (.error (refusal [internalText "the monotonic clock"]))) fun t0 =>
    match src with
    | .file names _ => window dir t0 names
    | .page =>
      get dir t0 (pageUrl size) pageCap [200] fun _ b =>
        match pageNames b with
        | .error c => .pure (.error (refusal [fetchLine (pageUrl size) c]))
        | .ok names => window dir t0 names

/-! ## K1's candidate file -/

/-- A path's directory (`.` for a bare name, `/` right under the root) + its last component. -/
def splitPath (f : String) : String × String :=
  match f.toList.reverse.span (· != '/') with
  | (name, []) => (".", String.ofList name.reverse)
  | (name, _ :: dir) =>
    (if dir.isEmpty then "/" else String.ofList dir.reverse, String.ofList name.reverse)

/-- K1: `--candidates <f>`'s read (U5 S1, at most 1 MiB) → its names + its bytes' digest, else the
refusal (a line's: `candidates: <f>: …`; the read's: `io`). -/
def fileSource (sha : ByteArray → String) (f : String) :
    FvdepCore.Project.FileObs → Except Outcome Cands
  | .bytes b =>
    match fileNames b with
    | .ok names => .ok (.file names (sha b))
    | .error cause => .error (refusal [s!"candidates: {f}: {cause}"])
  | .absent => .error (refusal [s!"io: the candidate file {f} does not exist"])
  | .nonregular k =>
    .error
      (refusal
        [if k == .link then s!"io: the candidate file {f} is a link"
          else s!"io: the candidate file {f} is not a regular file"])
  | .tooLarge => .error (refusal [s!"io: the candidate file {f} is larger than 1 MiB"])
  | .fault why => .error (refusal [s!"io: the candidate file {f} could not be read: {why}"])

/-- K1: the candidates — the page, or the names of the file `f` (one read). -/
def candidates (sha : ByteArray → String) : Option String → Plan (Except Outcome Cands)
  | none => .pure (.ok .page)
  | some f =>
    .step (.file (splitPath f).1 (splitPath f).2 fileCap) fun
      | .file o => .pure (fileSource sha f o)
      | _ => .pure (.error (refusal [internalText "the candidate file's read"]))

/-! ## The commit (K3 + A2) -/

def noCountLine : String := "no candidate has a download count"

def snapshotText (e : Doc.DocError) : String :=
  s!"internal: the ranking snapshot could not be encoded ({e.render})"

/-- K3's result line (the snapshot named by its digest's first 12 characters). -/
def rankedLine (k : Nat) (start stop d : String) : String :=
  s!"Ranked {k} npm packages by downloads {start}..{stop} " ++
    s!"(snapshot {String.ofList (d.toList.take 12)})"

/-- K3's snapshot of the kept counts at the commit's clock reading (`fetched` = now). -/
def snapshotOf (size : Nat) (source : String) (f : Fetched) (now : Nat) : Snapshot :=
  { entries := entriesOf size f.kept
    fetched := now
    periodEnd := f.stop
    periodStart := f.start
    source }

/-- K3 at the commit: the snapshot's canonical bytes published once as `<root>/rankings/<sha>.json`,
the state's `ranking` = that digest; an encoding refusal = internal. -/
def rankDecide (sha : ByteArray → String) (root : String) (size : Nat) (source : String)
    (f : Fetched) (st : State) (now : Nat) : Decision :=
  match encodeSnapshot (snapshotOf size source f now) with
  | .error e => .stop [snapshotText e] 2
  | .ok b =>
    .write { st with ranking := some (sha b) } [.file (root ++ "/rankings") (sha b ++ ".json") b]
      [rankedLine (snapshotOf size source f now).entries.length f.start f.stop (sha b)]

/-! ## The plan -/

/-- The staging directory of the answer `u`. -/
def stageDir (root u : String) : String := root ++ "/stage/" ++ u

/-- A2: the staging's answer = one plain component (no `/`, nonempty, neither `.` nor `..`). -/
def plainName (u : String) : Bool := plainComp u.toList && !u.toList.contains '/'

def stageText (root why : String) : String :=
  s!"io: a staging directory in {root}/stage could not be created: {why}"

/-- K after the fetch: the staging's removal issued (on every path), then K3 — none kept = its
refusal, else A2's commit (F1's floor again, F3's sweep). -/
def settle (sha : ByteArray → String) (root dir : String) (cfg : Config) (src : Cands)
    (r : Except Outcome Fetched) : Plan Outcome :=
  .step (.grow (.unstage dir)) fun _ =>
    match r with
    | .error o => .pure o
    | .ok f =>
      if f.kept.isEmpty then .pure (refusal [noCountLine])
      else
        commit root ⟨some cfg.minFree, true⟩
          (rankDecide sha root cfg.rankingSize (src.text cfg.rankingSize) f)

/-- K after F1: the staging (its answer a plain name), the fetch in it, then `settle`. -/
def staged (sha : ByteArray → String) (root : String) (cfg : Config) (src : Cands) : Plan Outcome :=
  ask (.stage root) Response.staged? (.pure (refusal [internalText "the staging"])) fun
    | .error why => .pure (refusal [stageText root why])
    | .ok u =>
      if plainName u then
        (fetch (stageDir root u) cfg.rankingSize src).bind
          (settle sha root (stageDir root u) cfg src)
      else .pure (refusal [internalText "the staging"])

/-- K over the state root: S5's settings, K1's candidates, F1's floor, then `staged`. -/
def run (sha : ByteArray → String) (file : Option String) (root : String) : Plan Outcome :=
  withConfig root .pure fun cfg =>
    (candidates sha file).bind fun
      | .error o => .pure o
      | .ok src => floorThen root cfg.minFree .pure (staged sha root cfg src)

/-- `fvdep-grow rank [--candidates <file>]`: S1's root (created when absent), `run`, the writes. -/
def plan (sha : ByteArray → String) (file : Option String) : Plan UInt32 :=
  (rooted true).bind fun
    | .dir root => (run sha file root).bind emit
    | .absent _ => emit (refusal [internalText "the root"])
    | .stop o => emit o

end FvdepCore.Grow.Rank
