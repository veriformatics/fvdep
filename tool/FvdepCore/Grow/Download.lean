import FvdepCore.Grow.Overview
import FvdepCore.Grow.Start

/-! `fvdep-grow input <n> <url>` = one input downloaded into attempt `n` (contract
`docs/contracts/U13-growth.md` A2, A4, A7, B6, F1–F3, I4, I7): S1's root (created when absent); the
preflight — S4's state (damaged = `io`; absent = the empty state), S5's settings, the clock (B6),
then attempt `n` open + live at that reading with a free input slot (A4's first check + A7's 16
slots: a refusal makes no request) —; F3's listings of the attempt's `inputs/`, `record/` +
`record/files/`; F1's floor, one staging directory holding I4's request (64 MiB, 300 s, 200 alone),
the staging's removal issued; then A2's commit: under the lock A7's change at the commit's clock
reading (`step`'s `.input`: the fence again, the slots, a fresh name), the attempt's unnamed files
removed (F3), `inputs/` ensured, the input put in `inputs/<k>-<seg>`, the state, then its line. The
input's time = the commit's clock reading; its URL = the operator's, whole. -/

namespace FvdepCore.Grow.Download

open FvdepCore FvdepCore.Grow

/-! ## The request (I4, I7) + the name (A7) -/

/-- I4: an input's cap (64 MiB). -/
def inputCap : Nat := 67108864

/-- I7: an input's time (seconds). -/
def inputSecs : Nat := 300

/-- I4: an input request accepts HTTP 200 alone. -/
def inputAccepts : List Nat := [200]

/-- A7: the URL's last path segment — after `https://` + the authority (up to the first `/`, `?` or
`#`), the query + fragment stripped, the text after the path's last `/` (no path = none) — with its
characters outside S4's name class dropped, cut to 100 bytes; `input` when nothing is left. -/
def segOf (url : String) : String :=
  let rest :=
    ((Text.afterPrefix Text.httpsChars url.toList).getD []).takeWhile fun c => c != '?' && c != '#'
  let last := ((rest.dropWhile (· != '/')).reverse.takeWhile (· != '/')).reverse
  let kept := (last.filter Text.nameChar).take 100
  if kept.isEmpty then "input" else String.ofList kept

/-- A7: input `k`'s file name (`k` = its 1-based position in the attempt's inputs). -/
def nameOf (k : Nat) (url : String) : String := s!"{k}-{segOf url}"

def slotsText (n : Nat) : String := s!"io: attempt {n} holds 16 inputs"

def namedText (n : Nat) (name : String) : String :=
  s!"io: attempt {n} already holds an input named {name}"

/-- A7's line. -/
def line (name h : String) (size : Nat) : String := s!"Input {name} sha256 {h} ({size} bytes)"

/-! ## The checks + the commit (A2, A4, A7, F3) -/

/-- A4's first check + A7's slots at the preflight's clock reading `now`: attempt `n` open + live
with fewer than 16 inputs; else its line (no request follows). -/
def admits (st : State) (n now : Nat) : Except String Attempt :=
  match fence false st.attempts n now with
  | .error s => .error (fenceText n s)
  | .ok a => if a.inputs.length < 16 then .ok a else .error (slotsText n)

/-- F3 at the commit: attempt `a`'s unnamed entries of its listed directories `d`, each one removal
below the root — a name that is not UTF-8 text stays (`status` reports it). -/
def removals (a : Attempt) (d : Overview.Dirs) : List Op :=
  (Overview.attemptStrays a d).filterMap fun
    | .path dir name => (String.fromUTF8? ⟨name.toArray⟩).map fun s => .remove (dir ++ [s])
    | .ref _ => none

/-- A7 at the commit (the re-read state `st`, B6's reading `now`): input `k` (= attempt `n`'s inputs
+ 1) named `<k>-<seg>`, stored at `now` (its size, its SHA-256 `h`, the URL whole); `step`'s
`.input` (the fence, the 16 slots, a fresh name) + the change; the attempt's unnamed files removed
(judged against the next state's attempt: the new input named), `inputs/` ensured, the input put,
the next state + its line. -/
def decide (cfg : Config) (n : Nat) (url : String) (b : ByteArray) (h : String) (d : Overview.Dirs)
    (st : State) (now : Nat) : Choice :=
  let k := ((st.attempts.find? (·.n == n)).map (·.inputs.length)).getD 0 + 1
  let name := nameOf k url
  match step cfg st now (.input n (.stored now b.size name h url)) with
  | .error (.fenced _ s) => .stop [fenceText n s] 2
  | .error (.inputs _) => .stop [slotsText n] 2
  | .error (.names _) => .stop [namedText n name] 2
  | .error _ => .stop [internalText "the input"] 2
  | .ok next =>
    let dir := ["attempts", toString n, "inputs"]
    match next.attempts.find? (·.n == n) with
    | some a => .write next (removals a d ++ [.mkdir dir, .put dir name b]) [] [line name h b.size]
    | none => .stop [internalText "the attempt"] 2

/-! ## The plan -/

/-- A7 past the request in the staging `dir`: the staging's removal issued, then a failure = its
`fetch` line; else A2's commit (every read its premise) deciding `decide` over the bytes + their
SHA-256. -/
def fetched (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (url : String)
    (d : Overview.Dirs) (dir : String) (r : Except String ByteArray) : Plan Outcome :=
  Start.unstageThen dir <|
    match r with
    | .error c => .pure (refusal [Rank.fetchLine url c])
    | .ok b =>
      commitOn root ⟨some cfg.minFree, true⟩ (fun _ => true)
        (.pure (refusal [internalText "the state's read"])) (decide cfg n url b (sha b) d)

/-- A7 past the staging's answer: its fault = `io`; a name that is not plain = internal; else I4's
request in it, then `fetched`. -/
def stagedIn (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (url : String)
    (d : Overview.Dirs) : Except String String → Plan Outcome
  | .error why => .pure (refusal [Rank.stageText root why])
  | .ok u =>
    if Rank.plainName u then
      (Rank.request inputCap inputSecs inputAccepts (Rank.stageDir root u) url).bind
        (fetched sha root cfg n url d (Rank.stageDir root u))
    else .pure (refusal [internalText "the staging"])

/-- A7 past the preflight: F3's listings of attempt `n`'s directories, F1's floor, one staging
directory, then `stagedIn`. -/
def admitted (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (url : String) :
    Plan Outcome :=
  Overview.dirsOf root n fun d =>
    floorThen root cfg.minFree .pure <|
      ask (.stage root) Response.staged? (.pure (refusal [internalText "the staging"]))
        (stagedIn sha root cfg n url d)

/-- A7's preflight over the state `st`: S5's settings, the clock (B6), `admits` at its reading (a
refusal = its line), then `admitted`. -/
def fromState (sha : ByteArray → String) (root : String) (n : Nat) (url : String) (st : State) :
    Plan Outcome :=
  withConfig root .pure fun cfg =>
    ask .now Response.now? (.pure (refusal [internalText "the clock"])) fun now =>
      match clockStop st now with
      | some m => .pure (refusal [m])
      | none =>
        match admits st n now with
        | .error l => .pure (refusal [l])
        | .ok _ => admitted sha root cfg n url

/-- A7 over the state root: S4's state (damaged = `io`; absent = the empty state), then
`fromState`. -/
def run (sha : ByteArray → String) (root : String) (n : Nat) (url : String) : Plan Outcome :=
  .step (.file root "state.json" stateCap) fun
    | .file o =>
      match readState o with
      | .damaged why => .pure (refusal [damagedText root why])
      | .absent => fromState sha root n url State.empty
      | .valid st => fromState sha root n url st
    | _ => .pure (refusal [internalText "the state's read"])

/-- `fvdep-grow input <n> <url>` (A7): S1's root (created when absent), `run`, the writes. -/
def plan (sha : ByteArray → String) (n : Nat) (url : String) : Plan UInt32 :=
  (rooted true).bind fun
    | .dir root => (run sha root n url).bind emit
    | .absent _ => emit (refusal [internalText "the root"])
    | .stop o => emit o

end FvdepCore.Grow.Download
