import FvdepCore.Grow.Base
import FvdepCore.Grow.Registry

/-! `fvdep-grow next` (contract `docs/contracts/U13-growth.md` C3, E1–E5, I2, I5, I7, G2, B6):
read-only — S1's root (absent = the empty state, nothing created), S4's state, S5's settings, S6's
current snapshot, the clock (B6), then E5's selection driven: its local checks decide at once; else
G2's base (`index.json` at the growth repository's `main`: `Base.read`, `planWith`'s parameter),
then each new registry request (I5) in one staging directory under `<state>/stage` (no floor: `next`
keeps nothing; the staging's removal issued once created, whatever the requests answered). The
lines: an expired open attempt's, the skips, the result (`NEXT …` | `NOTHING TO DO: …`), exit 0; a
transport fault = its `fetch` line alone (exit 2, stdout empty). -/

namespace FvdepCore.Grow.Next

open FvdepCore FvdepCore.Grow FvdepCore.Index

/-! ## The lines (C3, E4, E5: tested presentation) -/

/-- E4: a skip's reason. -/
def skipText : Skip → String
  | .unavailable => "unavailable: no such version"
  | .unsupported c => s!"unsupported: {c}"
  | .admitted m => s!"admitted at attempt {m}"
  | .declined m => s!"declined at attempt {m}"
  | .backoff e => s!"in backoff until {Library.utcText e}"
  | .listed k => s!"listed: the library lists {k}"

/-- E5: a skipped candidate's line. -/
def skipLine (p : Cand × Skip) : String := s!"skip {p.1.target.text}: {skipText p.2}"

/-- A3: where a candidate came from. -/
def srcText : Cand → String
  | .queued .. => "queue"
  | .ranked _ => "ranking"

/-- C3 + E5: why nothing starts (a choice + a fault have no such reason). -/
def whyText : Res Registry.Doc → String
  | .live a => s!"attempt {a.n} ({a.target}) is live until {Library.utcText a.lease}"
  | .budget (.budget u d) => s!"budget ({u} of {d} minutes used today)"
  | .budget .dayEnds => "the UTC day ends in under a minute"
  | .empty => "no ranking snapshot and an empty queue"
  | .limit k j => s!"resolve limit {k} reached ({j} candidates walked)"
  | .none q r => s!"no eligible candidate ({q} queued, {r} ranked)"
  | .pick .. | .fault .. => ""

/-- C3 + E5: the result's line at `now` (a fault's = its `fetch` line). -/
def resText (now : Nat) : Res Registry.Doc → String
  | .pick c key r _ =>
    s!"NEXT {key} ({srcText c}, {r} minutes until {Library.utcText (now + 60 * r)})"
  | .fault r c => Rank.fetchLine (Registry.url r) c
  | res => "NOTHING TO DO: " ++ whyText res

/-- C3: an expired open attempt's line (A1: read as `superseded` at its lease). -/
def expiredLine (a : Attempt) : String :=
  s!"attempt {a.n} ({a.target}) passed its cutoff at {Library.utcText a.lease}: " ++
    "the next committing start records it superseded"

/-- C3: the open attempts past their lease at `now` (S4 (2): at most one). -/
def expired (st : State) (now : Nat) : List Attempt :=
  st.attempts.filter fun a => a.ended.isNone && decide (a.lease ≤ now)

open FvdepCore.Json (Value) in
/-- Interface §6's `fvdep-grow next` result: the open attempts past their lease (`late`), the
choice at `now` or why there is none, the skips. -/
def facts (late : List Attempt) (now : Nat) (o : Out Registry.Doc) : List (String × Value) :=
  let choice : Value :=
    match o.res with
    | .pick c key r _ =>
      .obj
        [("cutoff", .str (Library.utcText (now + 60 * r))), ("minutes", .int r),
          ("source", .str (srcText c)), ("target", .str key)]
    | _ => .null
  let why : Value :=
    match o.res with
    | .pick .. | .fault .. => .null
    | res => .str (whyText res)
  [("expired",
      .arr
        (late.map fun a =>
          .obj
            [("cutoff", .str (Library.utcText a.lease)), ("n", .int a.n),
              ("target", .str a.target)])),
    ("next", choice), ("nothing", why),
    ("skipped",
      .arr
        (o.skips.map fun p =>
          .obj
            [("reason", .str (FvdepCore.Doc.clip (skipText p.2))),
              ("target", .str p.1.target.text)]))]

/-- Interface §6: `fvdep-grow next --json` (its default result = a stop's). -/
def asJson (json : Bool) : Option JsonAs :=
  if json then
    some
      ⟨.growNext, [("expired", .arr []), ("next", .null), ("nothing", .null), ("skipped", .arr [])]⟩
  else none

/-- C3 + C2: the selection's outcome as lines — a fault = its `fetch` line on stderr alone (exit
2); else the expired attempt's line, the skips, the result (exit 0). -/
def report (st : State) (now : Nat) (o : Out Registry.Doc) : Outcome :=
  match o.res with
  | .fault r c => refusal [Rank.fetchLine (Registry.url r) c]
  | res =>
    ⟨(expired st now).map expiredLine ++ o.skips.map skipLine ++ [resText now res], [], 0,
      facts (expired st now) now o⟩

/-! ## The requests (I2, I5, I7) -/

/-- I2 + I5 + I7: one registry request in the staging `dir` — curl (200 | 404), the answer's read
(at most 16 MiB), E2's typed answer; curl's failure or the read's = `fault` (its cause). -/
def fetchAnswer (dir : String) (r : Req) : Plan (Answer Registry.Doc) :=
  ask (.http (Registry.url r) Registry.cap Registry.secs dir) Response.http?
    (.pure (.fault (internalText "curl"))) fun o =>
    match Rank.statusCause Registry.accepts o with
    | .error c => .pure (.fault c)
    | .ok code =>
      .step (.file dir Rank.answerName Registry.cap) fun
        | .file fo =>
          match Rank.bodyCause Registry.cap fo with
          | .error c => .pure (.fault c)
          | .ok b => .pure (Registry.answerOf r.pkg code b)
        | _ => .pure (.fault (internalText "the answer's read"))

/-- E5 driven over the base `b`: each request fetched in the staging `dir` (`fetchAnswer`) + its
answer recorded, newest first (A3's redo seeds its walk with them); a `base` step reads `b` again
(none comes after the first: `selectShape`). -/
def drive (dir : String) (b : IndexFile) :
    Sel Registry.Doc →
      List (Req × Answer Registry.Doc) → Plan (Out Registry.Doc × List (Req × Answer Registry.Doc))
  | .done o, acc => .pure (o, acc)
  | .base k, acc => drive dir b (k b) acc
  | .ask r k, acc => (fetchAnswer dir r).bind fun a => drive dir b (k a) ((r, a) :: acc)

/-- E5 past the base `b`: decided = no staging; else one staging directory (its answer a plain
name), the requests driven in it, then the staging's removal issued. -/
def requests (root : String) (b : IndexFile) :
    Sel Registry.Doc → Plan (Except Outcome (Out Registry.Doc))
  | .done o => .pure (.ok o)
  | s =>
    ask (.stage root) Response.staged? (.pure (.error (refusal [internalText "the staging"]))) fun
      | .error why => .pure (.error (refusal [Rank.stageText root why]))
      | .ok u =>
        if Rank.plainName u then
          (drive (Rank.stageDir root u) b s []).bind fun r =>
            .step (.grow (.unstage (Rank.stageDir root u))) fun _ => .pure (.ok r.1)
        else .pure (.error (refusal [internalText "the staging"]))

/-- G2's base handed to a selection waiting on it (any other is passed on). -/
def withBase (b : IndexFile) : Sel Registry.Doc → Sel Registry.Doc
  | .base k => k b
  | s => s

/-! ## The plan -/

/-- E5 at `now`: a local result at once; else G2's base (`base`), then `requests`; the lines. -/
def selectRun (base : Plan (Except Outcome IndexFile)) (root : String) (cfg : Config) (st : State)
    (snap : Option Snapshot) (now : Nat) : Plan Outcome :=
  match select cfg st snap now [] with
  | .done o => .pure (report st now o)
  | s =>
    base.bind fun
      | .error o => .pure o
      | .ok b =>
        (requests root b (withBase b s)).bind fun
          | .error o => .pure o
          | .ok o => .pure (report st now o)

/-- B6 + E5: the clock (its reading against the state's latest time + S4's last `<t>`), then
`selectRun`. -/
def atNow (base : Plan (Except Outcome IndexFile)) (root : String) (cfg : Config) (st : State)
    (snap : Option Snapshot) : Plan Outcome := clockThen st .pure (selectRun base root cfg st snap)

def snapMissingText (root d : String) : String :=
  s!"io: the ranking snapshot {root}/rankings/{d}.json does not exist"

/-- A damaged snapshot's line (`why` names `rankings/<d>.json` itself: `readSnapshot`). -/
def snapDamagedText (root why : String) : String := s!"io: the ranking snapshot {root}/{why}"

/-- S6: the snapshot `ranking` names (none: no snapshot) — its read (U5 S1, at most 16 MiB);
absent or damaged = `io` naming its path. -/
def withSnapshot (sha : ByteArray → String) (root : String) (st : State)
    (k : Option Snapshot → Plan Outcome) : Plan Outcome :=
  match st.ranking with
  | none => k none
  | some d =>
    .step (.file (root ++ "/rankings") (d ++ ".json") rankingCap) fun
      | .file o =>
        match readSnapshot sha d o with
        | .valid s => k (some s)
        | .absent => .pure (refusal [snapMissingText root d])
        | .damaged why => .pure (refusal [snapDamagedText root why])
      | _ => .pure (refusal [internalText "the snapshot's read"])

/-- C3 over the state root: S4's state (absent = the empty state; damaged = `io`), S5's settings,
S6's snapshot, then `atNow`. -/
def run (sha : ByteArray → String) (base : String → Plan (Except Outcome IndexFile))
    (root : String) : Plan Outcome :=
  withState root .pure fun _ st =>
    withConfig root .pure fun cfg => withSnapshot sha root st (atNow (base root) root cfg st)

/-- `fvdep-grow next` over the base read `base` (`plan`'s: G2's): S1's root (absent = the empty
state with every default, nothing created), `run`, the writes. -/
def planWith (sha : ByteArray → String) (base : String → Plan (Except Outcome IndexFile))
    (json : Bool := false) : Plan UInt32 :=
  overRoot false (fun root => atNow (base root) root Config.defaults State.empty none)
    (run sha base) (asJson json)

/-- `fvdep-grow next` (C3): `planWith` over G2's base read (`Base.read`: `index.json` at the
growth repository's `main`). -/
def plan (sha : ByteArray → String) (json : Bool := false) : Plan UInt32 :=
  planWith sha Base.read json

end FvdepCore.Grow.Next
