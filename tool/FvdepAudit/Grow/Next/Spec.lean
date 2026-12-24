import FvdepAudit.Grow.Rank.Spec
import FvdepAudit.Grow.Select.Spec
import FvdepCore.Grow.Next

/-! `fvdep-grow next` written apart (contract `docs/contracts/U13-growth.md` C3, E5, G2, I5, I7, B6,
S1, S4–S6): a run = S1's root (absent = the empty state with every default, nothing created), S4's
state read, S5's settings (`ConfigRun`), S6's snapshot (`SnapRun`), the clock (B6: `NowRun`), then
E5's local result (`localS`: decided before any base read or request) or G2's base read, then the
selection over the base + the run's answers (`SelectS` from no earlier answer: `SelRun`) — each
request in one staging directory (`ReqsRun`), the staging's removal issued —; the lines (`report`) +
the writes (`NextRun`). Shared with the shipped code: G2's base read (data tier, tested; its git
runs = `GitReadAt`, `baseAllowed`), one registry request (`fetchAnswer`: its effects + outcome =
`AnswerRun`, `fetchShape`; the document's reading = data tier, tested), the result's lines (`report`
= `nextLinesS`, `nextReport`; the texts = tested presentation), the literals + small readings
`GrowPinClaims` pin. -/

namespace FvdepAudit.Grow.Next.Spec

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Select.Spec
  FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec

/-- E5's local result over the settled state, as `SelectS`'s first three cases: a live attempt,
then B2's stop, then E2's empty check; none = the walk (after the base). -/
def localS (c : Config) (st : State) (now : Nat) : Option (Out Registry.Doc) :=
  match liveS now st with
  | some a => some ⟨[], .live a⟩
  | none =>
    match budgetS c (st.attempts.map (settledS now)) now with
    | .error s => some ⟨[], .budget s⟩
    | .ok _ => if st.queue = [] ∧ st.ranking = none then some ⟨[], .empty⟩ else none

/-- Interface §6: the choice as data — its target, where it came from, its minutes + its cutoff (the
minutes past `now`); null while nothing starts. -/
def choiceS (now : Nat) : Res Registry.Doc → FvdepCore.Json.Value
  | .pick c key minutes _ =>
    .obj
      [("cutoff", .str (Library.utcText (now + 60 * minutes))), ("minutes", .int minutes),
        ("source",
          .str
            (match c with
            | .queued .. => "queue"
            | .ranked _ => "ranking")),
        ("target", .str key)]
  | _ => .null

/-- Interface §6: why nothing starts (`whyText`: tested presentation); null beside a choice + a
transport fault. -/
def nothingS : Res Registry.Doc → FvdepCore.Json.Value
  | .pick .. => .null
  | .fault .. => .null
  | .live a => .str (whyText (.live a))
  | .budget s => .str (whyText (.budget s))
  | .empty => .str (whyText .empty)
  | .limit k j => .str (whyText (.limit k j))
  | .none q r => .str (whyText (.none q r))

/-- Interface §6's `fvdep-grow next` result written apart: each open attempt past its lease
(`late`), the choice, why there is none, each skip with its reason, in order. -/
def nextS (late : List Attempt) (now : Nat) (o : Out Registry.Doc) :
    List (String × FvdepCore.Json.Value) :=
  [("expired",
      .arr
        (late.map fun a =>
          .obj
            [("cutoff", .str (Library.utcText a.lease)), ("n", .int a.n),
              ("target", .str a.target)])),
    ("next", choiceS now o.res), ("nothing", nothingS o.res),
    ("skipped",
      .arr
        (o.skips.map fun p =>
          .obj
            [("reason", .str (FvdepCore.Doc.clip (skipText p.2))),
              ("target", .str p.1.target.text)]))]

/-- Interface §6: `--json` = the `fvdep-grow next` envelope; a stop = no member set. -/
def nextAsS (json : Bool) : Option JsonAs :=
  if json then
    some
      ⟨.growNext, [("expired", .arr []), ("next", .null), ("nothing", .null), ("skipped", .arr [])]⟩
  else none

/-- C3 + C2: the outcome's lines written apart — a fault = its `fetch` line on stderr alone, exit 2;
else on stdout each open attempt's past its lease at `now`, each skip's in order, the result's, exit
0, its typed result over the same three (`nextS`; the texts shared: tested presentation). -/
def nextLinesS (st : State) (now : Nat) (o : Out Registry.Doc) : Outcome :=
  match o.res with
  | .fault r c => ⟨[], [Rank.fetchLine (Registry.url r) c], 2, []⟩
  | res =>
    let late := st.attempts.filter fun a => a.ended = none ∧ a.lease ≤ now
    ⟨late.map expiredLine ++ o.skips.map skipLine ++ [resText now res], [], 0, nextS late now o⟩

/-- I2 + I5 + I7: one registry request of `r` in `dir` answered `a` — one curl run (16 MiB, 60 s);
status 200 or 404 (`StatusS`) = one read of its answer (at most 16 MiB) → the typed answer
(`Registry.answerOf`: data tier), or a fault for a read that gives none; any other end = a fault,
nothing read. -/
def AnswerRun (dir : String) (r : Req) (evs : Evs) (a : Answer Registry.Doc) : Prop :=
  Asked (.http (Registry.url r) 16777216 60 dir) Grow.Response.http evs fun o rest =>
    (∃ code fo,
        StatusS [200, 404] o code ∧
          rest = [(.file dir "answer" 16777216, .file fo)] ∧
          ((∃ b, BodyS fo b ∧ a = Registry.answerOf r code b) ∨
            (¬∃ b, BodyS fo b) ∧ ∃ c, a = .fault c)) ∨
      (¬∃ code, StatusS [200, 404] o code) ∧ rest = [] ∧ ∃ c, a = .fault c

/-- I5 + I7: the requests `rs` in order, each one registry request in `dir` answered `ans r`
(shared: `fetchAnswer` = `AnswerRun`, `fetchShape`). -/
def ReqsRun (dir : String) (ans : Req → Answer Registry.Doc) : List Req → Evs → Prop
  | [], evs => evs = []
  | r :: rs, evs =>
    ∃ e₁ e₂,
      evs = e₁ ++ e₂ ∧ Plan.Runs (fetchAnswer dir r) e₁ (some (ans r)) ∧ ReqsRun dir ans rs e₂

/-- E5 past the clock at `now`: a local result = its lines at once (no base read, no request); else
G2's base read (`base`: its refusal ends the run), then the selection over the base `b` + answers
`ans` (`SelectS` from no earlier answer): no request = its lines; else one staging directory under
`<root>/stage` (its fault = `io`; an answer outside `PlainS` = internal), the requests in order
answered `ans` (`ReqsRun`), the staging's removal issued (whatever it answers), the lines. -/
def SelRun (base : Plan (Except Outcome IndexFile)) (root : String) (cfg : Config) (st : State)
    (snap : Option Snapshot) (now : Nat) (evs : Evs) (res : Outcome) : Prop :=
  match localS cfg st now with
  | some o => evs = [] ∧ res = report st now o
  | none =>
    ∃ evsB rest r,
      evs = evsB ++ rest ∧
        Plan.Runs base evsB (some r) ∧
        match r with
        | .error o => rest = [] ∧ res = o
        | .ok b =>
          ∃ (ans : Req → Answer Registry.Doc) (asks : List Req) (o : Out Registry.Doc),
            SelectS cfg st snap now [] b ans asks o ∧
              (asks = [] ∧ rest = [] ∧ res = report st now o ∨
                asks ≠ [] ∧
                  Asked (.stage root) Grow.Response.staged rest fun s rest2 =>
                    match s with
                    | .error why => rest2 = [] ∧ res = refusal [Rank.stageText root why]
                    | .ok u =>
                      ¬PlainS u ∧ rest2 = [] ∧ res = refusal [internalText "the staging"] ∨
                        PlainS u ∧
                          ∃ evsR w,
                            rest2 =
                                evsR ++
                                  [(.grow (.unstage (root ++ "/stage/" ++ u)),
                                      .grow (.written w))] ∧
                              ReqsRun (root ++ "/stage/" ++ u) ans asks evsR ∧
                              res = report st now o)

/-- B6 + E5: the clock asked — its reading against the state (`clockStop`: a refusal ends the run)
— then `SelRun`. -/
def NowRun (base : Plan (Except Outcome IndexFile)) (root : String) (cfg : Config) (st : State)
    (snap : Option Snapshot) (evs : Evs) (res : Outcome) : Prop :=
  Asked .now Grow.Response.now evs fun now rest =>
    match clockStop st now with
    | some m => rest = [] ∧ res = refusal [m]
    | none => SelRun base root cfg st snap now rest res

/-- S6: the snapshot `ranking` names — none = no read; else one read of `<root>/rankings/<d>.json`
(U5 S1, at most 16 MiB): valid → `P`; absent or damaged = `io` naming its path. -/
def SnapRun (sha : ByteArray → String) (root : String) (st : State) (evs : Evs) (res : Outcome)
    (P : Option Snapshot → Evs → Prop) : Prop :=
  match st.ranking with
  | none => P none evs
  | some d =>
    ∃ o rest,
      evs = (.file (root ++ "/rankings") (d ++ ".json") rankingCap, .file o) :: rest ∧
        match readSnapshot sha d o with
        | .valid s => P (some s) rest
        | .absent => rest = [] ∧ res = refusal [snapMissingText root d]
        | .damaged why => rest = [] ∧ res = refusal [snapDamagedText root why]

/-- C3 over the root with the state `st`: S5's settings (a refusal ends the run), S6's snapshot,
then `NowRun`. -/
def StateRun (sha : ByteArray → String) (base : Plan (Except Outcome IndexFile)) (root : String)
    (st : State) (evs : Evs) (res : Outcome) : Prop :=
  ConfigRun root evs (fun o rest => rest = [] ∧ res = o) fun cfg rest =>
    SnapRun sha root st rest res fun snap rest2 => NowRun base root cfg st snap rest2 res

/-- C3 over the root: `state.json` read once (S4: damaged = `io`; absent = the empty state), then
`StateRun`. -/
def BodyRun (sha : ByteArray → String) (base : String → Plan (Except Outcome IndexFile))
    (root : String) (evs : Evs) (res : Outcome) : Prop :=
  ∃ o rest,
    evs = (.file root "state.json" stateCap, .file o) :: rest ∧
      match readState o with
      | .damaged why => rest = [] ∧ res = refusal [damagedText root why]
      | .absent => StateRun sha (base root) root State.empty rest res
      | .valid st => StateRun sha (base root) root st rest res

/-- A complete run of `next`: S1's root (read-only: an absent root = nothing created), then
`BodyRun`, or for an absent root `NowRun` with every default over the empty state + no snapshot,
then the writes (`json`: interface §6's envelope). -/
def NextRun (json : Bool) (sha : ByteArray → String)
    (base : String → Plan (Except Outcome IndexFile)) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun false evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o,
          evs₂ = evs₃ ++ evs₄ ∧ BodyRun sha base root evs₃ o ∧ EmittedAs (nextAsS json) o evs₄ code
      | .absent root =>
        ∃ evs₃ evs₄ o,
          evs₂ = evs₃ ++ evs₄ ∧
            NowRun (base root) root Config.defaults State.empty none evs₃ o ∧
            EmittedAs (nextAsS json) o evs₄ code
      | .stop o => EmittedAs (nextAsS json) o evs₂ code

/-- G1 + G2: a git read under the root `root` — the repository `<root>/repo.git` named by G1's
options first (hooks off, then `--git-dir=<root>/repo.git`: no discovery), then one of G2's three
reads: `main`'s commit (at most 64 bytes of output), `index.json` in a commit's listing (at most
4,096), a blob (at most 1 MiB); 60 s each. -/
def GitReadAt (root : String) (e : FvdepCore.Eff) : Prop :=
  ∃ sub cap,
    e =
        .grow
          (.git (root ++ "/repo.git")
            (["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (root ++ "/repo.git")] ++ sub) cap
            60) ∧
      (sub = ["rev-parse", "--verify", "--quiet", "--end-of-options", "refs/heads/main^{commit}"] ∧
          cap = 64 ∨
        (∃ c, sub = ["ls-tree", "-l", "-z", c, "--", "index.json"]) ∧ cap = 4096 ∨
        (∃ o, sub = ["cat-file", "blob", o]) ∧ cap ≤ 1048576)

/-- G1 + G2: a git read under some root (`GitReadAt`). -/
def GitReadS (e : FvdepCore.Eff) : Prop := ∃ root, GitReadAt root e

/-- I1: a registry request's URL — under npm's registry, crates.io's index or PyPI's JSON API. -/
def RegistryUrlS (url : String) : Prop :=
  ∃ q,
    url = "https://registry.npmjs.org/" ++ q ∨
      url = "https://index.crates.io/" ++ q ∨ url = "https://pypi.org/pypi/" ++ q

/-- The effects a `next` run may issue — read-only: no lock, root creation, state write, publish,
sweep, floor or monotonic clock. The setting, the root's `lstat`, `state.json`'s, the settings' + a
snapshot's reads under a root, the clock, G2's git reads (`GitReadS`), the staging + its removal
under a root's `stage/` (a plain name), a registry request (`RegistryUrlS`, 16 MiB, 60 s) into a
staging directory + its answer's read there (16 MiB), an output. -/
def NextAllowed (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    (∃ r, e = .file r "config.toml" configCap) ∨
    (∃ r d, e = .file (r ++ "/rankings") (d ++ ".json") rankingCap) ∨
    e = .grow .now ∨
    GitReadS e ∨
    (∃ r, e = .grow (.stage r)) ∨
    (∃ r u, e = .grow (.unstage (r ++ "/stage/" ++ u)) ∧ PlainS u) ∨
    (∃ url r u,
      e = .grow (.http url 16777216 60 (r ++ "/stage/" ++ u)) ∧ RegistryUrlS url ∧ PlainS u) ∨
    (∃ r u, e = .file (r ++ "/stage/" ++ u) "answer" 16777216 ∧ PlainS u) ∨
    (∃ s, e = .out s) ∨ (∃ s, e = .err s) ∨ ∃ b, e = .outBytes b

end FvdepAudit.Grow.Next.Spec
