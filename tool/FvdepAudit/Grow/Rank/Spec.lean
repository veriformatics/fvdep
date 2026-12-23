import FvdepAudit.Grow.Run.Spec
import FvdepCore.Grow.Rank

/-! `fvdep-grow rank [--candidates <file>]` written apart (contract `docs/contracts/U13-growth.md`
K1–K3, I7, F1, F3, A2, S1, S5): a run = S1's root (created when absent), S5's settings
(`ConfigRun`), K1's candidates (`CandRun`), F1's floor (`FloorRun`), the staging (a plain answer),
the fetch, the staging's removal issued, K3's empty check, A2's commit with F1's floor + F3's sweep
(`CommitRun`), the writes (`RankRun`); the effects a run may issue (`RankAllowed`: every request to
one of K's two host prefixes, into a staging directory under a root); the commit's decision
(`DecideS`: the bytes published = a snapshot's canonical encoding at the commit's clock reading,
named by their digest, the state's `ranking` = that digest); one request's shape (`RequestRun`,
shared by `start`'s archives + `input`'s request) + the fetch's effects (`FetchS`). Shared with the
shipped code (data tier: tested; S6's encoder re-checks the snapshot + every later reader decodes
it): the candidate file's reader (`fileSource`, `splitPath`), the fetch (`fetch`: the requests'
order, their readers, K2's deadline; its effects = `FetchS`, `fetchAllowed`), the decision's
snapshot (`rankDecide`: `rankCommit`, `rankWrites`); the texts (tested presentation), the literals
`GrowPinClaims` pins. -/

namespace FvdepAudit.Grow.Rank.Spec

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Rank
open FvdepAudit.Grow.Run.Spec

/-- A2: the staging's answer = one plain path component: its characters nonempty, without `/`,
neither `.` nor `..`. -/
def PlainS (u : String) : Prop :=
  u.toList ≠ [] ∧ '/' ∉ u.toList ∧ u.toList ≠ ['.'] ∧ u.toList ≠ ['.', '.']

/-- K1: the candidates — the page (no read), or one read of the file `f` (U5 S1, at most 1 MiB) →
its source, else its refusal (the run ends). -/
def CandRun (sha : ByteArray → String) (file : Option String) (evs : Evs) (res : Outcome)
    (P : Cands → Evs → Prop) : Prop :=
  match file with
  | none => P .page evs
  | some f =>
    ∃ o rest,
      evs = (.file (splitPath f).1 (splitPath f).2 fileCap, .file o) :: rest ∧
        match fileSource sha f o with
        | .ok src => P src rest
        | .error o' => rest = [] ∧ res = o'

/-- K after F1: the staging asked (a fault = `io`; an answer outside `PlainS` = internal), the fetch
in `<root>/stage/<u>`, the staging's removal issued (whatever it answers), then K3: the fetch's
refusal; no kept count = `no candidate has a download count`; else A2's commit with F1's floor at
the commit (the settings' `min_free_mib`) + F3's sweep, the decision `rankDecide`. -/
def StagedRun (sha : ByteArray → String) (root : String) (cfg : Config) (src : Cands) (evs : Evs)
    (res : Outcome) : Prop :=
  Asked (.stage root) Grow.Response.staged evs fun s rest =>
    match s with
    | .error why => rest = [] ∧ res = refusal [stageText root why]
    | .ok u =>
      ¬PlainS u ∧ rest = [] ∧ res = refusal [internalText "the staging"] ∨
        PlainS u ∧
          ∃ evsF w post r,
            rest = evsF ++ (.grow (.unstage (root ++ "/stage/" ++ u)), .grow (.written w)) :: post ∧
              Plan.Runs (fetch (root ++ "/stage/" ++ u) cfg.rankingSize src) evsF (some r) ∧
              match r with
              | .error o => post = [] ∧ res = o
              | .ok f =>
                f.kept = [] ∧ post = [] ∧ res = refusal [noCountLine] ∨
                  f.kept ≠ [] ∧
                    CommitRun root ⟨some cfg.minFree, true⟩
                      (rankDecide sha root cfg.rankingSize (src.text cfg.rankingSize) f) post res

/-- K over the root: S5's settings (a refusal ends the run), K1's candidates, F1's floor before
any staging (unread or below it ends the run: no lock is held), then `StagedRun`. -/
def BodyRun (sha : ByteArray → String) (file : Option String) (root : String) (evs : Evs)
    (res : Outcome) : Prop :=
  ConfigRun root evs (fun o rest => rest = [] ∧ res = o) fun cfg rest =>
    CandRun sha file rest res fun src rest2 =>
      FloorRun root cfg.minFree rest2 (fun o rest3 => rest3 = [] ∧ res = o) fun rest3 =>
        StagedRun sha root cfg src rest3 res

/-- A complete run of `rank`: S1's root (created when absent), `BodyRun`, then the writes. -/
def RankRun (sha : ByteArray → String) (file : Option String) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun true evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o, evs₂ = evs₃ ++ evs₄ ∧ BodyRun sha file root evs₃ o ∧ Emitted o evs₄ code
      | .absent _ => Emitted (refusal [internalText "the root"]) evs₂ code
      | .stop o => Emitted o evs₂ code

/-! ## One request (I3, I4, I7) -/

/-- I7: curl ended by itself with exit 0 (within its bounds), its stdout = exactly three ASCII
digits, their value `code` one of `accepts`. -/
def StatusS (accepts : List Nat) (o : HttpObs) (code : Nat) : Prop :=
  ∃ (out err : ByteArray) (x y z : Nat),
    o = .ran (some 0) false out err ∧
      x ≤ 9 ∧
      y ≤ 9 ∧
      z ≤ 9 ∧
      out.data.toList.map UInt8.toNat = [48 + x, 48 + y, 48 + z] ∧
      code = 100 * x + 10 * y + z ∧ code ∈ accepts

/-- I7: the staged answer's bytes `b` — the read's, or none when curl wrote no body. -/
def BodyS (fo : FvdepCore.Project.FileObs) (b : ByteArray) : Prop :=
  fo = .bytes b ∨ fo = .absent ∧ b = .empty

/-- I3 + I4 + I7: one request in `dir` with the outcome `r` — exactly one curl run of `url` (`cap`
bytes, `secs` seconds); an accepted status (`StatusS`) = one read of `<dir>/answer` (at most `cap`
bytes) → its bytes (`BodyS`), or a cause for a read that gives none; any other end = a cause,
nothing read (the causes' wording: tested presentation). -/
def RequestRun (cap secs : Nat) (accepts : List Nat) (dir url : String) (evs : Evs)
    (r : Except String ByteArray) : Prop :=
  Asked (.http url cap secs dir) Grow.Response.http evs fun o rest =>
    (∃ code fo,
        StatusS accepts o code ∧
          rest = [(.file dir "answer" cap, .file fo)] ∧
          ((∃ b, BodyS fo b ∧ r = .ok b) ∨ (¬∃ b, BodyS fo b) ∧ ∃ c, r = .error c)) ∨
      (¬∃ code, StatusS accepts o code) ∧ rest = [] ∧ ∃ c, r = .error c

/-! ## The effects -/

/-- I7 + K1 + K2: a request built from one of K's two host prefixes under its own cap — the
candidate page's (16 MiB), or the download API's (the window + the counts: 1 MiB). -/
def HostS (url : String) (cap : Nat) : Prop :=
  (∃ q, url = "https://packages.ecosyste.ms/api/v1/registries/npmjs.org/package_names" ++ q) ∧
      cap = 16777216 ∨
    (∃ q, url = "https://api.npmjs.org/downloads/point/" ++ q) ∧ cap = 1048576

/-- K1 + K2: an effect of the fetch in the staging directory `dir` — the monotonic clock, a request
to one of K's hosts into `dir` (`HostS`, 60 s), an answer's read there (16 MiB or 1 MiB). -/
def FetchS (dir : String) (e : FvdepCore.Eff) : Prop :=
  e = .grow .mono ∨
    (∃ url cap, e = .grow (.http url cap 60 dir) ∧ HostS url cap) ∨
    ∃ cap, e = .file dir "answer" cap ∧ (cap = 16777216 ∨ cap = 1048576)

/-- The effects a `rank` run may issue: the setting, the root's `lstat` + `mkdir`, the settings'
read, the candidate file's read, `statvfs`, the staging + its removal under a root's `stage/`
(a plain name), the monotonic clock, a request to one of K's hosts under its cap (`HostS`, 60 s)
into a staging directory + its answer's read there (16 MiB or 1 MiB), the state lock + its release,
`state.json`'s read + replace, the clock, a publish under a root's `rankings/`, F3's sweep, an
output. -/
def RankAllowed (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .grow (.mkroot r)) ∨
    (∃ r, e = .file r "config.toml" configCap) ∨
    (∃ d n, e = .file d n 1048576) ∨
    (∃ r, e = .grow (.free r)) ∨
    (∃ r, e = .grow (.stage r)) ∨
    (∃ r u, e = .grow (.unstage (r ++ "/stage/" ++ u)) ∧ PlainS u) ∨
    e = .grow .mono ∨
    (∃ url cap r u, e = .grow (.http url cap 60 (r ++ "/stage/" ++ u)) ∧ PlainS u ∧ HostS url cap) ∨
    (∃ r u cap,
      e = .file (r ++ "/stage/" ++ u) "answer" cap ∧ PlainS u ∧ (cap = 16777216 ∨ cap = 1048576)) ∨
    (∃ r, e = .grow (.lock (lockPath r))) ∨
    (∃ r, e = .grow (.unlock (lockPath r))) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    e = .grow .now ∨
    (∃ r n b, e = .grow (.publish (r ++ "/rankings") n b)) ∨
    (∃ r b, e = .grow (.putState r b)) ∨
    (∃ r, e = .grow (.sweep r)) ∨ (∃ s, e = .out s) ∨ ∃ s, e = .err s

/-- K3 at A2's commit: a write decision publishes exactly one file — `<root>/rankings/<sha b>.json`
= `b`, the canonical bytes (S6's encoder) of a snapshot fetched at the commit's clock reading — and
the next state = the re-read state with `ranking` = `sha b`. -/
def DecideS (sha : ByteArray → String) (root : String) (st : State) (now : Nat) (next : State)
    (pubs : List Publish) : Prop :=
  ∃ (snap : Snapshot) (b : ByteArray),
    snap.fetched = now ∧
      encodeSnapshot snap = .ok b ∧
      pubs = [.file (root ++ "/rankings") (sha b ++ ".json") b] ∧
      next = { st with ranking := some (sha b) }

end FvdepAudit.Grow.Rank.Spec
