import FvdepAudit.Grow.Move.Spec
import FvdepAudit.Grow.Next.Spec
import FvdepCore.Grow.Start

/-! `fvdep-grow start` written apart (contract `docs/contracts/U13-growth.md` A2, A3, B2, B6, E5,
E6, F1–F3, G1, G2, I2, I3, I7): S1's root (created when absent), then at most two rounds (`RoundS`).
A round: S4's state read (its observation = the round's premise), `next` = 2^31 = exhausted before
any other effect, S5's settings, S6's snapshot, the clock (B6), then E5's local result (`localS`: a
live open attempt = `busy`, B2's stop or an empty queue + snapshot = its line) or G2's base
(`main`'s commit + its index) + the selection over it from the round's earlier answers (`SelectS`):
no request + no pick = its lines; else F1's floor, one staging directory, the requests (`ReqsRun`),
a pick's archives (`ArchivesS`: I3's package archive under its ecosystem's origin + its
identity against the registry's, then the source or why it stays absent), the staging's removal
issued, then A2's commit over the premise (`CommitOnRun`: another read = the second round from the
first one's answers, whose own change = `busy`) deciding `decideS` — A3's change (`stepS`) at the
commit's reading, the attempt's files (`opsS`), its ref at the base. Shared with the shipped code:
G2's base read (`Base.readPair`: data tier, tested; its git runs = `baseAllowed`), one registry
request (`fetchAnswer`: `fetchShape`), one archive request (`archive` = `Rank.request` at I3's
bounds, `archiveRequest`; its shape `requestShape`), a round's lines (`report` = `startLinesS`,
`startReport`), the source's URL (`Source.sourceOf`: data tier, tested), the texts (tested
presentation), the literals `GrowPinClaims` pins. -/

namespace FvdepAudit.Grow.Start.Spec

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Start FvdepCore.Ids FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Select.Spec
  FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Next.Spec FvdepAudit.Grow.Budget.Spec

/-! ## The attempt -/

/-- I3: the source archive — stored (its URL + bytes), or absent (why + the URL tried, if any). -/
inductive SrcS where
  | stored (url : String) (b : ByteArray)
  | absent (why : String) (url : Option String)

/-- A3 + I2 + I3: the attempt's inputs at the commit's reading `now`, in I's order — the registry
document (`registry.json`, its request's URL), the package archive (its ecosystem's stored name),
the source archive (`source.tar.gz`: stored, or absent naming why); each stored input's size + its
SHA-256 (`sha`: hex). -/
def inputsS (sha : ByteArray → String) (now : Nat) (r : Req) (doc : Registry.Doc) (pkg : ByteArray)
    (src : SrcS) : List Input :=
  [.stored now doc.bytes.size "registry.json" (sha doc.bytes) (Registry.url r),
      .stored now pkg.size (Registry.file r.eco) (sha pkg) doc.tarball] ++
    match src with
    | .stored u b => [.stored now b.size "source.tar.gz" (sha b) u]
    | .absent why u => [.absent why now "source.tar.gz" u]

/-- A3: attempt `n`'s files — a leftover `attempts/<n>` removed, its `inputs/`, `drop/` +
`record/` created, then each stored input put in `inputs/` under its name. -/
def opsS (n : Nat) (r : Req) (doc : Registry.Doc) (pkg : ByteArray) (src : SrcS) : List Op :=
  [.remove ["attempts", toString n], .mkdir ["attempts", toString n, "inputs"],
      .mkdir ["attempts", toString n, "drop"], .mkdir ["attempts", toString n, "record"],
      .put ["attempts", toString n, "inputs"] "registry.json" doc.bytes,
      .put ["attempts", toString n, "inputs"] (Registry.file r.eco) pkg] ++
    match src with
    | .stored _ b => [.put ["attempts", toString n, "inputs"] "source.tar.gz" b]
    | .absent .. => []

/-- A3 at the commit (the re-read state `st`, B6's reading `now`): A3's change (`stepS`) — `next` =
2^31 = exhausted, a live open attempt = `busy`, B2 at `now` = its stop, the pick's premises (else
internal) —, then the next state, attempt `next`'s files (`opsS`), its ref
`refs/heads/attempt/<next>` created at the base, A3's lines from the attempt the change opened (the
last of the next state's). -/
noncomputable def decideS (sha : ByteArray → String) (root : String) (cfg : Config) (p : Pick)
    (base : Commit) (r : Req) (doc : Registry.Doc) (pkg : ByteArray) (src : SrcS) (st : State)
    (now : Nat) : Choice :=
  match stepS cfg st now (.start p base (inputsS sha now r doc pkg src)) with
  | .error .attemptIds => .stop [exhaustedText] 2
  | .error (.live a) => .stop [liveText a] 2
  | .error (.budget s) => .stop [budgetText s] 2
  | .error _ => .stop [internalText "the pick"] 2
  | .ok next =>
    match next.attempts.getLast? with
    | some a =>
      .write next (opsS st.next r doc pkg src)
        [.create ("refs/heads/attempt/" ++ toString st.next) (toString base)] (attemptLines root a)
    | none => .stop [internalText "the opened attempt"] 2

/-- A3 at the commit, as a write: attempt `st.next` opened at the commit's clock reading `now` —
`next` below 2^31, no live open attempt (`ended = none` + `now < lease`), B2 at `now` reserving
`res`, the pick's premises (`PickS`) —; the next state = the settled attempts + the opened one
(`openedS` over the staged inputs `inputsS`), `next` + 1; attempt `st.next`'s files (`opsS`); its
ref `refs/heads/attempt/<st.next>` created at the base. -/
def CommitS (sha : ByteArray → String) (cfg : Config) (p : Pick) (base : Commit) (r : Req)
    (doc : Registry.Doc) (pkg : ByteArray) (src : SrcS) (st : State) (now : Nat) (next : State)
    (ops : List Op) (refs : List RefOp) : Prop :=
  st.next < 2147483648 ∧
    (st.attempts.filter fun a => a.ended = none ∧ now < a.lease) = [] ∧
    ∃ res,
      budgetS cfg st.attempts now = .ok res ∧
        PickS st p ∧
        next =
          { st with
            attempts :=
              st.attempts.map (settledS now) ++
                [openedS st now res p base (inputsS sha now r doc pkg src)]
            next := st.next + 1 } ∧
        ops = opsS st.next r doc pkg src ∧
        refs = [.create ("refs/heads/attempt/" ++ toString st.next) (toString base)]

/-- The plan's staged value for the spec's components (`startCommit` reads `decide` over it):
each stored input with its name, URL, bytes + SHA-256 (`sha`), the source or why it is absent. -/
def stagedS (sha : ByteArray → String) (r : Req) (doc : Registry.Doc) (pkg : ByteArray) :
    SrcS → Staged
  | .stored u b =>
    ⟨⟨"registry.json", Registry.url r, doc.bytes, sha doc.bytes⟩,
      ⟨Registry.file r.eco, doc.tarball, pkg, sha pkg⟩, .ok ⟨"source.tar.gz", u, b, sha b⟩⟩
  | .absent why u =>
    ⟨⟨"registry.json", Registry.url r, doc.bytes, sha doc.bytes⟩,
      ⟨Registry.file r.eco, doc.tarball, pkg, sha pkg⟩, .error (why, u)⟩

/-- An archives outcome as the plan's value. -/
def stagedOf (sha : ByteArray → String) (r : Req) (doc : Registry.Doc) :
    Except Outcome (ByteArray × SrcS) → Except Outcome Staged
  | .error o => .error o
  | .ok (pkg, src) => .ok (stagedS sha r doc pkg src)

/-- A3's premise: the state as the round read it — absent again, or the same bytes. -/
def sameS (s : FvdepCore.Project.FileObs) (o : FvdepCore.Project.FileObs) : Bool :=
  match s, o with
  | .absent, .absent => true
  | .bytes a, .bytes b => decide (a.data.toList = b.data.toList)
  | _, _ => false

/-- E6: a round's registry answers handed to the next round — each request it made with its answer,
the latest first. -/
def memoS (asks : List Req) (ans : Req → Answer Registry.Doc) : List (Req × Answer Registry.Doc) :=
  (asks.map fun q => (q, ans q)).reverse

/-- E5 + C2: a round's outcome as lines, written apart — a fault = its `fetch` line, a live open
attempt = `busy` (both on stderr alone, exit 2); else on stdout each skip's line in order, the
result's, exit 0 (the texts shared: tested presentation). -/
def startLinesS (now : Nat) (o : Out Registry.Doc) : Outcome :=
  match o.res with
  | .fault r c => ⟨[], [Rank.fetchLine (Registry.url r) c], 2, []⟩
  | .live a => ⟨[], [liveText a], 2, []⟩
  | res => ⟨o.skips.map Next.skipLine ++ [Next.resText now res], [], 0, []⟩

/-! ## The relations -/

/-- I3 in the staging `dir` for the pick's request `r` + document `doc`: the archive's URL under its
ecosystem's archive origin (else its `fetch` line, no request), the package archive (`archive`: a
failure = its `fetch` line) whose identity (`Registry.identity`) = the one the registry publishes
(else `integrity mismatch`), then the source: `Source.sourceOf`'s refusal = absent naming why, no
request; else its archive — a failure = absent naming why (`Source.fetchText`), the URL kept; the
package's bytes + the source. -/
def ArchivesS (sha sha512 : ByteArray → String) (dir : String) (r : Req) (doc : Registry.Doc)
    (evs : Evs) (x : Except Outcome (ByteArray × SrcS)) : Prop :=
  (¬∃ rest, doc.tarball.toList = (Registry.archiveOrigin r.eco).toList ++ rest) ∧
      evs = [] ∧ x = .error (refusal [Rank.fetchLine doc.tarball (originText r.eco)]) ∨
    (∃ rest, doc.tarball.toList = (Registry.archiveOrigin r.eco).toList ++ rest) ∧
      ∃ e₁ e₂ a,
        evs = e₁ ++ e₂ ∧
          Plan.Runs (archive dir doc.tarball) e₁ (some a) ∧
          match a with
          | .error c => e₂ = [] ∧ x = .error (refusal [Rank.fetchLine doc.tarball c])
          | .ok pkg =>
            Registry.identity sha sha512 r.eco pkg ≠ doc.digest ∧
                e₂ = [] ∧ x = .error (refusal [Rank.fetchLine doc.tarball integrityText]) ∨
              Registry.identity sha sha512 r.eco pkg = doc.digest ∧
                match Source.sourceOf r.eco doc.members with
                | .error why => e₂ = [] ∧ x = .ok (pkg, .absent why none)
                | .ok u =>
                  ∃ a₂,
                    Plan.Runs (archive dir u) e₂ (some a₂) ∧
                      match a₂ with
                      | .error c => x = .ok (pkg, .absent (Source.fetchText c) (some u))
                      | .ok b => x = .ok (pkg, .stored u b)

/-- A3 past the requests in the staging `dir`: a pick = its archives (`ArchivesS`), the staging's
removal issued (whatever it answers), then a refusal as it stands or A2's commit over the premise
`s0` (another read = `Changed` with the round's answers `memo`) deciding `decideS`; any other
outcome = the staging's removal issued, its lines. -/
def PickedS (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (now : Nat) (dir : String)
    (memo : List (Req × Answer Registry.Doc))
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop) (o : Out Registry.Doc)
    (evs : Evs) (res : Outcome) : Prop :=
  match o.res with
  | .pick cand key _ doc =>
    ∃ evsA w rest x,
      evs = evsA ++ (.grow (.unstage dir), .grow (.written w)) :: rest ∧
        ArchivesS sha sha512 dir (candReqS cand) doc evsA x ∧
        match x with
        | .error y => rest = [] ∧ res = y
        | .ok (pkg, src) =>
          CommitOnRun root ⟨some cfg.minFree, true⟩ (sameS s0) (fun rest2 => Changed memo rest2 res)
            (decideS sha root cfg (candPickS cand key) base (candReqS cand) doc pkg src) rest res
  | _ => ∃ w, evs = [(.grow (.unstage dir), .grow (.written w))] ∧ res = Start.report now o

/-- A3 past the staging's answer `s`: its fault = `io`; an answer outside `PlainS` = internal; else
the requests `asks` in order in `<root>/stage/<u>`, answered `ans` (`ReqsRun`), then `PickedS` over
the outcome `o` with the round's answers (`memoS`). -/
def StagingS (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (now : Nat) (ans : Req → Answer Registry.Doc)
    (asks : List Req) (o : Out Registry.Doc)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop) (s : Except String String)
    (evs : Evs) (res : Outcome) : Prop :=
  match s with
  | .error why => evs = [] ∧ res = refusal [Rank.stageText root why]
  | .ok u =>
    ¬PlainS u ∧ evs = [] ∧ res = refusal [internalText "the staging"] ∨
      PlainS u ∧
        ∃ evsR rest,
          evs = evsR ++ rest ∧
            ReqsRun (root ++ "/stage/" ++ u) ans asks evsR ∧
            PickedS sha sha512 root cfg s0 base now (root ++ "/stage/" ++ u) (memoS asks ans)
              Changed o rest res

/-- A3 past the selection (requests `asks` answered `ans`, outcome `o`): F1's floor (unread or below
it = its refusal), one staging directory under `<root>/stage`, then `StagingS`. -/
def StagedS (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (now : Nat) (ans : Req → Answer Registry.Doc)
    (asks : List Req) (o : Out Registry.Doc)
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop) (evs : Evs)
    (res : Outcome) : Prop :=
  FloorRun root cfg.minFree evs (fun x rest => rest = [] ∧ res = x) fun rest =>
    Asked (.stage root) Grow.Response.staged rest fun s rest2 =>
      StagingS sha sha512 root cfg s0 base now ans asks o Changed s rest2 res

/-- A3 past G2's base read `r`: its refusal ends the run; a commit `Commit.parse` refuses =
internal; else the selection over the base `b` + answers `ans` from the round's earlier answers
`memo` (`SelectS`): no request + no pick = its lines; else `StagedS`. -/
def BasedS (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer Registry.Doc))
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (r : Except Outcome (String × IndexFile)) (evs : Evs) (res : Outcome) : Prop :=
  match r with
  | .error y => evs = [] ∧ res = y
  | .ok (c, b) =>
    match Commit.parse c with
    | none => evs = [] ∧ res = refusal [internalText "main's commit"]
    | some base =>
      ∃ (ans : Req → Answer Registry.Doc) (asks : List Req) (o : Out Registry.Doc),
        SelectS cfg st snap now memo b ans asks o ∧
          (asks = [] ∧
              (∀ cand key m x, o.res ≠ .pick cand key m x) ∧ evs = [] ∧ res = Start.report now o ∨
            (asks ≠ [] ∨ ∃ cand key m x, o.res = .pick cand key m x) ∧
              StagedS sha sha512 root cfg s0 base now ans asks o Changed evs res)

/-- A3 past the clock at `now` over the premise `s0` + its state `st`: E5's local result = its lines
(no base read, no request); else G2's base read (`Base.readPair`), then `BasedS`. -/
def SelS (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer Registry.Doc))
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop) (evs : Evs)
    (res : Outcome) : Prop :=
  match localS cfg st now with
  | some o => evs = [] ∧ res = Start.report now o
  | none =>
    ∃ evsB rest r,
      evs = evsB ++ rest ∧
        Plan.Runs (Base.readPair root) evsB (some r) ∧
        BasedS sha sha512 root cfg s0 st snap now memo Changed r rest res

/-- A3's round over the state read `s0` (its state `st`): `next` = 2^31 = exhausted (no other
effect); else S5's settings (a refusal ends the run), S6's snapshot, the clock (B6: `clockStop`),
then `SelS`. -/
def FromS (sha sha512 : ByteArray → String) (root : String)
    (memo : List (Req × Answer Registry.Doc))
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop)
    (s0 : FvdepCore.Project.FileObs) (st : State) (evs : Evs) (res : Outcome) : Prop :=
  2147483648 ≤ st.next ∧ evs = [] ∧ res = refusal [exhaustedText] ∨
    st.next < 2147483648 ∧
      ConfigRun root evs (fun x rest => rest = [] ∧ res = x) fun cfg rest =>
        SnapRun sha root st rest res fun snap rest2 =>
          Asked .now Grow.Response.now rest2 fun now rest3 =>
            match clockStop st now with
            | some m => rest3 = [] ∧ res = refusal [m]
            | none => SelS sha sha512 root cfg s0 st snap now memo Changed rest3 res

/-- A3's round from the earlier answers `memo`: `state.json` read once (S4: damaged = `io`;
absent = the empty state), then `FromS` over that read. -/
def RoundS (sha sha512 : ByteArray → String) (root : String)
    (memo : List (Req × Answer Registry.Doc))
    (Changed : List (Req × Answer Registry.Doc) → Evs → Outcome → Prop) (evs : Evs)
    (res : Outcome) : Prop :=
  ∃ o rest,
    evs = (.file root "state.json" stateCap, .file o) :: rest ∧
      match readState o with
      | .damaged why => rest = [] ∧ res = refusal [damagedText root why]
      | .absent => FromS sha sha512 root memo Changed o State.empty rest res
      | .valid st => FromS sha sha512 root memo Changed o st rest res

/-- A complete run of `start`: S1's root (created when absent), the first round from no earlier
answer — a state changed under its commit = the second round from the first one's answers, whose
own change = `busy: the state changed during start` (no further effect) —, then the writes. -/
def StartRun (sha sha512 : ByteArray → String) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun true evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o,
          evs₂ = evs₃ ++ evs₄ ∧
            RoundS sha sha512 root []
              (fun ans rest res =>
                RoundS sha sha512 root ans
                  (fun _ rest2 res2 => rest2 = [] ∧ res2 = refusal [changedText]) rest res)
              evs₃ o ∧
            Emitted o evs₄ code
      | .absent _ => Emitted (refusal [internalText "the root"]) evs₂ code
      | .stop o => Emitted o evs₂ code

/-! ## The effects -/

/-- I3 + I7: an archive request's URL — a registry's package archive (npm's registry, crates.io's or
PyPI's file host: PyPI's source distributions too), or a GitHub source archive. -/
def ArchiveUrlS (url : String) : Prop :=
  ∃ q,
    url = "https://registry.npmjs.org/" ++ q ∨
      url = "https://static.crates.io/crates/" ++ q ∨
      url = "https://files.pythonhosted.org/packages/" ++ q ∨
      url = "https://codeload.github.com/" ++ q

/-- G1's refs phase at attempt `k`'s ref `refs/heads/attempt/<k>` under G1's options (60 s each):
its listing (16 MiB of output), a deletion at any listed value + its creation at any commit with
the expected old value none (4,096 bytes each). -/
def RefGitS (e : FvdepCore.Eff) : Prop :=
  ∃ (root : String) (k : Nat) (sub : List String) (cap : Nat),
    e =
        .grow
          (.git (root ++ "/repo.git")
            (["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (root ++ "/repo.git")] ++ sub) cap
            60) ∧
      (sub =
            ["for-each-ref", "--format=%(objectname) %(refname)", "--end-of-options",
              "refs/heads/attempt/" ++ toString k] ∧
          cap = 16777216 ∨
        (∃ o,
            sub =
              ["update-ref", "--no-deref", "-d", "--end-of-options",
                "refs/heads/attempt/" ++ toString k, o]) ∧
          cap = 4096 ∨
        (∃ oid,
            sub =
              ["update-ref", "--no-deref", "--end-of-options", "refs/heads/attempt/" ++ toString k,
                oid, String.ofList (List.replicate 40 '0')]) ∧
          cap = 4096)

/-- The effects a `start` run may issue: the setting, the root's `lstat` + `mkdir`, `state.json`'s,
the settings' + a snapshot's reads under a root, the clock, G2's git reads (`GitReadS`),
`statvfs`, the staging + its removal under a root's `stage/` (a plain name), a registry request
(`RegistryUrlS`, 16 MiB, 60 s) or an archive request (`ArchiveUrlS`, 256 MiB, 300 s)
into a staging directory + its answer's read there (16 MiB or 256 MiB), the state lock + its
release, `state.json`'s replace, F3's sweep, attempt `k`'s files under `<root>/attempts/<k>` (its
removal; its `inputs/`, `drop/` + `record/`; a file put in `inputs/`), G1's refs phase at
`refs/heads/attempt/<k>` (`RefGitS`), an output. -/
def StartAllowed (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .grow (.mkroot r)) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    (∃ r, e = .file r "config.toml" configCap) ∨
    (∃ r d, e = .file (r ++ "/rankings") (d ++ ".json") rankingCap) ∨
    e = .grow .now ∨
    GitReadS e ∨
    (∃ r, e = .grow (.free r)) ∨
    (∃ r, e = .grow (.stage r)) ∨
    (∃ r u, e = .grow (.unstage (r ++ "/stage/" ++ u)) ∧ PlainS u) ∨
    (∃ url r u,
      e = .grow (.http url 16777216 60 (r ++ "/stage/" ++ u)) ∧ RegistryUrlS url ∧ PlainS u) ∨
    (∃ url r u,
      e = .grow (.http url 268435456 300 (r ++ "/stage/" ++ u)) ∧ ArchiveUrlS url ∧ PlainS u) ∨
    (∃ (r u : String) (cap : Nat),
      e = .file (r ++ "/stage/" ++ u) "answer" cap ∧
        PlainS u ∧ (cap = 16777216 ∨ cap = 268435456)) ∨
    (∃ r, e = .grow (.lock (lockPath r))) ∨
    (∃ r, e = .grow (.unlock (lockPath r))) ∨
    (∃ r b, e = .grow (.putState r b)) ∨
    (∃ r, e = .grow (.sweep r)) ∨
    (∃ (r : String) (k : Nat), e = .grow (.remove r ["attempts", toString k])) ∨
    (∃ (r : String) (k : Nat) (d : String),
      e = .grow (.mkdir r ["attempts", toString k, d]) ∧
        (d = "inputs" ∨ d = "drop" ∨ d = "record")) ∨
    (∃ (r : String) (k : Nat) (n : String) (b : ByteArray),
      e = .grow (.put r ["attempts", toString k, "inputs"] n b)) ∨
    RefGitS e ∨ (∃ s, e = .out s) ∨ ∃ s, e = .err s

end FvdepAudit.Grow.Start.Spec
