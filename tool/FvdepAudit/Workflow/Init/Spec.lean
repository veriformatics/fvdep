import FvdepAudit.Workflow.Lock.Spec
import FvdepCore.Workflow.Init

/-! `fvdep init [--development]` written apart (contract `docs/contracts/U8-workflow.md` I1 + I2): a
complete run as a relation over the observation answers — Q1's directory (`--project <dir>` or the
working directory), K1's guard (its refusal — an absent or unwritable directory = its `io` fault — a
stop before any project file is read), Q2 on `fvdep.toml` under the guard (any entry = I1's `usage`
refusal, a fault = `io`), the cache's place (at or below `fvdep.toml`'s or `fvdep.lock`'s path =
`io`), the library source's head fetched now (L6's fallback to the last fetched head = its
`Fetch failed` line as `fetch_failed`; L's refusal = Q5's stop), the toolchain check,
then one `replace` of `fvdep.toml` with U3 T's canonical bytes of (the head, the policy, no module),
then `Created fvdep.toml (…)`. Shared with the shipped code: U5b L's `toolchainRefusal`, U3 T's
`printManifest`, U2's `Commit.parse`, the texts `createdLine` + `commitLine` + `internalStop`
(tested presentation). -/

namespace FvdepAudit.Workflow.Init.Spec

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.Check.Spec (Evs Asked plainS infraS internalS snapStopS)
open FvdepAudit.Workflow.Lock.Spec (guardStopS)
open FvdepAudit.Index.Command.Spec (Out)

/-- I1: the directory — `--project <dir>` as given, else the working directory (the observation's
nearest ancestor). -/
def dirS : FvdepCore.Project.Seen → Option String
  | .explicit d _ => some d
  | .ancestors ((d, _) :: _) => some d
  | .ancestors [] => none

/-- I1: the saved policy — `--development` = development, else proof required. -/
def policyS (a : FvdepCore.Workflow.Init.Args) : Policy :=
  if a.development then .development else .required

/-- I1 + Q2 under the guard: `fvdep.toml` absent = go on; any entry (a regular file, a link, a
special file) = `usage` + `fvdep.toml already exists in <dir>.`; a fault = `io` naming it. -/
def existingS (dir : String) : FvdepCore.Project.FileObs → Option Stop
  | .absent => none
  | .fault r => some (infraS .io s!"{dir}/fvdep.toml could not be read: {r}")
  | .bytes _ => some (plainS .usage s!"fvdep.toml already exists in {dir}.")
  | .tooLarge => some (plainS .usage s!"fvdep.toml already exists in {dir}.")
  | .nonregular _ => some (plainS .usage s!"fvdep.toml already exists in {dir}.")

/-- I1's head fetched now: a served snapshot without a notice; L6's fallback (the last fetched
head after a transport failure: its notice) = that notice as `fetch_failed`; L's refusal = Q5's
stop. -/
def headS :
    Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap → Except Stop FvdepCore.Oracle.Snap
  | .ok s =>
    match s.notice with
    | none => .ok s
    | some n => .error (plainS .fetchFailed n)
  | .error r => .error (snapStopS r)

/-- A path's components (no empty one). -/
def componentsS (p : String) : List String := (p.splitOn "/").filter (· != "")

/-- I1: the first of `<dir>/fvdep.toml`, `<dir>/fvdep.lock` whose path the cache directory `c` lies
at or below (`c`'s components extend the file path's). -/
def reservedS (dir c : String) : Option String :=
  match
    [dir ++ "/fvdep.toml", dir ++ "/fvdep.lock"].filter
      (fun p => (componentsS p).isPrefixOf (componentsS c)) with
  | p :: _ => some p
  | [] => none

/-- I1 + W1 narrowed (Decisions U8-D1): the first cache directory (destination order) at or below
`<dir>/fvdep.toml` or `<dir>/fvdep.lock` = `io` naming it + that file, before the fetch; any other
cache place = go on. -/
def cacheS (d : FvdepCore.Admit.Dest) : Option Stop :=
  match d.cache.filterMap (fun c => (reservedS d.library c).map fun p => (c, p)) with
  | (c, p) :: _ => some (infraS .io s!"the cache directory {c} lies at the path of {p}")
  | [] => none

/-- A stop: its line on stderr, exit 2. -/
def Stopped (st : Stop) (evs : Evs) (code : UInt32) : Prop :=
  evs = [(.err (Out [st.line]), .done)] ∧ code = 2

/-- I1 after the head: the toolchain check, then exactly one `replace` of `fvdep.toml` with the
canonical bytes of (the head, the policy, no module): acknowledged = `Created fvdep.toml (…)` on
stdout, exit 0; failed = `commit_io` + §2's line, exit 2. -/
def WriteRun (p : Policy) (s : FvdepCore.Oracle.Snap) (evs : Evs) (code : UInt32) : Prop :=
  match
    FvdepCore.Library.toolchainRefusal s.commit (FvdepCore.Index.Command.textOfBytes s.toolchain)
      FvdepCore.Index.Command.toolchain with
  | some r => Stopped (plainS .toolchain r) evs code
  | none =>
    match FvdepCore.Ids.Commit.parse s.commit with
    | none => Stopped (internalS "the head's commit") evs code
    | some c =>
      ∃ r rest,
        evs =
            (.replace .manifest
                  (FvdepCore.Manifest.printManifest
                    { library := c
                      policy := p
                      modules := [] }),
                .replace r) ::
              rest ∧
          match r with
          | .ok () =>
            rest = [(.out (Out [FvdepCore.Workflow.Init.createdLine p]), .done)] ∧ code = 0
          | .error e =>
            Stopped ⟨.commitIo, s!"fvdep.toml: {e}", FvdepCore.Workflow.Lock.commitLine .manifest e⟩
              rest code

/-- I1 → I2: a complete run of `fvdep init`. -/
def InitRun (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs) (code : UInt32) : Prop :=
  ∃ seen rest,
    evs = (.project a.project, .project seen) :: rest ∧
      match dirS seen with
      | none => Stopped (internalS "the working directory") rest code
      | some dir =>
        Asked (.guard dir) Workflow.Response.guard rest fun g rest3 =>
          match guardStopS dir g with
          | some st => Stopped st rest3 code
          | none =>
            ∃ o rest4,
              rest3 = (.file dir "fvdep.toml" 0, .file o) :: rest4 ∧
                match existingS dir o with
                | some st => Stopped st rest4 code
                | none =>
                  Asked (.dest dir) Workflow.Response.dest rest4 fun x rest5 =>
                    match x with
                    | .error why => Stopped (infraS .io why) rest5 code
                    | .ok d =>
                      match cacheS d with
                      | some st => Stopped st rest5 code
                      | none =>
                        ∃ r rest6,
                          rest5 = (.snapshot none lim.library, .snapshot r) :: rest6 ∧
                            match headS r with
                            | .error st => Stopped st rest6 code
                            | .ok s => WriteRun (policyS a) s rest6 code

/-- An effect `fvdep init` may issue: the project observation, the guard, the read of
`fvdep.toml`, the cache's destinations, the snapshot, a `replace` of `fvdep.toml`, an output. -/
def InitAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d, e = .workflow (.guard d)) ∨
    (∃ d, e = .workflow (.dest d)) ∨
    (∃ d c, e = .file d "fvdep.toml" c) ∨
    (∃ p l, e = .snapshot p l) ∨
    (∃ b, e = .replace .manifest b) ∨ (∃ s, e = .out s) ∨ ∃ s, e = .err s

/-- I1 + A3: `init`'s tokens read from `a` to `b` — `--development` once, one command-local
`--project <dir>`; no other token. -/
inductive InitTokens :
    FvdepCore.Workflow.Init.Args → List String → FvdepCore.Workflow.Init.Args → Prop
  | done (a : FvdepCore.Workflow.Init.Args) : InitTokens a [] a
  |
  development (a b : FvdepCore.Workflow.Init.Args) (rest : List String) :
    a.development = false →
      InitTokens { a with development := true } rest b → InitTokens a ("--development" :: rest) b
  |
  project (a b : FvdepCore.Workflow.Init.Args) (d : String) (rest : List String) :
    a.project = none →
      InitTokens { a with project := some d } rest b → InitTokens a ("--project" :: d :: rest) b

/-- I1 + A3: a well-formed `init` line — `init` + its tokens from the empty request, or a leading
`--project <dir>` + `init` + tokens holding no command-local `--project`. -/
def InitLine (args : List String) (a : FvdepCore.Workflow.Init.Args) : Prop :=
  (∃ rest, args = "init" :: rest ∧ InitTokens ⟨false, none⟩ rest a) ∨
    ∃ d rest b,
      args = "--project" :: d :: "init" :: rest ∧
        InitTokens ⟨false, none⟩ rest b ∧ b.project = none ∧ a = { b with project := some d }

end FvdepAudit.Workflow.Init.Spec
