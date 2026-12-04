import FvdepCore.Workflow.Lock

/-! `fvdep init [--development]` as a plan (contract `docs/contracts/U8-workflow.md` I1 + I2): the
directory (`--project <dir>` or the working directory: Q1's observation), K1's writer lock (held
through every effect of the plan's rest; an absent or unwritable directory = its `io` stop), Q2 on
`fvdep.toml` (any entry = the existing refusal), the cache's place (W1 narrowed: a cache
directory at or below `<dir>/fvdep.toml` or `<dir>/fvdep.lock` = `io`), the library source's head
fetched now (L6's fallback to the last fetched head = a refusal: `init` pins a fresh head alone),
the toolchain check, U3 T's printer over the empty manifest, one `replace` of `fvdep.toml` (U3
F2), then `Created fvdep.toml (…)`. A stop before the replace writes nothing; a failed replace
leaves the old (absent) or the new bytes. W1's full rule stays `check`'s, `lock`'s + `status`'s:
`init` captures no project source + builds nothing, so a cache elsewhere leaves its result
unchanged. -/

namespace FvdepCore.Workflow.Init

open FvdepCore FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Index.Command (lines)

/-- I1: a parsed `init` line — `--development`, `--project <dir>`. -/
structure Args where
  development : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-- The saved policy `init` writes. -/
def policyOf (a : Args) : Policy := if a.development then .development else .required

/-- I1's refusal of an existing `fvdep.toml` (any entry: a file, a link, a special file). -/
def existsLine (dir : String) : String := s!"fvdep.toml already exists in {dir}."

/-- Interface §3's line after the write. -/
def createdLine : Policy → String
  | .required => "Created fvdep.toml (proof required)"
  | .development => "Created fvdep.toml (development: test evidence accepted, never delivered)"

/-- Q1's directory for `init`: `--project <dir>` as given, else the working directory (the
observation's nearest ancestor); none = `none`. -/
def dirOf : FvdepCore.Project.Seen → Option String
  | .explicit d _ => some d
  | .ancestors ((d, _) :: _) => some d
  | .ancestors [] => none

/-- Q2 under the guard: `fvdep.toml` absent = go on (`none`); any entry = I1's refusal; a fault =
`io` naming it. -/
def existingStop (dir : String) : FvdepCore.Project.FileObs → Option Stop
  | .absent => none
  | .fault r => some (.infra .io s!"{dir}/fvdep.toml could not be read: {r}")
  | _ => some (.plain .usage (existsLine dir))

/-- I1: the project file whose path cache directory `c` lies at or below — `<dir>/fvdep.toml`,
then `<dir>/fvdep.lock` — if any. -/
def occupied (dir c : String) : Option String :=
  [dir ++ "/fvdep.toml", dir ++ "/fvdep.lock"].find? (FvdepCore.Admit.Plan.inside c)

/-- I1 + W1 narrowed (Decisions U8-D1): the first cache directory at or below `<dir>/fvdep.toml` or
`<dir>/fvdep.lock` — L's store would occupy that file's path — = `io` naming both, before the
fetch; a cache anywhere else leaves `init`'s result unchanged. -/
def cacheStop (d : FvdepCore.Admit.Dest) : Option Stop :=
  d.cache.findSome? fun c =>
    (occupied d.library c).map fun p =>
      .infra .io s!"the cache directory {c} lies at the path of {p}"

/-- I1's fresh head: a served snapshot without a notice; L6's fallback (the last fetched head,
served after a transport failure: its notice = `Fetch failed: <r>. Last successful fetch: <t>.`) =
that line as `fetch_failed`; L's refusal = its stop (Q5). -/
def headOf :
    Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap → Except Stop FvdepCore.Oracle.Snap
  | .ok s =>
    match s.notice with
    | none => .ok s
    | some n => .error (.plain .fetchFailed n)
  | .error r => .error (snapStop r)

/-- A stop: its line on stderr, exit 2 (init has no `--json`). -/
def stopped (st : Stop) : Plan UInt32 := FvdepCore.Index.Command.stop [st.line] 2

/-- I1 after the head: the toolchain check, the printer, one `replace` of `fvdep.toml`, the line. -/
def write (p : Policy) (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match
    FvdepCore.Library.toolchainRefusal s.commit (FvdepCore.Index.Command.textOfBytes s.toolchain)
      FvdepCore.Index.Command.toolchain with
  | some r => stopped (.plain .toolchain r)
  | none =>
    match Ids.Commit.parse s.commit with
    | none => stopped (internalStop "the head's commit")
    | some c =>
      (commitFiles
            [(.manifest,
                FvdepCore.Manifest.printManifest
                  { library := c
                    policy := p
                    modules := [] })]).bind
        fun
        | none => .step (.out (lines [createdLine p])) fun _ => .pure 0
        | some (f, e) => stopped ⟨.commitIo, s!"{fileName f}: {e}", Lock.commitLine f e⟩

/-- I1 under the guard: Q2's absence, the cache's place (`cacheStop`), the fresh head, then `write`.
-/
def guarded (lim : Limits) (a : Args) (dir : String) : Plan UInt32 :=
  .step (.file dir "fvdep.toml" 0) fun
    | .file o =>
      match existingStop dir o with
      | some st => stopped st
      | none =>
        ask (.dest dir) Workflow.Response.dest? (stopped (internalStop "the cache destinations"))
          fun
          | .error why => stopped (.infra .io why)
          | .ok d =>
            match cacheStop d with
            | some st => stopped st
            | none =>
              .step (.snapshot none lim.library) fun
                | .snapshot r =>
                  match headOf r with
                  | .error st => stopped st
                  | .ok s => write (policyOf a) s
                | _ => stopped (internalStop "the library snapshot")
    | _ => stopped (internalStop "the manifest observation")

/-- `fvdep init [--development]`: the directory, K1's guard (its refusal — an absent or unwritable
directory included — = a stop before any project file is read), then `guarded`. -/
def plan (lim : Limits) (a : Args) : Plan UInt32 :=
  .step (.project a.project) fun
    | .project seen =>
      match dirOf seen with
      | none => stopped (internalStop "the working directory")
      | some dir =>
        ask (.guard dir) Workflow.Response.guard? (stopped (internalStop "the writer lock"))
          fun g =>
          match Lock.guardStop dir g with
          | some st => stopped st
          | none => guarded lim a dir
    | _ => stopped (internalStop "the project observation")

/-- Human-facing usage text of `fvdep init`. -/
def usage : String :=
  "Usage: fvdep init [--development] [--project <dir>]\n\n" ++
    "Creates fvdep.toml in the project directory. The file lists no module yet.\n" ++
    "It pins the current head of the library source (FVDEP_LIBRARY_URL).\n" ++
    "By default, a module must have a proof to be delivered.\n" ++
    "If fvdep.toml already exists, it does not change.\n\n" ++
    "Options:\n" ++
    "  --development    Also accept test evidence. Test evidence is never delivered.\n" ++
    "  --project <dir>  Create fvdep.toml in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Init
