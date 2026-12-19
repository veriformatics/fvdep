import FvdepCore.Grow.Run

/-! G2's base (contract `docs/contracts/U13-growth.md` G1, G2, E3): `index.json` at the growth
repository's `main`, read by three git calls (`rev-parse` of `main`'s commit, `ls-tree` of its
`index.json` — one regular `100644` blob of at most 1 MiB, its size checked before any byte is
read —, `cat-file` of that blob), then U10's decode (schema 1 or 2). Every growth git call =
`args` (hooks off, the repository named: no discovery walks up from an absent or broken one, then
the subcommand) under `env` (U5b L3's list for a local repository + `GIT_NO_REPLACE_OBJECTS=1`).
Tier: data (contract G2) — E3's listing feeds `start`'s pick, and admission's C7 refuses a changed
published identity whatever growth read. -/

namespace FvdepCore.Grow.Base

open FvdepCore FvdepCore.Index FvdepCore.Library

/-- G1: the growth repository. -/
def repo (root : String) : String := root ++ "/repo.git"

/-- G1: a growth git call's argv — hooks off, the repository named, then `sub`. -/
def args (root : String) (sub : List String) : List String :=
  ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ repo root] ++ sub

/-- G1: a growth git call's environment — U5b L3's list for a local repository (the caller's
`PATH`, `LC_ALL=C`, no system or global config, no prompt or askpass, `HOME` = the repository) +
`GIT_NO_REPLACE_OBJECTS=1` (U13-G: a pushed replace ref would otherwise substitute a commit). -/
def env (repo : String) (path : Option String) : List String :=
  gitEnv repo repo path none none ++ ["GIT_NO_REPLACE_OBJECTS=1"]

/-- G1: a git read's time (seconds). -/
def secs : Nat := 60

/-- G2: `main`'s commit. -/
def mainArgs : List String :=
  ["rev-parse", "--verify", "--quiet", "--end-of-options", "refs/heads/main^{commit}"]

/-- G2: `index.json` in commit `c`'s listing. -/
def listArgs (c : String) : List String := ["ls-tree", "-l", "-z", c, "--", "index.json"]

/-- G2: the blob `o`'s bytes. -/
def blobArgs (o : String) : List String := ["cat-file", "blob", o]

/-- G2: `rev-parse`'s output cap (a commit's line: 41 bytes). -/
def mainCap : Nat := 64

/-- G2: the listing's cap (one record). -/
def listCap : Nat := 4096

/-- G2 + U4 I4: `index.json`'s cap (1 MiB). -/
def indexCap : Nat := 1048576

def noMainText : String := "the growth repository has no main: push main first"

def readText (root why : String) : String :=
  s!"io: the growth repository {repo root} could not be read: {why}"

/-- A commit's first 12 characters. -/
def short (c : String) : String := String.ofList (c.toList.take 12)

def indexText (c why : String) : String := s!"io: the growth repository's main {short c} {why}"

/-- A git run that ended by itself within its bounds: its exit, stdout + stderr; else why it did
not (it could not start, its deadline, its output bound, a signal). -/
def ended : Grow.GitObs → Except String (Nat × ByteArray × ByteArray)
  | .unstarted why => .error why
  | .ran exit timedOut out over err =>
    if timedOut then .error "git passed its deadline"
    else
      if over then .error "git printed more than its output bound"
      else
        match exit with
        | some n => .ok (n, out, err)
        | none => .error "git died by a signal"

/-- A failed exit's reason: its first nonblank stderr line, else its code. -/
def exitText (n : Nat) (err : ByteArray) : String := (firstLine "" err).getD s!"git exited with {n}"

/-- 40 lowercase hex bytes + LF → the commit's text. -/
def commitLine (b : ByteArray) : Option String :=
  match b.data.toList.reverse with
  | 10 :: rest =>
    if rest.length == 40 && rest.all isHexByte then some (String.ofList (rest.reverse.map charOf))
    else none
  | _ => none

/-- G2 + G4: `main`'s commit as `rev-parse` showed it — exit 0 with one commit line = the commit;
exit 1 with nothing printed = no `main` (`none`); anything else = the repository could not be
read. -/
def mainSeen (root : String) (o : Grow.GitObs) : Except String (Option String) :=
  match ended o with
  | .error why => .error (readText root why)
  | .ok (0, out, _) =>
    match commitLine out with
    | some c => .ok (some c)
    | none => .error (readText root "git printed no commit")
  | .ok (1, out, err) =>
    if out.isEmpty && err.isEmpty then .ok none else .error (readText root (exitText 1 err))
  | .ok (n, _, err) => .error (readText root (exitText n err))

/-- G2: `main`'s commit (`mainSeen`; no `main` = `noMainText`). -/
def mainOf (root : String) (o : Grow.GitObs) : Except String String :=
  match mainSeen root o with
  | .ok (some c) => .ok c
  | .ok none => .error noMainText
  | .error l => .error l

/-- G2: `index.json` in `main`'s listing — exactly one record at `index.json`: a regular `100644`
blob of at most 1 MiB (its listed size checked before any byte is read); none = absent; another kind
= named. -/
def indexEntry (c : String) : List TreeEntry → Except String Blob
  | [] => .error (indexText c "holds no index.json")
  | [e] =>
    if e.path != "index.json" then .error (indexText c s!"lists {e.path} for index.json")
    else
      if e.kind == .blob && e.mode == modeFile then
        match e.size with
        | some n =>
          if n ≤ indexCap then .ok ⟨e.path, e.oid, n⟩
          else .error (indexText c "holds an index.json over 1 MiB")
        | none => .error (indexText c "lists index.json without a size")
      else .error (indexText c s!"holds index.json as {entryKindText e}")
  | _ => .error (indexText c "lists index.json more than once")

/-- G2: the listing's run → `index.json`'s blob. -/
def listOf (root c : String) (o : Grow.GitObs) : Except String Blob :=
  match ended o with
  | .error why => .error (readText root why)
  | .ok (0, out, _) =>
    match parseTree out with
    | some es => indexEntry c es
    | none => .error (indexText c (listingReason out))
  | .ok (n, _, err) => .error (readText root (exitText n err))

/-- G2: the blob's run → its bytes, exactly the listed size (the run's cap). -/
def blobOf (root c : String) (bl : Blob) (o : Grow.GitObs) : Except String ByteArray :=
  match ended o with
  | .error why => .error (readText root why)
  | .ok (0, out, _) =>
    if out.size == bl.size then .ok out
    else .error (indexText c "holds an index.json other than its listing")
  | .ok (n, _, err) => .error (readText root (exitText n err))

/-- G2 + U10: the bytes' index (schema 1 or 2). -/
def indexOf (c : String) (b : ByteArray) : Except String IndexFile :=
  match decodeIndex b with
  | .ok i => .ok i
  | .error e => .error (indexText c s!"holds an index.json outside schemas 1 and 2: {e.render}")

/-- One growth git read of `sub` (`cap` bytes of stdout) → `k` with its observation. -/
def git {α : Type} (root : String) (sub : List String) (cap : Nat)
    (k : Grow.GitObs → Plan (Except Outcome α)) : Plan (Except Outcome α) :=
  ask (.git (repo root) (args root sub) cap secs) Response.git?
    (.pure (.error (refusal [internalText "git"]))) k

/-- G2: `index.json` at the growth repository's `main` — `rev-parse`, `ls-tree`, `cat-file`, U10's
decode; each refusal = exit 2. -/
def read (root : String) : Plan (Except Outcome IndexFile) :=
  git root mainArgs mainCap fun o =>
    match mainOf root o with
    | .error l => .pure (.error (refusal [l]))
    | .ok c =>
      git root (listArgs c) listCap fun o =>
        match listOf root c o with
        | .error l => .pure (.error (refusal [l]))
        | .ok bl =>
          git root (blobArgs (String.ofList (bl.oid.map charOf))) bl.size fun o =>
            match blobOf root c bl o with
            | .error l => .pure (.error (refusal [l]))
            | .ok b =>
              match indexOf c b with
              | .error l => .pure (.error (refusal [l]))
              | .ok i => .pure (.ok i)

end FvdepCore.Grow.Base
