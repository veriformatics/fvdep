import FvdepCore.Grow.Run

/-! G2's base (contract `docs/contracts/U13-growth.md` G1, G2, E3): `index.json` at the growth
repository's `main`, read by three git calls (`rev-parse` of `main`'s commit, `ls-tree` of its
`index.json` — one regular `100644` blob of at most 1 MiB, its size checked before any byte is read
—, `cat-file` of that blob), then U10's decode (schema 1 or 2); `admit` reads the same file at the
attempt's base (`indexAt`, its texts labeled `base`). Every growth read + ref write = `args` under
`env` (G1: `Repo.lean`); `admit`'s clone + checkout name their own repositories (A5). Tier: data
(contract G2) — E3's listing feeds `start`'s pick, and admission's C7 refuses a changed published
identity whatever growth read. -/

namespace FvdepCore.Grow.Base

open FvdepCore FvdepCore.Index FvdepCore.Library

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

/-- A commit's first 12 characters. -/
def short (c : String) : String := String.ofList (c.toList.take 12)

/-- A refusal over commit `c`'s `index.json`, the commit named by its role `what` (`main` |
`base`). -/
def indexText (what c why : String) : String :=
  s!"io: the growth repository's {what} {short c} {why}"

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

/-- G2: `index.json` in commit `c`'s listing — exactly one record at `index.json`: a regular
`100644` blob of at most 1 MiB (its listed size checked before any byte is read); none = absent;
another kind = named. -/
def indexEntry (what c : String) : List TreeEntry → Except String Blob
  | [] => .error (indexText what c "holds no index.json")
  | [e] =>
    if e.path != "index.json" then .error (indexText what c s!"lists {e.path} for index.json")
    else
      if e.kind == .blob && e.mode == modeFile then
        match e.size with
        | some n =>
          if n ≤ indexCap then .ok ⟨e.path, e.oid, n⟩
          else .error (indexText what c "holds an index.json over 1 MiB")
        | none => .error (indexText what c "lists index.json without a size")
      else .error (indexText what c s!"holds index.json as {entryKindText e}")
  | _ => .error (indexText what c "lists index.json more than once")

/-- G2: the listing's run → `index.json`'s blob. -/
def listOf (root what c : String) (o : Grow.GitObs) : Except String Blob :=
  match ended o with
  | .error why => .error (readText root why)
  | .ok (0, out, _) =>
    match parseTree out with
    | some es => indexEntry what c es
    | none => .error (indexText what c (listingReason out))
  | .ok (n, _, err) => .error (readText root (exitText n err))

/-- G2: the blob's run → its bytes, exactly the listed size (the run's cap). -/
def blobOf (root what c : String) (bl : Blob) (o : Grow.GitObs) : Except String ByteArray :=
  match ended o with
  | .error why => .error (readText root why)
  | .ok (0, out, _) =>
    if out.size == bl.size then .ok out
    else .error (indexText what c "holds an index.json other than its listing")
  | .ok (n, _, err) => .error (readText root (exitText n err))

/-- G2 + U10: the bytes' index (schema 1 or 2). -/
def indexOf (what c : String) (b : ByteArray) : Except String IndexFile :=
  match decodeIndex b with
  | .ok i => .ok i
  | .error e =>
    .error (indexText what c s!"holds an index.json outside schemas 1 and 2: {e.render}")

/-- One growth git read of `sub` (`cap` bytes of stdout) → `k` with its observation. -/
def git {α : Type} (root : String) (sub : List String) (cap : Nat)
    (k : Grow.GitObs → Plan (Except Outcome α)) : Plan (Except Outcome α) :=
  ask (.git (repo root) (args root sub) cap secs) Response.git?
    (.pure (.error (refusal [internalText "git"]))) k

/-- G2: `index.json` at commit `c` (its role `what` in the texts) — `ls-tree`, `cat-file`, U10's
decode; each refusal = exit 2; `k` = what a read returns of `c` + its index. -/
def indexAt {α : Type} (root what c : String) (k : String → IndexFile → α) :
    Plan (Except Outcome α) :=
  git root (listArgs c) listCap fun o =>
    match listOf root what c o with
    | .error l => .pure (.error (refusal [l]))
    | .ok bl =>
      git root (blobArgs (String.ofList (bl.oid.map charOf))) bl.size fun o =>
        match blobOf root what c bl o with
        | .error l => .pure (.error (refusal [l]))
        | .ok b =>
          match indexOf what c b with
          | .error l => .pure (.error (refusal [l]))
          | .ok i => .pure (.ok (k c i))

/-- G2: `index.json` at the growth repository's `main` — `rev-parse`, then `indexAt`; each refusal
= exit 2; `k` = what a read returns of `main`'s commit + its index. -/
def readWith {α : Type} (root : String) (k : String → IndexFile → α) : Plan (Except Outcome α) :=
  git root mainArgs mainCap fun o =>
    match mainOf root o with
    | .error l => .pure (.error (refusal [l]))
    | .ok c => indexAt root "main" c k

/-- G2's base for `next` (its index). -/
def read (root : String) : Plan (Except Outcome IndexFile) := readWith root fun _ i => i

/-- G2's base for `start` (`main`'s commit + its index: the attempt's base). -/
def readPair (root : String) : Plan (Except Outcome (String × IndexFile)) :=
  readWith root fun c i => (c, i)

end FvdepCore.Grow.Base
