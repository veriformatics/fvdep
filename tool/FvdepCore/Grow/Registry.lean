import FvdepCore.Grow.Rank
import FvdepCore.Grow.Select
import FvdepCore.Scan.Sri

/-! I2 + I5's registry documents (contract `docs/contracts/U13-growth.md` I1, I2, I5, E2): a
request's URL (I1: the name with a scoped name's `/` as `%2f`, then the version or `latest`), its
bounds (16 MiB, 60 s), the answer's reading (`answerOf`: HTTP 404 = unavailable; HTTP 200 = J's
grammar without its string cap (`decodeLoose`), then I2's members in order — `name`, `version`,
`dist.tarball`, `dist.integrity` —; a refusal = `unsupported` naming its cause). Tier: data
(contract I) — each judgment it feeds is checked again by a kernel claim: E2's key by `judgeFound`
(the target at the answer's version parses back), the request's URL, cap + time by `nextAllowed`,
the archive's host + SHA-512 by `start`'s claims (U13-P4). -/

namespace FvdepCore.Grow.Registry

open FvdepCore FvdepCore.Json

/-- I2: a registry answer's cap (16 MiB). -/
def cap : Nat := 16777216

/-- I7: a registry request's time (an API: 60 s). -/
def secs : Nat := 60

/-- I5: the statuses a registry request accepts (404 = no such version). -/
def accepts : List Nat := [200, 404]

/-- I1: the registry's origin — every registry URL starts with it, and so must a package archive's
(I2's `dist.tarball`). -/
def origin : String := "https://registry.npmjs.org/"

/-- I1 + I5: a request's URL — the name (a scoped name's `/` as `%2f`), then the pinned version or
`latest`. -/
def url (r : Req) : String := origin ++ Rank.transport r.pkg ++ "/" ++ r.ver.getD "latest"

/-- What `start` stages from a found document (I2 + I3): its bytes (`inputs/registry.json`), the
archive's URL, the `sha512` token's digest (lowercase hex of its 64 bytes) + the document's
members (I3's `gitHead` + `repository`). -/
structure Doc where
  bytes : ByteArray
  tarball : String
  digest : String
  members : List (String × Value)

def jsonCause : String := "the registry document is outside fvdep's JSON profile"

def tokenCause : String := "dist.integrity is not one canonical sha512 token"

/-- I3 + S4: the archive's URL is stored as an input's `url` (an S4 `<url>`: printable ASCII without
the space, at most 2,048 bytes). -/
def urlCause : String := "dist.tarball is not a URL of at most 2048 printable ASCII bytes"

/-- `cause` unless `b` holds. -/
def need (b : Bool) (cause : String) : Except String Unit := if b then .ok () else .error cause

/-- The string member `k` of `ms`, else `cause`. -/
def str (ms : List (String × Value)) (k cause : String) : Except String String :=
  match ms.lookup k with
  | some (.str s) => .ok s
  | _ => .error cause

/-- The object member `k` of `ms`, else `cause`. -/
def obj (ms : List (String × Value)) (k cause : String) : Except String (List (String × Value)) :=
  match ms.lookup k with
  | some (.obj ds) => .ok ds
  | _ => .error cause

/-- I2's one token: `dist.integrity` = exactly `sha512-<b>`, `<b>` the canonical base64 of 64
bytes → their lowercase hex. -/
def sha512Of (i : String) : Except String String :=
  match Scan.Sri.parse i with
  | some [("sha512", d)] => .ok d
  | _ => .error tokenCause

/-- I2's checks over a decoded document for package `pkg`, in order: an object, `name` = `pkg`,
`version` in I1's class, a `dist` object, `dist.tarball` under `origin` + an S4 `<url>`,
`dist.integrity` = one canonical `sha512` token → the version + what `start` stages; else the
first failing check. -/
def docOf (pkg : String) (b : ByteArray) : Value → Except String (String × Doc)
  | .obj ms => do
    let n ← str ms "name" "the registry document has no name"
    need (n == pkg) "the registry document names another package"
    let v ← str ms "version" "the registry document has no version"
    need (Text.isVersion v) "the registry document's version is not an npm version"
    let ds ← obj ms "dist" "the registry document has no dist object"
    let t ← str ds "tarball" "the registry document has no dist.tarball"
    need (t.startsWith origin) s!"dist.tarball is not under {origin}"
    need (Text.isUrl t) urlCause
    let i ← str ds "integrity" "the registry document has no dist.integrity"
    let d ← sha512Of i
    pure (v, ⟨b, t, d, ms⟩)
  | _ => .error "the registry document is not a JSON object"

/-- I2 + I5: a registry answer for package `pkg` (its accepted status `code`, its bytes) → E2's
typed answer: 404 = unavailable; else the document (`decodeLoose`, then `docOf`) — a refusal =
unsupported (its cause). -/
def answerOf (pkg : String) (code : Nat) (b : ByteArray) : Answer Doc :=
  if code == 404 then .unavailable
  else
    match decodeLoose b with
    | .error _ => .unsupported jsonCause
    | .ok v =>
      match docOf pkg b v with
      | .ok (ver, d) => .found ver d
      | .error c => .unsupported c

end FvdepCore.Grow.Registry
