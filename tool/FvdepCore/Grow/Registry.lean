import FvdepCore.Grow.Rank
import FvdepCore.Grow.Select
import FvdepCore.Grow.Source
import FvdepCore.Scan.Sri

/-! I2 + I5's registry documents (contract `docs/contracts/U13-growth.md` I1, I2, I5, E2), one form
per ecosystem: npm's registry (a version's document; `latest` = the dist-tag), crates.io's index
(one JSON line per release; the latest = its greatest release that is neither yanked nor a
pre-release), PyPI's JSON API (a version's document; the latest = its default answer). A request's
URL, its bounds (16 MiB, 60 s), the answer's reading (`answerOf`: HTTP 404 = unavailable; HTTP 200 =
J's grammar without its string cap (`decodeLoose`), then the document's checks in order; a refusal =
`unsupported` naming its cause) + an archive's identity in the algorithm its registry publishes.
Tier: data (contract I) — each judgment it feeds is checked again by a kernel claim: E2's key by
`judgeFound` (the target at the answer's version parses back), the request's URL, cap + time by
`nextAllowed`, the archive's origin + digest by `start`'s claims (U13-P4). -/

namespace FvdepCore.Grow.Registry

open FvdepCore FvdepCore.Json

/-- I2: a registry answer's cap (16 MiB). -/
def cap : Nat := 16777216

/-- I7: a registry request's time (an API: 60 s). -/
def secs : Nat := 60

/-- I5: the statuses a registry request accepts (404 = no such version). -/
def accepts : List Nat := [200, 404]

/-- I1: the origin every registry request's URL starts with. -/
def origin : Text.Eco → String
  | .npm => "https://registry.npmjs.org/"
  | .crates => "https://index.crates.io/"
  | .pypi => "https://pypi.org/pypi/"

/-- I3: the origin every package archive's URL starts with. -/
def archiveOrigin : Text.Eco → String
  | .npm => "https://registry.npmjs.org/"
  | .crates => "https://static.crates.io/crates/"
  | .pypi => Source.pythonFiles

/-- I3: the package archive's stored name. -/
def file : Text.Eco → String
  | .npm => "package.tgz"
  | .crates => "package.crate"
  | .pypi => "package.whl"

/-- crates.io's index directory of a lower-case name. -/
def indexDir : List Char → List Char
  | [] => []
  | [_] => ['1', '/']
  | [_, _] => ['2', '/']
  | [a, _, _] => ['3', '/', a, '/']
  | a :: b :: c :: d :: _ => [a, b, '/', c, d, '/']

/-- I1 + I5: a request's URL — npm: the name (a scoped name's `/` as `%2f`), then the pinned version
or `latest`; crates.io: the name's index file (every release); PyPI: the name, the pinned version
when there is one, `/json`. -/
def url (r : Req) : String :=
  origin r.eco ++
    match r.eco with
    | .npm => Rank.transport r.pkg ++ "/" ++ r.ver.getD "latest"
    | .crates =>
      let cs := r.pkg.toList.map Char.toLower
      String.ofList (indexDir cs ++ cs)
    | .pypi => r.pkg ++ (r.ver.map ("/" ++ ·)).getD "" ++ "/json"

/-- I3 + R2 (5): an archive's identity text (P10) in the algorithm its registry publishes. -/
def identity (sha sha512 : ByteArray → String) (e : Text.Eco) (b : ByteArray) : String :=
  match e with
  | .npm => "sha512:" ++ sha512 b
  | .crates | .pypi => "sha256:" ++ sha b

/-- What `start` stages from a found document (I2 + I3): its bytes (`inputs/registry.json`), the
archive's URL, the identity text the registry publishes for it (`identity`'s form) + the document's
members (I3's source). -/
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

def archiveUrlCause : String :=
  "the archive's URL is not a URL of at most 2048 printable ASCII bytes"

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

/-- I2's checks over npm's decoded document for package `pkg`, in order: an object, `name` = `pkg`,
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
    need (t.startsWith (archiveOrigin .npm)) s!"dist.tarball is not under {archiveOrigin .npm}"
    need (Text.isUrl t) urlCause
    let i ← str ds "integrity" "the registry document has no dist.integrity"
    let d ← sha512Of i
    pure (v, ⟨b, t, "sha512:" ++ d, ms⟩)
  | _ => .error "the registry document is not a JSON object"

/-! ## crates.io -/

/-- A file's lines without their LFs (a final unterminated line included). -/
def linesOf (b : ByteArray) : List ByteArray :=
  Id.run do
    let mut out := #[]
    let mut start := 0
    for i in [0:b.size] do
      if b[i]! == 10 then
        out := out.push (b.extract start i)
        start := i + 1
    if start < b.size then
      out := out.push (b.extract start b.size)
    return out.toList

/-- One release of crates.io's index: its version, its archive's SHA-256 (hex), whether it was
yanked, its line's members. -/
structure Release where
  ver : String
  cksum : String
  yanked : Bool
  members : List (String × Value)

/-- One index line for crate `pkg`: an object with `name` = `pkg`, `vers` in I1's class, `cksum` =
64 lowercase hex digits, a boolean `yanked`. -/
def releaseOf (pkg : String) (line : ByteArray) : Except String Release :=
  match decodeLoose line with
  | .ok (.obj ms) => do
    let n ← str ms "name" "the registry document has no name"
    need (n == pkg) "the registry document names another package"
    let v ← str ms "vers" "the registry document has no version"
    need (Text.isVersion v) "the registry document's version is not a crate version"
    let c ← str ms "cksum" "the registry document has no checksum"
    need (Package.Grammar.isHex 64 c.toList) "the registry document's checksum is not a SHA-256"
    match ms.lookup "yanked" with
    | some (.bool y) =>
      pure ⟨v, c, y, ms⟩
    | _ =>
      .error "the registry document does not say whether the version was yanked"
  | .ok _ => .error "the registry document is not a JSON object"
  | .error _ => .error jsonCause

/-- A release version's three numbers (build metadata dropped; a pre-release = none). -/
def triple (v : String) : Option (Nat × Nat × Nat) :=
  match (Package.Grammar.brk '+' v.toList).1 with
  | cs =>
    match Ids.cut '.' cs with
    | [a, b, c] =>
      if [a, b, c].all fun p => !p.isEmpty && p.all Package.Grammar.digit then
        let n (p : List Char) := p.foldl (fun x d => 10 * x + Text.dval d) 0
        some (n a, n b, n c)
      else none
    | _ => none

/-- Three numbers' order. -/
def tripleLt (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- I5: the greatest release that is neither yanked nor a pre-release (the first of equals). -/
def greatest (rs : List Release) : Option Release :=
  (rs.foldl
        (fun best r =>
          if r.yanked then best
          else
            match triple r.ver, best with
            | none, _ => best
            | some t, some (t', _) => if tripleLt t' t then some (t, r) else best
            | some t, none => some (t, r))
        none).map
    (·.2)

/-- I3: a crate's archive URL (a `+` of the version as `%2B`). -/
def crateUrl (pkg ver : String) : String :=
  archiveOrigin .crates ++ pkg ++ "/" ++ pkg ++ "-" ++
    String.ofList (ver.toList.flatMap fun c => if c == '+' then ['%', '2', 'B'] else [c]) ++
    ".crate"

/-- I2 + I5 for crates.io: every line of the index file read, then the pinned release (absent =
unavailable, yanked = unsupported) or the greatest. -/
def crateOf (r : Req) (b : ByteArray) : Answer Doc :=
  match (linesOf b).mapM (releaseOf r.pkg) with
  | .error c => .unsupported c
  | .ok rs =>
    let found (x : Release) : Answer Doc :=
      if Text.isUrl (crateUrl r.pkg x.ver) then
        .found x.ver ⟨b, crateUrl r.pkg x.ver, "sha256:" ++ x.cksum, x.members⟩
      else .unsupported archiveUrlCause
    match r.ver with
    | some v =>
      match rs.find? (·.ver == v) with
      | none => .unavailable
      | some x => if x.yanked then .unsupported s!"the registry yanked version {v}" else found x
    | none =>
      match greatest rs with
      | none =>
        .unsupported "the registry lists no release that is neither yanked nor a pre-release"
      | some x => found x

/-! ## PyPI -/

/-- PEP 503: a project name in lower case, each run of `-`, `_` + `.` as one `-`. -/
def normalized (s : String) : String :=
  let sep (c : Char) : Bool := c == '-' || c == '_' || c == '.'
  let rec go : Bool → List Char → List Char
    | _, [] => []
    | prev, c :: cs =>
      if sep c then if prev then go true cs else '-' :: go true cs else c.toLower :: go false cs
  String.ofList (go false s.toList)

/-- I2 for PyPI's document of package `pkg`, in order: `info.name` (normalized) = `pkg`,
`info.version` in I1's class, the version's first pure-Python wheel (a `bdist_wheel` whose name ends
in `-none-any.whl`) that was not yanked, its URL under PyPI's file host + an S4 `<url>`, its
`digests.sha256` = 64 lowercase hex digits. -/
def pypiOf (pkg : String) (b : ByteArray) : Value → Except String (String × Doc)
  | .obj ms => do
    let info ← obj ms "info" "the registry document has no info object"
    let n ← str info "name" "the registry document has no name"
    need (normalized n == pkg) "the registry document names another package"
    let v ← str info "version" "the registry document has no version"
    need (Text.isVersion v) "the registry document's version is outside fvdep's version characters"
    let wheel :=
      (Source.filesOf ms).find? fun f =>
        f.lookup "packagetype" matches some (.str "bdist_wheel") &&
          (match f.lookup "filename" with
          | some (.str n) => n.endsWith "-none-any.whl"
          | _ => false) &&
          f.lookup "yanked" matches some (.bool false)
    match wheel with
    | none =>
      .error "the registry lists no pure-Python wheel of the version"
    | some f =>
      do
        let u ← str f "url" "the wheel has no URL"
        need (u.startsWith (archiveOrigin .pypi)) s!"the wheel is not under {archiveOrigin .pypi}"
        need (Text.isUrl u) archiveUrlCause
        let ds ← obj f "digests" "the wheel has no digests"
        let d ← str ds "sha256" "the wheel has no SHA-256"
        need (Package.Grammar.isHex 64 d.toList)
            "the wheel's SHA-256 is not 64 lowercase hex digits"
        pure (v, ⟨b, u, "sha256:" ++ d, ms⟩)
  | _ => .error "the registry document is not a JSON object"

/-! ## Answers -/

/-- A decoded document's answer: `f`'s version + document, else its cause. -/
def documentOf (f : Value → Except String (String × Doc)) (b : ByteArray) : Answer Doc :=
  match decodeLoose b with
  | .error _ => .unsupported jsonCause
  | .ok v =>
    match f v with
    | .ok (ver, d) => .found ver d
    | .error c => .unsupported c

/-- I2 + I5: a registry answer to request `r` (its accepted status `code`, its bytes) → E2's typed
answer: 404 = unavailable; else the ecosystem's document — a refusal = unsupported (its cause). -/
def answerOf (r : Req) (code : Nat) (b : ByteArray) : Answer Doc :=
  if code == 404 then .unavailable
  else
    match r.eco with
    | .npm => documentOf (docOf r.pkg b) b
    | .crates => crateOf r b
    | .pypi => documentOf (pypiOf r.pkg b) b

end FvdepCore.Grow.Registry
