import FvdepCore.Json.Decode
import FvdepCore.Package.Grammar
import FvdepCore.Scan.Layout
import FvdepCore.Scan.Model
import Std.Data.HashSet

/-! F5: `lake-manifest.json` → its occurrences (`docs/contracts/U12-scan.md` V1–V4, J1, L1, L7, B3;
A6's order): J's decode → the version member → the top-level members in J's member order → each
`packages` entry (V2: its `type` first) → B3's identities → V3's unique names → V4's occurrences
(no graph: a git entry's scope = direct iff `inherited` is false; a path entry = local, no row).
Proven exact against `FvdepAudit.Scan.Lake.Spec.LakeS` (`lakeExact`, `lakeScopeExact`). -/

namespace FvdepCore.Scan.Lake

open FvdepCore.Json (Value)
open Layout

/-- V2: an entry — its name's components (V3), its revision (a git entry's; `none` = a path
entry), `inherited`. -/
structure Entry where
  name : List String
  rev : Option String
  inherited : Bool
  deriving Repr, DecidableEq, Inhabited

/-! ## V3 names -/

/-- V3: an ASCII identifier's first character (a letter or `_`). -/
def idStart (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

/-- V3: an ASCII identifier's later characters (+ digits, `'`, `!`, `?`). -/
def idRest (c : Char) : Bool :=
  idStart c || ('0' ≤ c && c ≤ '9') || c == '\'' || c == '!' || c == '?'

/-- V3: a Unicode `Cc` character (U+0000–U+001F, U+007F–U+009F). -/
def isCc (c : Char) : Bool := c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat ≤ 0x9f)

/-- V3's reader states: a component begins, inside an identifier, inside `«…»`, after `»`. -/
inductive NameSt where
  | start
  | ident
  | quoted
  | closed
  deriving Repr, DecidableEq

/-- V3: the components of the rest `cs` in state `st`; `cur` = the current component's
characters (reversed), `acc` = the earlier components (reversed). -/
def nameGo : NameSt → List Char → List Char → List String → Option (List String)
  | .start, c :: r, _, acc =>
    if c == '«' then nameGo .quoted r [] acc
    else if idStart c then nameGo .ident r [c] acc else none
  | .start, [], _, _ => none
  | .ident, c :: r, cur, acc =>
    if c == '.' then nameGo .start r [] (String.ofList cur.reverse :: acc)
    else if idRest c then nameGo .ident r (c :: cur) acc else none
  | .ident, [], cur, acc => some (String.ofList cur.reverse :: acc).reverse
  | .quoted, c :: r, cur, acc =>
    if c == '»' then
      if cur.isEmpty then none else nameGo .closed r [] (String.ofList cur.reverse :: acc)
    else if isCc c then none else nameGo .quoted r (c :: cur) acc
  | .quoted, [], _, _ => none
  | .closed, c :: r, _, acc => if c == '.' then nameGo .start r [] acc else none
  | .closed, [], _, acc => some acc.reverse

/-- V3: a name text's components (`none` outside the owned subset). -/
def name (s : String) : Option (List String) := nameGo .start s.toList [] []

/-- V3 + L1: the package text = the components joined by `.` (display alone). -/
def display (cs : List String) : String := ".".intercalate cs

/-! ## Layout (V1, V2) -/

/-- V3: a Lean name. -/
def nameChk (v : Value) : Except String Unit := do
  let s ← jstr v
  if (name s).isSome then
    .ok ()
  else
    .error (": " ++ jrender v ++ " is no Lean name")

/-- V2: a git revision = 40 lowercase hex digits. -/
def isRev (s : String) : Bool := s.toList.length == 40 && s.toList.all Package.Grammar.hexChar

/-- V2: a revision. -/
def revChk (v : Value) : Except String Unit := do
  let s ← jstr v
  if isRev s then
    .ok ()
  else
    .error ": not a commit (40 lowercase hex digits)"

/-- V2: a git entry's members. -/
def gitRules : Rules Value :=
  ⟨[("type", fun _ => .ok ()), ("url", jstrChk), ("rev", revChk), ("name", nameChk),
      ("inherited", jboolChk), ("inputRev", jstrOrNull), ("subDir", jstrOrNull),
      ("manifestFile", jstrOrNull), ("scope", jstrChk), ("configFile", jstrChk)],
    []⟩

/-- V2: a path entry's members (`copy` from 1.3.0 alone: `v13`). -/
def pathRules (v13 : Bool) : Rules Value :=
  ⟨[("type", fun _ => .ok ()), ("dir", jstrChk), ("name", nameChk), ("inherited", jboolChk),
        ("scope", jstrChk), ("configFile", jstrChk), ("manifestFile", jstrOrNull)] ++
      (if v13 then [("copy", jboolChk)] else []),
    []⟩

/-- V2: an entry's type, read first — `git` (true) or `path` (false). -/
def isGit (ms : List (String × Value)) : Except String Bool :=
  match ms.lookup "type" with
  | some (.str t) =>
    if t == "git" then .ok true
    else
      if t == "path" then .ok false else .error ("/type: an unsupported type " ++ jrender (.str t))
  | some t => .error ("/type: an unsupported type " ++ jrender t)
  | none => .error "/type: missing"

/-- V2: a git entry's record (its members, then the required ones). -/
def gitEntry (ms : List (String × Value)) : Except String Entry := do
  pass gitRules ms
  need ms "url"
  need ms "rev"
  need ms "name"
  need ms "inherited"
  pure ⟨(name (jgetStr ms "name")).getD [], some (jgetStr ms "rev"), jgetBool ms "inherited"⟩

/-- V2: a path entry's record (its members, then the required ones). -/
def pathEntry (v13 : Bool) (ms : List (String × Value)) : Except String Entry := do
  pass (pathRules v13) ms
  need ms "dir"
  need ms "name"
  need ms "inherited"
  pure ⟨(name (jgetStr ms "name")).getD [], none, jgetBool ms "inherited"⟩

/-- V2: one entry (an object; its `type` first). -/
def entry (v13 : Bool) (v : Value) : Except String Entry := do
  let ms ← jobj v
  if (← isGit ms) then
    gitEntry ms
  else
    pathEntry v13 ms

/-- V1: the supported format versions. -/
def versions : List String := ["1.1.0", "1.2.0", "1.3.0"]

/-- V1 + A6: the version member first. -/
def version (ms : List (String × Value)) : Except String String :=
  match ms.lookup "version" with
  | some (.str s) =>
    if versions.contains s then .ok s else .error ("unsupported version " ++ jrender (.str s))
  | some x => .error ("unsupported version " ++ jrender x)
  | none => .error "/version: missing"

/-- V1: the top-level members (`fixedToolchain` from 1.2.0 on: `fixed`). -/
def topRules (fixed : Bool) : Rules Value :=
  ⟨[("version", fun _ => .ok ()), ("packages", fun v => unit (jarr v)), ("name", nameChk),
        ("lakeDir", jstrChk), ("packagesDir", jstrOrNull)] ++
      (if fixed then [("fixedToolchain", jboolChk)] else []),
    []⟩

/-- V3: the first entry whose name an earlier entry carries, from index `i`. -/
def repeated (seen : Std.HashSet (List String)) : Nat → List Entry → Except String Unit
  | _, [] => .ok ()
  | i, e :: es =>
    if seen.contains e.name then
      .error ("/packages/" ++ toString i ++ ": a repeated package name " ++ display e.name)
    else repeated (seen.insert e.name) (i + 1) es

/-- V1–V3 + B3: the entries of a decoded manifest, in order. -/
def manifest (v : Value) : Except String (List Entry) := do
  let ms ← (jobj v).mapError fun _ => "the document is no object"
  let ver ← version ms
  pass (topRules (ver != "1.1.0")) ms
  need ms "packages"
  need ms "name"
  need ms "lakeDir"
  let es ← (mapAt (entry (ver == "1.3.0")) 0 (jgetArr ms "packages")).mapError ("/packages" ++ ·)
  check (es.length ≤ maxIds) ("more than " ++ toString maxIds ++ " identities")
  repeated {} 0 es
  pure es

/-- V4 + L7: a git entry's occurrence (scope direct iff `inherited` is false). -/
def occurrence (e : Entry) : Option Occurrence :=
  e.rev.map fun r => .resolved .lake (display e.name) (some r) .git {} !e.inherited

/-- V4 + L7: each git entry's occurrence, in order. -/
def occurrences (es : List Entry) : List Occurrence := es.filterMap occurrence

/-- F5: a `lake-manifest.json`'s bytes → its occurrences, or the first refusal's cause. -/
def read (b : ByteArray) : Except String (List Occurrence) :=
  match Json.decode b with
  | .ok v => (manifest v).map occurrences
  | .error e => .error (jcause e)

end FvdepCore.Scan.Lake
