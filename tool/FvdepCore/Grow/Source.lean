import FvdepCore.Doc
import FvdepCore.Grow.Text
import FvdepCore.Profile.Check

/-! I3's source archive (contract `docs/contracts/U13-growth.md` I3, S4): the registry document's
`gitHead` (40 hex digits) + `repository` (a string, or an object's `url`) in one GitHub form —
`[git+]https://github.com/<o>/<r>[.git]`, `git://github.com/<o>/<r>[.git]`, `github:<o>/<r>` or
`<o>/<r>` (`<o>`, `<r>` = `[A-Za-z0-9._-]+`, not `.`-led) → the codeload URL of that commit's
archive (an S4 `<url>`); otherwise why the source stays absent. PyPI's source = the version's source
distribution; crates.io's index names none. Tier: data (contract I3: the archive proves no build
provenance, a source the rule cannot place is recorded absent, never fatal) — every request URL lies
under `codeload` or `pythonFiles` by construction (`startAllowed`). -/

namespace FvdepCore.Grow.Source

open FvdepCore.Json

/-- I3: the source archives' prefix. -/
def codeload : String := "https://codeload.github.com/"

/-- I3: `<o>` or `<r>` — one or more of `[A-Za-z0-9._-]`, not `.`-led. -/
def isPart : List Char → Bool
  | c :: cs => c != '.' && Text.nameChar c && cs.all Text.nameChar
  | [] => false

/-- `<o>/<r>` → its two parts (the first `/` splits them; `<r>` holds none). -/
def pair (cs : List Char) : Option (List Char × List Char) :=
  match cs.span (· != '/') with
  | (o, '/' :: r) => if isPart o && isPart r then some (o, r) else none
  | _ => none

/-- `.git`. -/
def dotGit : List Char := ['.', 'g', 'i', 't']

/-- `<o>/<r>[.git]`: a final `.git` dropped when the rest of `<r>` stays a part. -/
def pairGit (cs : List Char) : Option (List Char × List Char) :=
  match pair cs with
  | some (o, r) =>
    if dotGit.isSuffixOf r && isPart (r.take (r.length - 4)) then some (o, r.take (r.length - 4))
    else some (o, r)
  | none => none

/-- `git+https://github.com/`. -/
def gitHttps : List Char := "git+https://github.com/".toList

/-- `https://github.com/`. -/
def https : List Char := "https://github.com/".toList

/-- `git://github.com/`. -/
def gitProto : List Char := "git://github.com/".toList

/-- `github:`. -/
def shortcut : List Char := "github:".toList

/-- I3: a repository text → its `<o>` + `<r>` (the four forms in order), else `none`. -/
def repoOf (s : String) : Option (List Char × List Char) :=
  match Text.afterPrefix gitHttps s.toList with
  | some rest => pairGit rest
  | none =>
    match Text.afterPrefix https s.toList with
    | some rest => pairGit rest
    | none =>
      match Text.afterPrefix gitProto s.toList with
      | some rest => pairGit rest
      | none =>
        match Text.afterPrefix shortcut s.toList with
        | some rest => pair rest
        | none => pair s.toList

/-- The document's `repository`: a string, or an object's string `url`. -/
def repoText (ms : List (String × Value)) : Option String :=
  match ms.lookup "repository" with
  | some (.str s) => some s
  | some (.obj ds) =>
    match ds.lookup "url" with
    | some (.str s) => some s
    | _ => none
  | _ => none

/-- A hex digit of either case. -/
def hexDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def noHeadText : String := "the registry document has no gitHead"

def badHeadText : String := "the registry document's gitHead is not 40 hex digits"

def noRepoText : String := "the registry document has no repository URL"

def formText : String := "the repository is not a GitHub repository in a supported form"

def longText : String := "the source URL would pass 2048 bytes"

/-- I3: a found document's members → the source archive's URL (an S4 `<url>`), else why the source
stays absent with no URL tried (each reason a fixed text: no byte of the document enters it). -/
def urlOf (ms : List (String × Value)) : Except String String :=
  match ms.lookup "gitHead" with
  | some (.str h) =>
    if h.length == 40 && h.toList.all hexDigit then
      match repoText ms with
      | some s =>
        match repoOf s with
        | some (o, r) =>
          let u := codeload ++ (String.ofList o ++ "/" ++ String.ofList r ++ "/tar.gz/" ++ h)
          if Text.isUrl u then .ok u else .error longText
        | none => .error formText
      | none => .error noRepoText
    else .error badHeadText
  | _ => .error noHeadText

/-! ## Per ecosystem -/

/-- I3: PyPI's archives' prefix. -/
def pythonFiles : String := "https://files.pythonhosted.org/packages/"

/-- PyPI's files of the answered version (`urls`' objects). -/
def filesOf (ms : List (String × Value)) : List (List (String × Value)) :=
  match ms.lookup "urls" with
  | some (.arr fs) =>
    fs.filterMap fun
      | .obj f => some f
      | _ => none
  | _ => []

def crateText : String := "crates.io's index names no source archive"

def noSdistText : String := "the registry lists no gzipped source distribution"

def sdistText : String := "the source distribution's URL is not a URL under PyPI's file host"

/-- I3 for PyPI: the version's source distribution (the first `sdist` whose name ends in
`.tar.gz`). -/
def sdistOf (ms : List (String × Value)) : Except String String :=
  let sdist :=
    (filesOf ms).find? fun f =>
      f.lookup "packagetype" matches some (.str "sdist") &&
        match f.lookup "filename" with
        | some (.str n) => n.endsWith ".tar.gz"
        | _ => false
  match sdist.bind (·.lookup "url") with
  | some (.str u) =>
    if (Text.afterPrefix pythonFiles.toList u.toList).isSome && Text.isUrl u then .ok u
    else .error sdistText
  | _ => .error noSdistText

/-- I3: a found document's members → its source archive's URL by ecosystem, else why the source
stays absent. -/
def sourceOf : Text.Eco → List (String × Value) → Except String String
  | .npm, ms => urlOf ms
  | .crates, _ => .error crateText
  | .pypi, ms => sdistOf ms

/-- A failed source fetch's reason — an S4 `<text>`: the fetch's cause §1-escaped, then cut to at
most 1,024 bytes. -/
def fetchText (cause : String) : String :=
  Profile.cutDetail (Doc.escapeControls ("the source archive could not be fetched: " ++ cause))

end FvdepCore.Grow.Source
