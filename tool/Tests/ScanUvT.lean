import FvdepCore.Scan.Uv

namespace ScanUvT

open FvdepCore.Scan

def head : String := "version = 1\nrevision = 3\nrequires-python = \">=3.12\"\n\n"

def regSrc : String := "{ registry = \"https://pypi.org/simple\" }"

/-- A source table with one member `k` = the string `v`. -/
def src (k v : String) : String := "{ " ++ k ++ " = \"" ++ v ++ "\" }"

def py : String := "requires-python = \">=3.12\"\n\n"

/-- An sdist archive with the hash text `h`. -/
def sdist (h : String) : String := "sdist = { url = \"x\", hash = \"" ++ h ++ "\" }\n"

def manifestX : String := "[manifest]\nmembers = [\"x\"]\n\n"

/-- `n` copies of the digit `c`. -/
def hx (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

/-- A `[[package]]` record: name, an optional version, its source table + the rest verbatim. -/
def pkg (name : String) (ver : Option String) (src : String := regSrc) (rest : String := "") :
    String :=
  "[[package]]\nname = \"" ++ name ++ "\"\n" ++
    (ver.map fun v => "version = \"" ++ v ++ "\"\n").getD "" ++
    "source = " ++
    src ++
    "\n" ++
    rest ++
    "\n"

def deps (names : List String) : String :=
  "dependencies = [" ++ ", ".intercalate (names.map fun n => "{ name = \"" ++ n ++ "\" }") ++ "]\n"

def root : String := pkg "app" (some "0.1.0") "{ virtual = \".\" }"

/-- The virtual root with the rest `r` (its dependencies). -/
def rootWith (r : String) : String := pkg "app" (some "0.1.0") "{ virtual = \".\" }" r

def occ (n v : String) (direct : Bool) (c : Class := .registry) (as : List (Option String) := [])
    (alt : Bool := false) : Occurrence :=
  .resolved .pypi n (some v) c { artifact := .archives as, alternative := alt } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match Uv.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match Uv.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

def archives : String :=
  "sdist = { url = \"https://example.org/a.tar.gz\", hash = \"sha256:" ++ hx 'b' 64 ++
    "\", size = 10 }\n" ++
    "wheels = [{ url = \"https://example.org/a.whl\", hash = \"md5:" ++
    hx 'c' 32 ++
    "\", size = 10 }]\n"

def extraX (target : String) : String :=
  "\n[package.optional-dependencies]\nx = [{ name = \"" ++ target ++ "\" }]\n"

def twoA : String :=
  "dependencies = [{ name = \"a\", version = \"1.0\", source = " ++ regSrc ++ " }, " ++
    "{ name = \"a\", version = \"2.0\", source = " ++
    regSrc ++
    " }]\n"

def cases : List (String × (Unit → Bool)) :=
  [("scan uv: a root's chain + an extra's group = its occurrences, archive facts (U7, K4)", fun _ =>
      accepts
        (head ++ pkg "app" (some "0.1.0") "{ virtual = \".\" }" (deps ["a"]) ++
          pkg "a" (some "1.0") regSrc
            ("dependencies = [{ name = \"b\", extra = [\"x\"] }]\n" ++ archives) ++
          pkg "b" (some "2.0") regSrc (extraX "c") ++
          pkg "c" (some "3.0") ++
          pkg "d" (some "4.0"))
        [occ "a" "1.0" true .registry [some (hx 'b' 64), none], occ "b" "2.0" false,
          occ "c" "3.0" false]),
    ("scan uv: two reached identities of one name = alternatives (U8)", fun _ =>
      accepts
        (head ++ pkg "app" (some "0.1.0") "{ virtual = \".\" }" twoA ++ pkg "a" (some "1.0") ++
          pkg "a" (some "2.0"))
        [occ "a" "1.0" true (alt := true), occ "a" "2.0" true (alt := true)]),
    ("scan uv: git, url + path sources = their classes; a directory = a root (L2, L3)", fun _ =>
      accepts
        (head ++ pkg "app" none "{ editable = \".\" }" (deps ["g", "u", "p", "w"]) ++
          pkg "g" (some "1.0") "{ git = \"https://example.org/g?rev=1#abc\" }" ++
          pkg "u" (some "1.0") "{ url = \"https://example.org/u.tar.gz\" }" ++
          pkg "p" (some "1.0") (src "path" "dist/p.whl") ++
          pkg "w" none (src "directory" "lib/w"))
        [occ "g" "1.0" true .git, occ "u" "1.0" true .url, occ "p" "1.0" true .file]),
    ("scan uv: members name the roots; an unreached package = none (U6)", fun _ =>
      accepts
        (head ++ "[manifest]\nmembers = [\"app\", \"lib\"]\n\n" ++
          pkg "app" (some "0.1.0") "{ editable = \".\" }" (deps ["a"]) ++
          pkg "lib" (some "0.1.0") "{ editable = \"lib\" }" (deps ["b"]) ++
          pkg "a" (some "1.0") ++
          pkg "b" (some "1.0") ++
          pkg "c" (some "1.0"))
        [occ "a" "1.0" true, occ "b" "1.0" true]),
    ("scan uv: no revision = refused, after the version (U1, A6)", fun _ =>
      refuses ("version = 1\n" ++ py ++ root) "unsupported revision (absent)"),
    ("scan uv: version 2 = refused before any other member (U1, A6)", fun _ =>
      refuses ("version = 2\nrevision = 4\nextra = 1\n\n" ++ root) "unsupported version 2"),
    ("scan uv: revisions 3, 4 + 5 = one layout; 4 records an empty group (U1)", fun _ =>
      let lock (r : Nat) : String :=
        s!"version = 1\nrevision = {r}\n" ++ py ++
          pkg "app" (some "0.1.0") "{ editable = \".\" }"
            (deps ["a"] ++ "\n[package.dev-dependencies]\ndev = []\n") ++
          pkg "a" (some "1.0")
      [3, 4, 5].all fun r => accepts (lock r) [occ "a" "1.0" true]),
    ("scan uv: revisions 2 + 6 = refused (U1)", fun _ =>
      [2, 6].all fun r =>
        refuses (s!"version = 1\nrevision = {r}\n" ++ py ++ root) s!"unsupported revision {r}"),
    ("scan uv: requires-preview-features = refused (U1)", fun _ =>
      refuses (head ++ "requires-preview-features = 1\n\n" ++ root)
        "/requires-preview-features: uv preview features"),
    ("scan uv: no requires-python = refused (U1)", fun _ =>
      refuses ("version = 1\nrevision = 3\n\n" ++ root) "/requires-python: missing"),
    ("scan uv: a name outside PEP 503's normal form = refused (U3)", fun _ =>
      refuses (head ++ pkg "App" (some "0.1.0") "{ virtual = \".\" }")
        "/package/0/name: not a normalized name"),
    ("scan uv: two source kinds = refused (U4)", fun _ =>
      refuses (head ++ root ++ pkg "a" (some "1.0") "{ registry = \"x\", url = \"y\" }")
        "/package/1/source: more than one source kind"),
    ("scan uv: a hash outside its algorithm's form = refused (U4)", fun _ =>
      refuses (head ++ root ++ pkg "a" (some "1.0") regSrc (sdist "sha256:abc"))
        "/package/1/sdist/hash: outside the hash form"),
    ("scan uv: a registry package without a version = refused (U3)", fun _ =>
      refuses (head ++ root ++ pkg "a" none) "/package/1/version: missing"),
    ("scan uv: an edge to no package = dangling (U5)", fun _ =>
      refuses (head ++ pkg "app" (some "0.1.0") "{ virtual = \".\" }" (deps ["z"]))
        "/package/0/dependencies/0: dangling dependency z of app"),
    ("scan uv: an edge over two identities without a source = ambiguous (U5)", fun _ =>
      refuses (head ++ rootWith (deps ["a"]) ++ pkg "a" (some "1.0") ++ pkg "a" (some "2.0"))
        "/package/0/dependencies/0: ambiguous dependency a of app"),
    ("scan uv: a dangling edge in an optional group = refused under the group's name (U5)", fun _ =>
      refuses (head ++ root ++ pkg "b" (some "2.0") regSrc (extraX "z"))
        "/package/1/optional-dependencies/x/0: dangling dependency z of b"),
    ("scan uv: a repeated identity = refused at its second record (U5)", fun _ =>
      refuses (head ++ root ++ pkg "a" (some "1.0") ++ pkg "a" (some "1.0"))
        "/package/2: a repeated package a"),
    ("scan uv: no root + declared requirements = projectless (U6)", fun _ =>
      refuses (head ++ "[manifest]\nrequirements = [{ name = \"a\" }]\n\n" ++ pkg "a" (some "1.0"))
        "projectless uv.lock"),
    ("scan uv: no root, nothing declared = no project root (U6)", fun _ =>
      refuses (head ++ pkg "a" (some "1.0")) "no project root"),
    ("scan uv: two . roots = refused (U6)", fun _ =>
      refuses (head ++ root ++ pkg "app2" (some "0.1.0") "{ editable = \".\" }")
        "several project roots"),
    ("scan uv: a member without its local package = refused (U6)", fun _ =>
      refuses (head ++ manifestX ++ root) "member x: no single local package"),
    ("scan uv: M's refusal = its line + column (O4)", fun _ =>
      refuses "version = 1\n[[package]\n" "line 2 column 10: expected \"]]\"")]

end ScanUvT
