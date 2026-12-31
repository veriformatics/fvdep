import FvdepCore.Scan.Lake

namespace ScanLakeT

open FvdepCore.Scan

/-- 40 copies of `c` (a revision's form). -/
def rev (c : Char) : String := String.ofList (List.replicate 40 c)

/-- A git entry's object: name, revision, `inherited`, extra members (each led by `,`). -/
def git (name : String) (r : String := rev 'a') (inh : Bool := false) (extra : String := "") :
    String :=
  "{\"type\":\"git\",\"url\":\"https://example.org/x\",\"rev\":\"" ++ r ++ "\",\"name\":\"" ++
    name ++
    "\",\"inherited\":" ++
    toString inh ++
    extra ++
    "}"

/-- A path entry's object. -/
def path (name : String) (extra : String := "") : String :=
  "{\"type\":\"path\",\"dir\":\"./lib\",\"name\":\"" ++ name ++ "\",\"inherited\":false" ++ extra ++
    "}"

/-- A manifest of version `ver` holding the entries `ps` + extra top members. -/
def doc (ps : List String) (ver : String := "1.1.0") (extra : String := "") : String :=
  "{\"version\":\"" ++ ver ++ "\",\"packagesDir\":null,\"packages\":[" ++ ",".intercalate ps ++
    "],\"name\":\"Main\",\"lakeDir\":\".lake\"" ++
    extra ++
    "}"

def occ (n r : String) (direct : Bool) : Occurrence := .resolved .lake n (some r) .git {} direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match FvdepCore.Scan.Lake.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match FvdepCore.Scan.Lake.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("scan lake: git entries in file order, direct iff not inherited, a path entry none (V4)",
      fun _ =>
      accepts (doc [git "AIndirect" (inh := true), path "Local", git "ZDirect" (rev 'b')])
        [occ "AIndirect" (rev 'a') false, occ "ZDirect" (rev 'b') true]),
    ("scan lake: identities = component lists, the package = them joined by . (V3)", fun _ =>
      accepts
        (doc
          [git "A.B", git "«A.B»" (rev 'b'), git "«package-name».X!" (rev 'c'),
            git "«C»" (rev 'd')])
        [occ "A.B" (rev 'a') true, occ "A.B" (rev 'b') true, occ "package-name.X!" (rev 'c') true,
          occ "C" (rev 'd') true]),
    ("scan lake: «A» = A, a repeated name refused at the later entry (V3)", fun _ =>
      refuses (doc [git "A", path "«A»"]) "/packages/1: a repeated package name A"),
    ("scan lake: 1.2.0's fixedToolchain + nullable git members, 1.3.0's copy (V1, V2)", fun _ =>
      accepts
          (doc [git "M" (extra := ",\"inputRev\":null,\"subDir\":null,\"manifestFile\":null")]
            "1.2.0" ",\"fixedToolchain\":true")
          [occ "M" (rev 'a') true] &&
        accepts (doc [path "L" ",\"copy\":true"] "1.3.0") []),
    ("scan lake: the version member first, quoted (V1, A6)", fun _ =>
      refuses (doc [] "1.0.0" ",\"zzz\":1") "unsupported version \"1.0.0\"" &&
        refuses "{\"version\":7,\"packages\":[]}" "unsupported version 7" &&
        refuses "{\"packages\":[]}" "/version: missing"),
    ("scan lake: J's refusals = its causes (J1)", fun _ =>
      refuses "{\"version\":" "malformed JSON" &&
        refuses "{\"version\":\"1.1.0\",\"version\":\"1.1.0\"}" "a duplicate key /version" &&
        refuses "[1]" "the document is no object"),
    ("scan lake: top members in J's order, then the required ones (V1, A6)", fun _ =>
      refuses (doc [] "1.1.0" ",\"fixedToolchain\":false") "/fixedToolchain: an unknown member" &&
        refuses (doc [] "1.2.0" ",\"fixedToolchain\":0,\"zzz\":1")
          "/fixedToolchain: not a boolean" &&
        refuses "{\"version\":\"1.1.0\",\"packages\":[],\"lakeDir\":\".lake\"}" "/name: missing" &&
        refuses "{\"version\":\"1.1.0\",\"packages\":[],\"name\":\"M\",\"lakeDir\":null}"
          "/lakeDir: not a string"),
    ("scan lake: an entry's type first, then its members, then the required ones (V2)", fun _ =>
      refuses (doc [path "L" ",\"type\":1"]) "a duplicate key /packages/0/type" &&
        refuses (doc ["{\"name\":\"A\",\"type\":\"archive\"}"])
          "/packages/0/type: an unsupported type \"archive\"" &&
        refuses (doc ["{\"name\":\"A\"}"]) "/packages/0/type: missing" &&
        refuses (doc ["1"]) "/packages/0: not an object" &&
        refuses (doc ["{\"type\":\"git\",\"name\":\"A\",\"rev\":\"x\"}"])
          "/packages/0/rev: not a commit (40 lowercase hex digits)" &&
        refuses (doc ["{\"type\":\"git\",\"name\":\"A\",\"rev\":\"" ++ rev 'a' ++ "\"}"])
          "/packages/0/url: missing"),
    ("scan lake: a member outside the entry's type = unknown (V2)", fun _ =>
      refuses (doc [path "L" ",\"inputRev\":null"]) "/packages/0/inputRev: an unknown member" &&
        refuses (doc [path "L" ",\"copy\":true"] "1.2.0") "/packages/0/copy: an unknown member"),
    ("scan lake: typed members (V2)", fun _ =>
      refuses (doc [git "A" (rev 'A')]) "/packages/0/rev: not a commit (40 lowercase hex digits)" &&
        refuses (doc [git "A" (extra := ",\"manifestFile\":0")])
          "/packages/0/manifestFile: neither a string nor null" &&
        refuses (doc [path "L" ",\"copy\":\"true\""] "1.3.0") "/packages/0/copy: not a boolean"),
    ("scan lake: names outside V3's subset", fun _ =>
      refuses (doc [git "invalid-name"]) "/packages/0/name: \"invalid-name\" is no Lean name" &&
        refuses (doc [git "A.0"]) "/packages/0/name: \"A.0\" is no Lean name" &&
        refuses (doc [git "A.«»"]) "/packages/0/name: \"A.«»\" is no Lean name" &&
        refuses (doc [git "É"]) "/packages/0/name: \"É\" is no Lean name" &&
        refuses (doc [git "A.«x\\u0085y»"]) "/packages/0/name: \"A.«x\u0085y»\" is no Lean name" &&
        refuses (doc [git "A."]) "/packages/0/name: \"A.\" is no Lean name" &&
        refuses (doc [git "«A»B"]) "/packages/0/name: \"«A»B\" is no Lean name" &&
        refuses (doc [git "«a\\u009fb»"]) "/packages/0/name: \"«a\u009fb»\" is no Lean name" &&
        refuses (doc [git "«a»xb"]) "/packages/0/name: \"«a»xb\" is no Lean name")]

end ScanLakeT
