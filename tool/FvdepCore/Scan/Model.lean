/-! The format-independent lock model of the U12 scan contract (`docs/contracts/U12-scan.md` L1,
L2, L7, K3 + K4's facts): what each reader records about an identity + the occurrences K classifies.
-/

namespace FvdepCore.Scan

/-- L1: an occurrence's ecosystem (F1 + F2 `npm`, F3 `crates`, F4 `pypi`, F5 `lake`). -/
inductive Eco where
  | npm
  | crates
  | pypi
  | lake
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- L1's ecosystem text (a profile id's `<eco>`, the report's `ecosystem`). -/
def Eco.text : Eco → String
  | .npm => "npm"
  | .crates => "crates"
  | .pypi => "pypi"
  | .lake => "lake"

/-- L2: how the lock records an identity's acquisition; `localTree` = L2's `local` (a root, never
a row). -/
inductive Class where
  | registry
  | url
  | file
  | git
  | patched
  | bundled
  | runtime
  | localTree
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- L2's class name (O1's `not covered (<class>)`, L8's class key). -/
def Class.text : Class → String
  | .registry => "registry"
  | .url => "url"
  | .file => "file"
  | .git => "git"
  | .patched => "patched"
  | .bundled => "bundled"
  | .runtime => "runtime"
  | .localTree => "local"

/-- K4: the artifact observations a record carries, by format — `sri` (F1 + F2: whether the
integrity names a comparable representation + its SRI tokens as (algorithm, lowercase hex of the
digest)), `checksum` (F3: the `.crate`'s SHA-256, lowercase hex), `archives` (F4: per locked
archive its SHA-256 hex, `none` = no SHA-256 hash), `unrecorded` (F5). -/
inductive Facts where
  | sri (comparable : Bool) (tokens : List (String × String))
  | checksum (hex : Option String)
  | archives (hashes : List (Option String))
  | unrecorded
  deriving Repr, DecidableEq, Inhabited

/-- K3: an identity's observations — its artifact facts, a recorded runtime + option set (no v1
format records either: `none`), + F4 U8's alternative mark (≥ 2 reached identities of its name). -/
structure Obs where
  artifact : Facts := .unrecorded
  runtime : Option String := none
  options : Option (List String) := none
  alternative : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- L7: an occurrence — a reached non-local identity (its recorded version, class, observations +
scope: `direct` = L5's direct, else indirect) or L6's unresolved declaration (scope direct). -/
inductive Occurrence where
  |
  resolved (eco : Eco) (package : String) (version : Option String) (cls : Class) (obs : Obs)
    (direct : Bool)
  | unresolved (eco : Eco) (package : String) (range : String)
  deriving Repr, DecidableEq, Inhabited

/-- L1 + L4: an identity of a recorded graph — package, recorded version, class, observations + its
edges' targets (indices of the graph's identities; a reader resolves each edge, L4). -/
structure Ident where
  package : String
  version : Option String
  cls : Class
  obs : Obs := {}
  deps : List Nat := []
  deriving Repr, Inhabited

/-- A format's recorded graph (F1–F4): every identity of the lock, project records included. -/
structure Lock where
  eco : Eco
  ids : Array Ident
  deriving Repr, Inhabited

end FvdepCore.Scan
