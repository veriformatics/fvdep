import FvdepAudit.Library.Spec
import FvdepCore.Grow.Delta

/-! Spec for G3's delta check (contract `docs/contracts/U13-growth.md` G3, M1), written from the
contract apart from `FvdepCore.Grow.Delta`: git's measured `diff-tree -r -z --raw` layout, the
growth file set + the rule. -/

namespace FvdepAudit.Grow.Delta.Spec

open FvdepCore.Grow.Delta FvdepAudit.Library.Spec FvdepAudit.Hash.Spec

/-- G3: a record's header: `:` m1 SP m2 SP o1 SP o2 SP S. -/
def headS (r : Rec) : List UInt8 :=
  ascii ":" ++ r.src ++ ascii " " ++ r.dst ++ ascii " " ++ r.srcOid ++ ascii " " ++ r.dstOid ++
    ascii " " ++
    [r.status]

/-- G3: a record as git prints it under `-z`: the header, NUL, the path, NUL. -/
def recordS (r : Rec) : List UInt8 := headS r ++ [0] ++ r.path ++ [0]

/-- G3: a whole output: the records in order. -/
def layoutS (rs : List Rec) : List UInt8 := (rs.map recordS).flatten

/-- G3: a record git prints: 6-digit octal modes, 40-digit lowercase hex object names, a status
letter of a two-tree diff without rename detection (`A`, `D`, `M`, `T`), a nonempty path without
NUL. -/
def RecWF (r : Rec) : Prop :=
  r.src.length = 6 ∧
    (∀ b ∈ r.src, 48 ≤ b ∧ b ≤ 55) ∧
    r.dst.length = 6 ∧
    (∀ b ∈ r.dst, 48 ≤ b ∧ b ≤ 55) ∧
    r.srcOid.length = 40 ∧
    (∀ b ∈ r.srcOid, 48 ≤ b ∧ b ≤ 57 ∨ 97 ≤ b ∧ b ≤ 102) ∧
    r.dstOid.length = 40 ∧
    (∀ b ∈ r.dstOid, 48 ≤ b ∧ b ≤ 57 ∨ 97 ≤ b ∧ b ≤ 102) ∧
    [r.status] ∈ [ascii "A", ascii "D", ascii "M", ascii "T"] ∧ r.path ≠ [] ∧ 0 ∉ r.path

/-- M1: the growth file set's files. -/
def FilesS : List String :=
  ["Fvdep.lean", "FvdepPreview.lean", "FvdepProofs.lean", "tools/trees.lock", "index.json",
    "lifecycle-v1.json", "docs/library.md", "docs/dependencies.md"]

/-- M1: its directories. -/
def DirsS : List String :=
  ["Fvdep", "FvdepPreview", "FvdepProofs", "profiles/npm", "profiles/crates", "profiles/pypi"]

/-- U5b L4's plain shape at its caps, spelled: a nonempty text without NUL, every component
nonempty + not led by `.`, at most 4,096 bytes + 32 components. -/
def PlainS (s : String) : Prop :=
  s ≠ "" ∧
    '\x00' ∉ s.toList ∧
    (∀ c ∈ s.splitOn "/", c ≠ "" ∧ c.toList.head? ≠ some '.') ∧
    s.utf8ByteSize ≤ 4096 ∧ (s.splitOn "/").length ≤ 32

/-- M1: a path inside the growth file set: a UTF-8 text in U5b L4's plain shape, naming a listed
file or lying below a listed directory. -/
def InsideS (p : List UInt8) : Prop :=
  (∃ s, utf8 s = p ∧ PlainS s) ∧
    ((∃ f ∈ FilesS, p = ascii f) ∨ ∃ d ∈ DirsS, ∃ rest, p = ascii d ++ ascii "/" ++ rest)

/-- G3: an addition of a regular file (`000000` → `100644`) or a modification keeping its mode
(`100644` or `100755` on both sides), at a path inside the growth file set. -/
def AllowedS (r : Rec) : Prop :=
  InsideS r.path ∧
    ([r.status] = ascii "A" ∧ r.src = ascii "000000" ∧ r.dst = ascii "100644" ∨
      [r.status] = ascii "M" ∧ r.src = r.dst ∧ (r.dst = ascii "100644" ∨ r.dst = ascii "100755"))

/-- G3: every record allowed (`none`), else the path of the first record (git's order) the rule
refuses. -/
def DeltaS (rs : List Rec) (o : Option (List UInt8)) : Prop :=
  o = none ∧ (∀ r ∈ rs, AllowedS r) ∨
    ∃ pre r post, rs = pre ++ r :: post ∧ (∀ x ∈ pre, AllowedS x) ∧ ¬AllowedS r ∧ o = some r.path

end FvdepAudit.Grow.Delta.Spec
