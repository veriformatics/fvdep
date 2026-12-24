import FvdepCore.Library

/-! G3's delta check (contract `docs/contracts/U13-growth.md` G3, M1): the output of git's
`diff-tree -r -z --no-renames --ignore-submodules=none --raw <base> R0` read exactly (git 2.53.0's
measured layout: per record `:` m1 SP m2 SP o1 SP o2 SP S, NUL, the path, NUL), then the rule over
its records. Paths stay bytes, as git prints them under `-z`: a path that is no UTF-8 text or
leaves U5b L4's plain shape lies outside the growth file set. -/

namespace FvdepCore.Grow.Delta

open FvdepCore.Library

/-- One `diff-tree --raw` record: the two modes, the two object names, the status letter, the
path. -/
structure Rec where
  src : List UInt8
  dst : List UInt8
  srcOid : List UInt8
  dstOid : List UInt8
  status : UInt8
  path : List UInt8
  deriving DecidableEq, Repr

/-- The status letters of a two-tree diff without rename detection: `A`, `D`, `M`, `T`. -/
def letters : List UInt8 := [65, 68, 77, 84]

/-- G3: one record from its header segment `h` + its path segment `p` (a segment holds no NUL),
exactly: the separators fix each field's length (6-digit modes, 40-digit object names: G1's
SHA-1). -/
def record (h p : List UInt8) : Option Rec :=
  match h with
  | 58 :: r1 =>
    match r1.drop 6 with
    | 32 :: r2 =>
      match r2.drop 6 with
      | 32 :: r3 =>
        match r3.drop 40 with
        | 32 :: r4 =>
          match r4.drop 40 with
          | [32, s] =>
            if
                (r1.take 6).all isOctal && (r2.take 6).all isOctal && (r3.take 40).all isHexByte &&
                  (r4.take 40).all isHexByte &&
                  letters.contains s &&
                  p != [] then
              some ⟨r1.take 6, r2.take 6, r3.take 40, r4.take 40, s, p⟩
            else none
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- The NUL-terminated segments of `b` from byte `i` on (`acc` newest first); bytes after the last
NUL = `none`. -/
def segmentsFrom (b : ByteArray) (i : Nat) (acc : List (List UInt8)) : Option (List (List UInt8)) :=
  if h : i < b.size then
    have := le_nulEnd b i (Nat.le_of_lt h)
    if nulEnd b i < b.size then
      segmentsFrom b (nulEnd b i + 1) ((b.extract i (nulEnd b i)).data.toList :: acc)
    else none
  else some acc.reverse
termination_by b.size - i
decreasing_by omega

/-- G3: the records, two segments each (the header, then the path); a segment left over = `none`. -/
def records : List (List UInt8) → List Rec → Option (List Rec)
  | [], acc => some acc.reverse
  | h :: p :: rest, acc =>
    match record h p with
    | some r => records rest (r :: acc)
    | none => none
  | [_], _ => none

/-- G3: a whole output, its records in git's order (an empty diff = no record). -/
def read (b : ByteArray) : Option (List Rec) :=
  match segmentsFrom b 0 [] with
  | some ss => records ss []
  | none => none

/-- Text as bytes, one per character (M1's names are ASCII). -/
def bytes (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8

/-- M1: the growth file set's files. -/
def files : List String :=
  ["Fvdep.lean", "FvdepPreview.lean", "FvdepProofs.lean", "tools/trees.lock", "index.json",
    "lifecycle-v1.json", "docs/library.md", "docs/dependencies.md"]

/-- M1: its directories (every path below one). -/
def dirs : List String :=
  ["Fvdep", "FvdepPreview", "FvdepProofs", "profiles/npm", "profiles/crates", "profiles/pypi"]

/-- M1: a UTF-8 text in U5b L4's plain shape (its default caps: a merged path passes every
snapshot) that names a listed file or lies below a listed directory. -/
def inside (p : List UInt8) : Bool :=
  (match FvdepCore.Hash.text p with
    | some s => pathOk {} s
    | none => false) &&
    (files.any (fun f => bytes f == p) || dirs.any fun d => (bytes d ++ [47]).isPrefixOf p)

/-- `000000`: an addition's absent side. -/
def modeNone : List UInt8 := [48, 48, 48, 48, 48, 48]

/-- G3: an addition of a regular file (`000000` → `100644`) or a modification keeping its mode
(`100644` or `100755` on both sides), inside the growth file set. -/
def allowed (r : Rec) : Bool :=
  inside r.path &&
    ((r.status == 65 && r.src == modeNone && r.dst == modeFile) ||
      (r.status == 77 && r.src == r.dst && (r.dst == modeFile || r.dst == modeExec)))

/-- G3: the first record the rule refuses (git's order = ascending path bytes: measured) → its
path; `none` = every record allowed. -/
def first (rs : List Rec) : Option (List UInt8) := (rs.find? fun r => !allowed r).map (·.path)

/-- A path's text for the stop line: its UTF-8 text, else each byte below 128 as its character +
each other byte as U+FFFD (tested presentation). -/
def shown (p : List UInt8) : String :=
  match FvdepCore.Hash.text p with
  | some s => s
  | none => String.ofList (p.map fun b => if b < 128 then Char.ofNat b.toNat else '\uFFFD')

/-- G3's growth stop (R2 (0)); U13-P escapes + cuts it as A5's stop line. -/
def text (p : List UInt8) : String :=
  "the draft changes " ++ shown p ++ " outside the growth file set"

end FvdepCore.Grow.Delta
