import FvdepCore.Grow.Delta
import FvdepCore.Grow.Overview

/-! R3's drop intake (contract `docs/contracts/U13-growth.md` R3, S1, S4, F3; `finish`, `attach` +
`admit` share it): attempt `n`'s `drop/` listed without following a link (F3's listing; absent =
no entries: an empty drop is valid), each entry judged in name-byte order — an S4 `<name>` other
than `admission.txt`, a regular file of at most 64 MiB, as listed —, then at most 64 entries +
256 MiB as listed, then each file read once (U5 S1's `openat` without following, at most
64 MiB; the batch's read bytes at most 256 MiB: a file grown since its listing). The bytes stay in
the plan (U13-P4b's reading of "read once into `stage/`"). At the commit `fresh` compares them
with the attempt's recorded files: a recorded name with equal bytes = nothing, with other bytes =
`io`, a new name = a copy into `record/files/`. -/

namespace FvdepCore.Grow.Drop

open FvdepCore FvdepCore.Grow

/-- R3: a drop file's cap (64 MiB). -/
def fileCap : Nat := 67108864

/-- R3: the batch's cap (256 MiB). -/
def batchCap : Nat := 268435456

/-- R3: the batch's count cap. -/
def countCap : Nat := 64

/-- R3 + R4: the name a drop file never takes (the admission's record). -/
def reserved : String := "admission.txt"

/-- R3: attempt `n`'s drop directory below the root. -/
def dropRel (n : Nat) : List String := ["attempts", toString n, "drop"]

/-- R3: attempt `n`'s retained copies below the root. -/
def filesRel (n : Nat) : List String := ["attempts", toString n, "record", "files"]

/-- R3: one drop file read — its name, bytes + SHA-256 (hex). -/
structure Item where
  name : String
  bytes : ByteArray
  sha : String

/-! ## The texts (tested presentation) -/

/-- An entry's path (its name as shown). -/
def pathText (root : String) (n : Nat) (shown : String) : String :=
  Overview.pathOf root (dropRel n ++ [shown])

/-- An entry's refusal: its path (a name's bytes outside UTF-8 = U+FFFD each: `Delta.shown`; `emit`
escapes every Unicode `Cc`) + its cause. -/
def entryText (root : String) (n : Nat) (name : List UInt8) (cause : String) : String :=
  s!"io: {pathText root n (Delta.shown name)}: {cause}"

def nameCause : String := "has a name outside [A-Za-z0-9._-] (1-128 characters, not led by .)"

def reservedCause : String := "is reserved for the admission's record"

def sizeCause : String := "holds more than 64 MiB"

def kindCause : FvdepCore.Phase.Kind → String
  | .link => "is a link"
  | .directory => "is a directory"
  | _ => "is not a regular file"

def notDirText (root : String) (n : Nat) : String :=
  s!"io: {Overview.pathOf root (dropRel n)} is not a directory"

def countText (root : String) (n : Nat) : String :=
  s!"io: {Overview.pathOf root (dropRel n)}: holds more than 64 files"

def batchText (root : String) (n : Nat) : String :=
  s!"io: {Overview.pathOf root (dropRel n)}: holds more than 256 MiB"

/-- R3: a read that gave no bytes — the file gone since its listing, another kind, past 64 MiB or a
fault. -/
def readText (root : String) (n : Nat) (name : String) : FvdepCore.Project.FileObs → String
  | .absent => s!"io: {pathText root n name}: does not exist"
  | .nonregular k => s!"io: {pathText root n name}: {kindCause k}"
  | .tooLarge => s!"io: {pathText root n name}: {sizeCause}"
  | .fault why => s!"io: {pathText root n name} could not be read: {why}"
  | .bytes _ => internalText "a drop file's read"

/-- R3's refusal of a file recorded with other bytes (tester-16's text). -/
def changedText (name : String) : String := s!"io: drop/{name} changed since it was recorded"

/-- A8's line for a new file. -/
def line (i : Item) : String := s!"Attached {i.name} sha256 {i.sha}"

/-! ## The checks -/

/-- R3: an entry's cause past its name (decoded `s`), in order — an S4 `<name>`, the reserved
name, the kind as listed (never followed), the listed size; none = accepted. -/
def cause (s : String) (e : DirEntry) : Option String :=
  if !Text.isName s then some nameCause
  else
    if s == reserved then some reservedCause
    else
      match e.kind with
      | .regular => if fileCap < e.bytes then some sizeCause else none
      | k => some (kindCause k)

/-- R3: the entries in order, each judged (a name that is not UTF-8 = the name's cause); the first
refused one = its line, else every decoded name. -/
def judge (root : String) (n : Nat) : List DirEntry → Except String (List String)
  | [] => .ok []
  | e :: es =>
    match FvdepCore.Hash.text e.name with
    | none => .error (entryText root n e.name nameCause)
    | some s =>
      match cause s e with
      | some c => .error (entryText root n e.name c)
      | none => (judge root n es).map (s :: ·)

/-- R3 over the listing: the entries in name-byte order (`judge`), then the count, then the
listed bytes; else the names in that order. -/
def check (root : String) (n : Nat) (es : List DirEntry) : Except String (List String) :=
  match judge root n (es.mergeSort fun x y => decide (x.name ≤ y.name)) with
  | .error l => .error l
  | .ok names =>
    if countCap < names.length then .error (countText root n)
    else if batchCap < (es.map (·.bytes)).sum then .error (batchText root n) else .ok names

/-- R3 at the commit: the items against the attempt's recorded files, in order — a recorded name
with the same size + SHA-256 = nothing, with others = `changedText` (the whole batch refused);
else the new items. -/
def fresh (recorded : List Rec) : List Item → Except String (List Item)
  | [] => .ok []
  | i :: is =>
    match recorded.find? (·.name == i.name) with
    | some r =>
      if r.bytes == i.bytes.size && r.sha256 == i.sha then fresh recorded is
      else .error (changedText i.name)
    | none => (fresh recorded is).map (i :: ·)

/-- S4: the new items' `files` entries. -/
def recs (is : List Item) : List Rec := is.map fun i => ⟨i.bytes.size, i.name, i.sha⟩

/-- R3 at the commit: the new items copied into `record/files/` (none = nothing). -/
def copies (n : Nat) (is : List Item) : List Op :=
  if is.isEmpty then [] else .mkdir (filesRel n) :: is.map fun i => .put (filesRel n) i.name i.bytes

/-! ## The intake -/

/-- R3's reads: each name in order (U5 S1's read, at most 64 MiB), the running total at most
256 MiB; a refusal = its line; then `k` with the items in that order. -/
def reads (sha : ByteArray → String) (root : String) (n : Nat) (k : List Item → Plan Outcome) :
    List String → Nat → List Item → Plan Outcome
  | [], _, acc => k acc.reverse
  | name :: rest, total, acc =>
    .step (.file (Overview.pathOf root (dropRel n)) name fileCap) fun
      | .file (.bytes b) =>
        if batchCap < total + b.size then .pure (refusal [batchText root n])
        else reads sha root n k rest (total + b.size) (⟨name, b, sha b⟩ :: acc)
      | .file o => .pure (refusal [readText root n name o])
      | _ => .pure (refusal [internalText "a drop file's read"])

/-- R3: attempt `n`'s `drop/` listed (absent = no entries; not a directory, past 4,096 entries or
a fault = `io`), `check`, `reads`, then `k` with the items. -/
def intake (sha : ByteArray → String) (root : String) (n : Nat) (k : List Item → Plan Outcome) :
    Plan Outcome :=
  Overview.listing root (dropRel n) Overview.dirCap fun
    | .absent => k []
    | .notDir => .pure (refusal [notDirText root n])
    | .entries es =>
      match check root n es with
      | .error l => .pure (refusal [l])
      | .ok names => reads sha root n k names 0 []

end FvdepCore.Grow.Drop
