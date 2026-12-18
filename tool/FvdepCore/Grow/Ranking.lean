import FvdepCore.Grow.State

/-! The ranking snapshot `rankings/<sha256>.json` (contract `docs/contracts/U13-growth.md` S6): its
D5 schema data, the JSON, total extraction, the relations (entries 1–10,000; downloads descending,
then `pkg` ascending; `pkg` unique; the window's six days) in that order, `encodeSnapshot` +
`decodeSnapshot`, the typed read (the file's name = the SHA-256 of its bytes). -/

namespace FvdepCore.Grow

open FvdepCore.Json FvdepCore.Doc
open FvdepCore.Index (IndexError dropFinalLF arrAt)

/-- S6: a snapshot file's cap, its final LF included (16 MiB). -/
def rankingCap : Nat := 16777216

/-- S6 entry. -/
def entryTy : Ty :=
  .obj none [("downloads", .scalar [.int] (.range 0 Json.maxInt)), ("pkg", .scalar [.str] .growPkg)]

/-- S6 period. -/
def periodTy : Ty := .obj none [("end", .scalar [.str] .date), ("start", .scalar [.str] .date)]

/-- S6 root; `schema` = 1 is its discriminator. -/
def rankingTy : Ty :=
  .obj (some (.int "schema" 1))
    [("entries", .arr [.arr] entryTy entryTy .any),
      ("fetched", .scalar [.int] (.range 0 Text.maxTime)), ("period", periodTy),
      ("source", .scalar [.str] .label)]

def Entry.toJson (e : Entry) : Value := .obj [("downloads", .int e.downloads), ("pkg", .str e.pkg)]

def Snapshot.toJson (s : Snapshot) : Value :=
  .obj
    [("entries", .arr (s.entries.map Entry.toJson)), ("fetched", .int s.fetched),
      ("period", .obj [("end", .str s.periodEnd), ("start", .str s.periodStart)]),
      ("schema", .int 1), ("source", .str s.source)]

def entryOfValue (v : Value) : Entry :=
  let ms := membersOf (some v)
  ⟨natAt (member? ms "downloads"), textOf (member? ms "pkg")⟩

def snapshotOfValue (v : Value) : Snapshot :=
  let ms := membersOf (some v)
  let pm := membersOf (member? ms "period")
  { entries := (arrAt (member? ms "entries")).map entryOfValue
    fetched := natAt (member? ms "fetched")
    periodEnd := textOf (member? pm "end")
    periodStart := textOf (member? pm "start")
    source := textOf (member? ms "source") }

/-- S6's order: downloads descending, then `pkg` ascending. -/
def entryBefore (a b : Entry) : Bool :=
  b.downloads < a.downloads || (a.downloads == b.downloads && decide (a.pkg < b.pkg))

/-- S6: each entry (index `i` onward) not after its predecessor. -/
def misorders : Nat → Option Entry → List Entry → List DocError
  | _, _, [] => []
  | i, prev, e :: es =>
    clause (prev.all fun p => entryBefore p e)
        ⟨[.key "entries", .index i], .badValue, some e.toJson⟩ ++
      misorders (i + 1) (some e) es

/-- S6's relations, every violation in order: the count, the order, `pkg` repeats, the window. -/
def snapshotViolations (s : Snapshot) : List DocError :=
  clause (1 ≤ s.entries.length && s.entries.length ≤ 10000)
      ⟨[.key "entries"], .badValue, some (.int s.entries.length)⟩ ++
    misorders 0 none s.entries ++
    dups Entry.pkg
      (fun k x => ⟨[.key "entries", .index k, .key "pkg"], .badValue, some (.str x.pkg)⟩) {} 0
      s.entries ++
    clause (Text.sixDays s.periodStart s.periodEnd)
      ⟨[.key "period", .key "end"], .badValue, some (.str s.periodEnd)⟩

/-- S6: the first relational violation. -/
def snapshotRel (s : Snapshot) : Option DocError := (snapshotViolations s).head?

/-- S6: the snapshot a value denotes, else the walk's first violation, else the first relational
one. -/
def Snapshot.ofJson (v : Value) : Except DocError Snapshot :=
  match walk "" rankingTy [] v with
  | some e => .error e
  | none =>
    match snapshotRel (snapshotOfValue v) with
    | some e => .error e
    | none => .ok (snapshotOfValue v)

/-- S6: the canonical bytes (J4 text + LF) of a well-formed snapshot; anything else is refused with
its first violation. -/
def encodeSnapshot (s : Snapshot) : Except DocError ByteArray :=
  match walk "" rankingTy [] s.toJson with
  | some e => .error e
  | none =>
    match snapshotRel s with
    | some e => .error e
    | none => .ok ((print s.toJson).push 0x0A)

/-- S6: the snapshot the bytes denote (one final LF dropped), else the first refusal. -/
def decodeSnapshot (b : ByteArray) : Except IndexError Snapshot :=
  match decode (dropFinalLF b) with
  | .error j => .error (.text j)
  | .ok v =>
    match Snapshot.ofJson v with
    | .ok s => .ok s
    | .error d => .error (.doc d)

/-- S6: a snapshot file as read: absent, damaged (its reason), valid. -/
inductive SnapshotRead where
  | absent
  | damaged (reason : String)
  | valid (s : Snapshot)
  deriving DecidableEq

/-- S6: `rankings/<name>.json`'s observation (U5 S1's read; at most `rankingCap` bytes): absent; a
link, a special file, over the cap, a fault, a name other than the bytes' SHA-256 (`sha`: lowercase
hex), bytes outside schema 1 or its relations, or bytes other than their decoding's canonical text =
damaged. -/
def readSnapshot (sha : ByteArray → String) (name : String) :
    FvdepCore.Project.FileObs → SnapshotRead
  | .absent => .absent
  | .nonregular k =>
    .damaged
      (if k == .link then s!"rankings/{name}.json is a link"
      else s!"rankings/{name}.json is not a regular file")
  | .tooLarge => .damaged s!"rankings/{name}.json is over 16 MiB"
  | .fault why => .damaged s!"rankings/{name}.json could not be read: {why}"
  | .bytes b =>
    if sha b != name then .damaged s!"rankings/{name}.json is not named by its SHA-256"
    else
      match decodeSnapshot b with
      | .error e => .damaged s!"rankings/{name}.json is outside schema 1: {e.render}"
      | .ok s =>
        if ((print s.toJson).push 0x0A).data == b.data then .valid s
        else .damaged s!"rankings/{name}.json is not in canonical form"

end FvdepCore.Grow
