import FvdepCore.Lifecycle.Feed
import FvdepCore.Project

/-! The lifecycle record `lifecycle.json` of one library store (contract
`docs/contracts/U11-updates.md` L2–L4 + L7): the record, its canonical JSON, the D5 schema data
(`recordTy`), the relational clauses in member order (the document's A1 relations, each observed
notice alone + once, the document's notices observed, the store's key), `encodeRecord` +
`decodeRecord`, L3's typed read + L4's transition. The store's filesystem effects =
`FvdepIO.Workflow` + `FvdepIO.Library` (residues `library-store`, `git`). -/

namespace FvdepCore.Lifecycle

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc
open FvdepCore.Index (IndexError dropFinalLF arrAt entryIdOf)

/-- L2: one store's record — the last fetched head commit + its feed, the fetch time (UTC), every
notice a fetch observed (the first observation first), the store's key. -/
structure Record where
  commit : Commit
  document : Feed
  fetched : String
  observed : List Notice
  source : String
  deriving DecidableEq

/-- L2: the record's cap, its final LF included. -/
def recordCap : Nat := 4194304

/-- L2: the record root; `schema` = 1 is its discriminator; `document` = a feed (A1). -/
def recordTy : Ty :=
  .obj (some (.int "schema" 1))
    [("commit", .scalar [.str] .commit), ("document", lifecycleTy),
      ("fetched", .scalar [.str] .utc), ("observed", .arr [.arr] noticeTy noticeTy .any),
      ("source", .scalar [.str] .digest)]

def Record.toJson (r : Record) : Value :=
  .obj
    [("commit", .str (toString r.commit)), ("document", r.document.toJson),
      ("fetched", .str r.fetched), ("observed", .arr (r.observed.map Notice.toJson)),
      ("schema", .int 1), ("source", .str r.source)]

/-- Extraction (total: a value the walk accepts never reaches a fallback). -/
def recordOfValue (v : Value) : Record :=
  let ms := membersOf (some v)
  { commit := (Commit.parse (textOf (member? ms "commit"))).getD defaultCommit
    document := feedOfValue ((member? ms "document").getD .null)
    fetched := textOf (member? ms "fetched")
    observed := (arrAt (member? ms "observed")).map noticeOfValue
    source := textOf (member? ms "source") }

/-! ## Relational clauses (L2) -/

/-- L2: an observed notice alone — A1's notice rule beside its syntax (`replacement` ≠ `version`);
no membership: it may name an entry the current document lacks. -/
def noticeAlone (n : Notice) : Bool :=
  match n.replacement with
  | some v => v != n.version
  | none => true

/-- L2: the first observed notice failing its rule alone or equal to an earlier one (all four
fields); its id must read back in its class (B1: the walk reads an id text by its grammar alone, so
a hand-built profile id spelled as an operation id would encode to another notice). -/
def firstObserved : Nat → List Notice → List Notice → Option DocError
  | _, _, [] => none
  | k, earlier, n :: ns =>
    if entryIdOf n.id.text == n.id && noticeAlone n && !earlier.contains n then
      firstObserved (k + 1) (earlier ++ [n]) ns
    else some ⟨[.key "observed", .index k], .badValue, some n.toJson⟩

/-- L2: the first notice of the document the observed list lacks. -/
def firstUnobserved (obs : List Notice) : Nat → List Notice → Option DocError
  | _, [] => none
  | k, n :: ns =>
    if obs.contains n then firstUnobserved obs (k + 1) ns
    else some ⟨[.key "document", .key "notices", .index k], .badValue, some n.toJson⟩

/-- A document violation placed under the record's `document` member. -/
def underDocument (e : DocError) : DocError := { e with path := .key "document" :: e.path }

/-- L2: the first relational violation in member order — the document's A1 relations (under
`document`), the observed notices, the document's notices observed, the store's key `key`. -/
def recordRel (key : String) (r : Record) : Option DocError :=
  ((relational r.document).map underDocument).orElse fun _ =>
    (firstObserved 0 [] r.observed).orElse fun _ =>
      (firstUnobserved r.observed 0 r.document.notices).orElse fun _ =>
        if r.source == key then none else some ⟨[.key "source"], .badValue, some (.str r.source)⟩

/-! ## Decoding + encoding -/

/-- L3: the record a value denotes for the store of `key`, else the walk's first violation, else
the first relational one. -/
def Record.ofJson (key : String) (v : Value) : Except DocError Record :=
  match walk "" recordTy [] v with
  | some e => .error e
  | none =>
    match recordRel key (recordOfValue v) with
    | some e => .error e
    | none => .ok (recordOfValue v)

/-- L2: the canonical bytes (J4 text + LF) of a well-formed record of its own key; anything else is
refused with its first violation, never clipped. -/
def encodeRecord (r : Record) : Except DocError ByteArray :=
  match walk "" recordTy [] r.toJson with
  | some e => .error e
  | none =>
    match recordRel r.source r with
    | some e => .error e
    | none => .ok ((print r.toJson).push 0x0A)

/-- L3: the record the bytes denote for the store of `key` (one final LF dropped, the rest J's
text), else the first refusal. -/
def decodeRecord (key : String) (b : ByteArray) : Except IndexError Record :=
  match decode (dropFinalLF b) with
  | .error j => .error (.text j)
  | .ok v =>
    match Record.ofJson key v with
    | .ok r => .ok r
    | .error d => .error (.doc d)

/-! ## L3 the typed read -/

/-- L3: a store's record as read: never fetched, damaged (its reason), valid. -/
inductive RecordRead where
  | absent
  | damaged (reason : String)
  | valid (r : Record)
  deriving DecidableEq

/-- L3: `lifecycle.json`'s observation (U5 S1's read: never through a link, a FIFO never blocks; at
most `recordCap` bytes) for the store of `key`: absent (`ENOENT` alone) = never fetched; a link,
a special file, over the cap, any other fault, bytes outside schema 1 or its relations, or bytes
other than their decoding's canonical text (fvdep writes canonical bytes alone) = damaged. -/
def readRecord (key : String) : FvdepCore.Project.FileObs → RecordRead
  | .absent => .absent
  | .nonregular k =>
    .damaged
      (if k == .link then "lifecycle.json is a link" else "lifecycle.json is not a regular file")
  | .tooLarge => .damaged "lifecycle.json is over 4 MiB"
  | .fault why => .damaged s!"lifecycle.json could not be read: {why}"
  | .bytes b =>
    match decodeRecord key b with
    | .error e => .damaged s!"lifecycle.json is outside schema 1: {e.render}"
    | .ok r =>
      if ((print r.toJson).push 0x0A).data == b.data then .valid r
      else .damaged "lifecycle.json is not in canonical form"

/-! ## L4 the transition -/

/-- L4: `acc`, then each notice of `ns` in order that the accumulated list lacks. -/
def mergeObserved (acc : List Notice) : List Notice → List Notice
  | [] => acc
  | n :: ns => mergeObserved (if acc.contains n then acc else acc ++ [n]) ns

/-- L4: the record after a fetch of `doc` at `commit` at `time`, over the prior record `prev`
(none = never fetched) of the store of `key`. -/
def afterFetch (key : String) (prev : Option Record) (doc : Feed) (commit : Commit)
    (time : String) : Record :=
  { commit
    document := doc
    fetched := time
    observed := mergeObserved ((prev.map (·.observed)).getD []) doc.notices
    source := key }

/-- L4: the transition's outcome — the record + its bytes, the cap's refusal (the old record
kept), or an encoding refusal (none from a valid prior record, a well-formed feed, a UTC time + a
store key: `transitionExact`). -/
inductive Next where
  | write (r : Record) (bytes : ByteArray)
  | overCap
  | refused (e : DocError)

/-- L4: `afterFetch`, encoded + capped before any replace. -/
def transition (key : String) (prev : Option Record) (doc : Feed) (commit : Commit)
    (time : String) : Next :=
  let r := afterFetch key prev doc commit time
  match encodeRecord r with
  | .error e => .refused e
  | .ok b => if b.size ≤ recordCap then .write r b else .overCap

end FvdepCore.Lifecycle
