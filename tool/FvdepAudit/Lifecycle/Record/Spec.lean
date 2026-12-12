import FvdepAudit.Lifecycle.Spec
import FvdepCore.Lifecycle.Record

/-! The lifecycle record `lifecycle.json` schema 1 written apart from the shipped schema data
(contract `docs/contracts/U11-updates.md` L2–L4 + L7): its layout, `RecordWellFormed` (each node,
the document's A1 relations, the observed notices, the store's key), the order of relational
refusals, every field's general JSON type, L4's record after a fetch. Shared with the code (data):
the feed spec's layouts, `LifecycleWF` + `relationViolations`, U11 B1's `entryIdOf`, core's
`List.eraseDups`. -/

namespace FvdepAudit.Lifecycle.Record.Spec

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle FvdepAudit.Doc.Spec
  FvdepAudit.Lifecycle.Spec

/-! ## Layout (L2: members in key order) -/

def recordLayout (r : Record) : Value :=
  .obj
    [("commit", .str (toString r.commit)), ("document", feedLayout r.document),
      ("fetched", .str r.fetched), ("observed", .arr (r.observed.map noticeLayout)),
      ("schema", .int 1), ("source", .str r.source)]

/-! ## Each node (what the D5 walk judges) -/

def RecordNodeWF (r : Record) : Prop :=
  FeedNodeWF r.document ∧
    UtcText r.fetched ∧ (∀ n ∈ r.observed, NoticeNodeWF n) ∧ DigestText r.source

/-! ## L2 `RecordWellFormed` -/

/-- L2: a notice well formed alone — a replacement, when set, differs from the notice's version
(A1's notice rule without membership: it may name an entry the current document lacks). -/
def NoticeAlone (n : Notice) : Prop := ∀ v, n.replacement = some v → v ≠ n.version

/-- L2 `RecordWellFormed` for the store of `key`: the document well formed (A1), the fetch time a
UTC text, every observed notice well formed alone + none repeated (all four fields), every notice of
the document observed, `source` a digest text equal to `key`. -/
def RecordWF (key : String) (r : Record) : Prop :=
  LifecycleWF r.document ∧
    UtcText r.fetched ∧
    (∀ n ∈ r.observed, NoticeNodeWF n ∧ NoticeAlone n) ∧
    r.observed.Nodup ∧
    (∀ n ∈ r.document.notices, n ∈ r.observed) ∧ DigestText r.source ∧ r.source = key

open Classical in
/-- Every observed notice failing its rule alone or equal to an earlier one, in order (its position
+ layout); a notice whose id does not read back in its class (`entryIdOf`, B1) fails too — the walk
reads an id text by its grammar alone, so only a hand-built record reaches that case. -/
noncomputable def observedViolations : Nat → List Notice → List Notice → List DocError
  | _, _, [] => []
  | k, earlier, n :: ns =>
    (if
          FvdepCore.Index.entryIdOf (FvdepAudit.Index.Spec.idText n.id) = n.id ∧
            NoticeAlone n ∧ n ∉ earlier then
        []
      else [⟨[.key "observed", .index k], .badValue, some (noticeLayout n)⟩]) ++
      observedViolations (k + 1) (earlier ++ [n]) ns

open Classical in
/-- Every notice of the document the observed list `obs` lacks, in order (its position under
`document` + layout). -/
noncomputable def unobservedViolations (obs : List Notice) : Nat → List Notice → List DocError
  | _, [] => []
  | k, n :: ns =>
    (if n ∈ obs then []
      else [⟨[.key "document", .key "notices", .index k], .badValue, some (noticeLayout n)⟩]) ++
      unobservedViolations obs (k + 1) ns

open Classical in
/-- L2: the relational refusals in member order — the document's A1 relations (each path under
`document`), the observed notices, the document's notices observed, the store's key `key`. -/
noncomputable def recordViolations (key : String) (r : Record) : List DocError :=
  (relationViolations r.document).map (fun e => ⟨.key "document" :: e.path, e.kind, e.value⟩) ++
    observedViolations 0 [] r.observed ++
    unobservedViolations r.observed 0 r.document.notices ++
    if r.source = key then [] else [⟨[.key "source"], .badValue, some (.str r.source)⟩]

/-! ## General types (L2): the kinds each field's `wrong_type` is judged against -/

/-- L2: the record root, its discriminator `schema` (an integer), then its members in key order;
`document` = A1's feed kinds under `document`. -/
def recordKinds : List (List String × List JKind) :=
  [([], [.obj]), (["schema"], [.int]), (["commit"], [.str])] ++
    lifecycleKinds.map (fun x => ("document" :: x.1, x.2)) ++
    [(["fetched"], [.str]), (["observed"], [.arr])] ++
    noticeKinds ["observed", "0"] ++
    noticeKinds ["observed", "*"] ++
    [(["source"], [.str])]

/-! ## L4 the transition -/

/-- L4 written apart: the record after a fetch of `doc` at commit `c` at time `t` over the prior
record `prev` (none = never fetched) of the store of `key` — the prior observed notices, then each
notice of `doc` they lack, its first occurrence alone, in `doc`'s order. -/
def afterFetchS (key : String) (prev : Option Record) (doc : Feed) (c : Commit) (t : String) :
    Record :=
  { commit := c
    document := doc
    fetched := t
    observed :=
      (prev.map (·.observed)).getD [] ++
        (doc.notices.filter fun n => decide (n ∉ (prev.map (·.observed)).getD [])).eraseDups
    source := key }

/-- L2 + L4: the canonical bytes of a record (J4 text + LF). -/
def recordBytes (r : Record) : ByteArray := (print (recordLayout r)).push 0x0A

end FvdepAudit.Lifecycle.Record.Spec
