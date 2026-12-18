import FvdepAudit.Grow.State.Spec
import FvdepCore.Grow.Ranking

/-! U13 S6 `rankings/<sha256>.json` schema 1 written apart from the shipped schema data: its layout,
`SnapshotNodeWF` (each node's syntax), `SnapshotWF` (S6's relations stated positively), the ordered
relational refusals, every field's general JSON type, the canonical bytes. Shared with the code
(data): the structures (`FvdepCore.Grow.State`). -/

namespace FvdepAudit.Grow.Ranking.Spec

noncomputable section

open Classical
open FvdepCore.Json FvdepCore.Doc FvdepCore.Grow FvdepAudit.Doc.Spec FvdepAudit.Grow.Text.Spec
  FvdepAudit.Grow.State.Spec

def entryLayout (e : Entry) : Value := .obj [("downloads", .int e.downloads), ("pkg", .str e.pkg)]

def snapshotLayout (s : Snapshot) : Value :=
  .obj
    [("entries", .arr (s.entries.map entryLayout)), ("fetched", .int s.fetched),
      ("period", .obj [("end", .str s.periodEnd), ("start", .str s.periodStart)]),
      ("schema", .int 1), ("source", .str s.source)]

/-- S6 entry: `<int>` downloads, an I1 transport name. -/
def EntryNodeWF (e : Entry) : Prop := e.downloads ≤ 9007199254740991 ∧ TransportNameText e.pkg

/-- S6's layout: every entry well formed, `fetched` a `<t>`, the window's dates, `source` a text. -/
def SnapshotNodeWF (s : Snapshot) : Prop :=
  (∀ e ∈ s.entries, EntryNodeWF e) ∧
    TimeOk s.fetched ∧ DateText s.periodEnd ∧ DateText s.periodStart ∧ TextFits 1024 s.source

/-- S6's order: more downloads, or as many + the package's name first in byte order. -/
def BeforeS (a b : Entry) : Prop :=
  b.downloads < a.downloads ∨ a.downloads = b.downloads ∧ a.pkg < b.pkg

/-- Each entry before the next. -/
def ChainS : List Entry → Prop
  | a :: b :: rest => BeforeS a b ∧ ChainS (b :: rest)
  | _ => True

/-- S6 well formed: the nodes; 1–10,000 entries; strictly ordered; `pkg` unique; `end − start = 6
days`. -/
def SnapshotWF (s : Snapshot) : Prop :=
  SnapshotNodeWF s ∧
    1 ≤ s.entries.length ∧
    s.entries.length ≤ 10000 ∧
    ChainS s.entries ∧ (s.entries.map (·.pkg)).Nodup ∧ SixDaysS s.periodStart s.periodEnd

def misordersS : Nat → Option Entry → List Entry → List DocError
  | _, _, [] => []
  | i, prev, e :: es =>
    clauseS (∀ p, prev = some p → BeforeS p e)
        ⟨[.key "entries", .index i], .badValue, some (entryLayout e)⟩ ++
      misordersS (i + 1) (some e) es

/-- S6's relational refusals in order: the count, the order, `pkg` repeats, the window. -/
def snapshotViolationsS (s : Snapshot) : List DocError :=
  clauseS (1 ≤ s.entries.length ∧ s.entries.length ≤ 10000)
      ⟨[.key "entries"], .badValue, some (.int s.entries.length)⟩ ++
    misordersS 0 none s.entries ++
    dupsS (·.pkg)
      (fun k x => ⟨[.key "entries", .index k, .key "pkg"], .badValue, some (.str x.pkg)⟩) [] 0
      s.entries ++
    clauseS (SixDaysS s.periodStart s.periodEnd)
      ⟨[.key "period", .key "end"], .badValue, some (.str s.periodEnd)⟩

def entryKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["downloads"], [.int]), (p ++ ["pkg"], [.str])]

/-- S6: the root, its discriminator `schema` (an integer), then its members in key order. -/
def snapshotKinds : List (List String × List JKind) :=
  [([], [.obj]), (["schema"], [.int]), (["entries"], [.arr])] ++ entryKinds ["entries", "0"] ++
    entryKinds ["entries", "*"] ++
    [(["fetched"], [.int]), (["period"], [.obj]), (["period", "end"], [.str]),
      (["period", "start"], [.str]), (["source"], [.str])]

/-- S6: the canonical bytes (J4 text + LF). -/
def snapshotBytes (s : Snapshot) : ByteArray := (print (snapshotLayout s)).push 0x0A

end

end FvdepAudit.Grow.Ranking.Spec
