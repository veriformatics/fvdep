import FvdepAudit.Grow.Overview.Spec
import FvdepCore.Grow.Drop

/-! R3's drop intake written apart (contract `docs/contracts/U13-growth.md` R3, S4, F3; `finish`,
`attach` + `admit` share it): attempt `n`'s `drop/` listed without following a link (`ListRun`;
absent = no entries: an empty drop is valid); each entry in name-byte order (`judgeS` over the
entries sorted by their names' bytes) — its name UTF-8 text in S4's `<name>` form, other than
`admission.txt`, a regular file as listed of at most 64 MiB —; then at most 64 entries, then at
most 256 MiB as listed (`checkS`); then each file read once (`ReadsS`: U5 S1's read, never
through a link, at most 64 MiB; the batch's read bytes at most 256 MiB: a file grown since its
listing). At the commit the items meet the attempt's recorded files (`freshS`): a recorded name
with the same size + SHA-256 = nothing, with others = the batch refused, a new name = a copy into
`record/files/` (`copiesS`) + a `files` entry (`recsS`). Shared with the shipped code: S4's
`<name>` check (`Text.isName`: `nameExact`), the texts (tested presentation). -/

namespace FvdepAudit.Grow.Drop.Spec

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Drop (entryText nameCause reservedCause sizeCause kindCause notDirText countText
  batchText readText changedText)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Overview.Spec

/-! ## The checks -/

/-- R3: one entry of `drop/` as listed — its name UTF-8 text in S4's `<name>` form
(`Text.isName`), other than `admission.txt`, a regular file (the listing never follows a link) of
at most 64 MiB; the refusal's cause, else the decoded name. -/
def entryS (e : DirEntry) : Except String String :=
  match String.fromUTF8? ⟨e.name.toArray⟩ with
  | none => .error nameCause
  | some s =>
    if Text.isName s = true then
      if s = "admission.txt" then .error reservedCause
      else
        match e.kind with
        | .regular => if 67108864 < e.bytes then .error sizeCause else .ok s
        | k => .error (kindCause k)
    else .error nameCause

/-- R3: the entries in order, each judged (`entryS`); the first refused one = its line (its path,
the name as `Delta.shown` shows it), else every decoded name in that order. -/
def judgeS (root : String) (n : Nat) : List DirEntry → Except String (List String)
  | [] => .ok []
  | e :: es =>
    match entryS e with
    | .error c => .error (entryText root n e.name c)
    | .ok s =>
      match judgeS root n es with
      | .error l => .error l
      | .ok names => .ok (s :: names)

/-- R3 over `drop/`'s entries: each in name-byte order (`judgeS` over the entries sorted by
their names' bytes, lexicographically), then at most 64 entries, then at most 256 MiB as listed;
else the names in that order. -/
def checkS (root : String) (n : Nat) (es : List DirEntry) : Except String (List String) :=
  match judgeS root n (es.mergeSort fun x y => decide (x.name ≤ y.name)) with
  | .error l => .error l
  | .ok names =>
    if 64 < names.length then .error (countText root n)
    else if 268435456 < (es.map (·.bytes)).sum then .error (batchText root n) else .ok names

/-! ## The reads -/

/-- R3's reads: each name in order, one read of `<root>/attempts/<n>/drop/<name>` (U5 S1's read:
never through a link, at most 64 MiB) — bytes that take the batch (`total` before them) past
256 MiB = `batchText`; another answer (gone, another kind, larger, a fault) = `readText` —; then
`P` with the items in order (each its name, its bytes + their SHA-256 by `sha`). -/
def ReadsS (sha : ByteArray → String) (root : String) (n : Nat) (res : Outcome)
    (P : List Drop.Item → Evs → Prop) : List String → Nat → List Drop.Item → Evs → Prop
  | [], _, acc, evs => P acc.reverse evs
  | name :: rest, total, acc, evs =>
    ∃ o evs2,
      evs =
          (.file (String.intercalate "/" [root, "attempts", toString n, "drop"]) name 67108864,
              .file o) ::
            evs2 ∧
        match o with
        | .bytes b =>
          if 268435456 < total + b.size then evs2 = [] ∧ res = refusal [batchText root n]
          else ReadsS sha root n res P rest (total + b.size) (⟨name, b, sha b⟩ :: acc) evs2
        | o => evs2 = [] ∧ res = refusal [readText root n name o]

/-- R3: attempt `n`'s `drop/` listed (`ListRun`, 4,096 entries: absent = no entries; not a
directory = `io`), `checkS` (a refusal = its line), `ReadsS` from an empty batch, then `P` with
the items. -/
def DropS (sha : ByteArray → String) (root : String) (n : Nat) (evs : Evs) (res : Outcome)
    (P : List Drop.Item → Evs → Prop) : Prop :=
  ListRun root ["attempts", toString n, "drop"] 4096 evs res fun l rest =>
    match l with
    | .absent => P [] rest
    | .notDir => rest = [] ∧ res = refusal [notDirText root n]
    | .entries es =>
      match checkS root n es with
      | .error m => rest = [] ∧ res = refusal [m]
      | .ok names => ReadsS sha root n res P names 0 [] rest

/-! ## The commit -/

/-- R3 at the commit: the items against the attempt's recorded files `fs`, in order — a recorded
name (the first so named) with the same size + SHA-256 = nothing, with others = `changedText` (the
batch refused); a new name = kept. -/
def freshS (fs : List Rec) : List Drop.Item → Except String (List Drop.Item)
  | [] => .ok []
  | i :: is =>
    match fs.find? (fun r => decide (r.name = i.name)) with
    | some r =>
      if r.bytes = i.bytes.size ∧ r.sha256 = i.sha then freshS fs is
      else .error (changedText i.name)
    | none =>
      match freshS fs is with
      | .error l => .error l
      | .ok new => .ok (i :: new)

/-- S4: the new items' `files` entries (size, name, SHA-256). -/
def recsS (is : List Drop.Item) : List Rec :=
  is.map fun i => { bytes := i.bytes.size, name := i.name, sha256 := i.sha }

/-- R3 at the commit: the new items copied into attempt `n`'s `record/files/` (the directory
ensured first); none = nothing. -/
def copiesS (n : Nat) : List Drop.Item → List Op
  | [] => []
  | i :: is =>
    .mkdir ["attempts", toString n, "record", "files"] ::
      (i :: is).map fun x => .put ["attempts", toString n, "record", "files"] x.name x.bytes

end FvdepAudit.Grow.Drop.Spec
