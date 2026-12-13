import FvdepAudit.Workflow.Check.Spec
import FvdepCore.Workflow.Fetch

/-! `fvdep fetch` written apart (contract `docs/contracts/U11-updates.md` F + L5): `refresh` as a
relation over the observation answers — the store, its lock (not held = `io`), L3's prior record
(damaged = `io`, before any network), F1's feed (a failure or a document outside schema 1 = `Fetch
failed` naming the prior record's last fetch), the clock (not D2's UTC = `io`), L4's transition
(the cap = `io`), the replace (a fault = `io`), the unlock after every outcome once the lock is
held — then `fetch`'s line. Shared with the shipped code: L3's `readRecord`, A4's
`decodeLifecycle`, L4's `transition` (each claimed apart), U2's `Commit.parse`, `failedLine` +
`fetchedLine` (claimed apart: `fetchTextsExact`), the texts `outsideText`, `overCapText`,
`writeText`, `encodeText`, `noCommitText`, `lockText` + U5b L's `damaged` + `stayedLocked` (tested
presentation). -/

namespace FvdepAudit.Workflow.Fetch.Spec

open FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepCore.Lifecycle
open FvdepCore.Workflow.Fetch (Refreshed failedLine outsideText overCapText writeText encodeText
  noCommitText lockText fetchedLine)
open FvdepAudit.Workflow.Check.Spec (Evs Asked plainS infraS clockStopS)
open FvdepAudit.Index.Command.Spec (Out)

/-- L5: the unlock of the store lock of `dir` issued, whatever it answers (the interpreter drops the
held handle before its `unlock`, so the descriptor's close releases the `flock` lock: residue
`workflow-io`), then the outcome `v`. -/
def Unlocked (dir : String) (evs : Evs) (res v : Refreshed) : Prop :=
  ∃ u, evs = [(.workflow (.storeUnlock dir), .workflow (.written u))] ∧ res = v

/-- F2 after the clock answered `t`: a UTC time (else `io`, nothing written), L4's transition (the
cap = `io`, the old record kept), the replace (a fault = `io`); then the unlock. -/
def ClockRun (id : StoreId) (prev : Option Record) (doc : Feed) (c : Ids.Commit) (t : String)
    (evs : Evs) (res : Refreshed) : Prop :=
  ¬FvdepAudit.Doc.Spec.UtcText t ∧ Unlocked id.dir evs res (.stop clockStopS) ∨
    FvdepAudit.Doc.Spec.UtcText t ∧
      match transition id.key prev doc c t with
      | .overCap => Unlocked id.dir evs res (.stop (infraS .io (overCapText id.source)))
      | .refused e => Unlocked id.dir evs res (.stop (plainS .internal (encodeText e)))
      | .write r b =>
        Asked (.recordPut id.dir b) Workflow.Response.written evs fun w rest =>
          match w with
          | .ok () => Unlocked id.dir rest res (.ok r)
          | .error why => Unlocked id.dir rest res (.stop (infraS .io (writeText id.source why)))

/-- F2 after F1's answer `x` (the prior record `prev`): a failure, or a document outside schema 1
(A4) = F3's failure — its reason + `prev` (`fetch_failed`); else the clock, then `ClockRun`. -/
def FedRun (id : StoreId) (prev : Option Record) (x : Except String (String × ByteArray))
    (evs : Evs) (res : Refreshed) : Prop :=
  match x with
  | .error why => Unlocked id.dir evs res (.failed why prev)
  | .ok p =>
    match Ids.Commit.parse p.1 with
    | none => Unlocked id.dir evs res (.stop (plainS .internal noCommitText))
    | some c =>
      match decodeLifecycle p.2 with
      | .error e => Unlocked id.dir evs res (.failed (outsideText p.1 e) prev)
      | .ok doc =>
        Asked .clock Workflow.Response.clock evs fun t rest => ClockRun id prev doc c t rest res

/-- F2 + F1: the head's feed, then `FedRun`. -/
def FeedRun (id : StoreId) (lim : FvdepCore.Library.Limits) (prev : Option Record) (evs : Evs)
    (res : Refreshed) : Prop :=
  Asked (.feed id.source lim) Workflow.Response.feed evs fun x rest => FedRun id prev x rest res

/-- L3 under the lock: the prior record damaged = `io` (before any network), else F1 with it (none
when absent). -/
def RecordRun (id : StoreId) (lim : FvdepCore.Library.Limits) (o : FvdepCore.Project.FileObs)
    (evs : Evs) (res : Refreshed) : Prop :=
  match readRecord id.key o with
  | .damaged why =>
    Unlocked id.dir evs res (.stop (infraS .io (FvdepCore.Library.damaged id.source why)))
  | .absent => FeedRun id lim none evs res
  | .valid r => FeedRun id lim (some r) evs res

/-- L5: the lock as taken — held = L3's read of `lifecycle.json` in the store, then `RecordRun`;
still held by another process past `lockSeconds` or a fault = `io` (nothing to release). -/
def LockRun (id : StoreId) (lim : FvdepCore.Library.Limits) (l : LockObs) (evs : Evs)
    (res : Refreshed) : Prop :=
  match l with
  | .held =>
    ∃ o rest,
      evs = (.file id.dir "lifecycle.json" recordCap, .file o) :: rest ∧ RecordRun id lim o rest res
  | .stayedLocked => evs = [] ∧ res = .stop (infraS .io (FvdepCore.Library.stayedLocked id.source))
  | .fault why => evs = [] ∧ res = .stop (infraS .io (lockText id.source why))

/-- L1: the source's store — a fault = `io`; else its lock, then `LockRun`. -/
def StoreRun (lim : FvdepCore.Library.Limits) (x : Except String StoreId) (evs : Evs)
    (res : Refreshed) : Prop :=
  match x with
  | .error why => evs = [] ∧ res = .stop (infraS .io why)
  | .ok id =>
    Asked (.storeLock id.dir lim.lockSeconds) Workflow.Response.storeLock evs fun l rest =>
      LockRun id lim l rest res

/-- F2: a complete run of `refresh` — the source's store, its lock, L3's prior record under the
lock, F1, the clock, L4, the replace, the unlock: the new record, F3's failure (its reason + the
prior record), or the stop. -/
def RefreshRun (lim : FvdepCore.Library.Limits) (evs : Evs) (res : Refreshed) : Prop :=
  Asked .store Workflow.Response.store evs fun x rest => StoreRun lim x rest res

/-- F2 + F3: a complete run of `fvdep fetch` — `refresh`, then `Fetched library status at …` on
stdout (exit 0) after the acknowledged replace, or F3's line (`Fetch failed: …` naming the prior
record's last fetch) / the stop's line on stderr (exit 2). -/
def FetchRun (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ res,
    evs = evs₁ ++ evs₂ ∧
      RefreshRun lim.library evs₁ res ∧
      match res with
      | .ok r => evs₂ = [(.out (Out [fetchedLine r]), .done)] ∧ code = 0
      | .failed why prev => evs₂ = [(.err (Out [failedLine why prev]), .done)] ∧ code = 2
      | .stop st => evs₂ = [(.err (Out [st.line]), .done)] ∧ code = 2

/-- F4: an effect `fvdep fetch` may issue — the store, its lock + its release, the feed, the
record's read + replace, the clock, an output. -/
def FetchAllowed (e : FvdepCore.Eff) : Prop :=
  e = .workflow .store ∨
    (∃ d s, e = .workflow (.storeLock d s)) ∨
    (∃ d, e = .workflow (.storeUnlock d)) ∨
    (∃ s l, e = .workflow (.feed s l)) ∨
    (∃ d c, e = .file d "lifecycle.json" c) ∨
    (∃ d b, e = .workflow (.recordPut d b)) ∨
    e = .workflow .clock ∨ (∃ s, e = .out s) ∨ ∃ s, e = .err s

end FvdepAudit.Workflow.Fetch.Spec
