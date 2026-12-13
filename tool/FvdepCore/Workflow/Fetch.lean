import FvdepCore.Lifecycle.Record
import FvdepCore.Workflow.Check

/-! `fvdep fetch` as a plan (contract `docs/contracts/U11-updates.md` F + L): `refresh` — the
library source's store (U5b L1: `library/v2/<key>`), its lock (L5), the prior record (L3: damaged =
`io`, before any network), the head's feed alone (F1: residue `git`), A4's decode, the clock (one
read), L4's transition + cap, the replace, the unlock (on every path after the lock) — then `Fetched
library status at <commit> (<time>)`. No project, no writer lock, no `--json`; `outdated` +
`upgrade` call `refresh` without the line. -/

namespace FvdepCore.Workflow.Fetch

open FvdepCore FvdepCore.Status FvdepCore.Lifecycle
open FvdepCore.Workflow.Check (ask internalStop clockStop)

/-- F3: a fetch failure's line: its reason + the record's last successful fetch (`never` without
one). -/
def failedLine (why : String) (prev : Option Record) : String :=
  s!"Fetch failed: {why}. Last successful fetch: {(prev.map (·.fetched)).getD "never"}."

/-- F1: a feed outside schema 1 (A4's refusal), named by its commit. -/
def outsideText (commit : String) (e : FvdepCore.Index.IndexError) : String :=
  s!"library commit {commit} holds a lifecycle-v1.json outside schema 1: {e.render}"

/-- L4: the cap's refusal (the old record kept). -/
def overCapText (source : String) : String :=
  s!"the lifecycle record of {FvdepCore.Library.redact source} would pass 4 MiB"

/-- L5: the replace's fault. -/
def writeText (source why : String) : String :=
  s!"the library store of {FvdepCore.Library.redact source} could not be written: {why}"

/-- L4's encoding refusal (none from a valid prior record, a well-formed feed, a UTC time + a store
key: `transitionExact`). -/
def encodeText (e : FvdepCore.Doc.DocError) : String :=
  s!"internal: the lifecycle record could not be encoded ({e.render})"

/-- F1's answer without a commit id (the residue's reader returns 40 hex digits). -/
def noCommitText : String := "internal: the library fetch gave no commit id"

/-- L5: the lock's fault. -/
def lockText (source why : String) : String :=
  s!"the library store of {FvdepCore.Library.redact source}: {why}"

/-- `refresh`'s outcome: the new record; F3's fetch failure — its reason + the prior record read
under the lock (`fetch_failed`: `fetch` prints `failedLine`, `outdated` + `upgrade` read both);
or a stop (a store fault = `io`, an internal stop). -/
inductive Refreshed where
  | ok (r : Record)
  | failed (why : String) (prev : Option Record)
  | stop (st : Stop)

abbrev R := Plan Refreshed

/-- L5: the store lock's unlock issued (after every outcome once held), then `x`. -/
def release (id : Workflow.StoreId) (x : Refreshed) : R :=
  .step (.workflow (.storeUnlock id.dir)) fun _ => .pure x

/-- F2 after the clock: a UTC time (else `io`, nothing written), L4's transition + cap, the
replace. -/
def onClock (id : Workflow.StoreId) (prev : Option Record) (doc : Feed) (c : Ids.Commit)
    (t : String) : R :=
  if !FvdepCore.Doc.isUtc t then release id (.stop clockStop)
  else
    match transition id.key prev doc c t with
    | .overCap => release id (.stop (.infra .io (overCapText id.source)))
    | .refused e => release id (.stop (.plain .internal (encodeText e)))
    | .write r b =>
      ask (.recordPut id.dir b) Workflow.Response.written?
        (release id (.stop (internalStop "the lifecycle record's replace"))) fun
        | .ok () => release id (.ok r)
        | .error why => release id (.stop (.infra .io (writeText id.source why)))

/-- F2 after F1: the fetched commit, A4's decode, then the clock. -/
def onFeed (id : Workflow.StoreId) (prev : Option Record) : Except String (String × ByteArray) → R
  | .error why => release id (.failed why prev)
  | .ok (commit, b) =>
    match Ids.Commit.parse commit with
    | none => release id (.stop (.plain .internal noCommitText))
    | some c =>
      match decodeLifecycle b with
      | .error e => release id (.failed (outsideText commit e) prev)
      | .ok doc =>
        ask .clock Workflow.Response.clock? (release id (.stop (internalStop "the clock")))
          (onClock id prev doc c)

/-- F1: the head's feed, then `onFeed`. -/
def feedStep (id : Workflow.StoreId) (lim : FvdepCore.Library.Limits) (prev : Option Record) : R :=
  ask (.feed id.source lim) Workflow.Response.feed? (release id (.stop (internalStop "the feed")))
    (onFeed id prev)

/-- F2 after the lock: L3's prior record (damaged = `io`, before any network), then F1. -/
def onRecord (id : Workflow.StoreId) (lim : FvdepCore.Library.Limits) : FvdepCore.Response → R
  | .file o =>
    match readRecord id.key o with
    | .damaged why => release id (.stop (.infra .io (FvdepCore.Library.damaged id.source why)))
    | .absent => feedStep id lim none
    | .valid r => feedStep id lim (some r)
  | _ => release id (.stop (internalStop "the lifecycle record"))

/-- F2 after the store: its lock (not acquired within `lockSeconds` or faulted = `io`), then the
prior record. -/
def onStore (lim : FvdepCore.Library.Limits) : Except String Workflow.StoreId → R
  | .error why => .pure (.stop (.infra .io why))
  | .ok id =>
    ask (.storeLock id.dir lim.lockSeconds) Workflow.Response.storeLock?
      (.pure (.stop (internalStop "the store lock"))) fun
      | .held => .step (.file id.dir "lifecycle.json" recordCap) (onRecord id lim)
      | .stayedLocked => .pure (.stop (.infra .io (FvdepCore.Library.stayedLocked id.source)))
      | .fault why => .pure (.stop (.infra .io (lockText id.source why)))

/-- F2: the source's store, its lock, L3's prior record, F1, the clock, L4, the replace, the unlock:
the new record, F3's failure (+ the prior record), or the stop. -/
def refresh (lim : FvdepCore.Library.Limits) : R :=
  ask .store Workflow.Response.store? (.pure (.stop (internalStop "the library store")))
    (onStore lim)

/-- F2: stdout's line after the acknowledged replace. -/
def fetchedLine (r : Record) : String := s!"Fetched library status at {r.commit} ({r.fetched})"

/-- `fvdep fetch`: `refresh`, then its line on stdout (exit 0), or F3's line / the stop's line on
stderr (exit 2). -/
def plan (lim : Workflow.Check.Limits) : Plan UInt32 :=
  (refresh lim.library).bind fun
    | .ok r => FvdepCore.Index.Command.say (fetchedLine r) 0
    | .failed why prev => FvdepCore.Index.Command.stop [failedLine why prev] 2
    | .stop st => FvdepCore.Index.Command.stop [st.line] 2

/-- Human-facing usage text of `fvdep fetch`. -/
def usage : String :=
  "Usage: fvdep fetch\n\n" ++ "Records the library's latest versions and retractions.\n" ++
    "It reads lifecycle-v1.json at the head of the library source (FVDEP_LIBRARY_URL).\n" ++
    "Later commands report each retraction that a fetch recorded,\n" ++
    "also for a project that pins an older library commit.\n\n" ++
    "Options:\n" ++
    "  --help  Show this help.\n"

end FvdepCore.Workflow.Fetch
