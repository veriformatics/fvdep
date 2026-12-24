import FvdepCore.Workflow.Fetch
import FvdepCore.Workflow.Lock
import FvdepCore.Workflow.Outdated

/-! `fvdep upgrade <id> [--to <ver>] [--json]` as a plan (contract
`docs/contracts/U11-updates.md` U1–U4, S1, T9): Q1's project, K1's writer lock (held through every
effect of the plan's rest), Q3 (the id a manifest module), Q4, W1, Q5's pinned snapshot; the target
— `--to w` listed in the pinned snapshot reads no head; else `refresh` (F2) + the target over its
record's document, the pin moving iff the target is not listed in the pinned snapshot, then to
exactly the record's commit (U5b L's pin path, its toolchain, its `index.json` listing the target);
T9's `proof_for` over the final tree's feed; M′; `check`'s chain over M′ from the status record on
(L3's read when no refresh ran, else the refresh's record — never re-read —, Q6 against the final
pin, the capture, every module); the clock once; P9's decision; the decision's bytes before the
first replace (the receipts' lock, M′'s printed bytes read back by Q3's reader, J2's layout over
every outcome the step can reach); the commit step (`fvdep.lock`, then `fvdep.toml` when it
changed); the writes. -/

namespace FvdepCore.Workflow.Upgrade

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Project (selectProject)
open FvdepCore.Index.Command (lines)
open FvdepCore.Lifecycle (Feed Record nodesOf transportPath)
open FvdepCore.Workflow.Fetch (Refreshed failedLine refresh)

/-- U1: a parsed `upgrade` line — the module id, `--to <ver>`, `--json`, `--project <dir>`. -/
structure Args where
  id : ModuleId
  to : Option EntryVersion := none
  json : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-- The run's fixed inputs after Q4: the project directory, M, the lock (absent = none), the
target module's entry. -/
structure Base where
  dir : String
  mf : FvdepCore.Manifest.ManifestFile
  lock : Option Lock
  entry : FvdepCore.Manifest.Entry

/-! ## Stops -/

/-- J1 under `upgrade`: a stop's envelope (no status snapshot stated: a stop judges no module). -/
def stopEnvelope (st : Stop) : FvdepCore.Doc.Envelope :=
  { Check.stopEnvelope none st with command := .upgrade }

/-- A stop: its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def stopped (json : Bool) (st : Stop) : Plan UInt32 :=
  if json then
    .step (.err (lines [st.line])) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope st))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop [st.line] 2

/-- O2 under `upgrade`: the clock's refusal after the loop keeps the loop's exit-2 causes `errs`
(manifest order): each one's line, then the clock's, on stderr, exit 2, no replace; `--json` (J1):
then the stop envelope of the earliest cause, the last write. -/
def clockStopped (json : Bool) (errs : List Stop) : Plan UInt32 :=
  let ls := (errs ++ [clockStop]).map (·.line)
  if json then
    .step (.err (lines ls)) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope (errs.headD clockStop)))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop ls 2

/-! ## The target (U1) + T9 -/

/-- U1: the index lists `m`@`w` as an operation. -/
def listed (i : FvdepCore.Index.IndexFile) (m : ModuleId) (w : EntryVersion) : Bool :=
  i.operations.any fun o => decide (o.id = m ∧ o.version = w)

/-- U1: the feed lists `m`@`w` as an operation. -/
def feedLists (f : Feed) (m : ModuleId) (w : EntryVersion) : Bool :=
  f.operations.any fun o => decide (o.id = m ∧ o.version = w)

/-- U1's usage line for a `--to` version the head's document does not list. -/
def unlistedText (m : ModuleId) (w : EntryVersion) (c : Commit) : String :=
  s!"{m}@{w} is no operation of library commit {c}"

/-- U1's usage line when every version the head's document lists is retracted. -/
def noneText (m : ModuleId) (c : Commit) : String :=
  s!"{m} has no unretracted version at library commit {c}"

/-- U1's `schema` line when the commit the pin moves to does not list the target. -/
def disagreeText (c : Commit) : String :=
  s!"library commit {c}'s lifecycle-v1.json disagrees with its index.json"

/-- U1 over the refresh's record `r` (its head commit + document): `--to w` listed there (else
`usage`), else the highest version the document lists that P8 over the record's notices, then the
original pin's (`i`), leaves unretracted (none = `usage`). -/
def targetOf (m : ModuleId) (i : FvdepCore.Index.IndexFile) (to : Option EntryVersion)
    (r : Record) : Except Stop EntryVersion :=
  match to with
  | some w =>
    if feedLists r.document m w then .ok w else .error (.plain .usage (unlistedText m w r.commit))
  | none =>
    match Outdated.highest (Outdated.candidates r.document (snapshotOf (some r) i) m) with
    | some w => .ok w
    | none => .error (.plain .usage (noneText m r.commit))

/-- T9: the compat edge of `m`@`w` (its first row in `f`) is `proven` + carries a locator. -/
def usable (f : Feed) (m : ModuleId) (w : EntryVersion) : Bool :=
  match (f.operations.find? fun o => o.id == m && o.version == w).bind (·.compat) with
  | some c =>
    (match c.status with
      | .proven => true
      | _ => false) &&
      c.locator.isSome
  | none => false

/-- T9: `upgrade`'s `proof_for` — the entry's proof origin `u` (its `proof_for`, else its version)
when `u ≠ w` and the final pin's feed `f` joins `u` to `w` by T2's path, each step a `proven`
compat edge with a locator; else none (a differential entry never carries one). -/
def transportChoice (f : Feed) (e : FvdepCore.Manifest.Entry) (w : EntryVersion) :
    Option EntryVersion :=
  let u := e.proofFor.getD e.decl.version
  if e.decl.kind != .proof || u == w then none
  else
    match transportPath (nodesOf f e.decl.module) u w with
    | some ss => if ss.all fun s => usable f e.decl.module s.version then some u else none
    | none => none

/-- T9 needs the final feed: a proof entry whose origin differs from the target. -/
def needsFeed (e : FvdepCore.Manifest.Entry) (w : EntryVersion) : Bool :=
  decide (e.decl.kind = .proof ∧ e.proofFor.getD e.decl.version ≠ w)

/-- U1: M′ = `mf` with `m`'s version := `w`, its `proof_for` := `pf`, the pin := `pin`. -/
def upgraded (mf : FvdepCore.Manifest.ManifestFile) (m : ModuleId) (w : EntryVersion)
    (pf : Option EntryVersion) (pin : Commit) : FvdepCore.Manifest.ManifestFile :=
  { mf with
    library := pin
    modules :=
      mf.modules.map fun e =>
        if e.decl.module == m then
          { e with
            decl := { e.decl with version := w }
            proofFor := pf }
        else e }

/-- S1: a snapshot's operation notices (P8's form). -/
def pinNotices (i : FvdepCore.Index.IndexFile) : List FvdepCore.Status.Notice :=
  i.notices.filterMap fun n => opNotice n.id n.version n.reason n.replacement

/-- U1's last line: `<id> is already at <w>` when M′ = M, else `Upgraded <id> from <old> to <w>` +
the pin's move (12 hex digits each) when it moved. -/
def doneLine (b : Base) (mf' : FvdepCore.Manifest.ManifestFile) (w : EntryVersion)
    (moved : Option (Commit × Commit)) : String :=
  let m := b.entry.decl.module
  if mf' = b.mf then s!"{m} is already at {w}"
  else
    s!"Upgraded {m} from {b.entry.decl.version} to {w}" ++
      match moved with
      | some (a, z) => s!" (library commit {(toString a).take 12} → {(toString z).take 12})"
      | none => ""

/-! ## The commit step (U1 + U2 + U3) -/

/-- What the commit step did: P9 refused (nothing written), every replace acknowledged (the lock,
then the manifest when it changed), or a stop inside the step after the acknowledged replaces. -/
inductive Outcome where
  | refused
  | wrote (files : List ProjectFile)
  | failed (files : List ProjectFile) (st : Stop)

/-- U3's `wrote`: the files whose replace was acknowledged, in order. -/
def acked : Outcome → List ProjectFile
  | .refused => []
  | .wrote fs => fs
  | .failed fs _ => fs

/-- U3's `library`: `{from, to}` once the manifest's replace that moved the pin was
acknowledged, else null. -/
def libraryJson (k : Outcome) (moved : Option (Commit × Commit)) : FvdepCore.Json.Value :=
  match moved with
  | some (a, z) =>
    if (acked k).contains .manifest then
      .obj [("from", .str (toString a)), ("to", .str (toString z))]
    else .null
  | none => .null

/-- J2 under `upgrade`: the report's envelope before its layout check — `check`'s (each module's
`lock` field null: the report takes no lock) under the command `upgrade` with U3's `library` +
`wrote`; a stop inside the commit step = exit 2 + its cause. -/
def envelopeOf (r : Report) (k : Outcome) (moved : Option (Commit × Commit)) :
    FvdepCore.Doc.Envelope :=
  let e := Check.envelopeOf r
  let base : FvdepCore.Doc.Envelope :=
    { e with
      command := .upgrade
      result :=
        [("library", libraryJson k moved), ("modules", .arr (r.modules.map ModReport.toJson)),
          ("wrote", .arr ((acked k).map fun f => .str (fileName f)))] }
  match k with
  | .failed _ st =>
    { base with
      exit := .failure
      error := some (e.error.getD ⟨st.code, st.detail⟩) }
  | _ => base

/-- J1 + J2 under `upgrade`: the envelope after J2's layout check (after a commit the check ran
before the first replace: `layoutOk`). -/
def envelope (r : Report) (k : Outcome) (moved : Option (Commit × Commit)) :
    FvdepCore.Doc.Envelope := checked (envelopeOf r k moved) (receiptsOk r)

/-- The text after the commit step: stdout = the blocks (+ U1's last line after every replace
acknowledged), stderr = the exit-2 causes (+ a failed step's line), the exit (2 after a failed
step, else the report's). -/
def texts (r : Report) (k : Outcome) (done : String) : List String × List String × UInt32 :=
  match k with
  | .refused => present r
  | .wrote _ => ((present r).1 ++ [done], (present r).2.1, (present r).2.2)
  | .failed _ st => ((present r).1, (present r).2.1 ++ [st.line], 2)

/-- The writes after the commit step: text — stdout, then stderr when it holds a line; `--json`
(J1) — that stderr, then the envelope, the last write. -/
def finish (json : Bool) (r : Report) (k : Outcome) (moved : Option (Commit × Commit))
    (done : String) : Plan UInt32 :=
  if json then
    let last : Plan UInt32 :=
      .step (.outBytes (jsonLine (envelope r k moved))) fun _ =>
        .pure (envelope r k moved).exit.code
    if (texts r k done).2.1.isEmpty then last
    else .step (.err (lines (texts r k done).2.1)) fun _ => last
  else
    .step (.out (lines (texts r k done).1)) fun _ =>
      FvdepCore.Index.Command.stop (texts r k done).2.1 (texts r k done).2.2

/-- U3: the outcomes a commit step over `fs` can reach — a failure after each proper prefix
acknowledged, or every replace acknowledged (the failure's cause leaves J2's layout unchanged). -/
def reachable (fs : List ProjectFile) : List Outcome :=
  (List.range fs.length).map (fun n => Outcome.failed (fs.take n) (.plain .commitIo "")) ++
    [.wrote fs]

/-- U1: J2's layout check over every outcome the step can reach, before the first replace. -/
def layoutOk (r : Report) (moved : Option (Commit × Commit)) (fs : List ProjectFile) : Bool :=
  receiptsOk r && (reachable fs).all fun k => (envelopeOf r k moved).wellFormed

/-- U1: J2's layout refusal before the first replace (`internal`, exit 2). -/
def layoutStop : Stop :=
  ⟨.internal, "the --json document does not fit schema 1",
    "internal: the --json document does not fit schema 1"⟩

/-- U2: the replaces over the decided bytes, in order (`acked` = the files acknowledged so far):
every one acknowledged = `wrote`; the first failure = `commit_io` naming its file (§2's line), the
replaces before it acknowledged, none after it. -/
def replaces (json : Bool) (r : Report) (moved : Option (Commit × Commit)) (done : String) :
    List (ProjectFile × ByteArray) → List ProjectFile → Plan UInt32
  | [], acked => finish json r (.wrote acked) moved done
  | (f, b) :: fs, acked =>
    .step (.replace f b) fun
      | .replace (.ok ()) => replaces json r moved done fs (acked ++ [f])
      | .replace (.error e) =>
        finish json r (.failed acked ⟨.commitIo, s!"{fileName f}: {e}", Lock.commitLine f e⟩) moved
          done
      | _ => finish json r (.failed acked (internalStop "the replace")) moved done

/-- U1 + U2: J2's layout over every outcome the step can reach (a failure = a typed no-write stop),
then the replaces. -/
def replaceAll (json : Bool) (r : Report) (moved : Option (Commit × Commit)) (done : String)
    (fs : List (ProjectFile × ByteArray)) : Plan UInt32 :=
  if !layoutOk r moved (fs.map (·.1)) then finish json r (.failed [] layoutStop) moved done
  else replaces json r moved done fs []

/-- U1: Q3's reader over M′'s printed bytes (the text stage, Lake's parse, `validate`) = M′, else a
typed no-write stop; then `k`. -/
def readBack (json : Bool) (dir : String) (r : Report) (moved : Option (Commit × Commit))
    (done : String) (mf' : FvdepCore.Manifest.ManifestFile) (mb : ByteArray) (k : Plan UInt32) :
    Plan UInt32 :=
  let bad :=
    finish json r
      (.failed [] (.plain .internal "internal: the upgraded fvdep.toml does not read back")) moved
      done
  match manifestText dir (.bytes mb) with
  | .error _ => bad
  | .ok text =>
    .step (.parse text) fun
      | .parse pr =>
        match manifestOf dir pr with
        | .ok m' => if m' = mf' then k else bad
        | .error _ => bad
      | _ => finish json r (.failed [] (internalStop "the manifest read-back")) moved done

/-- U1 + U2 after the clock: P9's decision over the fresh results (S1's snapshot), then the
decision's bytes — the receipts' lock (schema 1, ≤ 1 MiB), M′'s printed bytes when M′ ≠ M
(≤ 64 KiB, read back = M′), J2's layout — then the commit step (`fvdep.lock`, then `fvdep.toml`
when it changed). A refusal or a stop before the first replace writes nothing; a clock answer
outside D2's UTC = `clockStopped` over the loop's exit-2 causes. -/
def commit (json : Bool) (b : Base) (w : EntryVersion) (moved : Option (Commit × Commit)) (c : Ctx)
    (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) : Plan UInt32 :=
  if !FvdepCore.Doc.isUtc t then clockStopped json (outs.filterMap fun x => errOf x.1 x.2)
  else
    let r := report { c with lock := none } t outs
    let done := doneLine b c.mf w moved
    let fail (st : Stop) : Plan UInt32 := finish json r (.failed [] st) moved done
    let rs := outs.map fun x => (resultOf x.2, retraction c.status x.1.decl.module x.1.decl.version)
    match lockDecision c.mf.policy rs with
    | .refuse _ => finish json r .refused moved done
    | .commit =>
      match Lock.lockOf c t outs with
      | none => fail (.plain .internal "internal: a module that meets the policy has no receipt")
      | some lk =>
        if !lk.wellFormed then fail (.plain .internal "internal: the lock does not fit schema 1")
        else
          if lockBytes < (FvdepCore.Doc.encodeLock lk).size then
            fail (.infra .schema "fvdep.lock would pass 1 MiB")
          else
            let lb := FvdepCore.Doc.encodeLock lk
            if c.mf = b.mf then replaceAll json r moved done [(.lock, lb)]
            else
              let mb := FvdepCore.Manifest.printManifest c.mf
              if FvdepCore.Manifest.maxBytes < mb.size then
                fail (.infra .schema "fvdep.toml would pass 64 KiB")
              else
                readBack json b.dir r moved done c.mf mb
                  (replaceAll json r moved done [(.lock, lb), (.manifest, mb)])

/-! ## The chain over M′ -/

/-- U1 + S1 after T9's choice `pf`: M′ (the target `w`, `pf`, the final pin), then `check`'s chain
over M′ — the status record (`rec` = the refresh's, never re-read; none = no refresh ran: L3's
read), Q6 against the final pin, the capture — every module, the clock once, then the commit step.
`prior` = the original pin's notices when the pin moved (S1). -/
def chainOver (h : ByteArray → String) (lim : Limits) (a : Args) (b : Base) (w : EntryVersion)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (pin : Commit)
    (prior : List FvdepCore.Status.Notice) (rec : Option Record) (pf : Option EntryVersion) :
    Plan UInt32 :=
  let moved := if pin = b.mf.library then none else some (b.mf.library, pin)
  let mf' := upgraded b.mf b.entry.decl.module w pf pin
  let chain : P :=
    match rec with
    | some r =>
      lakeStep captureStage
        { dir := b.dir
          mf := mf'
          lock := b.lock
          snap := s
          index := i
          record := some r
          prior
          entries := mf'.modules }
    | none => served captureStage ⟨b.dir, mf', b.lock, mf'.modules⟩ s
  chain.bind fun
    | .error st => stopped a.json st
    | .ok c =>
      (loop h lim c 0 c.entries).bind fun outs =>
        ask .clock Workflow.Response.clock? (stopped a.json (internalStop "the clock"))
          (commit a.json b w moved c · outs)

/-- U1 + T9 after the target `w` + the final snapshot `s` (index `i`, pin `pin`): the final tree's
`lifecycle-v1.json` when T9 needs it (`Outdated.pinFeed`; a refusal = its stop), T9's choice, then
`chainOver`. -/
def withTarget (h : ByteArray → String) (lim : Limits) (a : Args) (b : Base) (w : EntryVersion)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (pin : Commit)
    (prior : List FvdepCore.Status.Notice) (rec : Option Record) : Plan UInt32 :=
  if needsFeed b.entry w then
    .step (.file s.tree "lifecycle-v1.json" FvdepCore.Index.Command.feedCap) fun
      | .file o =>
        match Outdated.pinFeed s o with
        | .ok f => chainOver h lim a b w s i pin prior rec (transportChoice f b.entry w)
        | .error st => stopped a.json st
      | _ => stopped a.json (internalStop "the final pin's lifecycle feed")
  else chainOver h lim a b w s i pin prior rec none

/-- U1 after `refresh`: the target (`targetOf`); listed in the pinned snapshot `s` → no move
(the refresh's record, the pin); else the pin moves to exactly the record's commit — U5b L's pin
path for it (its notice first, as Q5's), its toolchain + `index.json` (`libraryOf`), the target
listed there (else `schema`), the original pin's notices kept (S1). F3's failure = its line
(`fetch_failed`), exit 2; a stop = its line. -/
def afterRefresh (h : ByteArray → String) (lim : Limits) (a : Args) (b : Base)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) : Refreshed → Plan UInt32
  | .ok r =>
    let m := b.entry.decl.module
    match targetOf m i a.to r with
    | .error st => stopped a.json st
    | .ok w =>
      if listed i m w then withTarget h lim a b w s i b.mf.library [] (some r)
      else
        .step (.snapshot (some (toString r.commit)) lim.library) fun
          | .snapshot (.ok s') =>
            let next : Plan UInt32 :=
              match libraryOf s' with
              | .error st => stopped a.json st
              | .ok i' =>
                if listed i' m w then withTarget h lim a b w s' i' r.commit (pinNotices i) (some r)
                else stopped a.json (.infra .schema (disagreeText r.commit))
            match s'.notice with
            | some n => .step (.err (lines [n])) fun _ => next
            | none => next
          | .snapshot (.error x) => stopped a.json (snapStop x)
          | _ => stopped a.json (internalStop "the library snapshot")
  | .failed why prev => stopped a.json (.plain .fetchFailed (failedLine why prev))
  | .stop st => stopped a.json st

/-! ## The preflight (Q1 → Q5) -/

/-- Q5: the pinned snapshot (its notice first on stderr), its toolchain + `index.json`, then the
target: `--to w` listed there reads no head; else `refresh`. -/
def pinned (h : ByteArray → String) (lim : Limits) (a : Args) (b : Base) :
    FvdepCore.Response → Plan UInt32
  | .snapshot (.ok s) =>
    let next : Plan UInt32 :=
      match libraryOf s with
      | .error st => stopped a.json st
      | .ok i =>
        match a.to with
        | some w =>
          if listed i b.entry.decl.module w then withTarget h lim a b w s i b.mf.library [] none
          else (refresh lim.library).bind (afterRefresh h lim a b s i)
        | none => (refresh lim.library).bind (afterRefresh h lim a b s i)
    match s.notice with
    | some n => .step (.err (lines [n])) fun _ => next
    | none => next
  | .snapshot (.error r) => stopped a.json (snapStop r)
  | _ => stopped a.json (internalStop "the library snapshot")

/-- W1 (`check`'s): fvdep's cache inside the project or holding it → `io`, before the first cache
write; then Q5. -/
def onDest (h : ByteArray → String) (lim : Limits) (a : Args) (b : Base) :
    Except String FvdepCore.Admit.Dest → Plan UInt32
  | .ok d =>
    match FvdepCore.Admit.Plan.overlap d with
    | some x =>
      stopped a.json (.infra .io s!"the cache directory {x} overlaps the project {d.library}")
    | none => .step (.snapshot (some (toString b.mf.library)) lim.library) (pinned h lim a b)
  | .error why => stopped a.json (.infra .io why)

/-- Q4: the lock (absent = none), then W1. -/
def onLock (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String)
    (mf : FvdepCore.Manifest.ManifestFile) (e : FvdepCore.Manifest.Entry) :
    FvdepCore.Response → Plan UInt32
  | .file o =>
    match lockOf dir o with
    | .error st => stopped a.json st
    | .ok lock =>
      ask (.dest dir) Workflow.Response.dest? (stopped a.json (internalStop "the destinations"))
        (onDest h lim a ⟨dir, mf, lock, e⟩)
  | _ => stopped a.json (internalStop "the lock read")

/-- Q3 after Lake's parse: `validate`, then the id a manifest module (else `usage`), then Q4. -/
def onParse (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String) :
    FvdepCore.Response → Plan UInt32
  | .parse r =>
    match manifestOf dir r with
    | .error st => stopped a.json st
    | .ok mf =>
      match mf.modules.find? fun e => decide (e.decl.module = a.id) with
      | some e => .step (.file dir "fvdep.lock" lockBytes) (onLock h lim a dir mf e)
      | none => stopped a.json (.plain .usage s!"{a.id} is not a module of fvdep.toml")
  | _ => stopped a.json (internalStop "the manifest parse")

/-- Q3: the manifest's text (Q2's read), then Lake's parse. -/
def onManifest (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String) :
    FvdepCore.Response → Plan UInt32
  | .file o =>
    match manifestText dir o with
    | .error st => stopped a.json st
    | .ok text => .step (.parse text) (onParse h lim a dir)
  | _ => stopped a.json (internalStop "the manifest read")

/-- `fvdep upgrade <id> [--to <ver>] [--json]` (`h` = the digest function; IO: SHA-256 hex): Q1's
project, K1's guard (its refusal = a stop, before the manifest is read), then Q3 on. -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  .step (.project a.project) fun
    | .project seen =>
      match projectDir (selectProject seen) with
      | .error st => stopped a.json st
      | .ok dir =>
        ask (.guard dir) Workflow.Response.guard? (stopped a.json (internalStop "the writer lock"))
          fun g =>
          match Lock.guardStop dir g with
          | some st => stopped a.json st
          | none =>
            .step (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1))
              (onManifest h lim a dir)
    | _ => stopped a.json (internalStop "the project observation")

/-- Human-facing usage text of `fvdep upgrade`. -/
def usage : String :=
  "Usage: fvdep upgrade <id> [--to <version>] [--json] [--project <dir>]\n\n" ++
    "Moves the module <id> of fvdep.toml to another version, then checks every module again.\n" ++
    "Without --to, the target is the latest version that is not retracted.\n" ++
    "Unless the pinned library commit lists the --to version, fvdep first records the\n" ++
    "library's latest versions and retractions, as fvdep fetch does.\n" ++
    "If the target is not in the library commit that fvdep.toml pins, the pin moves to the\n" ++
    "latest library commit.\n" ++
    "If every module meets the proof policy of fvdep.toml, writes fvdep.lock, then fvdep.toml\n" ++
    "when it changes.\n" ++
    "If a module does not meet the policy, fvdep.toml and fvdep.lock do not change.\n\n" ++
    "Options:\n" ++
    "  --to <version>   Use this version as the target.\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Upgrade
