import FvdepAudit.Lifecycle.Transport.Spec
import FvdepAudit.Workflow.Lock.Spec
import FvdepAudit.Workflow.Outdated.Spec
import FvdepCore.Workflow.Upgrade

/-! `fvdep upgrade <id> [--to <ver>] [--json]` written apart (contract
`docs/contracts/U11-updates.md` U1–U4, S1, T9): a complete run as a relation over the observation
answers, parametrized by where it ends (`Tails`) — Q1's project, K1's guard, Q3 (the id a manifest
module), Q4, W1, Q5's pinned snapshot, the target (a `--to` version the pinned snapshot lists reads
no head; else F2's `RefreshRun` + the target over its record, the pin moved to exactly the record's
commit when the pinned snapshot lacks the target), T9's `proof_for` over the final tree's feed, M′,
`check`'s chain over M′ (`ServedRun` without a refresh, else `LakeRun` with the refresh's record;
then `CaptureRun`, `LoopRun`), the clock once, the commit step (P9, the receipts, the lock's bytes,
M′'s printed bytes read back by Q3's reader, J2's layout over every outcome the step can reach), the
replaces (the lock, then the manifest when it changed), the writes. `UpgradeRun` = a complete run
(`runTails`); `Decided` = the prefix before a replace (`decTails`). Shared with the shipped code:
`check`'s + `lock`'s pieces + their claims, F2's `RefreshRun`, O1's `pinFeedS`, the target
(`targetOf`: claim `upgradeTarget`), T9's choice (`transportChoice`: claim `transportChoiceExact`),
M′ (`upgraded`: `upgradeTarget`), J2's layout check (`layoutOk`) + the writes' layouts
(`upgradeResults`), the texts (`doneLine`, `unlistedText`, `noneText`, `disagreeText`: claimed
apart, `upgradeTextsExact`; `commitLine` + `present`: tested presentation). -/

namespace FvdepAudit.Workflow.Upgrade.Spec

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
  FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Lifecycle (Feed Record Step)
open FvdepCore.Workflow.Fetch (Refreshed failedLine)
open FvdepCore.Workflow.Upgrade (Base Outcome targetOf transportChoice upgraded doneLine layoutOk
  layoutStop unlistedText noneText disagreeText texts envelope)
open FvdepCore.Project (FileObs selectProject)
open FvdepAudit.Workflow.Check.Spec
open FvdepAudit.Workflow.Lock.Spec (guardStopS)
open FvdepAudit.Workflow.Fetch.Spec (RefreshRun)
open FvdepAudit.Workflow.Outdated.Spec (pinFeedS LatestS)
open FvdepAudit.Lifecycle.Transport.Spec (PathS nodesS)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## The target (U1), M′, S1's notices + T9 -/

/-- U1: the index lists `m`@`w` as an operation. -/
def ListedS (i : FvdepCore.Index.IndexFile) (m : ModuleId) (w : EntryVersion) : Prop :=
  ∃ o ∈ i.operations, o.id = m ∧ o.version = w

instance (i : FvdepCore.Index.IndexFile) (m : ModuleId) (w : EntryVersion) :
    Decidable (ListedS i m w) :=
  inferInstanceAs (Decidable (∃ o ∈ i.operations, o.id = m ∧ o.version = w))

/-- U1: the feed lists `m`@`w` as an operation. -/
def FeedListsS (f : Feed) (m : ModuleId) (w : EntryVersion) : Prop :=
  ∃ o ∈ f.operations, o.id = m ∧ o.version = w

/-- U1's target over the refresh's record `r` written apart (`upgradeTarget`): `--to w` = `w` when
the record's document lists it, else `usage` naming the head commit; without `--to`, the latest
version the document lists that P8 over the record's observed notices, then the original pin's
(`snapshotS`), leaves unretracted (O2's `LatestS`), none = `usage`. -/
def TargetS (m : ModuleId) (i : FvdepCore.Index.IndexFile) (to : Option EntryVersion) (r : Record) :
    Except Stop EntryVersion → Prop
  | .ok w =>
    match to with
    | some x => x = w ∧ FeedListsS r.document m w
    | none => LatestS r.document (snapshotS (some r) i) m (some w)
  | .error st =>
    match to with
    | some w => ¬FeedListsS r.document m w ∧ st = plainS .usage (unlistedText m w r.commit)
    | none =>
      LatestS r.document (snapshotS (some r) i) m none ∧ st = plainS .usage (noneText m r.commit)

/-- U1's M′ entry written apart: an entry of `m` takes version `w` + `proof_for` `pf`, every other
field kept; another entry stays as it is. -/
def EntryUpS (m : ModuleId) (w : EntryVersion) (pf : Option EntryVersion)
    (e e' : FvdepCore.Manifest.Entry) : Prop :=
  if e.decl.module = m then
    e'.decl.module = e.decl.module ∧
      e'.decl.version = w ∧
      e'.decl.shape = e.decl.shape ∧
      e'.decl.kind = e.decl.kind ∧
      e'.decl.impl = e.decl.impl ∧
      e'.decl.proof = e.decl.proof ∧
      e'.decl.adapter = e.decl.adapter ∧
      e'.implModules = e.implModules ∧ e'.proofModules = e.proofModules ∧ e'.proofFor = pf
  else e' = e

/-- U1's M′ written apart (`upgradeTarget`): the pin `pin`, the policy kept, the entries
pointwise (`EntryUpS`), in order. -/
def UpgradedS (mf : FvdepCore.Manifest.ManifestFile) (m : ModuleId) (w : EntryVersion)
    (pf : Option EntryVersion) (pin : Commit) (mf' : FvdepCore.Manifest.ManifestFile) : Prop :=
  mf'.library = pin ∧
    mf'.policy = mf.policy ∧
    mf'.modules.length = mf.modules.length ∧
    ∀ (k : Nat) e e', mf.modules[k]? = some e → mf'.modules[k]? = some e' → EntryUpS m w pf e e'

/-- U11 S1 (`upgrade`): the original pin's operation notices, kept after the pin moved. -/
def pinNoticesS (i : FvdepCore.Index.IndexFile) : List FvdepCore.Status.Notice :=
  i.notices.filterMap fun n => opNoticeS n.id n.version n.reason n.replacement

/-- T9: the entry's transport origin — its `proof_for`, else its version. -/
def originS (e : FvdepCore.Manifest.Entry) : EntryVersion := e.proofFor.getD e.decl.version

/-- T9: `w`'s compat edge in the feed — on `w`'s first operation row of `m` — is `proven` +
names a locator. -/
def UsableS (f : Feed) (m : ModuleId) (w : EntryVersion) : Prop :=
  ∃ pre o post,
    f.operations = pre ++ o :: post ∧
      (∀ y ∈ pre, ¬(y.id = m ∧ y.version = w)) ∧
      o.id = m ∧ o.version = w ∧ ∃ c t, o.compat = some c ∧ c.status = .proven ∧ c.locator = some t

/-- T9: the feed carries the entry's proof to `w` — a proof entry whose origin differs from `w`,
joined to `w` by a simple path of the compat forest (`PathS`) whose every step's compat edge is
proven with a locator. -/
def CarriesS (f : Feed) (e : FvdepCore.Manifest.Entry) (w : EntryVersion) : Prop :=
  e.decl.kind = .proof ∧
    originS e ≠ w ∧
    ∃ ss,
      PathS (nodesS f e.decl.module) (originS e) w ss ∧ ∀ s ∈ ss, UsableS f e.decl.module s.version

/-- T9 written apart (`transportChoice`): `proof_for'` = the origin when the feed carries the
proof to `w`, else none. -/
def ChoiceS (f : Feed) (e : FvdepCore.Manifest.Entry) (w : EntryVersion)
    (pf : Option EntryVersion) : Prop :=
  CarriesS f e w ∧ pf = some (originS e) ∨ ¬CarriesS f e w ∧ pf = none

/-! ## The ends of a run -/

/-- Where a run ends, written apart: a stop (`stop`), the clock's refusal after the loop (`clock`),
the writes after a commit step that replaced nothing (`fin`: P9 refused, or a typed stop before
the first replace), the replaces over the decided files + bytes, then the writes (`replace`). -/
structure Tails where
  stop : Stop → Evs → UInt32 → Prop
  clock : List Stop → Evs → UInt32 → Prop
  fin : Report → Outcome → Option (Commit × Commit) → String → Evs → UInt32 → Prop
  replace :
    Report →
      Option (Commit × Commit) → String → List (ProjectFile × ByteArray) → Evs → UInt32 → Prop

/-- A stop's writes under `upgrade`: its line on stderr; `--json` (J1): then its envelope, the
last write. -/
def Stopped (json : Bool) (st : Stop) (evs : Evs) : Prop :=
  if json then
    evs =
      [(.err (Out [st.line]), .done),
        (.outBytes (jsonLine (FvdepCore.Workflow.Upgrade.stopEnvelope st)), .done)]
  else evs = [(.err (Out [st.line]), .done)]

/-- O2 + J2 under `upgrade`: the clock's refusal after the loop — the loop's exit-2 causes `errs`
(manifest order), then the clock's: their lines on stderr, exit 2, no replace; `--json` (J1): then
the stop envelope of the earliest cause, the last write. -/
def ClockStopped (json : Bool) (errs : List Stop) (evs : Evs) : Prop :=
  if json then
    evs =
      [(.err (Out ((errs ++ [clockStopS]).map (·.line))), .done),
        (.outBytes (jsonLine (FvdepCore.Workflow.Upgrade.stopEnvelope (errs.headD clockStopS))),
          .done)]
  else evs = [(.err (Out ((errs ++ [clockStopS]).map (·.line))), .done)]

/-- U1–U3's writes after the commit step: text — stdout, then stderr when it holds a line, the
exit; `--json` (J1) — that stderr, then the envelope (the last write), exit = the envelope's. -/
def Finished (json : Bool) (r : Report) (k : Outcome) (moved : Option (Commit × Commit))
    (done : String) (evs : Evs) (code : UInt32) : Prop :=
  let errs := if (texts r k done).2.1 = [] then [] else [(.err (Out (texts r k done).2.1), .done)]
  if json then
    evs = errs ++ [(.outBytes (jsonLine (envelope r k moved)), .done)] ∧
      code = (envelope r k moved).exit.code
  else evs = (.out (Out (texts r k done).1), .done) :: errs ∧ code = (texts r k done).2.2

/-- U2: the replaces over the decided bytes, in order (`acked` = the files acknowledged so far):
each acknowledged = the next; the first failure = `commit_io` naming its file (§2's line), the
replaces before it acknowledged, none after it; all acknowledged = `wrote`. -/
def ReplacesS : List (ProjectFile × ByteArray) → List ProjectFile → Evs → Outcome → Prop
  | [], acked, evs, k => evs = [] ∧ k = .wrote acked
  | (f, b) :: fs, acked, evs, k =>
    ∃ res rest,
      evs = (.replace f b, .replace res) :: rest ∧
        match res with
        | .ok () => ReplacesS fs (acked ++ [f]) rest k
        | .error e =>
          rest = [] ∧
            k =
              .failed acked
                ⟨.commitIo, s!"{fileName f}: {e}", FvdepCore.Workflow.Lock.commitLine f e⟩

/-- A complete run's ends: each stop's + the clock's writes, exit 2; the writes after the commit
step; the replaces, then the writes. -/
def runTails (json : Bool) : Tails where
  stop st evs code := Stopped json st evs ∧ code = 2
  clock errs evs code := ClockStopped json errs evs ∧ code = 2
  fin r k moved done evs code := Finished json r k moved done evs code
  replace r moved done fs evs code :=
    ∃ e₁ e₂ k, evs = e₁ ++ e₂ ∧ ReplacesS fs [] e₁ k ∧ Finished json r k moved done e₂ code

/-- The prefix before the replace `e`: no stop, no clock refusal, no commit step without a replace;
at the replaces, the acknowledged replaces of the decided files before the `n`-th, `e` = the replace
of the `n`-th file with its decided bytes. -/
def decTails (e : FvdepCore.Eff) : Tails where
  stop _ _ _ := False
  clock _ _ _ := False
  fin _ _ _ _ _ _ := False
  replace _ _ _ fs evs _ :=
    ∃ (n : Nat) (f : ProjectFile) (b : ByteArray),
      fs[n]? = some (f, b) ∧
        e = .replace f b ∧ evs = (fs.take n).map fun x => (.replace x.1 x.2, .replace (.ok ()))

/-! ## The commit step (U1 + U2 + U3) -/

/-- J2's layout over every outcome the step can reach (`layoutOk`: `upgradeResults`), then the
replaces; a failure = the typed no-write stop `layoutStop`. -/
def LaidOutS (T : Tails) (r : Report) (moved : Option (Commit × Commit)) (done : String)
    (fs : List (ProjectFile × ByteArray)) (evs : Evs) (code : UInt32) : Prop :=
  if layoutOk r moved (fs.map (·.1)) = true then T.replace r moved done fs evs code
  else T.fin r (.failed [] layoutStop) moved done evs code

/-- U1's read-back stop: M′'s printed bytes do not read back as M′. -/
def readBackStopS : Stop := plainS .internal "internal: the upgraded fvdep.toml does not read back"

/-- U1: Q3's reader over M′'s printed bytes — the text stage, Lake's parse, `validate` — gives M′
back (else `readBackStopS`, before any replace); then `LaidOutS`. -/
def ReadBackS (T : Tails) (dir : String) (r : Report) (moved : Option (Commit × Commit))
    (done : String) (mf' : FvdepCore.Manifest.ManifestFile) (mb : ByteArray)
    (fs : List (ProjectFile × ByteArray)) (evs : Evs) (code : UInt32) : Prop :=
  match manifestTextS dir (.bytes mb) with
  | .error _ => T.fin r (.failed [] readBackStopS) moved done evs code
  | .ok text =>
    ∃ pr rest,
      evs = (.parse text, .parse pr) :: rest ∧
        match manifestOfS dir pr with
        | .ok m' =>
          if m' = mf' then LaidOutS T r moved done fs rest code
          else T.fin r (.failed [] readBackStopS) moved done rest code
        | .error _ => T.fin r (.failed [] readBackStopS) moved done rest code

/-- U1 + U2 + U3 after the clock's UTC time `t`: the commit step written apart — P9 over the fresh
results under S1's snapshot (`ctxSnapshotS`; refused = nothing written), each module's receipt, the
lock = the final pin + the receipts within schema 1 + 1 MiB, then — M′ = M — the lock alone, else
M′'s printed bytes within 64 KiB read back as M′ (`ReadBackS`), the lock then the manifest; J2's
layout (`LaidOutS`); every failure a typed stop before any replace (`fin`). -/
def CommitS (T : Tails) (b : Base) (moved : Option (Commit × Commit)) (w : EntryVersion) (c : Ctx)
    (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) (evs : Evs) (code : UInt32) :
    Prop :=
  let r := reportS { c with lock := none } t outs
  let done := doneLine b c.mf w moved
  if
      ((outs.map fun x =>
              (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)).all
          fun x => meets c.mf.policy x.1 x.2) =
        true then
    match outs.mapM fun x => freshS c t x.2 with
    | none =>
      T.fin r
        (.failed [] (plainS .internal "internal: a module that meets the policy has no receipt"))
        moved done evs code
    | some recs =>
      if ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = false then
        T.fin r (.failed [] (plainS .internal "internal: the lock does not fit schema 1")) moved
          done evs code
      else
        if
            lockBytes <
              (FvdepCore.Doc.encodeLock
                  (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).size then
          T.fin r (.failed [] (infraS .schema "fvdep.lock would pass 1 MiB")) moved done evs code
        else
          if c.mf = b.mf then
            LaidOutS T r moved done
              [(.lock,
                  FvdepCore.Doc.encodeLock
                    (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize)]
              evs code
          else
            if FvdepCore.Manifest.maxBytes < (FvdepCore.Manifest.printManifest c.mf).size then
              T.fin r (.failed [] (infraS .schema "fvdep.toml would pass 64 KiB")) moved done evs
                code
            else
              ReadBackS T b.dir r moved done c.mf (FvdepCore.Manifest.printManifest c.mf)
                [(.lock,
                    FvdepCore.Doc.encodeLock
                      (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize),
                  (.manifest, FvdepCore.Manifest.printManifest c.mf)]
                evs code
  else T.fin r .refused moved done evs code

/-! ## The chain over M′ -/

/-- U1 + S1 after M′: `check`'s chain over M′ — L3's read of the record when no refresh ran
(`ServedRun`), else Q6 with the refresh's record (`LakeRun`); the capture; every module; the clock
once (outside D2's UTC = the clock's refusal after the loop's exit-2 causes); the commit step. -/
def ChainS (T : Tails) (h : ByteArray → String) (lim : Limits) (b : Base) (w : EntryVersion)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (pin : Commit)
    (prior : List FvdepCore.Status.Notice) (rec : Option Record) (pf : Option EntryVersion)
    (evs : Evs) (code : UInt32) : Prop :=
  let moved := if pin = b.mf.library then none else some (b.mf.library, pin)
  let mf' := upgraded b.mf b.entry.decl.module w pf pin
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      (match rec with
      | some rr =>
        LakeRun CaptureRun
          { dir := b.dir
            mf := mf'
            lock := b.lock
            snap := s
            index := i
            record := some rr
            prior
            entries := mf'.modules } evs₁ r
      | none => ServedRun CaptureRun ⟨b.dir, mf', b.lock, mf'.modules⟩ s evs₁ r) ∧
      match r with
      | .error st => T.stop st evs₂ code
      | .ok c =>
        ∃ evs₃ evs₄ outs,
          evs₂ = evs₃ ++ evs₄ ∧
            LoopRun h lim c 0 c.entries evs₃ outs ∧
            Asked .clock Workflow.Response.clock evs₄ fun t rest =>
              ¬FvdepAudit.Doc.Spec.UtcText t ∧
                  T.clock (outs.filterMap fun x => errS x.1 x.2) rest code ∨
                FvdepAudit.Doc.Spec.UtcText t ∧ CommitS T b moved w c t outs rest code

/-- U1 + T9 after the target `w` + the final snapshot `s` (index `i`, pin `pin`): the final tree's
`lifecycle-v1.json` when T9 needs it (a proof entry whose origin differs from `w`: O1's
`pinFeedS`, a refusal = its stop), T9's choice (none without the read), then `ChainS`. -/
def WithTargetS (T : Tails) (h : ByteArray → String) (lim : Limits) (b : Base) (w : EntryVersion)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (pin : Commit)
    (prior : List FvdepCore.Status.Notice) (rec : Option Record) (evs : Evs) (code : UInt32) :
    Prop :=
  if b.entry.decl.kind = .proof ∧ originS b.entry ≠ w then
    ∃ o rest,
      evs = (.file s.tree "lifecycle-v1.json" FvdepCore.Index.Command.feedCap, .file o) :: rest ∧
        match pinFeedS s o with
        | .ok f => ChainS T h lim b w s i pin prior rec (transportChoice f b.entry w) rest code
        | .error st => T.stop st rest code
  else ChainS T h lim b w s i pin prior rec none evs code

/-- A snapshot's notice first on stderr (when it carries one), then `P`. -/
def NoticeThen (n : Option String) (evs : Evs) (P : Evs → Prop) : Prop :=
  match n with
  | some l => ∃ rest, evs = (.err (Out [l]), .done) :: rest ∧ P rest
  | none => P evs

/-- U1 after `refresh`: its record → the target (`targetOf`; a refusal = its stop); listed in the
pinned snapshot `s` → no move (the refresh's record, the pin); else the pin moves to exactly the
record's commit — U5b L's pin path (its notice first; L's refusal = its stop), its toolchain +
`index.json` (`libraryOfS`), the target listed there (else `schema`), the original pin's notices
kept (S1). F3's failure = its line (`fetch_failed`); F2's stop = its stop. -/
def AfterS (T : Tails) (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (b : Base) (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) :
    Refreshed → Evs → UInt32 → Prop
  | .ok r, evs, code =>
    match targetOf b.entry.decl.module i a.to r with
    | .error st => T.stop st evs code
    | .ok w =>
      if ListedS i b.entry.decl.module w then
        WithTargetS T h lim b w s i b.mf.library [] (some r) evs code
      else
        ∃ sr rest,
          evs = (.snapshot (some (toString r.commit)) lim.library, .snapshot sr) :: rest ∧
            match sr with
            | .error x => T.stop (snapStopS x) rest code
            | .ok s' =>
              NoticeThen s'.notice rest fun rest2 =>
                match libraryOfS s' with
                | .error st => T.stop st rest2 code
                | .ok i' =>
                  if ListedS i' b.entry.decl.module w then
                    WithTargetS T h lim b w s' i' r.commit (pinNoticesS i) (some r) rest2 code
                  else T.stop (infraS .schema (disagreeText r.commit)) rest2 code
  | .failed why prev, evs, code => T.stop (plainS .fetchFailed (failedLine why prev)) evs code
  | .stop st, evs, code => T.stop st evs code

/-- U1: F2's `refresh` (`RefreshRun`), then `AfterS`. -/
def RefreshedS (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base) (s : FvdepCore.Oracle.Snap)
    (i : FvdepCore.Index.IndexFile) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ res,
    evs = evs₁ ++ evs₂ ∧ RefreshRun lim.library evs₁ res ∧ AfterS T h lim a b s i res evs₂ code

/-- Q5: the pinned snapshot (L's typed refusal = its stop), its notice first, its toolchain +
`index.json` (`libraryOfS`), then the target: `--to w` listed there reads no head; else
`RefreshedS`. -/
def PinnedS (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base)
    (sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap) (evs : Evs) (code : UInt32) :
    Prop :=
  match sr with
  | .error x => T.stop (snapStopS x) evs code
  | .ok s =>
    NoticeThen s.notice evs fun rest =>
      match libraryOfS s with
      | .error st => T.stop st rest code
      | .ok i =>
        match a.to with
        | some w =>
          if ListedS i b.entry.decl.module w then
            WithTargetS T h lim b w s i b.mf.library [] none rest code
          else RefreshedS T h lim a b s i rest code
        | none => RefreshedS T h lim a b s i rest code

/-- W1 (`check`'s): the cache inside the project or holding it = `io`; then Q5's snapshot of the
pin. -/
def DestS (T : Tails) (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (b : Base) (d : Except String FvdepCore.Admit.Dest) (evs : Evs) (code : UInt32) : Prop :=
  match d with
  | .error why => T.stop (infraS .io why) evs code
  | .ok dd =>
    match FvdepCore.Admit.Plan.overlap dd with
    | some x =>
      T.stop (infraS .io s!"the cache directory {x} overlaps the project {dd.library}") evs code
    | none =>
      ∃ sr rest,
        evs = (.snapshot (some (toString b.mf.library)) lim.library, .snapshot sr) :: rest ∧
          PinnedS T h lim a b sr rest code

/-- Q3 → U1's membership → Q4 → W1 → …: the manifest's text, Lake's parse, `validate`, the id's
entry (none = `usage` naming it), the lock (absent = none), W1's destinations. -/
def ManifestS (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (dir : String) (o : FileObs) (evs : Evs) (code : UInt32) :
    Prop :=
  match manifestTextS dir o with
  | .error st => T.stop st evs code
  | .ok text =>
    ∃ pr rest,
      evs = (.parse text, .parse pr) :: rest ∧
        match manifestOfS dir pr with
        | .error st => T.stop st rest code
        | .ok mf =>
          match mf.modules.find? fun e => decide (e.decl.module = a.id) with
          | none => T.stop (plainS .usage s!"{a.id} is not a module of fvdep.toml") rest code
          | some e =>
            ∃ lo rest2,
              rest = (.file dir "fvdep.lock" lockBytes, .file lo) :: rest2 ∧
                match lockOfS dir lo with
                | .error st => T.stop st rest2 code
                | .ok lock =>
                  Asked (.dest dir) Workflow.Response.dest rest2 fun d rest3 =>
                    DestS T h lim a ⟨dir, mf, lock, e⟩ d rest3 code

/-- U1: a run of `fvdep upgrade` ending as `T` says — Q1's project, K1's guard (its refusal a stop
before any project file is read), then `ManifestS` over the manifest's read. -/
def UpgradeRunWith (T : Tails) (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs) (code : UInt32) : Prop :=
  ∃ seen rest,
    evs = (.project a.project, .project seen) :: rest ∧
      match projectS (selectProject seen) with
      | .error st => T.stop st rest code
      | .ok dir =>
        Asked (.guard dir) Workflow.Response.guard rest fun g rest2 =>
          match guardStopS dir g with
          | some st => T.stop st rest2 code
          | none =>
            ∃ o rest3,
              rest2 = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest3 ∧
                ManifestS T h lim a dir o rest3 code

/-- U1–U3: a complete run of `fvdep upgrade` (`upgradeOrder`). -/
def UpgradeRun (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (evs : Evs) (code : UInt32) : Prop := UpgradeRunWith (runTails a.json) h lim a evs code

/-! ## The trace claims' vocabulary (U2, U4) -/

/-- U4: an effect `fvdep upgrade` may issue — `check`'s (`Allowed`: the project, a file read, Lake's
parse, the snapshot, a workflow effect `checkWf` names, an output), F2's refresh's (`FetchAllowed`:
the store, its lock + release, the feed, the record's read + replace, the clock, the text writes),
the writer lock's guard, a `replace` of `fvdep.lock` or `fvdep.toml`. -/
def UpgradeAllowed (e : FvdepCore.Eff) : Prop :=
  Allowed e ∨
    FvdepAudit.Workflow.Fetch.Spec.FetchAllowed e ∨
    (∃ d, e = .workflow (.guard d)) ∨ (∃ b, e = .replace .lock b) ∨ ∃ b, e = .replace .manifest b

/-- U1 + U2's replace, located (`upgradeNoWriteBeforeDecision`): the events before it = a run's
events up to its commit step's replaces — Q1's project, the guard held, Q3 … the target, M′'s chain,
every module, the clock's UTC time, P9's commit, the receipts, the lock within schema 1 + 1 MiB,
M′'s bytes within 64 KiB read back (M′ ≠ M), J2's layout — ending in the acknowledged replaces of
the decided files before it; the effect = the next decided file's replace with its decided bytes
(`decTails`: no stop, no refusal, no failed commit step on the way). -/
def Decided (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (pre : Evs) (e : FvdepCore.Eff) : Prop := ∃ code, UpgradeRunWith (decTails e) h lim a pre code

/-- The files a run replaced, in order. -/
def replacedS (evs : Evs) : List ProjectFile :=
  evs.filterMap fun x =>
    match x.1 with
    | .replace f _ => some f
    | _ => none

/-! ## The writes' layouts (U3, J1 + J2: claim `upgradeResults`) -/

/-- U3's `wrote`, apart: the files whose replace was acknowledged, in order. -/
def ackedS : Outcome → List ProjectFile
  | .refused => []
  | .wrote fs => fs
  | .failed fs _ => fs

/-- §2's project file names, apart. -/
def fileNameS : ProjectFile → String
  | .lock => "fvdep.lock"
  | .manifest => "fvdep.toml"
  | .index => "index.json"
  | .lifecycle => "lifecycle-v1.json"

/-- The text after the commit step, apart: P9's refusal = the blocks + the causes (`present`,
`check`'s renderer: tested presentation); every replace acknowledged = + U1's last line `done`; a
stop inside the step = the blocks, the causes + the stop's line, exit 2. -/
def textsUS (r : Report) (k : Outcome) (done : String) : List String × List String × UInt32 :=
  match k with
  | .refused => present r
  | .wrote _ => ((present r).1 ++ [done], (present r).2.1, (present r).2.2)
  | .failed _ st => ((present r).1, (present r).2.1 ++ [st.line], 2)

/-- J2 under `upgrade`, apart (U3): `check`'s layout over the report (each module's `lock` null: the
report takes no lock) under the command `upgrade`; `library` = the pin's move `{from, to}` once the
manifest's replace was acknowledged, else null; `wrote` = the acknowledged files' names in order; a
stop inside the commit step = exit 2 + its code + detail as `error`, the report's own first exit-2
cause standing before it were there one. -/
def envelopeUS (r : Report) (k : Outcome) (moved : Option (Commit × Commit)) :
    FvdepCore.Doc.Envelope :=
  { command := .upgrade
    exit :=
      match k with
      | .failed _ _ => .failure
      | _ => r.exit
    error :=
      match r.errs, k with
      | s :: _, _ => some ⟨s.code, s.detail⟩
      | [], .failed _ st => some ⟨st.code, st.detail⟩
      | [], _ => none
    result :=
      [("library",
          match moved with
          | some (a, z) =>
            if (ackedS k).contains .manifest then
              .obj [("from", .str (toString a)), ("to", .str (toString z))]
            else .null
          | none => .null),
        ("modules", .arr (r.modules.map moduleS)),
        ("wrote", .arr ((ackedS k).map fun f => .str (fileNameS f)))]
    status := headStateS r.head
    trusted :=
      if r.proven then
        (FvdepCore.Trust.residues.map (·.1)).filter fun x =>
          x != "lock-receipts" && x != "oracle-driver" && x != "adapter-step" && x != "c-shim" &&
            x != "c-build" &&
            x != "bindings" &&
            x != "growth-io" &&
            x != "http"
      else [] }

/-- J1 under `upgrade`: a stop's envelope, apart — exit 2, the stop's code + detail, the default
`result`, no status snapshot, no trusted base. -/
def stopEnvelopeUS (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .upgrade
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := emptyResultS
    status := ⟨none, none, none⟩
    trusted := [] }

/-- U1 + U3: the outcomes a commit step over the files `fs` can reach, apart — a stop after each
proper prefix acknowledged (any cause), or every replace acknowledged. -/
def ReachableS (fs : List ProjectFile) (k : Outcome) : Prop :=
  (∃ n st, n < fs.length ∧ k = .failed (fs.take n) st) ∨ k = .wrote fs

/-! ## The command line (U1 + P1 + U8 A3: claim `cliUpgradeArgs`) -/

/-- U1's token state: the module id, `--to`'s version, `--json`, the command-local `--project`. -/
abbrev Toks := Option ModuleId × Option EntryVersion × Bool × Option String

/-- U1's tokens read from `a` to `b`: the module id once (U2's grammar, a token naming no option),
`--to <ver>` once (an entry version), `--json` once, one command-local `--project <dir>`; no
other token. -/
inductive UpgradeTokens : Toks → List String → Toks → Prop
  | done (a : Toks) : UpgradeTokens a [] a
  |
  json (m : Option ModuleId) (t : Option EntryVersion) (p : Option String) (b : Toks)
    (rest : List String) :
    UpgradeTokens (m, t, true, p) rest b → UpgradeTokens (m, t, false, p) ("--json" :: rest) b
  |
  toVer (m : Option ModuleId) (j : Bool) (p : Option String) (b : Toks) (v : String)
    (w : EntryVersion) (rest : List String) :
    EntryVersion.parse v = some w →
      UpgradeTokens (m, some w, j, p) rest b → UpgradeTokens (m, none, j, p) ("--to" :: v :: rest) b
  |
  project (m : Option ModuleId) (t : Option EntryVersion) (j : Bool) (b : Toks) (d : String)
    (rest : List String) :
    UpgradeTokens (m, t, j, some d) rest b →
      UpgradeTokens (m, t, j, none) ("--project" :: d :: rest) b
  |
  operand (t : Option EntryVersion) (j : Bool) (p : Option String) (b : Toks) (s : String)
    (x : ModuleId) (rest : List String) :
    s ≠ "--json" →
      s ≠ "--to" →
      s ≠ "--project" →
      ModuleId.parse s = some x →
      UpgradeTokens (some x, t, j, p) rest b → UpgradeTokens (none, t, j, p) (s :: rest) b

/-- U1 + P1 + A3: a well-formed `upgrade` line — `upgrade` + its tokens from the empty state holding
the module id, or a leading `--project <dir>` + `upgrade` + tokens holding the id + no command-local
`--project`. -/
def UpgradeLine (args : List String) (a : FvdepCore.Workflow.Upgrade.Args) : Prop :=
  (∃ rest,
      args = "upgrade" :: rest ∧
        UpgradeTokens (none, none, false, none) rest (some a.id, a.to, a.json, a.project)) ∨
    ∃ d rest,
      args = "--project" :: d :: "upgrade" :: rest ∧
        UpgradeTokens (none, none, false, none) rest (some a.id, a.to, a.json, none) ∧
        a.project = some d

end FvdepAudit.Workflow.Upgrade.Spec
