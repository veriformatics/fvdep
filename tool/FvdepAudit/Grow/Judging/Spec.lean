import FvdepAudit.Grow.Finish.Spec
import FvdepCore.Grow.Judging

/-! `fvdep-grow admit <n>` (A5) written apart (contract `docs/contracts/U13-growth.md` A2, A4, A5,
A10, B6, F1, F3, G1–G3, I3, R0–R4, S1, S3–S5, S7): S1's root (created when absent); S4's state read
(damaged = `io`; absent = the empty state); S5's settings; the clock (B6); A4's fence at that
reading (`FenceS`: a refusal = its line, no other effect); the admit lock (S3: `busy` | a fault =
its line), released once on every path past it; attempt `n`'s leftover admission directories'
removal issued; R0 = the draft's commit (`tipS`); the base an ancestor of R0 (`descendsS`); G3's
delta (`deltaS`: a refused path = R2's growth stop committed at once); the base's `index.json` (G2's
reads at the base: `Base.indexAt`, data tier, shared); the stored inputs re-hashed (`RehashS`); F3's
three listings (`ListRun`); R3's intake (`DropS`); F1's floor; one admission directory (a plain name
under `admit/`); R0 cloned + checked out (`doneS`: a failure = its line, the directory's removal
issued); the admission's cache (the same on a fault); the admission (A10: `Admit.Bridge.judge` under
`fvdep admit`'s own arguments, shared — `judgeExact`); its stderr lines written at once; the
directory's removal issued; R2 (`Classify.classify`, shared — `classifyExact`); A2's commit (every
read its premise; F1's floor + F3's sweep there) deciding `decideS`; C2's exit for a written state
(`exitAsS`). Shared with the shipped code beside those: the fence at the commit (`fence`:
`fenceDecision`), the observation classifier of a git run (`Base.ended`), the registry document's
integrity (`packageOf`, data), the recorded digest of a stored input (`storedSha`), the record's
bytes (`recordOf`) + the texts (tested presentation). -/

namespace FvdepAudit.Grow.Judging.Spec

open FvdepCore FvdepCore.Grow
open FvdepCore.Ids (Commit)
open FvdepCore.Index (IndexFile)
open FvdepCore.Grow.Classify (Class)
open FvdepCore.Grow.Overview (Dirs)
open FvdepCore.Grow.Judging (noDraftText notDescendText deltaText admitDirText cloneText cacheText
  noInputText changedText inputReadText endLine recordOf storedSha packageOf stopsText)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepAudit.Grow.Rank.Spec (PlainS)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Overview.Spec
  FvdepAudit.Grow.Download.Spec FvdepAudit.Grow.Drop.Spec

/-! ## The readings -/

/-- G1: a growth git call's leading options (hooks off, the repository named: no discovery). -/
def preS (root : String) : List String :=
  ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (root ++ "/repo.git")]

/-- R0 (G2's `rev-parse` reading): exit 0 with one commit line = the commit; exit 1 with nothing
printed = no draft; anything else = the repository could not be read. -/
def tipS (root : String) (n : Nat) (o : Grow.GitObs) : Except String Commit :=
  match Base.ended o with
  | .error why => .error (Base.readText root why)
  | .ok (0, out, _) =>
    match (Base.commitLine out).bind Commit.parse with
    | some c => .ok c
    | none => .error (Base.readText root "git printed no commit")
  | .ok (1, out, err) =>
    if out.isEmpty && err.isEmpty then .error (noDraftText n)
    else .error (Base.readText root (Base.exitText 1 err))
  | .ok (k, _, err) => .error (Base.readText root (Base.exitText k err))

/-- A5: `merge-base --is-ancestor` — exit 0 = the base is an ancestor of the tip; exit 1 with
nothing printed = not (its line); anything else = the repository could not be read. -/
def descendsS (root : String) (n : Nat) (base tip : String) (o : Grow.GitObs) :
    Except String Unit :=
  match Base.ended o with
  | .error why => .error (Base.readText root why)
  | .ok (0, _, _) => .ok ()
  | .ok (1, out, err) =>
    if out.isEmpty && err.isEmpty then .error (notDescendText n tip base)
    else .error (Base.readText root (Base.exitText 1 err))
  | .ok (k, _, err) => .error (Base.readText root (Base.exitText k err))

/-- G3: the delta's run — exit 0 with G3's layout = its first refused path (none = every record
allowed: `Delta.read`, `Delta.first`, claimed by `DeltaClaims`); other bytes, another exit or a run
that did not end by itself = the repository could not be read. -/
def deltaS (root : String) (o : Grow.GitObs) : Except String (Option (List UInt8)) :=
  match Base.ended o with
  | .error why => .error (Base.readText root why)
  | .ok (0, out, _) =>
    match Delta.read out with
    | some rs => .ok (Delta.first rs)
    | none => .error (Base.readText root deltaText)
  | .ok (k, _, err) => .error (Base.readText root (Base.exitText k err))

/-- G2: a clone or checkout that ended by itself with exit 0; else why (git's first stderr line,
else its exit). -/
def doneS (o : Grow.GitObs) : Except String Unit :=
  match Base.ended o with
  | .error why => .error why
  | .ok (0, _, _) => .ok ()
  | .ok (k, _, err) => .error (Base.exitText k err)

/-! ## The commit -/

/-- R2's stop of the class: its kind + its line (none = an end). -/
def stopOfS : Class → Option (StopKind × String)
  | .growth t => some (.growth, t)
  | .infra t => some (.infrastructure, t)
  | .refused _ => none
  | .admitted => none
  | .drafted => none

/-- R1's end of the class with the tip + the admission record (a stop = none). -/
def closingOfS (tip : Commit) (r : Rec) : Class → Option Closing
  | .admitted => some (.admitted tip r)
  | .drafted => some (.drafted tip r)
  | .refused why => some (.refused tip r why)
  | .growth _ => none
  | .infra _ => none

/-- G1 + A5: the refs an end writes — `admitted/<n>` = the tip for `admitted` + `drafted`. -/
def refsOfS (n : Nat) (tip : Commit) : Class → List RefOp
  | .admitted => [.create ("refs/heads/admitted/" ++ toString n) (toString tip)]
  | .drafted => [.create ("refs/heads/admitted/" ++ toString n) (toString tip)]
  | .refused _ => []
  | .growth _ => []
  | .infra _ => []

/-- R4: attempt `n`'s `record/` below the root. -/
def recordS (n : Nat) : List String := ["attempts", toString n, "record"]

/-- A5 at the commit (the re-read state `st`, B6's reading `now`; the admission's stdout lines
`out`, the record `record` + its SHA-256 `rh`, the drop's items, the listings `d`): A4's fence (a
refusal = its line); a stop (`stopOfS`) = its `stops` entry (`stepS`: S7's 65th stop = `holds 64
stops`), the state alone, the admission's lines + A5's line; an end (`closingOfS`: the record
`⟨size, admission.txt, rh⟩`) = R3's comparison (`freshS`), the end with the new files
(`stepS`: the 65th file = `holds 64 files`), the next state's attempt's unnamed entries removed
(`removalsS`), `record/` ensured + `admission.txt` put, the new copies (`copiesS`), the refs
(`refsOfS`), the admission's lines + A5's line. -/
noncomputable def decideS (cfg : Config) (n : Nat) (tip : Commit) (c : Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs) (st : State)
    (now : Nat) : Choice :=
  match fence false st.attempts n now with
  | .error s => .stop [fenceText n s] 2
  | .ok a =>
    match stopOfS c with
    | some (k, t) =>
      match stepS cfg st now (.stop n k t tip) with
      | .error (.fenced _ s) => .stop [fenceText n s] 2
      | .error (.stops _) => .stop [stopsText n] 2
      | .error _ => .stop [internalText "the stop"] 2
      | .ok next => .write next [] [] (out ++ [endLine n a.target c])
    | none =>
      match closingOfS tip ⟨record.size, "admission.txt", rh⟩ c with
      | none => .stop [internalText "the class"] 2
      | some cl =>
        match freshS a.files items with
        | .error l => .stop [l] 2
        | .ok new =>
          match stepS cfg st now (.close n cl (recsS new)) with
          | .error (.fenced _ s) => .stop [fenceText n s] 2
          | .error (.files _) => .stop [Finish.filesText n] 2
          | .error _ => .stop [internalText "the change"] 2
          | .ok next =>
            match next.attempts.find? (·.n == n) with
            | some a' =>
              .write next
                (removalsS a' d ++ [.mkdir (recordS n), .put (recordS n) "admission.txt" record] ++
                  copiesS n new)
                (refsOfS n tip c) (out ++ [endLine n a.target c])
            | none => .stop [internalText "the attempt"] 2

/-- A5 at the commit, as a write: the first attempt numbered `n` (`a`) passing A4 at the commit's
reading `now` (`FenceS`); a stop = its `stops` entry (`stepS`), no file, no ref; an end = the new
files `new` against the recorded ones (`freshS`), the end (`stepS`), the next state's first
attempt numbered `n` (`a'`), its unnamed entries removed, `record/` + `admission.txt`, the new
copies, the refs (`refsOfS`); the lines = the admission's stdout lines + A5's line. -/
def GrowAdmitCommitS (cfg : Config) (n : Nat) (tip : Commit) (c : Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs) (st : State) (now : Nat)
    (next : State) (ops : List Op) (refs : List RefOp) (lines : List String) : Prop :=
  ∃ a,
    FenceS false st.attempts n now (.ok a) ∧
      lines = out ++ [endLine n a.target c] ∧
      ((∃ k t,
          stopOfS c = some (k, t) ∧
            stepS cfg st now (.stop n k t tip) = .ok next ∧ ops = [] ∧ refs = []) ∨
        ∃ cl new a',
          stopOfS c = none ∧
            closingOfS tip ⟨record.size, "admission.txt", rh⟩ c = some cl ∧
            freshS a.files items = .ok new ∧
            stepS cfg st now (.close n cl (recsS new)) = .ok next ∧
            FirstN next.attempts n a' ∧
            ops =
              removalsS a' d ++ [.mkdir (recordS n), .put (recordS n) "admission.txt" record] ++
                copiesS n new ∧
            refs = refsOfS n tip c)

/-- C2: the exit of a class's written state — 0 admitted or drafted, 1 refused or a growth stop,
2 an infrastructure stop. -/
def exitOfS : Class → UInt32
  | .growth _ => 1
  | .infra _ => 2
  | .refused _ => 1
  | .admitted => 0
  | .drafted => 0

/-- C2 after the commit: a written state (no stderr line) exits with the class's code; a refusal
keeps its own. -/
def exitAsS (c : Class) (o : Outcome) : Outcome :=
  if o.err = [] then { o with code := exitOfS c } else o

/-! ## The relations -/

/-- A2's commit over the class `c` (every read its premise; F1's floor + F3's sweep there)
deciding `decideS`, then C2's exit (`exitAsS`). -/
def CommittedS (root : String) (cfg : Config) (n : Nat) (tip : Commit) (c : Class)
    (out : List String) (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs)
    (evs : Evs) (res : Outcome) : Prop :=
  ∃ o,
    CommitOnRun root ⟨some cfg.minFree, true⟩ (fun _ => true)
        (fun rest => rest = [] ∧ o = refusal [internalText "the state's read"])
        (decideS cfg n tip c out record rh items d) evs o ∧
      res = exitAsS c o

/-- The admission directory `dir` removed (whatever it answers), then the outcome `o`. -/
def UnstagedS (dir : String) (evs : Evs) (res o : Outcome) : Prop :=
  ∃ w, evs = [(.grow (.unstage dir), .grow (.written w))] ∧ res = o

/-- C5: the lines `ls` on stderr at once (none = no write), then `P`. -/
def ProgressS (ls : List String) (evs : Evs) (P : Evs → Prop) : Prop :=
  ls = [] ∧ P evs ∨ ls ≠ [] ∧ ∃ rest, evs = (.err (Out ls), .done) :: rest ∧ P rest

/-- A5 past the admission (its result `j`): its stderr lines at once, the directory's removal
issued, R2's class over the base's index + the archive's identity, then `CommittedS` (the record
= the admission's lines, `sha` its digest). -/
def JudgedS (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item) (d : Dirs)
    (dir : String) (j : Admit.Bridge.Judged) (evs : Evs) (res : Outcome) : Prop :=
  ProgressS j.text.2.1 evs fun rest =>
    ∃ w rest2,
      rest = (.grow (.unstage dir), .grow (.written w)) :: rest2 ∧
        CommittedS root cfg n tip (Classify.classify a.target idx hex j) j.text.1
          (recordOf j.text.1 j.text.2.1) (sha (recordOf j.text.1 j.text.2.1)) items d rest2 res

/-- G2 in the admission directory `dir`: R0's clone (no checkout, no hardlinks) into `dir/tree`, its
checkout (detached), then the admission's cache `<root>/cache`, each a failure = its line + the
directory's removal issued; the admission (A10, `--base` = the attempt's base); then `JudgedS`. -/
def ClonedS (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item) (d : Dirs)
    (dir : String) (evs : Evs) (res : Outcome) : Prop :=
  Asked
    (.git (root ++ "/repo.git")
      ["-c", "core.hooksPath=/dev/null", "clone", "--quiet", "--no-checkout", "--no-hardlinks",
        "--", root ++ "/repo.git", dir ++ "/tree"]
      4096 600)
    Grow.Response.git evs fun o rest =>
    match doneS o with
    | .error why => UnstagedS dir rest res (refusal [cloneText why])
    | .ok () =>
      Asked
        (.git (root ++ "/repo.git")
          ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (dir ++ "/tree") ++ "/.git",
            "--work-tree=" ++ (dir ++ "/tree"), "checkout", "--quiet", "--detach", toString tip]
          4096 600)
        Grow.Response.git rest fun o2 rest2 =>
        match doneS o2 with
        | .error why => UnstagedS dir rest2 res (refusal [cloneText why])
        | .ok () =>
          Asked (.admitCache (root ++ "/cache")) Grow.Response.written rest2 fun w rest3 =>
            match w with
            | .error why => UnstagedS dir rest3 res (refusal [cacheText root why])
            | .ok () =>
              ∃ evsJ rest4 j,
                rest3 = evsJ ++ rest4 ∧
                  Plan.Runs
                    (Admit.Bridge.judge sha {} FvdepCore.Judge.verification (dir ++ "/tree")
                      (some (toString a.base)))
                    evsJ (some j) ∧
                  JudgedS sha root cfg n a tip idx hex items d dir j rest4 res

/-- A5 + I3: the stored input `name` (its SHA-256 as `start` recorded it; none = its line) read
once (U5 S1, at most `cap` bytes) — bytes hashing to it → `P`; other bytes, none, another kind =
changed since start; a fault = its line. -/
def InputS (sha : ByteArray → String) (root : String) (n : Nat) (a : Attempt) (name : String)
    (cap : Nat) (evs : Evs) (res : Outcome) (P : ByteArray → Evs → Prop) : Prop :=
  match storedSha a name with
  | none => evs = [] ∧ res = refusal [noInputText n name]
  | some h =>
    ∃ o rest,
      evs =
          (.file (String.intercalate "/" [root, "attempts", toString n, "inputs"]) name cap,
              .file o) ::
            rest ∧
        match o with
        | .bytes b =>
          sha b = h ∧ P b rest ∨ sha b ≠ h ∧ rest = [] ∧ res = refusal [changedText name]
        | .absent => rest = [] ∧ res = refusal [inputReadText root n name .absent]
        | .nonregular k => rest = [] ∧ res = refusal [inputReadText root n name (.nonregular k)]
        | .tooLarge => rest = [] ∧ res = refusal [inputReadText root n name .tooLarge]
        | .fault why => rest = [] ∧ res = refusal [inputReadText root n name (.fault why)]

/-- A5 + I3: `registry.json` (16 MiB) + the package archive (256 MiB, its ecosystem's stored name)
re-read, each its recorded SHA-256; the identity the document publishes for the attempt's version
(`packageOf`, data: `GrowAdmitClaims.growAdmitPackage`; none = the document changed) = the archive's
(else the archive changed) → `P` with that identity. -/
def RehashS (sha sha512 : ByteArray → String) (root : String) (n : Nat) (a : Attempt) (evs : Evs)
    (res : Outcome) (P : String → Evs → Prop) : Prop :=
  InputS sha root n a "registry.json" 16777216 evs res fun r rest =>
    match packageOf a.target r with
    | none => rest = [] ∧ res = refusal [changedText "registry.json"]
    | some (e, want) =>
      InputS sha root n a (Registry.file e) 268435456 rest res fun t rest2 =>
        Registry.identity sha sha512 e t = want ∧ P want rest2 ∨
          Registry.identity sha sha512 e t ≠ want ∧
            rest2 = [] ∧ res = refusal [changedText (Registry.file e)]

/-- A5 past the re-hash: F3's listings of attempt `n`'s directories, R3's intake (`DropS`), F1's
floor, one admission directory (a fault = its line; a name that is not plain = internal), then
`ClonedS`. -/
def PreparedS (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (tip : Commit) (idx : IndexFile) (hex : String) (evs : Evs) (res : Outcome) : Prop :=
  ListRun root ["attempts", toString n, "inputs"] 4096 evs res fun i rest =>
    ListRun root ["attempts", toString n, "record"] 4096 rest res fun r rest2 =>
      ListRun root ["attempts", toString n, "record", "files"] 4096 rest2 res fun f rest3 =>
        DropS sha root n rest3 res fun items rest4 =>
          FloorRun root cfg.minFree rest4 (fun x rest5 => rest5 = [] ∧ res = x) fun rest5 =>
            Asked (.admitDir root n) Grow.Response.staged rest5 fun s rest6 =>
              match s with
              | .error why => rest6 = [] ∧ res = refusal [admitDirText root why]
              | .ok u =>
                PlainS u ∧
                    ClonedS sha root cfg n a tip idx hex items ⟨i, r, f⟩ (root ++ "/admit/" ++ u)
                      rest6 res ∨
                  ¬PlainS u ∧ rest6 = [] ∧ res = refusal [internalText "the admission directory"]

/-- A5 past G3: the base's `index.json` (G2's reads at the attempt's base, its texts labeled
`base`: data, shared), the re-hash (`RehashS`), then `PreparedS`. -/
def CheckedS (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (evs : Evs) (res : Outcome) : Prop :=
  ∃ evsB rest r,
    evs = evsB ++ rest ∧
      Plan.Runs (Base.indexAt root "base" (toString a.base) fun _ i => i) evsB (some r) ∧
      match r with
      | .error o => rest = [] ∧ res = o
      | .ok idx =>
        RehashS sha sha512 root n a rest res fun hex rest2 =>
          PreparedS sha root cfg n a tip idx hex rest2 res

/-- A5 under the admit lock: attempt `n`'s leftover admission directories' removal issued (whatever
it answers); R0 (`tipS`); the base an ancestor of R0 (`descendsS`); G3's delta (`deltaS`: a refused
path = R2's growth stop committed at once — no record, no file, no ref); then `CheckedS`. -/
def HeldS (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (evs : Evs) (res : Outcome) : Prop :=
  ∃ w rest,
    evs = (.grow (.reclaim root n), .grow (.written w)) :: rest ∧
      Asked
        (.git (root ++ "/repo.git")
          (preS root ++
            ["rev-parse", "--verify", "--quiet", "--end-of-options",
              "refs/heads/attempt/" ++ toString n ++ "^{commit}"])
          64 60)
        Grow.Response.git rest fun o rest2 =>
        match tipS root n o with
        | .error l => rest2 = [] ∧ res = refusal [l]
        | .ok tip =>
          Asked
            (.git (root ++ "/repo.git")
              (preS root ++ ["merge-base", "--is-ancestor", toString a.base, toString tip]) 4096 60)
            Grow.Response.git rest2 fun o2 rest3 =>
            match descendsS root n (toString a.base) (toString tip) o2 with
            | .error l => rest3 = [] ∧ res = refusal [l]
            | .ok () =>
              Asked
                (.git (root ++ "/repo.git")
                  (preS root ++
                    ["diff-tree", "-r", "-z", "--no-renames", "--ignore-submodules=none", "--raw",
                      toString a.base, toString tip])
                  16777216 60)
                Grow.Response.git rest3 fun o3 rest4 =>
                match deltaS root o3 with
                | .error l => rest4 = [] ∧ res = refusal [l]
                | .ok (some p) =>
                  CommittedS root cfg n tip (.growth (Classify.stopText (Delta.text p))) []
                    ByteArray.empty "" [] ⟨.absent, .absent, .absent⟩ rest4 res
                | .ok none => CheckedS sha sha512 root cfg n a tip rest4 res

/-- S3: attempt `n`'s admit lock below the root. -/
def admitLockS (root : String) (n : Nat) : String :=
  String.intercalate "/" [root, "attempts", toString n, ".admit.lock"]

/-- S3 + A5: the admit lock — held elsewhere = `busy`, a fault = its line (nothing to release);
held = `HeldS`, then the lock's release (whatever it answers), the outcome kept. -/
def LockedS (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (a : Attempt)
    (evs : Evs) (res : Outcome) : Prop :=
  Asked (.lock (admitLockS root n)) Grow.Response.lock evs fun l rest =>
    match l with
    | .busy => rest = [] ∧ res = refusal [busyText (admitLockS root n)]
    | .fault why => rest = [] ∧ res = refusal [lockText (admitLockS root n) why]
    | .held =>
      ∃ evsH u,
        rest = evsH ++ [(.grow (.unlock (admitLockS root n)), .grow (.written u))] ∧
          HeldS sha sha512 root cfg n a evsH res

/-- The preflight over the state `st`: S5's settings (a refusal ends the run), the clock (B6:
`clockStop`), A4's fence at its reading (`FenceS`: a refusal = its line, no other effect), then
`LockedS`. -/
def FromS (sha sha512 : ByteArray → String) (root : String) (n : Nat) (st : State) (evs : Evs)
    (res : Outcome) : Prop :=
  ConfigRun root evs (fun x rest => rest = [] ∧ res = x) fun cfg rest =>
    Asked .now Grow.Response.now rest fun now rest2 =>
      match clockStop st now with
      | some l => rest2 = [] ∧ res = refusal [l]
      | none =>
        ∃ r,
          FenceS false st.attempts n now r ∧
            match r with
            | .error s => rest2 = [] ∧ res = refusal [fenceText n s]
            | .ok a => LockedS sha sha512 root cfg n a rest2 res

/-- Over the root: `state.json` read once (S4: damaged = `io`; absent = the empty state), then
`FromS`. -/
def RunS (sha sha512 : ByteArray → String) (root : String) (n : Nat) (evs : Evs) (res : Outcome) :
    Prop :=
  ∃ o rest,
    evs = (.file root "state.json" stateCap, .file o) :: rest ∧
      match readState o with
      | .damaged why => rest = [] ∧ res = refusal [damagedText root why]
      | .absent => FromS sha sha512 root n State.empty rest res
      | .valid st => FromS sha sha512 root n st rest res

/-- A complete run of `admit <n>`: S1's root (created when absent), `RunS`, then the writes. -/
def GrowAdmitRun (sha sha512 : ByteArray → String) (n : Nat) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun true evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o, evs₂ = evs₃ ++ evs₄ ∧ RunS sha sha512 root n evs₃ o ∧ Emitted o evs₄ code
      | .absent _ => Emitted (refusal [internalText "the root"]) evs₂ code
      | .stop o => Emitted o evs₂ code

/-! ## The effects -/

/-- G1 + A5 + G2 + G3: a git call of `admit <n>` under G1's options (60 s each): R0's `rev-parse`
of `attempt/<n>` (64 bytes of output), the ancestry check (4,096), the delta (16 MiB), G2's
listing + blob reads (`GitReadS`'s two at any commit), or a clone of the repository into an
admission directory `<root>/admit/<u>/tree` + its checkout (a plain `u`; hooks off; 4,096 bytes,
600 s each). -/
def GitAdmitS (n : Nat) (e : FvdepCore.Eff) : Prop :=
  (∃ (root : String) (sub : List String) (cap : Nat),
      e = .grow (.git (root ++ "/repo.git") (preS root ++ sub) cap 60) ∧
        (sub =
              ["rev-parse", "--verify", "--quiet", "--end-of-options",
                "refs/heads/attempt/" ++ toString n ++ "^{commit}"] ∧
            cap = 64 ∨
          (∃ b t, sub = ["merge-base", "--is-ancestor", b, t]) ∧ cap = 4096 ∨
          (∃ b t,
              sub =
                ["diff-tree", "-r", "-z", "--no-renames", "--ignore-submodules=none", "--raw", b,
                  t]) ∧
            cap = 16777216 ∨
          (∃ c, sub = ["ls-tree", "-l", "-z", c, "--", "index.json"]) ∧ cap = 4096 ∨
          (∃ o, sub = ["cat-file", "blob", o]) ∧ cap ≤ 1048576)) ∨
    ∃ (root u : String),
      PlainS u ∧
        (e =
            .grow
              (.git (root ++ "/repo.git")
                ["-c", "core.hooksPath=/dev/null", "clone", "--quiet", "--no-checkout",
                  "--no-hardlinks", "--", root ++ "/repo.git", root ++ "/admit/" ++ u ++ "/tree"]
                4096 600) ∨
          ∃ tip,
            e =
              .grow
                (.git (root ++ "/repo.git")
                  ["-c", "core.hooksPath=/dev/null",
                    "--git-dir=" ++ (root ++ "/admit/" ++ u ++ "/tree") ++ "/.git",
                    "--work-tree=" ++ (root ++ "/admit/" ++ u ++ "/tree"), "checkout", "--quiet",
                    "--detach", tip]
                  4096 600))

/-- G1's refs phase at attempt `n`'s judged ref `refs/heads/admitted/<n>` under G1's options (60 s
each): its listing (16 MiB of output), a deletion at any listed value + its creation at any commit
with the expected old value none (4,096 bytes each). -/
def RefAdmitS (n : Nat) (e : FvdepCore.Eff) : Prop :=
  ∃ (root : String) (sub : List String) (cap : Nat),
    e = .grow (.git (root ++ "/repo.git") (preS root ++ sub) cap 60) ∧
      (sub =
            ["for-each-ref", "--format=%(objectname) %(refname)", "--end-of-options",
              "refs/heads/admitted/" ++ toString n] ∧
          cap = 16777216 ∨
        (∃ o,
            sub =
              ["update-ref", "--no-deref", "-d", "--end-of-options",
                "refs/heads/admitted/" ++ toString n, o]) ∧
          cap = 4096 ∨
        (∃ oid,
            sub =
              ["update-ref", "--no-deref", "--end-of-options", "refs/heads/admitted/" ++ toString n,
                oid, String.ofList (List.replicate 40 '0')]) ∧
          cap = 4096)

/-- The effects an `admit <n>` run may issue: the setting, the root's `lstat` + `mkdir`,
`state.json`'s + the settings' reads under a root, the clock, attempt `n`'s admit lock + its
release, its leftover admission directories' removal, its git calls (`GitAdmitS`), a read of
`registry.json` (16 MiB) or a package archive (256 MiB) in its `inputs/`, its four listings (4,096
entries each), a read of one file in its `drop/` (64 MiB), `statvfs`, one admission directory for
attempt `n` + its removal (a plain name under `<root>/admit/`), the admission's cache
`<root>/cache`, an admission effect (A10: `fvdep admit`'s own), the state lock + its release,
`state.json`'s replace, F3's sweep, a removal of one name in attempt `n`'s `inputs/`, `record/` or
`record/files/`, its `record/` ensured + `admission.txt` put there, its `record/files/` ensured + a
copy put there, G1's refs phase at `refs/heads/admitted/<n>` (`RefAdmitS`), an output. -/
def GrowAdmitAllowed (n : Nat) (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .grow (.mkroot r)) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    (∃ r, e = .file r "config.toml" configCap) ∨
    e = .grow .now ∨
    (∃ r, e = .grow (.lock (admitLockS r n))) ∨
    (∃ r, e = .grow (.unlock (admitLockS r n))) ∨
    (∃ r, e = .grow (.reclaim r n)) ∨
    GitAdmitS n e ∨
    (∃ r,
      e =
        .file (String.intercalate "/" [r, "attempts", toString n, "inputs"]) "registry.json"
          16777216) ∨
    (∃ r x,
      e = .file (String.intercalate "/" [r, "attempts", toString n, "inputs"]) x 268435456 ∧
        (x = "package.tgz" ∨ x = "package.crate" ∨ x = "package.whl")) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "inputs"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "record"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "record", "files"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "drop"] 4096)) ∨
    (∃ r x, e = .file (String.intercalate "/" [r, "attempts", toString n, "drop"]) x 67108864) ∨
    (∃ r, e = .grow (.free r)) ∨
    (∃ r, e = .grow (.admitDir r n)) ∨
    (∃ r u, e = .grow (.unstage (r ++ "/admit/" ++ u)) ∧ PlainS u) ∨
    (∃ r, e = .grow (.admitCache (r ++ "/cache"))) ∨
    (∃ a, e = .admit a) ∨
    (∃ r, e = .grow (.lock (lockPath r))) ∨
    (∃ r, e = .grow (.unlock (lockPath r))) ∨
    (∃ r b, e = .grow (.putState r b)) ∨
    (∃ r, e = .grow (.sweep r)) ∨
    (∃ r rel, e = .grow (.remove r rel) ∧ StrayPathS n rel) ∨
    (∃ r, e = .grow (.mkdir r (recordS n))) ∨
    (∃ r b, e = .grow (.put r (recordS n) "admission.txt" b)) ∨
    (∃ r, e = .grow (.mkdir r ["attempts", toString n, "record", "files"])) ∨
    (∃ (r x : String) (b : ByteArray),
      e = .grow (.put r ["attempts", toString n, "record", "files"] x b)) ∨
    RefAdmitS n e ∨ (∃ s, e = .out s) ∨ ∃ s, e = .err s

end FvdepAudit.Grow.Judging.Spec
