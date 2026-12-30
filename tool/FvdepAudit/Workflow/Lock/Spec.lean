import FvdepAudit.Workflow.Check.Spec
import FvdepCore.Workflow.Lock

/-! `fvdep lock [--json]` written apart (contract `docs/contracts/U8-workflow.md` K1, K2, W1, J): a
complete run as a relation over the observation answers — Q1's project, K1's guard (its refusal a
stop before any project file is read), C2 from the project directory over every manifest module
(`ManifestRun`, `LoopRun`: `check`'s; every manifest module: no id requested), the clock once (an
answer outside D2's UTC = `ClockStopped`: the loop's exit-2 causes, then `clockStopS`), the commit
step (`CommitRun`: P9's decision, the receipts, the lock within schema 1 + 1 MiB, one `replace` —
before every result write; Q6's Lake-pin warning precedes it on stderr), then the writes
(`Finished`). Shared with the shipped code: `check`'s plan pieces + their claims, U2's
`meets`, `retraction`, `normalize`, `wellFormed`, U3's `encodeLock`, the texts `texts` + the
envelope `envelope` (their layouts: `lockResults`), `jsonLine`, a failed commit's line
(`commitLine` over `fileName`: tested presentation). -/

namespace FvdepAudit.Workflow.Lock.Spec

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepAudit.Workflow.Check.Spec
open FvdepCore.Workflow.Lock (Commit texts)
open FvdepCore.Project (selectProject)
open FvdepAudit.Index.Command.Spec (Out)

/-- Interface §2's line while another fvdep command holds the writer lock. -/
def busyS : String :=
  "Another fvdep command is writing this project. Wait for it to finish, then run the command " ++
    "again."

/-- The writer lock's file in `dir`. -/
def guardFileS (dir : String) : String := s!"{dir}/.fvdep-writer.lock"

/-- K1: the guard's stop (`none` = held) — another writer = `busy` + §2's line; a node at the lock
file that is no regular file, a fault = `io` naming it. -/
def guardStopS (dir : String) : GuardObs → Option Stop
  | .held => none
  | .busy => some (plainS .busy busyS)
  | .nonregular k => some (infraS .io (irregularS (guardFileS dir) (k == .link)))
  | .fault r => some (infraS .io s!"{guardFileS dir}: {r}")

/-- A stop's writes under `lock`: its line on stderr; `--json` (J1): then its envelope, the last
write. -/
def Stopped (json : Bool) (st : Stop) (evs : Evs) : Prop :=
  if json then
    evs =
      [(.err (Out [st.line]), .done),
        (.outBytes (jsonLine (FvdepCore.Workflow.Lock.stopEnvelope st)), .done)]
  else evs = [(.err (Out [st.line]), .done)]

/-- O2 + J2 under `lock`: the clock's refusal after the loop — the loop's exit-2 causes `errs`
(manifest order), then the clock's (`clockStopS`): their lines on stderr, exit 2, no replace;
`--json` (J1): then the stop envelope of the earliest cause, the last write. -/
def ClockStopped (json : Bool) (errs : List Stop) (evs : Evs) : Prop :=
  if json then
    evs =
      [(.err (Out ((errs ++ [clockStopS]).map (·.line))), .done),
        (.outBytes (jsonLine (FvdepCore.Workflow.Lock.stopEnvelope (errs.headD clockStopS))),
          .done)]
  else evs = [(.err (Out ((errs ++ [clockStopS]).map (·.line))), .done)]

/-- K1 + K2: the commit step written apart — every fresh result meets the saved policy (U2 P1;
else nothing is written: `refused`) → each module's receipt (U2 P3), the lock = the pin + the
receipts, ids ascending, within schema 1 + 1 MiB (else a stop, nothing written) → exactly one
`replace` of `fvdep.lock` with its canonical bytes: acknowledged = `wrote`, failed = `commit_io`
+ §2's line. -/
def CommitRun (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) (evs : Evs)
    (k : Commit) : Prop :=
  let rs :=
    outs.map fun x => (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)
  if (rs.all fun x => meets c.mf.policy x.1 x.2) = true then
    match outs.mapM fun x => freshS c t x.2 with
    | none =>
      evs = [] ∧
        k = .failed (plainS .internal "internal: a module that meets the policy has no receipt")
    | some recs =>
      let lk : FvdepCore.Status.Lock := (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize
      if lk.wellFormed = false then
        evs = [] ∧ k = .failed (plainS .internal "internal: the lock does not fit schema 1")
      else
        if lockBytes < (FvdepCore.Doc.encodeLock lk).size then
          evs = [] ∧ k = .failed (infraS .schema "fvdep.lock would pass 1 MiB")
        else
          ∃ r,
            evs = [(.replace .lock (FvdepCore.Doc.encodeLock lk), .replace r)] ∧
              k =
                match r with
                | .ok () => .wrote lk.entries.length
                | .error e =>
                  .failed
                    ⟨.commitIo, s!"{fileName .lock}: {e}",
                      FvdepCore.Workflow.Lock.commitLine .lock e⟩
  else evs = [] ∧ k = .refused

/-- K1 + K2's writes after the commit step: text — stdout, then stderr when it holds a line, the
exit; `--json` (J1) — that stderr, then the envelope (the last write), exit = the envelope's. -/
def Finished (json : Bool) (r : Report) (k : Commit) (evs : Evs) (code : UInt32) : Prop :=
  let errs := if (texts r k).2.1 = [] then [] else [(.err (Out (texts r k).2.1), .done)]
  if json then
    evs = errs ++ [(.outBytes (jsonLine (FvdepCore.Workflow.Lock.envelope r k)), .done)] ∧
      code = (FvdepCore.Workflow.Lock.envelope r k).exit.code
  else evs = (.out (Out (texts r k).1), .done) :: errs ∧ code = (texts r k).2.2

/-- K1 → K2: a complete run of `fvdep lock`. -/
def LockRun (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args) (evs : Evs)
    (code : UInt32) : Prop :=
  ∃ seen rest,
    evs = (.project a.project, .project seen) :: rest ∧
      match projectS (selectProject seen) with
      | .error st => Stopped a.json st rest ∧ code = 2
      | .ok dir =>
        Asked (.guard dir) Workflow.Response.guard rest fun g rest2 =>
          match guardStopS dir g with
          | some st => Stopped a.json st rest2 ∧ code = 2
          | none =>
            ∃ evs₁ evs₂ r,
              rest2 = evs₁ ++ evs₂ ∧
                (∃ o rest3,
                  evs₁ =
                      (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest3 ∧
                    ManifestRun lim
                      { ids := []
                        json := a.json
                        project := a.project } dir o rest3 r) ∧
                match r with
                | .error st => Stopped a.json st evs₂ ∧ code = 2
                | .ok c =>
                  ∃ evs₃ evs₄ outs,
                    evs₂ = evs₃ ++ evs₄ ∧
                      LoopRun h lim c 0 c.entries evs₃ outs ∧
                      Asked .clock Workflow.Response.clock evs₄ fun t rest4 =>
                        ¬FvdepAudit.Doc.Spec.UtcText t ∧
                            ClockStopped a.json (outs.filterMap fun x => errS x.1 x.2) rest4 ∧
                            code = 2 ∨
                          FvdepAudit.Doc.Spec.UtcText t ∧
                            ∃ evs₅ evs₆ k,
                              rest4 = evs₅ ++ evs₆ ∧
                                CommitRun c t outs evs₅ k ∧
                                Finished a.json (reportS { c with lock := none } t outs) k evs₆ code

/-! ## The writes' layouts (claim `lockResults`) -/

/-- Interface §3's last line of a `lock` that wrote. -/
def wroteS (n : Nat) : String := s!"Wrote fvdep.lock ({n} modules)"

/-- K1 + K2's text after the commit step, apart: P9 refused = `check`'s text over the report; a
commit = its blocks + §3's `Wrote` line; a stop inside the step = the blocks, the causes + the
stop's line, exit 2. The blocks + causes = `present` (`check`'s renderer: tested presentation). -/
def textsS (r : Report) : Commit → List String × List String × UInt32
  | .refused => present r
  | .wrote n => ((present r).1 ++ [wroteS n], (present r).2.1, (present r).2.2)
  | .failed st => ((present r).1, (present r).2.1 ++ [st.line], 2)

/-- J2 under `lock`, apart: `check`'s layout over the report (each module's `lock` null: the report
takes no lock) under the command `lock`; `wrote` = `fvdep.lock` after an acknowledged replace
alone; a stop inside the commit step = exit 2 + its code + detail as `error`, the report's own
first exit-2 cause standing before it were there one. -/
def envelopeLS (r : Report) (k : Commit) : FvdepCore.Doc.Envelope :=
  { command := .lock
    exit :=
      match k with
      | .failed _ => .failure
      | _ => r.exit
    error :=
      match r.errs, k with
      | s :: _, _ => some ⟨s.code, s.detail⟩
      | [], .failed st => some ⟨st.code, st.detail⟩
      | [], _ => none
    result :=
      [("library", .null), ("modules", .arr (r.modules.map moduleS)),
        ("wrote",
          .arr
            (match k with
            | .wrote _ => [.str "fvdep.lock"]
            | _ => []))]
    status := headStateS r.head
    trusted :=
      if r.proven then
        (FvdepCore.Trust.residues.map (·.1)).filter fun x =>
          x != "lock-receipts" && x != "oracle-driver" && x != "adapter-step" && x != "c-shim" &&
            x != "c-build" &&
            x != "bindings" &&
            x != "growth-io" &&
            x != "http" &&
            x != "verdict-store" &&
            x != "wasm-build" &&
            x != "wasm-runtime" &&
            x != "wasm-loader"
      else [] }

/-- J1 under `lock`: a stop's envelope, apart — exit 2, the stop's code + detail, the default
`result`, no status snapshot, no trusted base. -/
def stopEnvelopeLS (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .lock
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := emptyResultS
    status := ⟨none, none, none⟩
    trusted := [] }

/-! ## The trace claims' vocabulary (K1, K2) -/

/-- An effect `fvdep lock` may issue: `check`'s (`Allowed`), the writer lock's guard, a `replace`
of `fvdep.lock`. -/
def LockAllowed (e : FvdepCore.Eff) : Prop :=
  Allowed e ∨ (∃ d, e = .workflow (.guard d)) ∨ ∃ b, e = .replace .lock b

/-- K1's write, located: the events before it = Q1's project, the guard held, C2's chain from the
project directory to a context `c` (every manifest module), every entry (`outs`), the clock `t` (a
D2 UTC time); every fresh result meets
the saved policy (U2 P1); the effect = a `replace` of `fvdep.lock` with the canonical bytes of the
lock made of the pin + each module's fresh receipt (U2 P3), ids ascending, within schema 1 +
1 MiB. -/
def Decided (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args) (pre : Evs)
    (e : FvdepCore.Eff) : Prop :=
  ∃ seen dir evs₁ c evs₃ outs t recs,
    pre =
        (.project a.project, .project seen) ::
          (.workflow (.guard dir), .workflow (.guard .held)) ::
          (evs₁ ++ evs₃ ++ [(.workflow .clock, .workflow (.clock t))]) ∧
      projectS (selectProject seen) = .ok dir ∧
      (∃ o rest,
        evs₁ = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest ∧
          ManifestRun lim
            { ids := []
              json := a.json
              project := a.project } dir o rest (.ok c)) ∧
      LoopRun h lim c 0 c.entries evs₃ outs ∧
      FvdepAudit.Doc.Spec.UtcText t ∧
      ((outs.map fun x =>
              (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)).all
          fun x => meets c.mf.policy x.1 x.2) =
        true ∧
      (outs.mapM fun x => freshS c t x.2) = some recs ∧
      ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = true ∧
      (FvdepCore.Doc.encodeLock (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).size ≤
        lockBytes ∧
      e =
        .replace .lock
          (FvdepCore.Doc.encodeLock (⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize)

/-! ## K1's command line (claim `cliLockArgs`) -/

/-- K1 + A3: `lock`'s tokens read from `a` to `b` — `--json` sets the flag once, one command-local
`--project <dir>`; no other token. -/
inductive LockTokens :
    FvdepCore.Workflow.Lock.Args → List String → FvdepCore.Workflow.Lock.Args → Prop
  | done (a : FvdepCore.Workflow.Lock.Args) : LockTokens a [] a
  |
  json (a b : FvdepCore.Workflow.Lock.Args) (rest : List String) :
    a.json = false → LockTokens { a with json := true } rest b → LockTokens a ("--json" :: rest) b
  |
  project (a b : FvdepCore.Workflow.Lock.Args) (d : String) (rest : List String) :
    a.project = none →
      LockTokens { a with project := some d } rest b → LockTokens a ("--project" :: d :: rest) b

/-- K1 + A3: a well-formed `lock` line — `lock` + its tokens from the empty request (no `--json`,
no `--project`), or a leading
`--project <dir>` + `lock` + tokens holding no command-local `--project`. -/
def LockLine (args : List String) (a : FvdepCore.Workflow.Lock.Args) : Prop :=
  (∃ rest, args = "lock" :: rest ∧ LockTokens ⟨false, none⟩ rest a) ∨
    ∃ d rest b,
      args = "--project" :: d :: "lock" :: rest ∧
        LockTokens ⟨false, none⟩ rest b ∧ b.project = none ∧ a = { b with project := some d }

end FvdepAudit.Workflow.Lock.Spec
