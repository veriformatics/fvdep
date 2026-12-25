import FvdepCore.Cli
import FvdepDev.Judge
import FvdepIO.Run

/-! U7 Part B's dev seams over `fvdep admit`'s shipped plan + interpreter:
- `fvdep-dev admit <dir> --candidate` (B·G's B5 oracle): the global stage (B10 → B5), then the
  candidate index B5 built (canonical J), never an entry's proofs; a global stop = `fvdep admit`'s
  own lines + exit code.
- `fvdep-dev admit <dir> --measure <file> [--base <rev>]` (B·Q2): `fvdep admit`'s plan — the global
  stage, then the entries (`plan`'s own bind) — its writes + exit code unchanged; `<file>` = one
  tab-separated record per observation: each admission effect's wall (`effect`), each kernel's wall
  + status + peak (`kernel`, through `FvdepIO.Admit.kernelsWith`), the observation's request +
  answer sizes (`size`); then, recomputed by the plan's own pure functions over the recorded exports
  + the global context: each export's size, each statement's S + G work, whether its kernels ran,
  the opaques G3 reached + X10's bound (`work`), each decode walk's expanded size (`walk`: B5's
  countdowns from a budget no launch walk reaches); last this process's peak (`peak`) + the run's
  wall (`total`).
- `fvdep-dev admit <dir> [--base <rev>] --limit <name>=<n>…`: `fvdep admit`'s plan under T's
  admission limits overridden (stage `admit`'s `request-cap` case: B4a's cap at a small value). -/

namespace FvdepDev.Admit

open Lean FvdepCore FvdepCore.Admit FvdepCore.Judge FvdepCore.Export FvdepCore.Index
open FvdepCore.Index.Registry FvdepCore.Index.Statuses

def usage : String :=
  "usage: fvdep-dev admit <dir> --candidate\n" ++
    "       fvdep-dev admit <dir> --measure <file> [--base <rev>]\n" ++
    "       fvdep-dev admit <dir> [--base <rev>] --limit <name>=<n> [--limit <name>=<n>]…\n" ++
    "         (names: decodeNodes, observeSeconds, requestBytes)\n"

/-- The global stage, then its candidate index on stdout (exit 0), else its stop's writes. -/
def candidatePlan (dir : String) : Plan UInt32 :=
  (Admit.Plan.global Cli.sha {} dir none).bind fun
    | .error g => Admit.Plan.gstop g
    | .ok c =>
      match (FvdepCore.Index.encodeIndex c.index).toOption.bind String.fromUTF8? with
      | some s => .step (.out (if s.endsWith "\n" then s else s ++ "\n")) fun _ => .pure 0
      | none => .step (.err "fvdep-dev: the candidate index does not encode\n") fun _ => .pure 2

/-! ## B·Q2's measurement -/

/-- The measuring interpreter's record: its lines so far + each export (its imports, its bytes). -/
structure Rec where
  lines : Array String := #[]
  exports : Array (List String × ByteArray) := #[]

def tsv (xs : List String) : String := "\t".intercalate xs

def effName : Admit.Eff → String
  | .dest _ => "dest"
  | .base .. => "base"
  | .tools => "tools"
  | .capture _ => "capture"
  | .barrier .. => "barrier"
  | .fill _ => "fill"
  | .roots .. => "roots"
  | .leanexport .. => "leanexport"
  | .observe .. => "observe"
  | .compile .. => "compile"
  | .kernels .. => "kernels"

def resultWord : KResult → String
  | .status .accept => "accept"
  | .status .reject => "reject"
  | .status .crash => "crash"
  | .status (.timeout s) => s!"timeout {s}"
  | .status (.decline _) => "decline"
  | .infra .. => "infra"

/-- `FvdepIO.runPlan` with each admission effect timed + recorded, each export's bytes kept, the
kernels through `kernelsWith` (each kernel's own wall + status). -/
def measured {α : Type} (st : IO.Ref FvdepIO.Index.State) (os : IO.Ref FvdepIO.Oracle.State)
    (as : IO.Ref FvdepIO.Admit.State) (ws : IO.Ref FvdepIO.Workflow.State) (log : IO.Ref Rec) :
    Plan α → IO α
  | .pure a => pure a
  | .step e k => do
    let t0 ← IO.monoMsNow
    let r ←
      match e with
      | .admit (.kernels e2 d) =>
        let seen (ks : List FvdepIO.Judge.KernelOut) : IO Unit :=
          log.modify fun m =>
            { m with
              lines :=
                m.lines ++
                  (ks.map fun x =>
                      tsv
                        ["kernel", d, Evidence.kernelName x.kernel, toString x.ms,
                          resultWord x.result, toString x.peakKiB]).toArray }
        pure (.admit (← FvdepIO.Admit.kernelsWith seen as e2 d))
      | _ =>
        FvdepIO.perform st os as ws e
    let ms := (← IO.monoMsNow) - t0
    if let .admit a := e then
      log.modify fun m => { m with lines := m.lines.push (tsv ["effect", effName a, toString ms]) }
      match a, r with
      | .leanexport _ imps _, .admit (.leanexport (.ok (.ok b))) =>
        log.modify fun m => { m with exports := m.exports.push (imps, b) }
      | .observe _ _ q _, .admit (.observe (.ok b)) =>
        log.modify fun m =>
            { m with
              lines :=
                m.lines ++
                  #[tsv ["size", "request", "library", toString q.size],
                    tsv ["size", "answers", "library", toString b.size]] }
      | _, _ =>
        pure ()
    measured st os as ws log (k r)

/-- A budget no launch walk reaches: a countdown from it = the walk's expanded size. -/
def big : Nat := 1000000000000

/-- A countdown's record: the walk's expanded size (`over` past `big`). -/
def walkLine (who what : String) (rest : Option Nat) : String :=
  tsv
    ["walk", who, what,
      match rest with
      | some r => toString (big - r)
      | none => "over"]

/-- B5's registry walks over `F` (`tag`: e1a's provisional facts or Facts₁; the preview list when
its module is present). -/
def registryWalks (tag : String) (F : Facts) : List String :=
  (registryLists F).filterMap fun x =>
    (defValue? F x.1).map fun v => walkLine "library" s!"{tag} {x.1}" (withinF F x.2 big v [] [x.1])

/-- B5's declaration walks (`largeDecl`'s: each library declaration's type + value), the largest
over every kind (`largeDecl` walks each value it holds) + over the definitions alone (C3's walks
read definition values): its size, its declaration + how many were walked. -/
def declWalks (F : Facts) : List String :=
  let ds := F.decls.filter fun d => d.module.getRoot == `Fvdep || d.module.getRoot == `FvdepPreview
  let size (e : Expr) : Nat := big - (withinTree big e).getD 0
  let best (xs : List Registry.Decl) : Name × Nat :=
    xs.foldl
      (fun (acc : Name × Nat) d =>
        let n := max (size d.type) ((d.value.map size).getD 0)
        if acc.2 < n then (d.name, n) else acc)
      (.anonymous, 0)
  let defs := ds.filter (·.kind == .defn)
  let (a, b) := (best ds, best defs)
  [tsv ["walk", "library", "declaration", toString a.2, s!"{a.1} of {ds.length}"],
    tsv ["walk", "library", "definition", toString b.2, s!"{b.1} of {defs.length}"]]

def isOpaque (w : View) (n : Name) : Bool :=
  match w.byName[n]? with
  | some (.opaque ..) => true
  | _ => false

def stmtWord : Stmt → String
  | .prop o => s!"prop {o}"
  | .compat t _ => s!"compat {t}"

/-- The opaques G3's closure reaches for `r`, in reach order (S passed; else none). -/
def reached (w1 w2 : View) (r : Request) : List Name :=
  match statement w1 w2 r verification.work {} with
  | (.matched, fuel, memo) =>
    (graphWalk w1 w2 (fuel + 1) (walkStart r fuel memo)).2.order.reverse.filter (isOpaque w1)
  | _ => []

/-- One target's records from its two exports (P_E, e2_E): their sizes, P_E's decode walk, each
mapped statement's work as the plan computed it (`preOf` over the same views + request); a preview's
unmapped claim = an `open` line of its own (deliberately open: no theorem, never measured). -/
def entryLines (c : Admit.Plan.Ctx) (e : Registry.Entry) (s : String) (P : Name) (preview : Bool)
    (ss : List Stmt) (pE e2 : ByteArray) : List String :=
  let d2 := Cli.sha e2
  let sizes :=
    [tsv ["size", "P_E", s, toString pE.size], tsv ["size", "e2", s, toString e2.size, d2]]
  match readTables Lean.githash Lean.versionString pE with
  | .error _ => sizes ++ [tsv ["skip", s, "P_E unreadable"]]
  | .ok tp =>
    let F := proofFacts tp
    let walk :=
      ((defValue? F P).map fun v => walkLine s "proofs" (withinF F rootModule big v [] [P])).toList
    let mapped : Option (List (Stmt × Option Name)) :=
      if preview then
        match
          previewMapping big F P
            (ss.filterMap fun st =>
              match st with
              | .prop o => some o
              | .compat .. => none) with
        | .error _ => none
        | .ok (_, ts) => some (ss.zip ts)
      else
        match mapping big F P ss with
        | .error _ => none
        | .ok (_, ts) => some (ss.zip (ts.map some))
    match mapped with
    | none => sizes ++ walk ++ [tsv ["skip", s, "the map refused"]]
    | some ys =>
      let w2 := (readTables Lean.githash Lean.versionString e2).map viewOf
      sizes ++ walk ++
        ys.map fun y =>
          match y.2 with
          | none => tsv ["open", s, stmtWord y.1]
          | some t =>
            let r := requestOf e.spec t y.1
            let pre := preOf verification c.d1 d2 c.w1 w2 r
            let ops :=
              match w2 with
              | .ok w => reached c.w1 w r
              | .error _ => []
            let bound :=
              match w2 with
              | .ok w => toString (FvdepDev.Work.runWork c.w1 w r)
              | .error _ => "0"
            tsv
              ["work", s, stmtWord y.1, toString pre.used, toString pre.kernels,
                ",".intercalate (ops.map toString), bound]

/-- A target's job as the plan builds it (`Admit.Plan.entry`, `publishedEntry`, `previewEntry`):
the entry (a profile's carrier), its subject, its export key, its proof registry, whether a
preview, its statements. -/
def targetJob (c : Admit.Plan.Ctx) :
    Admit.Plan.Target → Registry.Entry × String × String × Name × Bool × List Stmt
  | .op e =>
    (e, FvdepCore.Index.Rules.subject e.id e.version, dotted (reroot e.module), proofsName e.module,
      false, statementsOf c.lists e)
  | .pub pe =>
    (carrier Cli.sha false pe, FvdepCore.Index.Rules.subject pe.id pe.version,
      dotted (reroot pe.module), profileProofsName false pe.module, false,
      (FvdepCore.Admit.claimsOf pe).map .prop)
  | .pre pe =>
    (carrier Cli.sha true pe, FvdepCore.Index.Rules.subject pe.id pe.version,
      dotted (previewRoot pe.module), profileProofsName true pe.module, true,
      (FvdepCore.Admit.claimsOf pe).map .prop)

/-- After the run: e1a + e1's sizes, B5's walks (e1a's provisional facts, Facts₁), then each target
(operations, published profiles, previews: `Admit.Plan.targets`) whose two exports were made. -/
def summary (c : Admit.Plan.Ctx) (xs : List (List String × ByteArray)) : List String :=
  let glob :=
    match (xs.filter (·.1 == Admit.Plan.libRoots)).map (·.2) with
    | a :: e1 :: _ =>
      [tsv ["size", "e1a", "library", toString a.size],
          tsv ["size", "e1", "library", toString e1.size]] ++
        match readTables Lean.githash Lean.versionString a with
        | .ok ta => registryWalks "provisional" (provisionalFacts ta c.facts.modules)
        | .error _ => [tsv ["skip", "library", "e1a unreadable"]]
    | _ => [tsv ["skip", "library", "no e1a + e1"]]
  glob ++ registryWalks "authoritative" c.facts ++ declWalks c.facts ++
    (Admit.Plan.targets c.lists).flatMap fun t =>
      let (e, s, R, P, preview, ss) := targetJob c t
      match (xs.filter (·.1 == [R])).map (·.2) with
      | [pE, e2] => entryLines c e s P preview ss pE e2
      | ys => [tsv ["skip", s, s!"{ys.length} exports"]]

/-- B·Q2: `fvdep admit <dir> [--base <rev>]`'s plan through the measuring interpreter (`FvdepIO`'s
state + cleanup), its records into `file`. -/
def measure (dir file : String) (rev : Option String) : IO UInt32 := do
  let st ← IO.mkRef ({} : FvdepIO.Index.State)
  let os ← IO.mkRef ({} : FvdepIO.Oracle.State)
  let as ← IO.mkRef ({ fresh := true } : FvdepIO.Admit.State)
  let ws ← IO.mkRef ({} : FvdepIO.Workflow.State)
  let log ← IO.mkRef ({} : Rec)
  let t0 ← IO.monoMsNow
  let code ←
    tryFinally
        (do
          match ← measured st os as ws log (Admit.Plan.global Cli.sha {} dir rev) with
          | .error g =>
            measured st os as ws log (Admit.Plan.gstop g)
          | .ok c =>
            let code ← measured st os as ws log (Admit.Plan.entries Cli.sha {} verification c)
            let xs := (← log.get).exports.toList
            log.modify fun m => { m with lines := m.lines ++ (summary c xs).toArray }
            pure code)
        (do
          FvdepIO.Index.cleanup st
          FvdepIO.Oracle.cleanup os
          FvdepIO.Admit.cleanup as)
  let lines :=
    ((← log.get).lines.push (tsv ["peak", toString (← FvdepDev.Judge.ownPeak)])).push
      (tsv ["total", toString ((← IO.monoMsNow) - t0)])
  IO.FS.writeFile file (String.join (lines.toList.map (· ++ "\n")))
  return code

/-- `--limit <name>=<n>` over T's admission limits (a dev override: `fvdep admit` runs `{}`). -/
def limitOf (l : Admit.Plan.Limits) (s : String) : Option Admit.Plan.Limits :=
  match s.splitOn "=" with
  | [k, v] =>
    v.toNat?.bind fun n =>
      match k with
      | "decodeNodes" => some { l with decodeNodes := n }
      | "observeSeconds" => some { l with observeSeconds := n }
      | "requestBytes" => some { l with requestBytes := n }
      | _ => none
  | _ => none

/-- The options after `<dir>` of the override form: `--base <rev>` once, `--limit` at least once. -/
def overrides (l : Admit.Plan.Limits) (rev : Option String) (seen : Bool) :
    List String → Option (Admit.Plan.Limits × Option String)
  | [] => if seen then some (l, rev) else none
  | "--base" :: r :: rest => if rev.isSome then none else overrides l (some r) seen rest
  | "--limit" :: s :: rest => (limitOf l s).bind fun l' => overrides l' rev true rest
  | _ => none

def run : List String → IO UInt32
  | [dir, "--candidate"] => FvdepIO.executeWith none (candidatePlan dir)
  | [dir, "--measure", file] => measure dir file none
  | [dir, "--measure", file, "--base", r] => measure dir file (some r)
  | dir :: rest =>
    match overrides {} none false rest with
    | some (lim, rev) => FvdepIO.executeWith none (Admit.Plan.plan Cli.sha lim verification dir rev)
    | none => do
      IO.eprint usage
      return 2
  | _ => do
    IO.eprint usage
    return 2

end FvdepDev.Admit
