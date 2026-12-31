import Tests.FetchT
import Tests.StatusT

/-! ## U11 S: one status snapshot in `check`, `lock` + `status` (scripted answers; the claims =
`snapshotExact` + the commands' `*Results`) -/

namespace SnapshotT

open FvdepCore FvdepCore.Lifecycle LifecycleT RecordT FetchT

/-- The pinned snapshot's notices: a profile notice + its own notice of `base64.encode@1.0.0`
(another reason than the record's). -/
def pinned : List FvdepCore.Index.Notice :=
  [⟨.profile "npm:x@1", ver "0.9.0", "withdrawn", none⟩,
    ⟨.operation (mod "base64.encode"), ver "1.0.0", "pinned reason", none⟩]

def ix : FvdepCore.Index.IndexFile :=
  { toolchain := FvdepCore.Index.Command.toolchain
    operations := []
    notices := pinned
    removed := [] }

/-- The reason of P8's retraction of `base64.encode@1.0.0` in `s`. -/
def why (s : FvdepCore.Status.Snapshot) : Option String :=
  (FvdepCore.Status.retraction s (mod "base64.encode") (ver "1.0.0")).map (·.reason)

/-- The damaged-record stop's line (`lifecycle.json` a link). -/
def damagedLine : String :=
  "err:infra io: the library store of " ++ src ++ " is damaged: lifecycle.json is a link\n"

def cases : List (String × (Unit → Bool)) :=
  [("snapshot: the record's observed notices first, then the pinned snapshot's, profile notices " ++
        "dropped; P8 reads the first match (U11 S1)",
      fun _ =>
      let s := FvdepCore.Workflow.Check.snapshotOf (some first) ix
      let n := FvdepCore.Workflow.Check.snapshotOf none ix
      s.notices.map (·.reason) == ["superseded", "retired", "pinned reason"] &&
        why s == some "superseded" &&
        n.notices.map (·.reason) == ["pinned reason"] &&
        why n == some "pinned reason"),
    ("snapshot: the head = the record's head commit + fetch time, else the pin, never fetched; " ++
        "J2's fallback keeps a UTC fetch time + drops another (U11 S2)",
      fun _ =>
      let f := FvdepCore.Workflow.Check.StatusHead.fetched c1 t0
      let p := FvdepCore.Workflow.Check.StatusHead.pinned c1
      let kept (s : FvdepCore.Doc.SnapshotState) : Option String :=
        (FvdepCore.Workflow.Check.keptState s).fetched
      f.line == "Status as of " ++ t0 ++ " (" ++ toString c1 ++ ")" &&
        p.line == "Status as of library commit " ++ toString c1 ++ " (never fetched)" &&
        f.state.commit == some c1 &&
        f.state.fetched == some t0 &&
        f.state.fetchError.isNone &&
        p.state.commit == some c1 &&
        p.state.fetched.isNone &&
        kept f.state == some t0 &&
        kept ⟨some c1, some "yesterday", none⟩ == none)]

/-- A scripted run of `plan`: the project `/p` (`fvdep.toml` = `CheckT.emptyToml`, no lock),
the pinned snapshot an empty library, the store `sid` + its record `rec`, the guard held, the
clock UTC, each replace done; the effects `StatusT.trace` names. -/
def run (plan : Plan UInt32) (rec : Project.FileObs)
    (store : Except String Workflow.StoreId := .ok sid) : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree CheckT.emptyToml
  match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
  | .error _ =>
    return ([], none)
  | .ok idx =>
    return StatusT.trace
        (fun
          | .project _ => .project (.explicit "/p" .file)
          | .file _ "fvdep.toml" _ => .file (.bytes CheckT.emptyToml.toUTF8)
          | .parse _ => .parse tree
          | .file _ "lifecycle.json" _ => .file rec
          | .file _ _ _ => .file .absent
          | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
          | .snapshot _ _ => .snapshot (.ok (CheckT.snapOf idx))
          | .workflow .store => .workflow (.store store)
          | .workflow (.guard _) => .workflow (.guard .held)
          | .workflow .clock => .workflow (.clock "2026-12-12T00:00:00Z")
          | .replace _ _ => .replace (.ok ())
          | _ => .done)
        60 plan

/-- The reads of C2's chain before the record's verdict. -/
def front : List String := ["read:fvdep.toml", "read:fvdep.lock", "read:lifecycle.json"]

def ioCases : List (String × IO Bool) :=
  [("check + status: a valid record = its head on the status line + in the envelope (U11 S2)", do
      let rd : Project.FileObs := .bytes (bytesOf first)
      let line := "out:Status as of " ++ t0 ++ " (" ++ toString c1 ++ ")\n"
      let state :=
        "\"status\":{\"commit\":\"" ++ toString c1 ++ "\",\"fetch_error\":null,\"fetched\":\"" ++
          t0 ++
          "\"}"
      let c ← run (FvdepCore.Workflow.Check.plan (fun _ => "") {} {}) rd
      let s ← run (FvdepCore.Workflow.Status.plan (fun _ => "") {} {}) rd
      let j ← run (FvdepCore.Workflow.Check.plan (fun _ => "") {} { json := true }) rd
      let sj ← run (FvdepCore.Workflow.Status.plan (fun _ => "") {} { json := true }) rd
      let has (r : List String × Option UInt32) : Bool :=
        r.2 == some 0 && r.1.any fun w => w.startsWith "bytes:" && (w.splitOn state).length == 2
      return c == (front ++ ["read:lake-manifest.json", "clock", line], some 0) &&
          s == (front ++ ["read:lake-manifest.json", line], some 0) &&
          has j &&
          has sj),
    ("check, lock + status: a damaged record = io before Q6 + any module, files untouched; " ++
        "--json: the stop's envelope, no status; no store (no cache) = io likewise (U11 S3)",
      do
      let rd : Project.FileObs := .nonregular .link
      let c ← run (FvdepCore.Workflow.Check.plan (fun _ => "") {} {}) rd
      let s ← run (FvdepCore.Workflow.Status.plan (fun _ => "") {} {}) rd
      let l ← run (FvdepCore.Workflow.Lock.plan (fun _ => "") {} {}) rd
      let j ← run (FvdepCore.Workflow.Check.plan (fun _ => "") {} { json := true }) rd
      let ns ← run (FvdepCore.Workflow.Check.plan (fun _ => "") {} {}) .absent (.error "no cache")
      return c == (front ++ [damagedLine], some 2) && s == (front ++ [damagedLine], some 2) &&
          ns == (["read:fvdep.toml", "read:fvdep.lock", "err:infra io: no cache\n"], some 2) &&
          l == (["guard:/p"] ++ front ++ [damagedLine], some 2) &&
          j.2 == some 2 &&
          j.1.any fun w =>
            w.startsWith "bytes:" &&
              (w.splitOn
                    ("\"status\":{\"commit\":null,\"fetch_error\":null," ++
                      "\"fetched\":null}")).length ==
                2 &&
              (w.splitOn "\"code\":\"io\"").length == 2)]

end SnapshotT
