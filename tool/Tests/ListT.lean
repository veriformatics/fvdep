import FvdepCore.Workflow.Report
import Tests.StatusT

namespace ListT

open FvdepCore

/-- An operation `id@v` with `p` proven of `n` obligations. -/
def op (id v : String) (p n : Nat) : Option Index.Operation := do
  let m ← Ids.ModuleId.parse id
  let ver ← Ids.EntryVersion.parse v
  return ⟨m, ver, String.ofList (List.replicate 64 'a'),
      (List.range n).map fun k => ⟨s!"o{k}", if k < p then .proven else .«open», []⟩, none⟩

/-- `base64.encode` at 1.0.2 + 1.0.10 (C6's numeric order), then `semver.parse`. -/
def ops : List Index.Operation :=
  [op "base64.encode" "1.0.2" 2 2, op "base64.encode" "1.0.10" 1 2,
        op "semver.parse" "1.0.0" 3 3].filterMap
    id

/-- The pinned snapshot holding `os` (+ L6's notice when given). -/
def snapWith (os : List Index.Operation) (notice : Option String := none) : Option Oracle.Snap :=
  match Index.encodeIndex ⟨Index.Command.toolchain, os, [], [], none⟩ with
  | .ok idx => some { CheckT.snapOf idx with notice := notice }
  | .error _ => none

/-- `fvdep list` over scripted answers: the project observation `seen` (default: none = the head),
the head's snapshot `snap`; a pinned snapshot is refused. -/
def listRun (a : Workflow.Report.ListArgs) (snap : Except Library.Refusal Oracle.Snap)
    (seen : Project.Seen := .ancestors [("/p", .absent), ("/", .absent)]) :
    List String × Option UInt32 :=
  StatusT.trace
    (fun
      | .project _ => .project seen
      | .snapshot none _ => .snapshot snap
      | .snapshot (some _) _ => .snapshot (.error (.never "pinned"))
      | _ => .done)
    20 (Workflow.Report.listPlan {} a)

def rowsText : String :=
  "base64.encode@1.0.10  1/2 obligations proven\nsemver.parse@1.0.0  3/3 obligations proven\n"

def cases : List (String × (Unit → Bool)) :=
  [("list: the rows = per id its latest version (1.0.10 after 1.0.2, numeric) + its counts, ids " ++
        "ascending (U8 R2)",
      fun _ =>
      ops.length == 3 &&
        (Workflow.Report.rows ops).map Workflow.Report.Row.line ==
          ["base64.encode@1.0.10  1/2 obligations proven",
            "semver.parse@1.0.0  3/3 obligations proven"]),
    ("list: outside a project = the head's rows on stdout, exit 0 (U8 R1, R2)", fun _ =>
      match snapWith ops with
      | none => false
      | some s => listRun {} (.ok s) == (["out:" ++ rowsText], some 0)),
    ("list: L's notice first on stderr, then the rows (U8 R1)", fun _ =>
      let n := "Fetch failed: x. Last successful fetch: 2026-12-01T00:00:00Z."
      match snapWith ops (some n) with
      | none => false
      | some s => listRun {} (.ok s) == (["err:" ++ n ++ "\n", "out:" ++ rowsText], some 0)),
    ("list: a head never fetched = its Fetch failed line, exit 2; --json: then the stop's " ++
        "envelope, fetch_failed (U8 R1, J1)",
      fun _ =>
      listRun {} (.error (.never "x")) ==
          (["err:Fetch failed: x. Last successful fetch: never.\n"], some 2) &&
        match listRun { json := true } (.error (.never "x")) with
        | ([e, w], some 2) =>
          e == "err:Fetch failed: x. Last successful fetch: never.\n" &&
            (w.splitOn "\"code\":\"fetch_failed\"").length == 2 &&
            (w.splitOn "\"result\":{\"operations\":[],\"profiles\":[]}").length == 2
        | _ => false),
    ("list: --project naming no project = no_project's line, exit 2 (U8 R1, Q1)", fun _ =>
      match snapWith ops with
      | none => false
      | some s =>
        listRun { project := some "/q" } (.ok s) (seen := .explicit "/q" .absent) ==
          (["err:" ++ CheckT.noProjectLine], some 2)),
    ("list: --json = the envelope: the rows, no profile, the served commit, exit 0 (U8 J2)",
      fun _ =>
      match snapWith ops with
      | none => false
      | some s =>
        match listRun { json := true } (.ok s) with
        | ([w], some 0) =>
          (w.splitOn
                  ("\"result\":{\"operations\":[{\"id\":\"base64.encode\",\"obligations\":" ++
                    "{\"proven\":1,\"total\":2},\"version\":\"1.0.10\"}," ++
                    "{\"id\":\"semver.parse\"," ++
                    "\"obligations\":{\"proven\":3,\"total\":3},\"version\":\"1.0.0\"}]," ++
                    "\"profiles\":[]}")).length ==
              2 &&
            (w.splitOn ("\"commit\":\"" ++ CheckT.pin ++ "\"")).length == 2 &&
            (w.splitOn "\"command\":\"list\",\"error\":null,\"exit\":0").length == 2
        | _ => false)]

def ioCases : List (String × IO Bool) :=
  [("list: inside a project = its pin's snapshot, never the head (U8 R1)", do
      let tree ← FvdepIO.Toml.parseTree CheckT.emptyToml
      match snapWith ops with
      | none =>
        return false
      | some s =>
        let r :=
          StatusT.trace
            (fun
              | .project _ => .project (.explicit "/p" .file)
              | .file _ "fvdep.toml" _ => .file (.bytes CheckT.emptyToml.toUTF8)
              | .parse _ => .parse tree
              | .snapshot (some p) _ =>
                if p == CheckT.pin then .snapshot (.ok s) else .snapshot (.error (.never "pin"))
              | .snapshot none _ => .snapshot (.error (.never "head"))
              | _ => .done)
            20 (Workflow.Report.listPlan {} {})
        return r == (["read:fvdep.toml", "out:" ++ rowsText], some 0))]

end ListT
