import Tests.ShowT

namespace DiffCmdT

open FvdepCore

/-- `diff` over scripted answers: the head (no project) + the snapshot `snap`, T1 answered, K2's
discovery refused with `gone` (the trace names each discovery's module index). -/
def diffRun (a : Workflow.Report.DiffArgs) (snap : Except Library.Refusal Oracle.Snap) :
    List String × Option UInt32 :=
  StatusT.trace
    (fun
      | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
      | .snapshot none _ => .snapshot snap
      | .workflow (.tools _) => .workflow (.tools (.ok "fp"))
      | .workflow (.closure _ _ _) => .workflow (.closure (.error "gone"))
      | _ => .done)
    20 (Workflow.Report.diffPlan (fun _ => "") {} a)

def digest : String := String.ofList (List.replicate 64 'b')

/-- ListT's operations + `base64.encode@1.0.0` + `base64.decode` 1.0.0 + 2.0.0 removed (each with
its notice). -/
def removedSnap : Option Oracle.Snap :=
  match Ids.ModuleId.parse "base64.encode", Ids.ModuleId.parse "base64.decode",
    Ids.EntryVersion.parse "1.0.0", Ids.EntryVersion.parse "2.0.0", Ids.Commit.parse CheckT.pin with
  | some e, some d, some v0, some v2, some c =>
    match
      Index.encodeIndex
        ⟨Index.Command.toolchain, ListT.ops,
          [⟨.operation d, v0, "gone", none⟩, ⟨.operation d, v2, "old", none⟩,
            ⟨.operation e, v0, "superseded", none⟩],
          [⟨.operation d, v0, digest, c, Index.Command.toolchain⟩,
            ⟨.operation d, v2, digest, c, Index.Command.toolchain⟩,
            ⟨.operation e, v0, digest, c, Index.Command.toolchain⟩],
          none⟩ with
    | .ok idx => some (CheckT.snapOf idx)
    | .error _ => none
  | _, _, _, _, _ => none

def removedLine (v : String) : String :=
  s!"  {v}: removed (toolchain {Index.Command.toolchain}, last commit {CheckT.pin})"

/-- D2 over a hand-built index: `m` at 1.0.0 (no edge), 1.1.0 (a proven edge to 1.0.0), 1.2.0 (an
open edge to 1.0.0), after another id's 1.1.0 (no edge: only `m`'s rows count); the relation's
line, an active version's lines + a removed one's, the notices. -/
def linesCase : Bool :=
  match Ids.ModuleId.parse "base64.encode", Ids.ModuleId.parse "base64.decode",
    Ids.EntryVersion.parse "1.0.0", Ids.EntryVersion.parse "1.1.0", Ids.EntryVersion.parse "1.2.0",
    Ids.EntryVersion.parse "2.0.0", Ids.Commit.parse CheckT.pin with
  | some m, some d, some v0, some v1, some v2, some w, some c =>
    let o0 : Index.Operation := ⟨m, v0, digest, [], none⟩
    let o1 : Index.Operation :=
      ⟨m, v1, digest, [⟨"bits", .proven, []⟩, ⟨"length", .«open», []⟩], some ⟨v0, .proven, []⟩⟩
    let o2 : Index.Operation := ⟨m, v2, digest, [⟨"bits", .proven, []⟩], some ⟨v0, .«open», []⟩⟩
    let od : Index.Operation := ⟨d, v1, digest, [⟨"total", .proven, []⟩], none⟩
    let r : Index.Removed := ⟨.operation m, w, digest, c, Index.Command.toolchain⟩
    let i : Index.IndexFile :=
      ⟨Index.Command.toolchain, [od, o0, o1, o2],
        [⟨.operation m, v1, "bad", some v0⟩, ⟨.operation m, w, "gone", none⟩], [r], none⟩
    let ds :=
      ShowT.decls ++
        [⟨`Spec.encode, .defn, [],
            ShowT.arrow (ShowT.listOf (ShowT.ty `UInt8)) (ShowT.listOf (ShowT.ty `Char)), none⟩]
    let x1 : Workflow.Report.Side := .active ⟨o1, `Spec.encode, some (`Abi, `Abi.encoder), ds⟩
    let x0 : Workflow.Report.Side := .active ⟨o0, `Spec.encode, none, ds⟩
    Workflow.Report.diffHead i m v0 v1 == "base64.encode 1.0.0 → 1.1.0: same behaviour (proven)" &&
      Workflow.Report.diffHead i m v1 v0 ==
        "base64.encode 1.1.0 → 1.0.0: same behaviour (proven)" &&
      Workflow.Report.diffHead i m v1 v2 ==
        "base64.encode 1.1.0 → 1.2.0: compatibility not stated" &&
      Workflow.Report.diffHead i m v1 w ==
        "base64.encode 1.1.0 → 2.0.0: major version: prove again" &&
      Workflow.Report.diffOut i m v1 w x1 (.removed r) ==
        ["base64.encode 1.1.0 → 2.0.0: major version: prove again",
          "  1.1.0: Spec.encode : List UInt8 → List Char", "  1.1.0: ABI shape Abi.encoder",
          "  1.1.0 obligations: bits, length", removedLine "2.0.0",
          "  1.1.0: retracted (bad); replacement 1.0.0",
          "  2.0.0: retracted (gone); no replacement"] &&
      Workflow.Report.sideLines v0 x0 ==
        ["  1.0.0: Spec.encode : List UInt8 → List Char", "  1.0.0 obligations: none"]
  | _, _, _, _, _, _, _ => false

def cases : List (String × (Unit → Bool)) :=
  [("diff: a malformed id or version + two equal versions = usage before any read (U11 D1)",
      fun _ =>
      let none' : Except Library.Refusal Oracle.Snap := .error (.never "unused")
      diffRun ⟨"bad", "1.0.0", "1.1.0"⟩ none' == (["err:bad is no operation id\n"], some 2) &&
        diffRun ⟨"base64.encode", "01.0.0", "1.1.0"⟩ none' ==
          (["err:01.0.0 is no version of the form x.y.z\n"], some 2) &&
        diffRun ⟨"base64.encode", "1.0.0", "1.1"⟩ none' ==
          (["err:1.1 is no version of the form x.y.z\n"], some 2) &&
        diffRun ⟨"base64.encode", "1.0.0", "1.0.0"⟩ none' ==
          (["err:fvdep diff compares two different versions.\n"], some 2)),
    ("diff: both memberships before any resolution — an unknown version = R3's line, no T1 " ++
        "(U11 D1)",
      fun _ =>
      match ListT.snapWith ListT.ops with
      | none => false
      | some s =>
        let unknown :=
          "err:base64.encode@9.9.9 is no operation of library commit " ++ CheckT.pin ++ "\n"
        diffRun ⟨"base64.encode", "9.9.9", "1.0.2"⟩ (.ok s) == ([unknown], some 2) &&
          diffRun ⟨"base64.encode", "1.0.2", "9.9.9"⟩ (.ok s) == ([unknown], some 2) &&
          diffRun ⟨"base64.encode", "9.9.9", "8.8.8"⟩ (.ok s) == ([unknown], some 2)),
    ("diff: each listed version resolves in its own run namespace — from at index 0, to at 1 " ++
        "(U11 D1)",
      fun _ =>
      match removedSnap with
      | none => false
      | some s =>
        diffRun ⟨"base64.encode", "1.0.2", "1.0.10"⟩ (.ok s) ==
            (["tools", "closure:0", "err:infra io: base64.encode@1.0.2: the library: gone\n"],
              some 2) &&
          diffRun ⟨"base64.encode", "1.0.0", "1.0.10"⟩ (.ok s) ==
            (["tools", "closure:1", "err:infra io: base64.encode@1.0.10: the library: gone\n"],
              some 2)),
    ("diff: two removed versions = their records + notices by their labels, no resolution " ++
        "(U11 D2)",
      fun _ =>
      match removedSnap with
      | none => false
      | some s =>
        diffRun ⟨"base64.decode", "2.0.0", "1.0.0"⟩ (.ok s) ==
          (["out:base64.decode 2.0.0 → 1.0.0: major version: prove again\n" ++
                removedLine "2.0.0" ++
                "\n" ++
                removedLine "1.0.0" ++
                "\n" ++
                "  2.0.0: retracted (old); no replacement\n" ++
                "  1.0.0: retracted (gone); no replacement\n"],
            some 0)),
    ("diff: the lines — T2's relation over the index (a proven edge, an open one, another " ++
        "major), an active version's spec, ABI shape + obligations (none = none), a removed " ++
        "one, the notices (U11 D2)",
      fun _ => linesCase)]

end DiffCmdT
