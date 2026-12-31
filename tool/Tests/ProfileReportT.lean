import Tests.OracleT
import Tests.ShowT

namespace ProfileReportT

open FvdepCore FvdepCore.Index

def hex (c : Char) (n : Nat := 64) : String := String.ofList (List.replicate n c)

def st (c : String) (s : Status := .proven) (ax : List String := []) : ClaimStatus := ⟨c, s, ax⟩

/-- An operation `name` of contract `base64.encode@1.0.10` (ListT's), its constants under `pfx`. -/
def opRow (name pfx : String) (devs : List DevRow := []) : Option OpRow := do
  let m ← Ids.ModuleId.parse "base64.encode"
  let v ← Ids.EntryVersion.parse "1.0.10"
  return ⟨name, s!"{name}(x)", (m, v), pfx ++ ".model", "a port of the package", pfx ++ ".domain",
      "every byte list", pfx ++ ".input", pfx ++ ".output", "bytes as is", st (pfx ++ ".exact"),
      devs⟩

/-- A profile row of `id` (`pname` = its R3 name) at `v` in `area`: `ops` + `uncovered`. -/
def row (area : Area) (id pname v : String) (ops : List String) (uncovered : List String) :
    Option ProfileRow := do
  let ver ← Ids.EntryVersion.parse v
  let vp := "V" ++ "_".intercalate (v.splitOn ".")
  let lib := if area == .published then "Fvdep" else "FvdepPreview"
  let pfx := s!"Fvdep.Profiles.Npm.{pname}.{vp}"
  let os ← ops.mapM fun o => opRow o (pfx ++ "." ++ o)
  return ⟨area, id, ver, s!"{lib}.Registry.Profiles.Npm.{pname}.{vp}", hex 'd',
      "sha256:" ++ hex 'e', "node 20.0.0", [], [], os, uncovered⟩

/-- `npm:a@1`: published 1.0.0 + 1.2.0 (`encode`), preview 1.1.0 (`decode`); `npm:b@1`: preview
1.0.0 (`encode`), then 1.1.0 emptied. -/
def rows : List ProfileRow :=
  [row .published "npm:a@1" "A" "1.0.0" ["encode"] ["decode"],
        row .preview "npm:a@1" "A" "1.1.0" ["decode"] ["encode"],
        row .published "npm:a@1" "A" "1.2.0" ["encode"] ["decode"],
        row .preview "npm:b@1" "B" "1.0.0" ["encode"] [],
        row .preview "npm:b@1" "B" "1.1.0" [] ["encode"]].filterMap
    id

def snap2 : Option Oracle.Snap :=
  match Index.encodeIndex ⟨Index.Command.toolchain, ListT.ops, [], [], some rows⟩ with
  | .ok idx => some (CheckT.snapOf idx)
  | .error _ => none

def listRun (a : Workflow.Report.ListArgs) : List String × Option UInt32 :=
  match snap2 with
  | some s => ListT.listRun a (.ok s)
  | none => ([], none)

def showRun (target : String) : List String × Option UInt32 :=
  match snap2 with
  | some s => ShowT.showRun target (.ok s)
  | none => ([], none)

/-- U11 B7: `rows` + a retraction of `npm:a@1@1.0.0`, `npm:a@1@0.9.0` removed + `npm:z@1`'s every
version (1.0.0, 1.1.0) removed, each removal with its notice. -/
def snap3 : Option Oracle.Snap := do
  let c ← Ids.Commit.parse CheckT.pin
  let v (s : String) : Ids.EntryVersion := (Ids.EntryVersion.parse s).getD ⟨0, 0, 0⟩
  let rm (id ver : String) : Removed := ⟨.profile id, v ver, hex 'f', c, Index.Command.toolchain⟩
  let nt (id ver reason : String) (rep : Option String) : Notice :=
    ⟨.profile id, v ver, reason, rep.map v⟩
  let i : IndexFile :=
    ⟨Index.Command.toolchain, ListT.ops,
      [nt "npm:a@1" "1.0.0" "superseded" (some "1.2.0"), nt "npm:a@1" "0.9.0" "gone" none,
        nt "npm:z@1" "1.0.0" "old" none, nt "npm:z@1" "1.1.0" "older" none],
      [rm "npm:a@1" "0.9.0", rm "npm:z@1" "1.0.0", rm "npm:z@1" "1.1.0"], some rows⟩
  match Index.encodeIndex i with
  | .ok idx =>
    some (CheckT.snapOf idx)
  | .error _ =>
    none

def showRun3 (target : String) : List String × Option UInt32 :=
  match snap3 with
  | some s => ShowT.showRun target (.ok s)
  | none => ([], none)

/-- One stdout write of `ls` (each LF-ended), exit 0. -/
def out0 (ls : List String) : List String × Option UInt32 :=
  (["out:" ++ String.join (ls.map (· ++ "\n"))], some 0)

/-- U11 B7: a removed profile version's lines (`snap3`'s record + its notice). -/
def removedLs (id v reason : String) : List String :=
  [s!"{id}@{v} (removed)",
    "  removed: digest " ++ hex 'f' ++ ", toolchain " ++ Index.Command.toolchain ++
      ", last commit " ++
      CheckT.pin,
    s!"  notice: retracted ({reason}); no replacement"]

def entryLines (id v area op : String) (uncovered : String) : List String :=
  let vp := "V" ++ "_".intercalate (v.splitOn ".")
  let pname := if id == "npm:a@1" then "A" else "B"
  let pfx := s!"Fvdep.Profiles.Npm.{pname}.{vp}.{op}"
  [s!"{id}@{v}  {area}", "  artifact: sha256:" ++ hex 'e', "  runtime: node 20.0.0",
    s!"  operation {op}  {area}  {op}(x)  contract base64.encode@1.0.10",
    s!"    model {pfx}.model: a port of the package",
    s!"    adapters {pfx}.input / {pfx}.output: bytes as is",
    s!"    domain {pfx}.domain: every byte list", "    exact relation: proven",
    s!"  not covered: {uncovered}"]

/-- A schema-3 index (schema 1's layout otherwise). -/
def schema3 : ByteArray :=
  ("{\"notices\":[],\"operations\":[],\"removed\":[],\"schema\":3,\"toolchain\":\"" ++
      Index.Command.toolchain ++
      "\"}\n").toUTF8

def cases : List (String × (Unit → Bool)) :=
  [("profile target (U10 C1): an id alone, an id + version, a scoped id, a variant; each " ++
        "prints back",
      fun _ =>
      [("npm:semver@7.7.3@1.0.0", "npm:semver@7.7.3", some "1.0.0"),
            ("npm:@scope/pkg@1.0.0", "npm:@scope/pkg@1.0.0", none),
            ("crates:base64@0.22.1#std@1.0.0", "crates:base64@0.22.1#std", some "1.0.0"),
            ("npm:@scope/pkg@1.0.0@2.0.0", "npm:@scope/pkg@1.0.0", some "2.0.0")].all
        fun (t, id, v) =>
        match Package.ProfileRef.parse t with
        | some r => r.id == id && r.version.map toString == v && toString r == t
        | none => false),
    ("profile target (U10 C1): a malformed id or version, no version text, an extra @ = none",
      fun _ =>
      ["npm:base64-js", "npm:@scope/name", "npm:p@1@01.0.0", "npm:p@1#bad--variant",
            "npm:@p@1@2.0.0@3.0.0", "npm:p@1@", "npm:p@1@1.0", "Npm:p@1", "npm:p@1@1.0.0@2.0.0",
            ":p@1", "npm:p@1#A"].all
        fun t => (Package.ProfileRef.parse t).isNone),
    ("list (U10 C2): the current published entries after the operations; --previews adds the " ++
        "current previews; an emptied latest preview never falls back",
      fun _ =>
      rows.length == 5 &&
        listRun {} ==
          (["out:" ++ ListT.rowsText ++ "npm:a@1@1.2.0  published  1 operations\n"], some 0) &&
        listRun { previews := true } ==
          (["out:" ++ ListT.rowsText ++ "npm:a@1@1.2.0  published  1 operations\n" ++
                "npm:a@1@1.1.0  preview  1 operations\n"],
            some 0)),
    ("list --json (U10 C2, interface §6): profiles = area, id, operations (contract, name, " ++
        "status = the area), version",
      fun _ =>
      match listRun { json := true, previews := true } with
      | ([w], some 0) =>
        (w.splitOn
              ("\"profiles\":[{\"area\":\"published\",\"id\":\"npm:a@1\",\"operations\":" ++
                "[{\"contract\":\"base64.encode@1.0.10\",\"name\":\"encode\",\"status\":" ++
                "\"published\"}],\"version\":\"1.2.0\"},{\"area\":\"preview\",\"id\":" ++
                "\"npm:a@1\",\"operations\":[{\"contract\":\"base64.encode@1.0.10\",\"name\":" ++
                "\"decode\",\"status\":\"preview\"}],\"version\":\"1.1.0\"}]")).length ==
          2
      | _ => false),
    ("show (U10 C3): no version = the current published entry, then the current preview", fun _ =>
      showRun "npm:a@1" ==
        (["out:" ++
              String.join
                ((entryLines "npm:a@1" "1.2.0" "published" "encode" "decode" ++
                      entryLines "npm:a@1" "1.1.0" "preview" "decode" "encode").map
                  (· ++ "\n"))],
          some 0)),
    ("show (U10 C3): a version = that entry, a historical one included", fun _ =>
      showRun "npm:a@1@1.0.0" ==
        (["out:" ++
              String.join
                ((entryLines "npm:a@1" "1.0.0" "published" "encode" "decode").map (· ++ "\n"))],
          some 0)),
    ("show (U10 C3): an emptied entry = no operations, before not covered", fun _ =>
      showRun "npm:b@1@1.1.0" ==
        (["out:npm:b@1@1.1.0  preview\n  artifact: sha256:" ++ hex 'e' ++
              "\n  runtime: node 20.0.0\n  no operations\n  not covered: encode\n"],
          some 0)),
    ("show (U10 C1, C3): an unknown version + an id with no current entry = the unknown-target " ++
        "line, exit 2",
      fun _ =>
      showRun "npm:a@1@9.9.9" ==
          (["err:unknown target npm:a@1@9.9.9: the library snapshot " ++ CheckT.pin ++
                " does not list it\n"],
            some 2) &&
        showRun "npm:b@1" ==
          (["err:unknown target npm:b@1: the library snapshot " ++ CheckT.pin ++
                " does not list it\n"],
            some 2)),
    ("show (U11 B7): an entry's notices after its not covered line; a removed version = its " ++
        "record + notices, exit 0; the current entries keep U10 C3's lines",
      fun _ =>
      showRun3 "npm:a@1@1.0.0" ==
          out0
            (entryLines "npm:a@1" "1.0.0" "published" "encode" "decode" ++
              ["  notice: retracted (superseded); replacement 1.2.0"]) &&
        showRun3 "npm:a@1@0.9.0" == out0 (removedLs "npm:a@1" "0.9.0" "gone") &&
        showRun3 "npm:a@1" ==
          out0
            (entryLines "npm:a@1" "1.2.0" "published" "encode" "decode" ++
              entryLines "npm:a@1" "1.1.0" "preview" "decode" "encode")),
    ("show (U11 B7): an id whose versions are all removed = its latest removed record; a " ++
        "version neither listed nor removed = the unknown-target line, exit 2",
      fun _ =>
      showRun3 "npm:z@1" == out0 (removedLs "npm:z@1" "1.1.0" "older") &&
        showRun3 "npm:z@1@1.0.0" == out0 (removedLs "npm:z@1" "1.0.0" "old") &&
        showRun3 "npm:z@1@2.0.0" ==
          (["err:unknown target npm:z@1@2.0.0: the library snapshot " ++ CheckT.pin ++
                " does not list it\n"],
            some 2)),
    ("show (U10 C3): the lines — options, notes, a deviation + its witness, a trusts status",
      fun _ =>
      match
        opRow "encode" "P.encode"
          [⟨"nul-byte", "a NUL byte differs", st "P.w" .trusts ["X.ax", "Y.ax"]⟩],
        Ids.EntryVersion.parse "2.0.0" with
      | some o, some v =>
        let x : ProfileRow :=
          ⟨.preview, "npm:c@1", v, "FvdepPreview.Registry.Profiles.Npm.C.V2_0_0", hex 'd',
            "sha256:" ++ hex 'e', "node 20.0.0", ["mode=strict"], ["From the README."],
            [{ o with exact := st "P.x" .«open» }], []⟩
        Workflow.Report.profileLines x ==
          ["npm:c@1@2.0.0  preview", "  artifact: sha256:" ++ hex 'e', "  runtime: node 20.0.0",
            "  option: mode=strict", "  note: From the README.",
            "  operation encode  preview  encode(x)  contract base64.encode@1.0.10",
            "    model P.encode.model: a port of the package",
            "    adapters P.encode.input / P.encode.output: bytes as is",
            "    domain P.encode.domain: every byte list", "    exact relation: open",
            "    deviation nul-byte: a NUL byte differs", "      witness: trusts X.ax, Y.ax",
            "  not covered: none"]
      | _, _ => false),
    ("readers (U10 I4): a snapshot index outside schemas 1 and 2 = Q5's schema stop + the " ++
        "oracle's refusal, each naming both schemas",
      fun _ =>
      let s := CheckT.snapOf schema3
      let named (r : List String × Option UInt32) : Bool :=
        r.2 == some 2 &&
          r.1.any fun w => (w.splitOn "holds an index.json outside schemas 1 and 2: ").length == 2
      named (ListT.listRun {} (.ok s)) &&
        named
          (match FvdepCore.Oracle.Target.parse "base64.encode@1.0.0" with
          | some t =>
            StatusT.trace (OracleT.answering (OracleT.snap schema3)) 50
              (FvdepCore.Oracle.Command.plan (fun _ => "") {} t none)
          | none => ([], none)))]

end ProfileReportT
