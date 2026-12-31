import FvdepCore.Cli
import Tests.OutdatedT

/-! ## U11 U1–U4 + T9: `fvdep upgrade` -/

open FvdepCore.Cli

namespace UpgradeT

open FvdepCore FvdepCore.Ids FvdepCore.Lifecycle LifecycleT RecordT
open FvdepCore.Workflow.Upgrade (targetOf targetsOf transportChoice movesOf upgraded doneLines)

/-- A proof entry of `base64.encode` at `v` (its `proof_for` = `pf`). -/
def enc (v : String) (pf : Option EntryVersion := none) : Manifest.Entry :=
  { decl :=
      { module := mod "base64.encode"
        version := ver v
        shape := some .fn
        kind := .proof
        impl := some "Impl.encode"
        proof := some "Proof.encode_eq"
        adapter := none }
    implModules := ["Impl"]
    proofModules := ["Proof"]
    proofFor := pf }

/-- A differential entry of `base64.decode` at `v`. -/
def dec (v : String) : Manifest.Entry :=
  { decl :=
      { module := mod "base64.decode"
        version := ver v
        shape := none
        kind := .differential
        impl := none
        proof := none
        adapter := some ["python3", "a.py"] }
    implModules := []
    proofModules := [] }

/-- A differential entry of `base64.encode` at `v`. -/
def encDiff (v : String) : Manifest.Entry :=
  { dec v with decl := { (dec v).decl with module := mod "base64.encode" } }

/-- An index listing no operation. -/
def idx0 : FvdepCore.Index.IndexFile := ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩

/-- `rich` + a retraction of its highest `base64.encode` version. -/
def richR : Feed :=
  { rich with
    notices := rich.notices ++ [⟨.operation (mod "base64.encode"), ver "1.2.0", "broken", none⟩] }

/-- `rich` with `1.2.0`'s edge proven but without a locator (`P`), or open with one (`O`). -/
def richEdge (c : Compat) : Feed :=
  { rich with
    operations :=
      rich.operations.map fun o =>
        if o.version == ver "1.2.0" then { o with compat := some c } else o }

/-- U1's target over a record (default `first`: `rich` at `c1`): the version, else the stop's line.
-/
def tgt (m : String) (to : Option String) (r : Record := first) : String :=
  match targetOf (mod m) idx0 (to.map ver) r with
  | .ok w => toString w
  | .error st => st.line

/-- T9's `proof_for` over a feed (default `rich`; `-` = none). -/
def choice (e : Manifest.Entry) (w : String) (f : Feed := rich) : String :=
  ((transportChoice f e (ver w)).map toString).getD "-"

def mf0 : Manifest.ManifestFile := ⟨cm, .required, [dec "1.0.0", enc "1.0.0"]⟩

/-- An `upgrade` line's parse (`none` = usage). -/
def parse (args : List String) : Option FvdepCore.Workflow.Upgrade.Args := Cli.upgradeArgs args

def cases : List (String × (Unit → Bool)) :=
  [("upgrade: U1's target — the highest version the head's document lists that P8 over the " ++
        "record's notices leaves unretracted; --to a listed version; an unlisted one + an id " ++
        "with no unretracted version = usage naming the head commit",
      fun _ =>
      tgt "base64.encode" none == "1.2.0" && tgt "base64.encode" (some "1.1.0") == "1.1.0" &&
        tgt "base64.decode" none == "1.0.0" &&
        tgt "base64.encode" (some "1.3.0") ==
          "base64.encode@1.3.0 is no operation of library commit " ++ toString c1 &&
        tgt "semver.parse" none ==
          "semver.parse has no unretracted version at library commit " ++ toString c1 &&
        tgt "base64.encode" none (afterFetch key none richR c1 t0) == "1.1.0"),
    ("upgrade: T9's proof_for — the origin when every step of T2's path is a proven compat " ++
        "edge with a locator; an open step, the origin = the target or a differential entry = none",
      fun _ =>
      choice (enc "1.0.0") "1.1.0" == "1.0.0" && choice (enc "1.0.0") "1.2.0" == "-" &&
        choice (enc "1.1.0" (some (ver "1.0.0"))) "1.0.0" == "-" &&
        choice (encDiff "1.0.0") "1.1.0" == "-" &&
        choice (enc "1.0.0") "1.2.0" (richEdge ⟨ver "1.1.0", .proven, some loc⟩) == "1.0.0" &&
        choice (enc "1.0.0") "1.2.0" (richEdge ⟨ver "1.1.0", .proven, none⟩) == "-" &&
        choice (enc "1.0.0") "1.2.0" (richEdge ⟨ver "1.1.0", .«open», some loc⟩) == "-"),
    ("upgrade: U1's targets — one per entry, in order; the first refusal = the stop", fun _ =>
      let es := [dec "1.0.0", enc "1.0.0"]
      (match targetsOf es idx0 none first with
        | .ok ts => decide (ts = [(dec "1.0.0", ver "1.0.0"), (enc "1.0.0", ver "1.2.0")])
        | .error _ => false) &&
        match targetsOf es idx0 (some (ver "1.2.0")) first with
        | .ok _ => false
        | .error st =>
          st.line == "base64.decode@1.2.0 is no operation of library commit " ++ toString c1),
    ("upgrade: U1's M′ — each moved id's version + proof_for set, the pin moved, every other " ++
        "entry + the policy kept; the last lines: already at, or the move, with both pins' 12 " ++
        "hex digits when the pin moved",
      fun _ =>
      let e := mod "base64.encode"
      let mf1 := upgraded mf0 [⟨e, ver "1.1.0", some (ver "1.0.0")⟩] c1
      let mf2 :=
        upgraded mf0 (movesOf (some rich) [(dec "1.0.0", ver "2.0.0"), (enc "1.0.0", ver "1.1.0")])
          c1
      decide (mf1 = ⟨c1, .required, [dec "1.0.0", enc "1.1.0" (some (ver "1.0.0"))]⟩) &&
        decide (mf2 = ⟨c1, .required, [dec "2.0.0", enc "1.1.0" (some (ver "1.0.0"))]⟩) &&
        decide (movesOf none [(enc "1.0.0", ver "1.1.0")] = [⟨e, ver "1.1.0", none⟩]) &&
        doneLines [(enc "1.0.0", ver "1.0.0")] none == ["base64.encode is already at 1.0.0"] &&
        doneLines [(dec "1.0.0", ver "1.0.0"), (enc "1.0.0", ver "1.1.0")] (some (cm, c1)) ==
          ["base64.decode is already at 1.0.0 (library commit aaaaaaaaaaaa → cccccccccccc)",
            "Upgraded base64.encode from 1.0.0 to 1.1.0 (library commit aaaaaaaaaaaa → " ++
              "cccccccccccc)"]),
    ("upgrade: the grammar — one id or more, --to <version> once + then exactly one id, --json " ++
        "once, one --project (leading or command-local); anything else = usage",
      fun _ =>
      let e := mod "base64.encode"
      let d := mod "base64.decode"
      parse ["upgrade", "base64.encode"] == some ⟨[e], none, false, none⟩ &&
        parse ["upgrade", "--to", "1.1.0", "base64.encode", "--json"] ==
          some ⟨[e], some (ver "1.1.0"), true, none⟩ &&
        parse ["upgrade", "base64.encode", "--project", "d"] == some ⟨[e], none, false, some "d"⟩ &&
        parse ["--project", "d", "upgrade", "base64.encode"] == some ⟨[e], none, false, some "d"⟩ &&
        parse ["--project", "d", "upgrade", "base64.encode", "--project", "e"] == none &&
        parse ["upgrade"] == none &&
        parse ["upgrade", "base64.encode", "--json", "base64.decode"] ==
          some ⟨[e, d], none, true, none⟩ &&
        (parse ["upgrade", "base64.encode", "--to"] == none &&
          parse ["upgrade", "base64.encode", "--to", "1.1"] == none &&
          parse ["upgrade", "--json", "--json", "base64.encode"] == none &&
          parse ["upgrade", "base64.encode", "--to", "1.1.0", "--to", "1.2.0"] == none &&
          parse ["upgrade", "base64.encode", "base64.decode", "--to", "1.1.0"] == none &&
          parse ["upgrade", "--bogus"] == none))]

/-- `fvdep upgrade` over scripted answers (the project `/p` with `OutdatedT.toml`, the guard held,
no lock, the cache `/c`, the store `FetchT.sid` + its lock, no record, the head `c1` holding `rich`,
the clock `t0`, every snapshot = `snap`, by default `OutdatedT.snap` (an index listing no
operation)). -/
def run (a : FvdepCore.Workflow.Upgrade.Args)
    (feed : Except String (String × ByteArray) := .ok (FetchT.pin, FetchT.feedBytes))
    (snap : FvdepCore.Oracle.Snap := OutdatedT.snap) : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree OutdatedT.toml
  return OutdatedT.otrace
      (fun
        | .project _ => .project (.explicit "/p" .file)
        | .workflow (.guard _) => .workflow (.guard .held)
        | .file _ "fvdep.toml" _ => .file (.bytes OutdatedT.toml.toUTF8)
        | .parse _ => .parse tree
        | .file _ _ _ => .file .absent
        | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
        | .workflow .store => .workflow (.store (.ok FetchT.sid))
        | .workflow (.storeLock _ _) => .workflow (.storeLock .held)
        | .workflow (.feed _ _) => .workflow (.feed feed)
        | .workflow .clock => .workflow (.clock t0)
        | .workflow (.recordPut _ _) => .workflow (.written (.ok ()))
        | .workflow (.storeUnlock _) => .workflow (.written (.ok ()))
        | .snapshot _ _ => .snapshot (.ok snap)
        | _ => .done)
      60 (FvdepCore.Workflow.Upgrade.plan (fun _ => "") {} a)

/-- The effects up to the pinned snapshot. -/
def pre : List String := ["guard:/p", "read:fvdep.toml", "read:fvdep.lock", "snapshot"]

/-- A successful refresh after it. -/
def refreshed : List String :=
  pre ++ ["store", "lock", "read:lifecycle.json", "feed", "clock", "put", "unlock"]

def ioCases : List (String × IO Bool) :=
  [("upgrade: the id must be a manifest module — usage after the guard + the manifest, before " ++
        "the lock, the library or any write; --json: then the stop's envelope (U11 U1, J1)",
      do
      let t ← run ⟨[mod "semver.parse"], none, false, none⟩
      let j ← run ⟨[mod "semver.parse"], none, true, none⟩
      let line := "semver.parse is not a module of fvdep.toml\n"
      return t == (["guard:/p", "read:fvdep.toml", "err:" ++ line], some 2) &&
          match j with
          | (["guard:/p", "read:fvdep.toml", e, b], some 2) =>
            e == "err:" ++ line && (b.splitOn "\"command\":\"upgrade\"").length == 2 &&
              (b.splitOn "\"code\":\"usage\"").length == 2
          | _ => false),
    ("upgrade: --to a version the pinned snapshot lacks — the refresh, then the head's " ++
        "document: unlisted = usage naming the head commit, no further effect (U11 U1)",
      do
      let t ← run ⟨[mod "base64.encode"], some (ver "1.3.0"), false, none⟩
      return t ==
          (refreshed ++
              ["err:base64.encode@1.3.0 is no operation of library commit " ++ toString c1 ++ "\n"],
            some 2)),
    ("upgrade: a failed refresh = F3's line, exit 2, no pin move or write (U11 U1, F3)", do
      let t ← run ⟨[mod "base64.encode"], none, false, none⟩ (feed := .error "x")
      return t ==
          (pre ++
              ["store", "lock", "read:lifecycle.json", "feed", "unlock",
                "err:" ++ OutdatedT.never ++ "\n"],
            some 2)),
    ("upgrade: the pin moves to exactly the head's commit — its snapshot, then a target that " ++
        "commit's index.json does not list = schema, before any build or write (U11 U1)",
      do
      let t ← run ⟨[mod "base64.encode"], none, false, none⟩
      return t ==
          (refreshed ++
              ["snapshot",
                "err:infra schema: library commit " ++ toString c1 ++
                  "'s lifecycle-v1.json disagrees with its index.json\n"],
            some 2)),
    ("upgrade: a pinned snapshot on another toolchain — no stop there: --to a version it lists " ++
        "still reads the head, the pin moves to the head's commit, whose own toolchain is " ++
        "checked (U11 U1)",
      do
      let row : FvdepCore.Index.Operation :=
        ⟨mod "base64.encode", ver "1.1.0", String.ofList (List.replicate 64 'a'), [], none⟩
      let .ok i := FvdepCore.Index.encodeIndex { idx0 with operations := [row] } | return false
      let here := CheckT.snapOf i
      let old := { here with toolchain := "leanprover/lean4:v4.0.0\n".toUTF8 }
      let a : FvdepCore.Workflow.Upgrade.Args :=
        ⟨[mod "base64.encode"], some (ver "1.1.0"), false, none⟩
      let there ← run a (snap := old)
      let same ← run a (snap := here)
      return (match there with
          | (es, some 2) =>
            es.take (refreshed.length + 1) == refreshed ++ ["snapshot"] &&
              (es.drop (refreshed.length + 1)).all fun e =>
                e.startsWith "err:Library commit " && (e.splitOn " uses Lean ").length == 2
          | _ => false) &&
          !same.1.contains "feed")]

end UpgradeT
