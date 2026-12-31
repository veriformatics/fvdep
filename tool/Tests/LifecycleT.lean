import FvdepCore.Index.Command

/-! Compiled-code smoke for the lifecycle feed (contract U11 A1–A4): the proofs cover the codec, the
projection + the locator (`LifecycleClaims`) and the plan (`CommandClaims`); these cases pin the
refusal texts, the locator's spelling + the plan's two-file order through the compiled code. -/

namespace LifecycleT

open FvdepCore FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle

def ver (s : String) : EntryVersion := (EntryVersion.parse s).getD ⟨0, 0, 0⟩

def mod (s : String) : ModuleId := (ModuleId.parse s).getD defaultModule

def cm : Commit := (Commit.parse (String.ofList (List.replicate 40 'a'))).getD defaultCommit

def old : String := "leanprover/lean4:v4.34.0"

def loc : String := "FvdepProofs.Registry.Base64.Encode.V1_1_0.compatible"

/-- Every member form: both id classes, a replacement, a located + an unlocated edge, both areas,
both removed kinds. -/
def rich : Feed :=
  { toolchain := "leanprover/lean4:v4.35.0"
    notices :=
      [⟨.operation (mod "base64.encode"), ver "1.0.0", "superseded", some (ver "1.1.0")⟩,
        ⟨.profile "npm:x@1", ver "0.9.0", "withdrawn", none⟩,
        ⟨.operation (mod "base64.decode"), ver "0.9.0", "retired", none⟩]
    operations :=
      [⟨mod "base64.decode", ver "1.0.0", none⟩, ⟨mod "base64.encode", ver "1.0.0", none⟩,
        ⟨mod "base64.encode", ver "1.1.0", some ⟨ver "1.0.0", .proven, some loc⟩⟩,
        ⟨mod "base64.encode", ver "1.2.0", some ⟨ver "1.1.0", .«open», none⟩⟩]
    profiles := [⟨.published, "npm:x@1", ver "1.0.0"⟩, ⟨.preview, "npm:x@1", ver "1.1.0"⟩]
    removed :=
      [⟨.profile "npm:x@1", ver "0.9.0", cm, old⟩,
        ⟨.operation (mod "base64.decode"), ver "0.9.0", cm, old⟩] }

/-- The encoder's refusal, rendered (`ok` = accepted). -/
def refusal (f : Feed) : String :=
  match encodeLifecycle f with
  | .ok _ => "ok"
  | .error e => e.render

/-- The decoder's verdict on the feed's own JSON text (+ LF): its refusal rendered, else `ok` when
it decodes to the feed itself. -/
def decoded (f : Feed) : String :=
  match decodeLifecycle ((print f.toJson).push 0x0A) with
  | .ok g => if g = f then "ok" else "another feed"
  | .error e => e.render

/-- A run's effects (`read:` / `replace:` + the file, `out:` / `err:` + the text, in order) + its
exit, each effect answered by `answer` (fuel-bounded). -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .read f => ["read:" ++ FvdepCore.Status.fileName f]
      | .replace f _ => ["replace:" ++ FvdepCore.Status.fileName f]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

def reads (idx feed : Except String (Option ByteArray)) : Eff → Response
  | .read .index => .read idx
  | .read .lifecycle => .read feed
  | _ => .done

def replaces (second : Except String Unit) : Eff → Response
  | .replace .lifecycle _ => .replace second
  | .replace _ _ => .replace (.ok ())
  | _ => .done

def ib : ByteArray := "{\"index\":1}\n".toUTF8

def fb : ByteArray := "{\"feed\":1}\n".toUTF8

def finish (check : Bool) (answer : Eff → Response) : List String × Option UInt32 :=
  trace answer 12 (FvdepCore.Index.Command.finish check [] ib fb 3)

/-- A status row of `base64.encode@1.1.0` whose counted compat theorem is `t`. -/
def row (t : Option Lean.Name) :
    FvdepCore.Index.Registry.Entry × FvdepCore.Index.Statuses.EntryStatus :=
  let e : FvdepCore.Index.Registry.Entry :=
    { module := `Fvdep.Registry.Base64.Encode.V1_1_0
      id := "base64.encode"
      version := "1.1.0"
      spec := `Fvdep.Base64.Encode.V1_1_0.encode
      obligations := []
      abi := none
      compat := some "1.0.0" }
  (e, { obligations := [], compat := none, warnings := [], counted := t })

def cases : List (String × (Unit → Bool)) :=
  [("lifecycle: every member form encodes, then decodes back to the feed (A1, A4)", fun _ =>
      refusal rich == "ok" && decoded rich == "ok"),
    ("lifecycle: the canonical text — members in key order, schema 1, final LF (A1)", fun _ =>
      match encodeLifecycle ⟨"t", [], [], [], []⟩ with
      | .ok b =>
        FvdepCore.Index.Command.textOfBytes b ==
          "{\"notices\":[],\"operations\":[],\"profiles\":[],\"removed\":[],\"schema\":1," ++
            "\"toolchain\":\"t\"}\n"
      | .error _ => false),
    ("lifecycle: a removed record's kind selects its id's grammar (B1: walk refusal)", fun _ =>
      let f := { rich with removed := [⟨.profile "base64.decode", ver "0.9.0", cm, old⟩] }
      refusal f == "/removed/0/id bad_value \"base64.decode\"" &&
        decoded f == "/removed/0/id bad_value \"base64.decode\""),
    ("lifecycle: a notice naming no listed or removed entry of its class → its index (B2)", fun _ =>
      let f :=
        { rich with notices := rich.notices ++ [⟨.profile "npm:x@1", ver "9.9.9", "r", none⟩] }
      refusal f == "/notices/3 bad_value object" && decoded f == refusal f),
    ("lifecycle: a notice id in neither id grammar is the walk's refusal (A1)", fun _ =>
      let f :=
        { rich with notices := rich.notices ++ [⟨.profile "Not An Id", ver "1.0.0", "r", none⟩] }
      refusal f == "/notices/3/id bad_value \"Not An Id\"" && decoded f == refusal f),
    ("lifecycle: relational refusals in member order — notices before operations (A4)", fun _ =>
      let f :=
        { rich with
          notices := [⟨.operation (mod "base64.encode"), ver "1.0.0", "s", some (ver "4.0.0")⟩]
          operations :=
            [⟨mod "base64.decode", ver "1.0.0", none⟩,
              ⟨mod "base64.encode", ver "1.0.0", some ⟨ver "1.1.0", .proven, none⟩⟩,
              ⟨mod "base64.encode", ver "1.1.0", none⟩]
          removed := [] }
      (refusal f).startsWith "/notices/0 bad_value "),
    ("lifecycle: a compat edge forward or to an unlisted version is refused (A1)", fun _ =>
      let fwd :=
        { rich with
          operations :=
            [⟨mod "base64.decode", ver "1.0.0", none⟩,
              ⟨mod "base64.encode", ver "1.0.0", some ⟨ver "1.1.0", .proven, none⟩⟩,
              ⟨mod "base64.encode", ver "1.1.0", none⟩] }
      let unl :=
        { rich with
          operations :=
            [⟨mod "base64.decode", ver "1.0.0", none⟩, ⟨mod "base64.encode", ver "1.0.0", none⟩,
              ⟨mod "base64.encode", ver "1.1.0", some ⟨ver "0.5.0", .proven, none⟩⟩] }
      (refusal fwd).startsWith "/operations/1 bad_value " &&
        (refusal unl).startsWith "/operations/2 bad_value "),
    ("lifecycle: a removed record still listed or recorded twice is refused (B3)", fun _ =>
      let listed :=
        { rich with
          notices := rich.notices ++ [⟨.operation (mod "base64.encode"), ver "1.2.0", "r", none⟩]
          removed := rich.removed ++ [⟨.operation (mod "base64.encode"), ver "1.2.0", cm, old⟩] }
      let extra : FvdepCore.Lifecycle.Removed := ⟨.profile "npm:x@1", ver "0.9.0", cm, old⟩
      let twice := { rich with removed := rich.removed ++ [extra] }
      (refusal listed).startsWith "/removed/2 bad_value " &&
        (refusal twice).startsWith "/removed/2 bad_value "),
    ("lifecycle: a locator outside U10 P6's plain names is refused (A1)", fun _ =>
      let f :=
        { rich with
          operations :=
            [⟨mod "base64.decode", ver "1.0.0", none⟩, ⟨mod "base64.encode", ver "1.0.0", none⟩,
              ⟨mod "base64.encode", ver "1.1.0", some ⟨ver "1.0.0", .proven, some "not plain"⟩⟩] }
      (refusal f).startsWith "/operations/2/compat bad_value "),
    ("lifecycleOf: the index's rows, compat edges with the locator of each row (A2)", fun _ =>
      let i : FvdepCore.Index.IndexFile :=
        { toolchain := "t"
          operations :=
            [⟨mod "base64.encode", ver "1.0.0", String.ofList (List.replicate 64 'a'), [], none⟩,
              ⟨mod "base64.encode", ver "1.1.0", String.ofList (List.replicate 64 'b'), [],
                some ⟨ver "1.0.0", .trusts, ["Z.ax"]⟩⟩]
          notices := [⟨.operation (mod "base64.encode"), ver "1.0.0", "superseded", none⟩]
          removed := []
          profiles := some [] }
      let at11 (m : ModuleId) (v : EntryVersion) : Option String :=
        if m == mod "base64.encode" && v == ver "1.1.0" then some loc else none
      lifecycleOf i at11 ==
        { toolchain := "t"
          notices := [⟨.operation (mod "base64.encode"), ver "1.0.0", "superseded", none⟩]
          operations :=
            [⟨mod "base64.encode", ver "1.0.0", none⟩,
              ⟨mod "base64.encode", ver "1.1.0", some ⟨ver "1.0.0", .trusts, some loc⟩⟩]
          profiles := []
          removed := [] }),
    ("locator: the counted theorem when plain; none quoted, numeric or uncounted (A2)", fun _ =>
      let m := mod "base64.encode"
      let v := ver "1.1.0"
      let c := `FvdepProofs.Registry.Base64.Encode.V1_1_0.compatible
      FvdepCore.Index.Statuses.locator [row (some c)] m v == some loc &&
        FvdepCore.Index.Statuses.locator [row (some (.str .anonymous "not plain"))] m v == none &&
        FvdepCore.Index.Statuses.locator [row (some (.num `FvdepProofs 1))] m v == none &&
        FvdepCore.Index.Statuses.locator [row none] m v == none &&
        FvdepCore.Index.Statuses.locator [row (some `A.b)] m (ver "1.0.0") == none),
    ("index: --check reads index.json, then the feed (A3)", fun _ =>
      finish true (reads (.ok (some ib)) (.ok (some fb))) ==
          (["read:index.json", "read:lifecycle-v1.json", "out:index.json is current\n"], some 0) &&
        finish true (reads (.ok (some ib)) (.ok none)) ==
          (["read:index.json", "read:lifecycle-v1.json",
              "out:lifecycle-v1.json differs from the library\n"],
            some 1) &&
        finish true (reads (.ok (some ib)) (.ok (some ib))) ==
          (["read:index.json", "read:lifecycle-v1.json",
              "out:lifecycle-v1.json differs from the library\n"],
            some 1)),
    ("index: --check stops at a differing index.json; the feed is never read (A3)", fun _ =>
      finish true (reads (.ok (some fb)) (.ok (some fb))) ==
          (["read:index.json", "out:index.json differs from the library\n"], some 1) &&
        finish true (reads (.ok none) (.ok (some fb))) ==
          (["read:index.json", "out:index.json differs from the library\n"], some 1)),
    ("index: an unreadable feed → exit 2 naming it (A3)", fun _ =>
      finish true (reads (.ok (some ib)) (.error "Is a directory")) ==
        (["read:index.json", "read:lifecycle-v1.json",
            "err:Could not read lifecycle-v1.json: Is a directory.\n"],
          some 2)),
    ("index: index.json is replaced, then the feed; a failed second replace → exit 2 (A3)", fun _ =>
      let both := ["replace:index.json", "replace:lifecycle-v1.json"]
      finish false (replaces (.ok ())) ==
          (both ++ ["out:Wrote index.json (3 entries)\n"], some 0) &&
        finish false (replaces (.error "EISDIR")) ==
          (both ++ ["err:Could not finish writing lifecycle-v1.json: EISDIR.\n"], some 2))]

end LifecycleT
