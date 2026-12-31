import Tests.ShowT

namespace BriefT

open FvdepCore

def spec : Lean.Name := `Fvdep.Base64.Encode.V1_0_0.encode

def shape : Lean.Name × Lean.Name := (`Fvdep.Abi.V1_0_0, `Fvdep.Abi.V1_0_0.encoder)

def fnTemplate : List String :=
  ["import Impl", "import Fvdep.Base64.Encode.V1_0_0", "", "theorem Proof.encode_eq :",
    "    @Eq (type_of% @Fvdep.Base64.Encode.V1_0_0.encode) @Impl.encode",
    "      @Fvdep.Base64.Encode.V1_0_0.encode := by", "  sorry"]

def abiTemplate : List String :=
  ["import Impl", "import Fvdep.Abi.V1_0_0", "import Fvdep.Base64.Encode.V1_0_0", "",
    "theorem Proof.encode_eq :",
    "    @Eq (type_of% (@Fvdep.Abi.V1_0_0.encoder @Fvdep.Base64.Encode.V1_0_0.encode)) " ++
      "@Impl.encode",
    "      (@Fvdep.Abi.V1_0_0.encoder @Fvdep.Base64.Encode.V1_0_0.encode) := by", "  sorry"]

def entry (s : String) : List String :=
  ["[modules.\"base64.encode\"]", "version = \"1.0.0\"", s!"shape = \"{s}\"",
    "impl_modules = [\"Impl\"]", "proof_modules = [\"Proof\"]", "impl = \"Impl.encode\"",
    "proof = \"Proof.encode_eq\""]

/-- `base64.encode@1.0.0` resolved (the ABI shape when `abi`) + an index holding a notice of that
version + one of another. -/
def shown (abi : Bool) : Option (Index.IndexFile × Workflow.Report.Shown) := do
  let m ← Ids.ModuleId.parse "base64.encode"
  let v ← Ids.EntryVersion.parse "1.0.0"
  let w ← Ids.EntryVersion.parse "0.9.0"
  let o : Index.Operation :=
    ⟨m, v, String.ofList (List.replicate 64 'a'), [⟨"bits", .proven, []⟩], none⟩
  let ds :=
    ShowT.decls ++
      [⟨spec, .defn, [],
          ShowT.arrow (ShowT.listOf (ShowT.ty `UInt8)) (ShowT.listOf (ShowT.ty `Char)), none⟩]
  return (⟨Index.Command.toolchain, [o],
        [⟨.operation m, v, "bad", none⟩, ⟨.operation m, w, "old", none⟩], [], none⟩,
      ⟨o, spec, if abi then some shape else none, ds⟩)

/-- The `n` lines after `label`'s line. -/
def after (ls : List String) (label : String) (n : Nat) : List String :=
  ((ls.dropWhile (· != label)).drop 1).take n

/-- `brief` over scripted answers: the head (no project) + the snapshot `snap`. -/
def briefRun (target : String) (snap : Except Library.Refusal Oracle.Snap) :
    List String × Option UInt32 :=
  StatusT.trace
    (fun
      | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
      | .snapshot none _ => .snapshot snap
      | _ => .done)
    20 (Workflow.Report.briefPlan (fun _ => "") {} ⟨target, none, false⟩)

/-- `brief <target>` over ListT's operations: T1 answered, K2's discovery refused with `gone`. -/
def resolveRun (target : String) : List String × Option UInt32 :=
  match ListT.snapWith ListT.ops with
  | none => ([], none)
  | some s =>
    StatusT.trace
      (fun
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .workflow (.tools _) => .workflow (.tools (.ok "fp"))
        | .workflow (.closure _ _ _) => .workflow (.closure (.error "gone"))
        | _ => .done)
      20 (Workflow.Report.briefPlan (fun _ => "") {} ⟨target, none, false⟩)

def removedLine (ref id : String) : String :=
  s!"err:{ref} was removed from the library (last commit {CheckT.pin}). Run fvdep show {id} " ++
    "to see its versions.\n"

def cases : List (String × (Unit → Bool)) :=
  [("brief: the fn + abi templates = U7 S's statement, its type by type_of% (U8 R4)", fun _ =>
      Workflow.Report.briefTemplate "Fvdep.Base64.Encode.V1_0_0" spec none "Impl.encode"
            "Proof.encode_eq" ==
          fnTemplate &&
        Workflow.Report.briefTemplate "Fvdep.Base64.Encode.V1_0_0" spec (some shape) "Impl.encode"
            "Proof.encode_eq" ==
          abiTemplate),
    ("brief: the names (the spec's last component) + the fvdep.toml entries (U8 R4)", fun _ =>
      Workflow.Report.briefNames spec == ("Impl.encode", "Proof.encode_eq") &&
        match shown false with
        | some (_, x) =>
          Workflow.Report.briefEntry x.op .fn "Impl.encode" "Proof.encode_eq" == entry "fn" &&
            Workflow.Report.briefEntry x.op .abi "Impl.encode" "Proof.encode_eq" == entry "abi"
        | none => false),
    ("brief: the lines — the statement + the version's notice, the steps, the rules, fn alone " ++
        "without an ABI shape (U8 R4)",
      fun _ =>
      match shown false with
      | some (i, x) =>
        let ls := Workflow.Report.briefLines i x
        ls.take 3 ==
            ["base64.encode@1.0.0",
              "spec: Fvdep.Base64.Encode.V1_0_0.encode : List UInt8 → List Char",
              "notice: retracted (bad); no replacement"] &&
          ls.contains
            ("5. Run fvdep check base64.encode. When it prints PROVEN, run fvdep lock to " ++
              "record the result.") &&
          ls.contains
            ("Rules for the implementation (implementation profile " ++ Profile.profileId ++
              "):") &&
          after ls "Shape fn (a Lean function): Proof.lean" 7 == fnTemplate &&
          after ls "Shape fn (a Lean function): fvdep.toml" 7 == entry "fn" &&
          !ls.any (·.startsWith "Shape abi") &&
          !ls.any (·.startsWith "abi:") &&
          !ls.contains "notice: retracted (old); no replacement"
      | none => false),
    ("brief: with an ABI shape — its line + its fn and abi blocks (U8 R4)", fun _ =>
      match shown true with
      | some (i, x) =>
        let ls := Workflow.Report.briefLines i x
        ls.take 3 ==
            ["base64.encode@1.0.0",
              "spec: Fvdep.Base64.Encode.V1_0_0.encode : List UInt8 → List Char",
              "abi: Fvdep.Abi.V1_0_0.encoder (its type uses a form fvdep cannot print)"] &&
          after ls "Shape fn (a Lean function): Proof.lean" 7 == fnTemplate &&
          after ls "Shape abi (a C library): Proof.lean" 8 == abiTemplate &&
          after ls "Shape abi (a C library): fvdep.toml" 7 == entry "abi" &&
          ls.getLast? == some "proof = \"Proof.encode_eq\""
      | none => false),
    ("brief: an unknown version = R3's line; a target outside ModuleRef = usage before any read " ++
        "(U8 R4)",
      fun _ =>
      match ListT.snapWith ListT.ops with
      | none => false
      | some s =>
        briefRun "base64.encode@9.9.9" (.ok s) ==
            (["err:base64.encode@9.9.9 is no operation of library commit " ++ CheckT.pin ++ "\n"],
              some 2) &&
          briefRun "npm:base64-js@1.5.1" (.error (.never "unused")) ==
            (["err:npm:base64-js@1.5.1 is no operation id\n"], some 2)),
    ("brief: a removed version (given, or the id's only record) = its usage line with the fix " ++
        "(U8 R4)",
      fun _ =>
      match ShowT.removedSnap with
      | none => false
      | some s =>
        briefRun "base64.decode@1.0.0" (.ok s) ==
            ([removedLine "base64.decode@1.0.0" "base64.decode"], some 2) &&
          briefRun "base64.decode" (.ok s) ==
            ([removedLine "base64.decode@1.0.0" "base64.decode"], some 2)),
    ("brief: no version = the latest (1.0.10 after 1.0.2); a discovery fault names it (U8 R4)",
      fun _ =>
      resolveRun "base64.encode" ==
        (["tools", "closure:0", "err:infra io: base64.encode@1.0.10: the library: gone\n"],
          some 2))]

end BriefT
