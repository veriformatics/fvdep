import Tests.ListT

namespace ShowT

open FvdepCore

/-- An export declaration of a type former \`n : Type → Type\` (explicit or implicit binder). -/
def former (n : Lean.Name) (bi : Lean.BinderInfo := .default) : Export.Decl :=
  ⟨n, .induct, [], .forallE `α (.sort (.succ .zero)) (.sort (.succ .zero)) bi, none⟩

def ty (n : Lean.Name) : Lean.Expr := .const n []

def arrow (a b : Lean.Expr) : Lean.Expr := .forallE `x a b .default

def decls : List Export.Decl := [former `List, former `Option, former `Foo .implicit]

def listOf (e : Lean.Expr) : Lean.Expr := .app (ty `List) e

/-- \`show\` over scripted answers: the head (no project) + the snapshot \`snap\`. -/
def showRun (target : String) (snap : Except Library.Refusal Oracle.Snap) :
    List String × Option UInt32 :=
  StatusT.trace
    (fun
      | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
      | .snapshot none _ => .snapshot snap
      | _ => .done)
    20 (Workflow.Report.showPlan (fun _ => "") {} ⟨target, none, false⟩)

/-- The index with \`base64.decode@1.0.0\` removed (its notice beside it) + ListT's operations. -/
def removedSnap : Option Oracle.Snap :=
  match Ids.ModuleId.parse "base64.decode", Ids.EntryVersion.parse "1.0.0",
    Ids.Commit.parse CheckT.pin with
  | some m, some v, some c =>
    match
      Index.encodeIndex
        ⟨Index.Command.toolchain, ListT.ops, [⟨.operation m, v, "gone", none⟩],
          [⟨.operation m, v, String.ofList (List.replicate 64 'b'), c, Index.Command.toolchain⟩],
          none⟩ with
    | .ok idx => some (CheckT.snapOf idx)
    | .error _ => none
  | _, _, _ => none

/-- R3's lines over a synthetic resolution: the spec (printed), the ABI shape (outside the printer),
the versions (the active one + a removed one), a proven, an open + a trusting obligation, the compat
edge, the version's notice (the other version's left out). -/
def shownCase : Bool :=
  match Ids.ModuleId.parse "base64.encode", Ids.EntryVersion.parse "1.0.0",
    Ids.EntryVersion.parse "1.1.0", Ids.Commit.parse CheckT.pin with
  | some m, some v0, some v1, some c =>
    let o : Index.Operation :=
      ⟨m, v1, String.ofList (List.replicate 64 'a'),
        [⟨"bits", .proven, []⟩, ⟨"length", .«open», []⟩, ⟨"extra", .trusts, ["Foo.ax", "Bar.ax"]⟩],
        some ⟨v0, .proven, []⟩⟩
    let i : Index.IndexFile :=
      ⟨Index.Command.toolchain, [o],
        [⟨.operation m, v1, "bad", some v0⟩, ⟨.operation m, v0, "old", none⟩],
        [⟨.operation m, v0, String.ofList (List.replicate 64 'b'), c, Index.Command.toolchain⟩],
        none⟩
    let ds :=
      decls ++
        [⟨`Spec.encode, .defn, [], arrow (listOf (ty `UInt8)) (listOf (ty `Char)), none⟩,
          ⟨`Abi.encoder, .defn, [], .forallE `n (ty `Nat) (.bvar 0) .default, none⟩]
    Workflow.Report.shownLines i ⟨o, `Spec.encode, some (`Abi, `Abi.encoder), ds⟩ ==
      ["base64.encode@1.1.0", "spec: Spec.encode : List UInt8 → List Char",
        "abi: Abi.encoder (its type uses a form fvdep cannot print)",
        "versions: 1.1.0, 1.0.0 (removed)", "obligation bits: proven", "obligation length: open",
        "obligation extra: trusts Foo.ax, Bar.ax", "compat: equals 1.0.0 (proven)",
        "notice: retracted (bad); replacement 1.0.0"]
  | _, _, _, _ => false

/-- \`show <target>\` over the snapshot of ListT's operations: T1 answered, K2's discovery refused
with \`gone\` (the trace names the operation the lookup resolved). -/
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
      20 (Workflow.Report.showPlan (fun _ => "") {} ⟨target, none, false⟩)

/-- `show` or `brief` of `base64.encode` over ListT's operations, T1 refused. -/
def t1Run (cmd : String) : List String × Option UInt32 :=
  match ListT.snapWith ListT.ops with
  | none => ([], none)
  | some s =>
    StatusT.trace
      (fun
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .workflow (.tools _) => .workflow (.tools (.error ⟨.toolMissing, "bwrap is missing"⟩))
        | _ => .done)
      20
      (if cmd == "show" then
        Workflow.Report.showPlan (fun _ => "") {} ⟨"base64.encode", none, false⟩
      else Workflow.Report.briefPlan (fun _ => "") {} ⟨"base64.encode", none, false⟩)

def cases : List (String × (Unit → Bool)) :=
  [("show: the printer — arrows, applications, a parenthesized domain + argument (U8 R3)", fun _ =>
      let ds := decls
      Workflow.Report.typeText ds (arrow (listOf (ty `UInt8)) (listOf (ty `Char))) ==
          some "List UInt8 → List Char" &&
        Workflow.Report.typeText ds
            (arrow (listOf (ty `Char)) (.app (ty `Option) (listOf (ty `UInt8)))) ==
          some "List Char → Option (List UInt8)" &&
        Workflow.Report.typeText ds
            (arrow (arrow (listOf (ty `UInt8)) (listOf (ty `Char)))
              (arrow (ty `ByteArray) (ty `ByteArray))) ==
          some "(List UInt8 → List Char) → ByteArray → ByteArray" &&
        Workflow.Report.typeText ds (.sort .zero) == some "Prop"),
    ("show: the printer — an implicit head = @, a constant outside the export = @ (U8 R3)", fun _ =>
      Workflow.Report.typeText decls (.app (ty `Foo) (ty `UInt8)) == some "@Foo UInt8" &&
        Workflow.Report.typeText [] (listOf (ty `UInt8)) == some "@List UInt8"),
    ("show: the printer declines a dependent binder, a literal, a lambda (U8 R3)", fun _ =>
      (Workflow.Report.typeText decls (.forallE `n (ty `Nat) (.bvar 0) .default)).isNone &&
        (Workflow.Report.typeText decls (.lit (.natVal 8))).isNone &&
        (Workflow.Report.typeText decls (.lam `x (ty `Nat) (.bvar 0) .default)).isNone &&
        (Workflow.Report.typeText decls (.forallE `x (ty `Nat) (ty `Nat) .implicit)).isNone),
    ("show: the target grammar — <id>, <id>@<ver>, a profile target, malformed (U8 R3, U10 C1)",
      fun _ =>
      (match Workflow.Report.Target.parse "base64.encode" with
        | some (.op _ none) => true
        | _ => false) &&
        (match Workflow.Report.Target.parse "base64.encode@1.0.10" with
        | some (.op _ (some v)) => toString v == "1.0.10"
        | _ => false) &&
        ["npm:base64-js@1.5.1", "npm:@scope/name@1.0.0", "npm:semver@7.7.3@1.0.0"].all
          (fun t =>
            match Workflow.Report.Target.parse t with
            | some (.profile p) => toString p == t
            | _ => false) &&
        ["base64.encode@1.0", "a@b@c", "x:", "a b:c", "npm:base64-js@", ":x", "npm:base64-js",
              "npm:@scope/name"].all
          fun t => (Workflow.Report.Target.parse t).isNone),
    ("show: an unknown version = its usage line, exit 2; a profile target = unknown target (U8 R3)",
      fun _ =>
      match ListT.snapWith ListT.ops with
      | none => false
      | some s =>
        showRun "base64.encode@9.9.9" (.ok s) ==
            (["err:base64.encode@9.9.9 is no operation of library commit " ++ CheckT.pin ++ "\n"],
              some 2) &&
          showRun "npm:base64-js@1.5.1" (.ok s) ==
            (["err:unknown target npm:base64-js@1.5.1: the library snapshot " ++ CheckT.pin ++
                  " does not list it\n"],
              some 2)),
    ("show: a malformed target = its usage line before any read, exit 2 (U8 R3)", fun _ =>
      showRun "base64.encode@x" (.error (.never "unused")) ==
        (["err:base64.encode@x is no operation id or profile target\n"], some 2)),
    ("show: a removed version = its record + notice + the id's versions, exit 0; no " ++
        "version + no operation = the latest removed record (U8 R3)",
      fun _ =>
      match removedSnap with
      | none => false
      | some s =>
        let want :=
          (["out:base64.decode@1.0.0 (removed)\n" ++ "removed: digest " ++
                String.ofList (List.replicate 64 'b') ++
                ", toolchain " ++
                Index.Command.toolchain ++
                ", last commit " ++
                CheckT.pin ++
                "\n" ++
                "versions: 1.0.0 (removed)\n" ++
                "notice: retracted (gone); no replacement\n"],
            some 0)
        showRun "base64.decode@1.0.0" (.ok s) == want && showRun "base64.decode" (.ok s) == want),
    ("show: the lines — spec, an unprintable ABI type, versions, statuses, compat, the " ++
        "version's notice (U8 R3)",
      fun _ => shownCase),
    ("show: no version = the latest (1.0.10 after 1.0.2); a discovery fault names it (U8 R3)",
      fun _ =>
      resolveRun "base64.encode" ==
          (["tools", "closure:0", "err:infra io: base64.encode@1.0.10: the library: gone\n"],
            some 2) &&
        resolveRun "base64.encode@1.0.2" ==
          (["tools", "closure:0", "err:infra io: base64.encode@1.0.2: the library: gone\n"],
            some 2)),
    ("show + brief: T1's failure is a stage's failure, naming the target (U8 R3, R4)", fun _ =>
      let want : List String × Option UInt32 :=
        (["tools", "err:infra tool_missing: base64.encode@1.0.10: bwrap is missing\n"], some 2)
      t1Run "show" == want && t1Run "brief" == want)]

end ShowT
