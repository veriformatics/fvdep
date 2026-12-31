import Tests.ProfileReportT

namespace OracleProfileT

open Lean FvdepCore FvdepCore.Protocol FvdepCore.Oracle FvdepCore.Oracle.Command FvdepCore.Index

/-- A batch run's effects as texts: each evaluation's operation + requests, stderr, stdout. -/
def traceB (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .evaluate _ d b _ =>
        ["eval:" ++ (if (d.splitOn "stepModel").length == 2 then "step" else "combine") ++ ":" ++
            Index.Command.textOfBytes b]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ Index.Command.textOfBytes b]
      | _ => []
    let (ws, r) := traceB answer n (k (answer e))
    (w ++ ws, r)

def sigStep : Sig := ⟨"step", [.nat], .plain .nat⟩

def sigComb : Sig := ⟨"combine", [.nat, .nat], .plain .nat⟩

def parts : List Part :=
  [⟨sigStep, `M.stepModel, "evaluate step"⟩, ⟨sigComb, `M.combModel, "evaluate combine"⟩]

def req (op : String) (args : List Nat) : String :=
  "{\"args\":[" ++ ",".intercalate (args.map toString) ++ "],\"op\":\"" ++ op ++ "\"}"

def w1 (args : List Nat) : String := Wire.encodeArgs (args.map Val.nat) ++ "\n"

def line (n : Nat) : String := Wire.printResult (.nat n) ++ "\n"

def rep (r : Reply) : String := Index.Command.textOfBytes (encodeReply r)

/-- Each step answers by its requests (the table's reply text or fault), else a malformed line. -/
def answerB (table : List (String × Except Cause String)) : Eff → Response
  | .evaluate _ _ b _ =>
    match table.find? (·.1 == Index.Command.textOfBytes b) with
    | some (_, .ok t) => .evaluate (.ok t.toUTF8)
    | some (_, .error c) => .evaluate (.error c)
    | none => .evaluate (.ok "ok n:x\n".toUTF8)
  | _ => .done

def batch (lim : Limits) (ls : List String) (table : List (String × Except Cause String)) :
    List String × Option UInt32 :=
  traceB (answerB table) 50
    (onBatch lim `M parts "/v" (.stdin (.bytes (String.join (ls.map (· ++ "\n"))).toUTF8)))

def same (a b : Except String (Nat × List Val)) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

/-- An entry decoded as the row `r` (statuses aside). -/
def entryOf (r : ProfileRow) : Registry.ProfileEntry :=
  { module := nameOf r.module
    id := r.id
    version := toString r.version
    artifact := r.artifact
    runtime := r.runtime
    options := r.options
    notes := r.notes
    operations :=
      r.operations.map fun o =>
        { name := o.name
          api := o.api
          contract := Index.contractText o.contract
          model := nameOf o.model
          modelSays := o.modelSays
          domain := nameOf o.domain
          domainSays := o.domainSays
          input := nameOf o.input
          output := nameOf o.output
          adapterSays := o.adapterSays
          samples := `X.samples
          claim := nameOf o.exact.claim
          deviations :=
            o.deviations.map fun d =>
              ⟨d.name, d.says, `G.guard, `G.behaviour, `G.witness, nameOf d.witness.claim⟩ }
    uncovered := r.uncovered }

def opsOf (e : Registry.ProfileEntry) (f : List Registry.ProfileOp → List Registry.ProfileOp) :
    Registry.ProfileEntry := { e with operations := f e.operations }

/-- `f` on the first operation alone. -/
def flipOp (e : Registry.ProfileEntry) (f : Registry.ProfileOp → Registry.ProfileOp) :
    Registry.ProfileEntry := opsOf e fun os =>
    match os with
    | o :: rest => f o :: rest
    | [] => []

/-- `f` on the first operation's deviations. -/
def flipDev (e : Registry.ProfileEntry) (f : Registry.ProfileDev → Registry.ProfileDev) :
    Registry.ProfileEntry := flipOp e fun o => { o with deviations := o.deviations.map f }

/-- A published row of two operations, each with one deviation, an option + a note. -/
def rowD : Option ProfileRow := do
  let r ← ProfileReportT.row .published "npm:a@1" "A" "1.0.0" ["encode", "decode"] ["x"]
  let dev : DevRow := ⟨"nul-byte", "a NUL byte differs", ProfileReportT.st "P.encode.nul"⟩
  return { r with
      options := ["o1"]
      notes := ["n1"]
      operations := r.operations.map fun o => { o with deviations := [dev] } }

def cases : List (String × (Unit → Bool)) :=
  [("oracle C4: one step per operation with a valid request (record order), the replies merged " ++
        "by position, one write",
      fun _ =>
      batch {} [req "step" [2], req "combine" [1, 2], req "nope" [0], req "step" [3]]
          [(w1 [2] ++ w1 [3], .ok (line 22 ++ line 23)), (w1 [1, 2], .ok (line 3))] ==
        (["eval:step:" ++ w1 [2] ++ w1 [3], "eval:combine:" ++ w1 [1, 2],
            "bytes:" ++ rep (.ok (.nat 22)) ++ rep (.ok (.nat 3)) ++ rep (.invalid "unknown op") ++
              rep (.ok (.nat 23))],
          some 0)),
    ("oracle C4: no step for a partition without a valid request; an all-refused batch runs none",
      fun _ =>
      batch {} [req "combine" [1, 2]] [(w1 [1, 2], .ok (line 3))] ==
          (["eval:combine:" ++ w1 [1, 2], "bytes:" ++ rep (.ok (.nat 3))], some 0) &&
        batch {} [req "nope" [1], "{"] [] ==
          (["bytes:" ++ rep (.invalid "unknown op") ++ rep (.invalid "not a JSON text")], some 0)),
    ("oracle C4: a later step's malformed reply names its operation + rank; no reply leaves",
      fun _ =>
      batch {} [req "step" [2], req "combine" [1, 2]] [(w1 [2], .ok (line 22))] ==
          (["eval:step:" ++ w1 [2], "eval:combine:" ++ w1 [1, 2],
              "err:infra io: oracle, evaluate combine: the driver's reply 1 is malformed\n"],
            some 2) &&
        batch {} [req "step" [2], req "combine" [1, 2]] [(w1 [2], .ok (line 22 ++ line 9))] ==
          (["eval:step:" ++ w1 [2],
              "err:infra io: oracle, evaluate step: the driver's reply 2 is malformed\n"],
            some 2)),
    ("oracle C4: a step's fault ends the command before the next step", fun _ =>
      batch {} [req "step" [2], req "combine" [1, 2]] [(w1 [2], .error ⟨.io, "x"⟩)] ==
        (["eval:step:" ++ w1 [2], "err:infra io: oracle, evaluate step: x\n"], some 2)),
    ("oracle C4: the batch budget covers every partition's replies, charged before the next step",
      fun _ =>
      let tbl := [(w1 [2], .ok (line 22)), (w1 [1, 2], .ok (line 3))]
      batch { batchBytes := 10 } [req "step" [2], req "combine" [1, 2]] tbl ==
          (["eval:step:" ++ w1 [2], "eval:combine:" ++ w1 [1, 2],
              "err:infra io: oracle, output: the encoded batch exceeds 10 bytes\n"],
            some 2) &&
        batch { batchBytes := 9 } [req "step" [2], req "combine" [1, 2]] tbl ==
          (["eval:step:" ++ w1 [2],
              "err:infra io: oracle, output: the encoded batch exceeds 9 bytes\n"],
            some 2) &&
        batch { batchBytes := 19 } [req "step" [2], req "combine" [1, 2]] tbl ==
          (["eval:step:" ++ w1 [2], "eval:combine:" ++ w1 [1, 2],
              "bytes:" ++ rep (.ok (.nat 22)) ++ rep (.ok (.nat 3))],
            some 0)),
    ("oracle C4: the staging budget covers every partition; the first line passing it names it",
      fun _ =>
      let n := (w1 [2]).utf8ByteSize + (w1 [1, 2]).utf8ByteSize - 1
      batch { stagingBytes := n } [req "step" [2], req "combine" [1, 2]] [] ==
        (["err:infra io: oracle, input: the staged requests.txt exceeds " ++ toString n ++
              " bytes\n"],
          some 2)),
    ("oracle C4: the dispatch — decodeRequest's reasons per operation; one signature = " ++
        "decodeRequest",
      fun _ =>
      let sigs := [sigStep, sigComb]
      let ls :=
        [req "combine" [1], "{\"args\":[\"2\"],\"op\":\"step\"}", req "nope" [1], "{",
          "{\"op\":\"step\"}", req "combine" [1, 2], req "step" [5]]
      let want : List (Except String (Nat × List Val)) :=
        [.error "wrong number of arguments", .error "an argument outside its encoding",
          .error "unknown op", .error "not a JSON text",
          .error "not an object with exactly `args` + `op`", .ok (1, [.nat 1, .nat 2]),
          .ok (0, [.nat 5])]
      (ls.zip want).all (fun (l, w) => same (decodeAmong sigs l.toUTF8) w) &&
        ls.all fun l =>
          same (decodeAmong [sigComb] l.toUTF8)
            ((decodeRequest sigComb l.toUTF8).map fun x => (0, x))),
    ("oracle C4: the merge puts each partition's replies at its requests' positions", fun _ =>
      let a : Reply := .ok (.nat 1)
      let b : Reply := .ok (.nat 2)
      let c : Reply := .err
      interleave [.valid 1, .invalid "x", .valid 0, .valid 1] [[a], [b, c]] ==
        [b, .invalid "x", a, c]),
    ("oracle C4: the models export's roots = each model once, record order", fun _ =>
      let op (m : Name) : Registry.ProfileOp := ⟨"o", "", "", m, "", `d, "", `i, `o, "", `s, `c, []⟩
      modelRoots [op `A, op `B, op `A, op `C] == [`A, `B, `C]),
    ("oracle C4: E3's projection — every represented field, claim names + order + count included",
      fun _ =>
      match rowD with
      | none => false
      | some r =>
        let e := entryOf r
        let other : Name := `Other.n
        sameEntry r e &&
          [{ e with module := other }, { e with id := "npm:b@1" }, { e with version := "1.0.1" },
                { e with artifact := "x" }, { e with runtime := "x" }, { e with options := [] },
                { e with notes := [] }, { e with uncovered := [] }, opsOf e fun os => os.reverse,
                opsOf e fun os => os ++ os, flipOp e fun o => { o with name := "x" },
                flipOp e fun o => { o with api := "x" },
                flipOp e fun o => { o with contract := "base64.encode@1.0.9" },
                flipOp e fun o => { o with model := other },
                flipOp e fun o => { o with modelSays := "x" },
                flipOp e fun o => { o with domain := other },
                flipOp e fun o => { o with domainSays := "x" },
                flipOp e fun o => { o with input := other },
                flipOp e fun o => { o with output := other },
                flipOp e fun o => { o with adapterSays := "x" },
                flipOp e fun o => { o with claim := other },
                flipOp e fun o =>
                  { o with model := .str .anonymous (Package.Grammar.nameText o.model) },
                flipOp e fun o => { o with deviations := [] },
                flipOp e fun o => { o with deviations := o.deviations ++ o.deviations },
                flipDev e fun d => { d with name := "x" },
                flipDev e fun d => { d with says := "x" },
                flipDev e fun d => { d with claim := other }].all
            fun x => !sameEntry r x),
    ("oracle C4: a profile target's row — an emptied entry + an unknown version refused before " ++
        "any discovery; a listed one reaches the discovery",
      fun _ =>
      match ProfileReportT.snap2 with
      | none => false
      | some s =>
        let run (t : String) : List String × Option UInt32 :=
          match Target.parse t with
          | some tgt =>
            StatusT.trace (OracleT.answering s) 50 (Command.plan (fun _ => "") {} tgt none)
          | none => ([], none)
        let names (t : String) : List String × Option UInt32 :=
          match Target.parse t with
          | some tgt =>
            OracleT.trace (OracleT.answering s) 50 (Command.plan (fun _ => "") {} tgt none)
          | none => ([], none)
        run "npm:b@1@1.1.0" == (["err:npm:b@1@1.1.0 lists no operations\n"], some 2) &&
          names "npm:b@1@1.1.0" == (["project", "snapshot", "err"], some 2) &&
          run "npm:a@1@9.9.9" ==
            (["err:unknown target npm:a@1@9.9.9: the library snapshot " ++ s.commit ++
                  " does not list it\n"],
              some 2) &&
          names "npm:a@1@1.0.0" == (["project", "snapshot", "closure", "err"], some 2) &&
          names "npm:a@1@1.1.0" == (["project", "snapshot", "closure", "err"], some 2))]

end OracleProfileT
