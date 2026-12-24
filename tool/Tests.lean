import Fvdep.Profile.V1_0_0
import FvdepCore
import FvdepCore.Lifecycle.Transport
import FvdepCore.Oracle
import FvdepCore.Profile.Record
import FvdepCore.Scan.Cargo
import FvdepCore.Scan.Graph
import FvdepCore.Scan.Lake
import FvdepCore.Scan.Npm
import FvdepCore.Scan.Pnpm
import FvdepCore.Scan.Rows
import FvdepCore.Scan.Sri
import FvdepCore.Scan.Toml
import FvdepCore.Scan.Uv
import FvdepCore.Scan.Yaml
import FvdepCore.Workflow.Adapter
import FvdepIO.Admit
import FvdepIO.Admit.Driver
import FvdepIO.CLib
import FvdepIO.Grow
import FvdepIO.Judge
import FvdepIO.Library
import FvdepIO.Phase
import FvdepIO.Profile
import FvdepIO.Project
import FvdepIO.Sha256
import FvdepIO.Snapshot
import FvdepIO.Step
import FvdepIO.Toml
import FvdepIO.Toolchain
import FvdepIO.Workflow

/-! `lake test` driver (contract U1 K3): PASS/FAIL per case, the slowest case, exit = failures.
Generated cases use a fixed seed (printed; `FVDEP_TEST_SEED` overrides it for exploration), so a
red reruns from committed state. -/

open FvdepCore.Cli

/-- One case: name, verdict, wall-clock (ms). -/
structure Result where
  name : String
  ok : Bool
  ms : Nat

def check (name : String) (ok : Unit → Bool) : IO Result := do
  let t0 ← IO.monoMsNow
  let held := ok ()
  let t1 ← IO.monoMsNow
  IO.println s!"{if held then "PASS" else "FAIL"} {name}"
  return ⟨name, held, t1 - t0⟩

/-- An exception = FAIL (its message on stderr), never an aborted run. -/
def checkIO (name : String) (ok : IO Bool) : IO Result := do
  let t0 ← IO.monoMsNow
  let held ←
    try
      ok
    catch e =>
      IO.eprintln s!"{name}: {e}"
      pure false
  let t1 ← IO.monoMsNow
  IO.println s!"{if held then "PASS" else "FAIL"} {name}"
  return ⟨name, held, t1 - t0⟩

/-- splitmix64: next output + next state. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- Tokens near the grammar's edges: real names, case + spacing variants, options, empties. -/
def tokens : Array String :=
  #["help", "--help", "--version", "-h", "-v", "version", "check", "--json", "", " ", "HELP",
    "help ", "--", "-", "fvdep", "--version=1", "--Help", "x", "oracle"]

/-- `count` argument lists of 0–3 tokens from `seed`. -/
def argLists (seed : UInt64) (count : Nat) : List (List String) :=
  Id.run do
    let mut s := seed
    let mut out := []
    for _ in [0:count] do
      let (r, s') := splitmix s
      s := s'
      let mut args := []
      for _ in [0:(r % 4).toNat] do
        let (t, s'') := splitmix s
        s := s''
        args := tokens[(t % tokens.size.toUInt64).toNat]! :: args
      out := args :: out
    return out

/-- The contract's outcome for `args` (K2 + `docs/interface.md` §1: a command's own usage for its
lines, U5b O1 + U8 C1), stated as a table. -/
def expected (args : List String) : Outcome :=
  if args == ["--version"] then ⟨s!"fvdep {Fvdep.version}\n", "", 0⟩
  else
    if [["--help"], ["help"], ["help", "help"], ["help", "--help"]].contains args then
      ⟨usage, "", 0⟩
    else
      if [["oracle", "--help"], ["help", "oracle"]].contains args then
        ⟨FvdepCore.Oracle.Command.usage, "", 0⟩
      else
        if [["check", "--help"], ["help", "check"]].contains args then
          ⟨FvdepCore.Workflow.Check.usage, "", 0⟩
        else
          if args.head? == some "oracle" then ⟨"", FvdepCore.Oracle.Command.usage, 2⟩
          else
            if args.head? == some "check" then ⟨"", FvdepCore.Workflow.Check.usage, 2⟩
            else ⟨"", usage, 2⟩

/-! Core regressions (contract U2 E3, E5, P7, P9): named cases from reviewer-2's counterexamples. -/

namespace Core

open FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status

def seg : Seg := ⟨⟨0, by decide⟩, []⟩

def modId : ModuleId := ⟨seg, seg, []⟩

def commit : Commit := ⟨List.replicate 40 ⟨0, by decide⟩, by decide⟩

def decl : Decl := ⟨modId, ⟨1, 0, 0⟩, some .fn, .proof, some "Impl.f", some "Proof.eq", none⟩

def request : RequestKey := ⟨decl, "spec", some "impl", some "proof", none⟩

def profile : Profile := ⟨"qualified-v1", ["propext", "Classical.choice", "Quot.sound"]⟩

def key : ChallengeKey := ⟨request, commit, profile, "statement"⟩

/-- Phases 0–2 passed; the statement did not match. -/
def statementFailed : List Observation :=
  [Obs.implProfile none, .phase1 (.ok "e1"), .phase2 "e1" (.ok "e2"),
        .statement "e1" "e2" false].map
    fun o => ⟨key, o⟩

def base : FvdepCore.Evidence.Result := result key statementFailed

def diffKey : ChallengeKey :=
  { key with
    request :=
      { request with
        decl :=
          { decl with
            kind := .differential
            shape := none
            impl := none
            proof := none
            adapter := some ["adapter"] }
        implSources := none
        proofSources := none
        adapter := some "adapter" } }

def comparison : Observation :=
  ⟨diffKey, .compare "adapter" "encode" "00" (.mismatch "wrong" "right")⟩

def common : Common := ⟨request, commit, profile.id, .required, "now"⟩

/-- An empty manifest + a lock with one entry: the files disagree. -/
def emptyManifest : Manifest := ⟨commit, []⟩

def extraLock : Lock := ⟨commit, [.proof common "e1" "e2"]⟩

def outOfDateNamed : LockState → Bool
  | .outOfDate cs => !cs.isEmpty
  | _ => false

def cases : List (String × (Unit → Bool)) :=
  [("core: a failed statement is NOT PROVEN with statement_mismatch", fun _ =>
      match base with
      | .verdict .notProven rs => rs.any (·.code == .statementMismatch)
      | _ => false),
    ("core E3: an observation bound to other exports never changes the result", fun _ =>
      result key (statementFailed ++ [⟨key, .graph "other-e1" "other-e2" true⟩]) == base),
    ("core E5: a protocol violation keeps the failed phase's reasons", fun _ =>
      match base, result key (statementFailed ++ [⟨key, .graph "e1" "e2" true⟩]) with
      | .verdict .notProven rs, .infra cause ns => cause.code == .internal && ns == rs
      | _, _ => false),
    ("core E3: an identical comparison counts once", fun _ =>
      result diffKey [comparison, comparison] == result diffKey [comparison]),
    ("core P7: files that disagree → development status exit 1, no manifest module too", fun _ =>
      statusExit .development emptyManifest extraLock ⟨[]⟩ [] == .negative),
    ("core P7: files that disagree → required status exit 1, no manifest module too", fun _ =>
      statusExit .required emptyManifest extraLock ⟨[]⟩ [] == .negative),
    ("core P9: an export-only lock difference names its change", fun _ =>
      outOfDateNamed (lockState (some (.proof common "e1" "e2")) (.proof common "e1'" "e2"))),
    ("core P9: a policy-only lock difference names its change", fun _ =>
      outOfDateNamed
        (lockState (some (.proof common "e1" "e2"))
          (.proof { common with policy := .development } "e1" "e2")))]

end Core

/-! Compiled-code smoke for the JSON codec (contract U3 J3, J5): the proofs cover the definitions,
these run the compiled C, incl. the error-path loops over 10^6 siblings (stack safety). -/

namespace Json

open FvdepCore.Json

def text (s : String) : ByteArray := s.toUTF8

/-- `decode` names this duplicate-key site. -/
def siteIs (s : String) (site : List PathSeg × String) : Bool :=
  match decode (text s) with
  | .error (.duplicateKey got) => got == site
  | _ => false

/-- 10^6 integers, then an object repeating a key. -/
def longArray : String :=
  "[" ++ String.intercalate "," (List.replicate 1000000 "0") ++ ",{\"a\":1,\"a\":2}]"

/-- An object with 10^6 distinct keys + one late repeat of `k500000`. -/
def flatObject : String :=
  "{" ++ String.intercalate "," ((List.range 1000000).map fun i => s!"\"k{i}\":0") ++
    ",\"k500000\":1}"

def cases : List (String × (Unit → Bool)) :=
  [("json: J3 site example 1: {\"a\":{\"b\":1,\"b\":2},\"a\":3} → ([], a)", fun _ =>
      siteIs "{\"a\":{\"b\":1,\"b\":2},\"a\":3}" ([], "a")),
    ("json: J3 site example 2 → ([1], c)", fun _ =>
      siteIs "[{\"x\":1},{\"y\":1,\"y\":2,\"c\":3,\"c\":4}]" ([.index 1], "c")),
    ("json: a nested site names its key + index path", fun _ =>
      siteIs "{\"p\":[{\"q\":{\"z\":0,\"z\":1}}]}" ([.key "p", .index 0, .key "q"], "z")),
    ("json: an escaped alias repeats its key", fun _ => siteIs "{\"a\":1,\"\\u0061\":2}" ([], "a")),
    ("json: decode → canonical value; print → canonical text; decode ∘ print = id", fun _ =>
      match decode (text "{ \"b\" : [1, -2, \"\\u00e9\"], \"a\" : null }") with
      | .ok v =>
        (print v).data == (text "{\"a\":null,\"b\":[1,-2,\"é\"]}").data &&
          match decode (print v) with
          | .ok w => w == v
          | .error _ => false
      | .error _ => false),
    ("json: a site after 10^6 array elements (no stack overflow)", fun _ =>
      siteIs longArray ([.index 1000000], "a")),
    ("json: a late repeat among 10^6 object keys", fun _ => siteIs flatObject ([], "k500000"))]

end Json

/-! Compiled-code smoke for the documents (contract U3 D1, D3–D6, D8): the proofs cover the
definitions, these run the compiled C, incl. a 10^4-receipt lock (walk + extraction + sort). -/

namespace Doc

open FvdepCore.Json FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Doc

def mid (s : String) : ModuleId := (ModuleId.parse s).getD Core.modId

def ver : EntryVersion := (EntryVersion.parse "1.0.0").getD ⟨0, 0, 0⟩

def cm : Commit := (Commit.parse (String.ofList (List.replicate 40 'a'))).getD Core.commit

def d64 (c : Char) : String := String.ofList (List.replicate 64 c)

def proofReceipt (m : String) : Receipt :=
  .proof
    ⟨⟨⟨mid m, ver, some .fn, .proof, some "Impl.f", some "Proof.eq", none⟩, d64 'a', some (d64 'b'),
        some (d64 'c'), none⟩,
      cm, "qualified-v1", .required, "2026-11-14T00:00:00Z"⟩
    (d64 'd') (d64 'e')

def diffReceipt (m : String) : Receipt :=
  .differential
    ⟨⟨⟨mid m, ver, none, .differential, none, none, some ["python3", "", "a.py"]⟩, d64 'a', none,
        none, some (d64 'f')⟩,
      cm, "qualified-v1", .development, "2026-11-14T00:00:00Z"⟩

/-- Alternating proof + differential receipts for the module ids. -/
def lockOf (ms : List String) : Lock :=
  ⟨cm, ms.zipIdx.map fun (m, i) => if i % 2 == 0 then proofReceipt m else diffReceipt m⟩

/-- `m00000.op`, `m00001.op`, …: zero-padded, so byte order = index order. -/
def ids (n : Nat) : List String :=
  (List.range n).map fun i =>
    let s := toString i
    "m" ++ String.ofList (List.replicate (5 - s.length) '0') ++ s ++ ".op"

/-- U8 A1: `lockOf ms` with every receipt under U7's verification profile id. -/
def profLock (p : String) (ms : List String) : Lock :=
  ⟨cm,
    (lockOf ms).entries.map fun
      | .proof c a b => .proof { c with profile := p } a b
      | .differential c => .differential { c with profile := p }⟩

def roundTrips (l : Lock) : Bool :=
  match decodeLock (encodeLock l) with
  | .ok l' => l' == l
  | .error _ => false

def rendered (s : String) : String :=
  match decodeLock s.toUTF8 with
  | .ok _ => "ok"
  | .error e => e.render

/-- The receipt's `request.adapter` member replaced by `x`. -/
def withAdapter (x : Value) : Value → Value
  | .obj ms =>
    .obj <|
      ms.map fun (k, v) =>
        if k = "request" then
          (k,
            match v with
            | .obj rs => .obj (rs.map fun (k2, v2) => if k2 = "adapter" then (k2, x) else (k2, v2))
            | other => other)
        else (k, v)
  | v => v

/-- An array nested `k` deep around `null` (depth `k`). -/
def nest : Nat → Value
  | 0 => .null
  | k + 1 => .arr [nest k]

def envelope (exit : Exit) (error : Option Failure) (result : List (String × Value)) : Envelope :=
  ⟨.check, exit, error, result, ⟨some cm, some "2026-11-14T00:00:00Z", none⟩, ["Lean runtime"]⟩

def cases : List (String × (Unit → Bool)) :=
  [("doc: a well-formed lock (proof + differential receipts) round-trips through its bytes",
      fun _ =>
      let l := lockOf ["base64.decode", "base64.encode"]
      l.wellFormed && roundTrips l),
    ("doc: a lock naming U7's verification profile `fvdep/verification/3` round-trips, " ++
        "so does one naming `/1` (a stale receipt's lock) (U8 A1)",
      fun _ =>
      let ms := ["base64.decode", "base64.encode"]
      let l := profLock FvdepCore.Judge.verificationId ms
      let old := profLock "fvdep/verification/1" ms
      FvdepCore.Judge.verificationId == "fvdep/verification/3" && l.wellFormed && roundTrips l &&
        old.wellFormed &&
        roundTrips old),
    ("doc: an unsorted lock is refused at the second module id; normalize repairs it", fun _ =>
      let l := lockOf ["base64.encode", "base64.decode"]
      !l.wellFormed && l.normalize.wellFormed &&
        rendered ((String.fromUTF8? (encodeLock l)).getD "") ==
          "/modules/1/request/module bad_value \"base64.decode\""),
    ("doc: text refusals come first (J3)", fun _ =>
      rendered "x" == "malformed" && rendered "{\"a\":1,\"a\":2}" == "duplicate_key /a"),
    ("doc: D5 root + discriminator refusals", fun _ =>
      rendered "[]" == "wrong_type []" && rendered "{}" == "/schema missing_field" &&
        rendered "{\"schema\":\"1\"}" == "/schema wrong_type \"1\"" &&
        rendered "{\"schema\":2}" == "/schema bad_value 2"),
    ("doc: unknown members before missing ones; RFC 6901 escaping", fun _ =>
      rendered "{\"schema\":1,\"zz\":0,\"a/b~c\":1}" == "/a~1b~0c unknown_field 1"),
    ("doc: a nullness violation fails at the field itself (proof receipt, adapter [1])", fun _ =>
      let bad := withAdapter (.arr [.int 1]) (proofReceipt "base64.encode").toJson
      match
        Lock.ofJson
          (.obj [("library", .str (toString cm)), ("modules", .arr [bad]), ("schema", .int 1)]) with
      | .error e => e.render == "/modules/0/request/adapter bad_value [1]"
      | .ok _ => false),
    ("doc: clip keeps 65,536 bytes whole, cuts longer text to 65,532 bytes", fun _ =>
      let whole := String.ofList (List.replicate 65536 'x')
      let long := clip (String.ofList (List.replicate 70000 'é'))
      clip whole == whole && long.utf8ByteSize == 65532 && long.endsWith " [truncated]"),
    ("doc: envelope: result depth 31 ok, 32 refused; error exactly when exit 2", fun _ =>
      (envelope .ok none [("r", nest 30)]).wellFormed &&
        !(envelope .ok none [("r", nest 31)]).wellFormed &&
        !(envelope .failure none []).wellFormed &&
        (envelope .failure (some ⟨.busy, "x"⟩) []).wellFormed &&
        !(envelope .negative (some ⟨.schema, "x"⟩) []).wellFormed),
    ("doc: a 10^4-receipt lock round-trips; normalize sorts its reversal back", fun _ =>
      let l := lockOf (ids 10000)
      let r : Lock := ⟨l.library, l.entries.reverse⟩
      roundTrips l && r.normalize == l),
    ("doc: line rule: TAB, LF, CR short; every other Cc (C0, DEL, C1) → \\u00XX uppercase", fun _ =>
      escapeControls "a\tb\nc\rd\x00e\x1bf\x7fg\u0085h\u009bi" ==
        "a\\tb\\nc\\rd\\u0000e\\u001Bf\\u007Fg\\u0085h\\u009Bi"),
    ("doc: line rule: no Cc survives; every other character as is", fun _ =>
      let all :=
        (List.range 0x2100).map Char.ofNat ++
          [Char.ofNat 0x2028, Char.ofNat 0xFEFF, Char.ofNat 0x10FFFF]
      let plain := all.filter (!isControl ·)
      !(escapeControls (String.ofList all)).toList.any isControl &&
        escapeControls (String.ofList plain) == String.ofList plain)]

end Doc

/-! Index regressions (contract U4 C6 + C9): the refusal the D5 walk over `indexTy` names. -/

namespace Index

open FvdepCore.Index

/-- `decodeIndex`'s rendered refusal of an index text whose one obligation holds `axioms` under
`status` (`accepted` when it decodes). -/
def refusal (axioms status : String) : String :=
  let text :=
    "{\"notices\":[],\"operations\":[{\"compat\":null,\"digest\":\"" ++
      String.ofList (List.replicate 64 'a') ++
      "\",\"id\":\"a.b\",\"obligations\":[{\"axioms\":" ++
      axioms ++
      ",\"name\":\"n\",\"status\":\"" ++
      status ++
      "\"}],\"version\":\"1.0.0\"}],\"removed\":[],\"schema\":1,\"toolchain\":\"t\"}\n"
  match decodeIndex text.toUTF8 with
  | .error e => e.render
  | .ok _ => "accepted"

/-- A schema-`n` document with one operation + one published profile row (module `m`). -/
def v2text (n : Nat) (m : String) : String :=
  let hex (c : Char) := String.ofList (List.replicate 64 c)
  "{\"notices\":[],\"operations\":[{\"compat\":null,\"digest\":\"" ++ hex 'a' ++
    "\",\"id\":\"a.b\",\"obligations\":[],\"version\":\"1.0.0\"}]," ++
    "\"profiles\":[{\"area\":\"published\",\"artifact\":\"sha256:" ++
    hex 'b' ++
    "\",\"digest\":\"" ++
    hex 'c' ++
    "\",\"id\":\"npm:fixture@1.0.0\",\"module\":\"" ++
    m ++
    "\",\"notes\":[]," ++
    "\"operations\":[{\"adapters\":{\"input\":\"A.i\",\"output\":\"A.o\",\"says\":\"s\"}," ++
    "\"api\":\"f(x)\",\"contract\":\"a.b@1.0.0\",\"deviations\":[]," ++
    "\"domain\":{\"name\":\"A.d\",\"says\":\"s\"}," ++
    "\"exact\":{\"axioms\":[],\"claim\":\"A.c\",\"status\":\"proven\"}," ++
    "\"model\":{\"name\":\"A.m\",\"says\":\"s\"},\"name\":\"f\"}],\"options\":[]," ++
    "\"runtime\":\"node 26.14.0\",\"uncovered\":[],\"version\":\"1.0.0\"}],\"removed\":[]," ++
    "\"schema\":" ++
    toString n ++
    ",\"toolchain\":\"t\"}\n"

def v2module : String := "Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0"

/-- `decodeIndex`'s rendered refusal of a text (`accepted` when it decodes). -/
def v2render (t : String) : String :=
  match decodeIndex t.toUTF8 with
  | .error e => e.render
  | .ok _ => "accepted"

/-- `v2text 2 v2module` with `notices` + `removed` (JSON array texts) in place of its empty ones. -/
def v2with (notices removed : String) : String :=
  ((v2text 2 v2module).replace "{\"notices\":[]" ("{\"notices\":" ++ notices)).replace
    "\"removed\":[]" ("\"removed\":" ++ removed)

/-- U11 B1: one removed record of `id` at 0.9.0 with `kind` (a JSON array text). -/
def removedArr (id kind : String) : String :=
  "[{\"digest\":\"" ++ String.ofList (List.replicate 64 'd') ++ "\",\"id\":\"" ++ id ++
    "\",\"kind\":\"" ++
    kind ++
    "\",\"last_commit\":\"" ++
    String.ofList (List.replicate 40 'e') ++
    "\",\"toolchain\":\"t\",\"version\":\"0.9.0\"}]"

/-- U11 B1: one notice of `id` at `v` (a JSON array text). -/
def noticeArr (id : String) (v : String := "0.9.0") : String :=
  "[{\"id\":\"" ++ id ++ "\",\"reason\":\"r\",\"replacement\":null,\"version\":\"" ++ v ++ "\"}]"

def cases : List (String × (Unit → Bool)) :=
  [("index: proven + descending axioms → the descent first (C9: elements, order, then status)",
      fun _ =>
      refusal "[\"z\",\"a\"]" "proven" == "/operations/0/obligations/0/axioms/1 bad_value \"a\""),
    ("index: proven + ascending nonempty axioms → the status rule's array refusal", fun _ =>
      refusal "[\"a\"]" "proven" == "/operations/0/obligations/0/axioms bad_value [\"a\"]"),
    ("index: open + trusts name the descent too", fun _ =>
      refusal "[\"z\",\"a\"]" "trusts" == "/operations/0/obligations/0/axioms/1 bad_value \"a\"" &&
        refusal "[\"sorryAx\",\"a\"]" "open" ==
          "/operations/0/obligations/0/axioms/1 bad_value \"a\""),
    ("index: proven + equal adjacent axioms → the repeat (strictly ascending)", fun _ =>
      refusal "[\"a\",\"a\"]" "proven" == "/operations/0/obligations/0/axioms/1 bad_value \"a\""),
    ("index: proven + no axioms decodes", fun _ => refusal "[]" "proven" == "accepted"),
    ("index: a schema-2 document decodes + re-encodes byte-identical (U10 I3, I4)", fun _ =>
      match decodeIndex (v2text 2 v2module).toUTF8 with
      | .ok i =>
        i.profiles.isSome &&
          match encodeIndex i with
          | .ok b => b == (v2text 2 v2module).toUTF8
          | .error _ => false
      | .error _ => false),
    ("index: schema 3 → its bad_value; a schema-1 document with profiles → unknown_field (I4)",
      fun _ =>
      v2render (v2text 3 v2module) == "/schema bad_value 3" &&
        (v2render (v2text 1 v2module)).startsWith "/profiles unknown_field"),
    ("index: U11 B1 — a profile notice + a removed profile record decode + re-encode " ++
        "byte-identical (schema 2)",
      fun _ =>
      let t := v2with (noticeArr "npm:fixture@1.0.0") (removedArr "npm:fixture@1.0.0" "profile")
      match decodeIndex t.toUTF8 with
      | .ok i =>
        i.removed.map (·.id) == [.profile "npm:fixture@1.0.0"] &&
          i.notices.map (·.id) == [.profile "npm:fixture@1.0.0"] &&
          match encodeIndex i with
          | .ok b => b == t.toUTF8
          | .error _ => false
      | .error _ => false),
    ("index: U11 B1 — the kind selects the id's grammar; schema 1 = operation ids alone; V8 + " ++
        "V9 per class",
      fun _ =>
      let s1 (notices removed : String) : String :=
        "{\"notices\":" ++ notices ++ ",\"operations\":[],\"removed\":" ++ removed ++
          ",\"schema\":1,\"toolchain\":\"t\"}\n"
      (v2render
              (v2with (noticeArr "npm:fixture@1.0.0")
                (removedArr "npm:fixture@1.0.0" "operation"))).startsWith
          "/removed/0/id bad_value" &&
        (v2render (v2with (noticeArr "a.b") (removedArr "a.b" "profile"))).startsWith
          "/removed/0/id bad_value" &&
        (v2render (s1 (noticeArr "npm:fixture@1.0.0" "1.0.0") "[]")).startsWith
          "/notices/0/id bad_value" &&
        (v2render (s1 (noticeArr "a.b") (removedArr "a.b" "profile"))).startsWith
          "/removed/0/kind bad_value" &&
        (v2render (v2with (noticeArr "npm:fixture@1.0.0" "9.9.9") "[]")).startsWith "/notices/0" &&
        (v2render
              (v2with (noticeArr "npm:fixture@1.0.0" "1.0.0")
                (removedArr "npm:fixture@1.0.0" "profile"))).startsWith
          "/removed/0"),
    ("index: a module of another ecosystem → the row's relational refusal (I3, R3)", fun _ =>
      (v2render (v2text 2 "Fvdep.Registry.Profiles.Crates.Fixture.V1_0_0")).startsWith
        "/profiles/0 bad_value"),
    ("index: a published module under FvdepPreview → the row's relational refusal (I3, R3)",
      fun _ =>
      (v2render (v2text 2 "FvdepPreview.Registry.Profiles.Npm.Fixture.V1_0_0")).startsWith
        "/profiles/0 bad_value"),
    ("grammar: package ids (P2) — scope, variant, the first @ after the package", fun _ =>
      open FvdepCore.Package.Grammar in
        ["npm:fixture@1.0.0", "npm:@scope/pkg@1.0.0", "crates:base64@0.22.1#std",
                "cpython:base64@3.14", "npm:p@1.0.0-beta+b.1"].all
            isPackageId &&
          !(["npm:fixture", "Npm:x@1", "npm:x@1#Bad", "npm:@@1", "npm:x@", ":x@1", "npm:x@1#a--b",
                  "npm:x/y@1/2", "n_m:x@1"].any
              isPackageId)),
    ("grammar: artifact, runtime, option, names, plain names (P5, P6, P10)", fun _ =>
      open FvdepCore.Package.Grammar in
        isArtifact ("sha256:" ++ String.ofList (List.replicate 64 'a')) &&
          isArtifact ("sha512:" ++ String.ofList (List.replicate 128 'f')) &&
          !isArtifact ("sha256:" ++ String.ofList (List.replicate 64 'A')) &&
          !isArtifact ("sha384:" ++ String.ofList (List.replicate 96 'a')) &&
          isRuntime "node 26.14.0" &&
          !isRuntime "node  26" &&
          !isRuntime "Node 26" &&
          isOption "mode=a=b" &&
          !isOption "Mode=x" &&
          !isOption "mode=" &&
          !isOption "mode" &&
          isOpName "STANDARD.encode" &&
          !isOpName "1x" &&
          isDevName "unused-bits-ignored" &&
          !isDevName "a--b" &&
          !isDevName "-a" &&
          isPlainText "Fvdep.Profiles.Npm.Base64Js.V1_0_0.model" &&
          !isPlainText "a..b" &&
          !isPlainText "" &&
          keyOf "mode=a=b" == ['m', 'o', 'd', 'e']),
    ("grammar: R3 module forms (≥ 2 components, a canonical version last)", fun _ =>
      open FvdepCore.Package.Grammar in
        isProfileModule "Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0" &&
          isProfileModule "FvdepPreview.Registry.Profiles.Npm.A.B.V10_0_1" &&
          !isProfileModule "Fvdep.Registry.Profiles.Npm.V1_0_0" &&
          !isProfileModule "Fvdep.Registry.Profiles.Npm.fixture.V1_0_0" &&
          !isProfileModule "Fvdep.Registry.Profiles.Npm.Fixture.V01_0_0" &&
          !isProfileModule "Fvdep.Registry.Other.Npm.Fixture.V1_0_0")]

end Index

/-! Compiled-code smoke for registry reading (contract U4 C2): the proofs cover the definitions,
these run the compiled C — a 10^6-element list (the loop: no stack per element), Lean's `have`
chunks of a long list literal, root-constant + entry-reference reads, refusals + their constant. -/

namespace Registry

open Lean FvdepCore.Index.Registry

def strE (s : String) : Expr := .lit (.strVal s)

def consE (T h t : Expr) : Expr := .app (.app (.app (.const ``List.cons [.zero]) T) h) t

def nilE (T : Expr) : Expr := .app (.const ``List.nil [.zero]) T

def strT : Expr := .const ``String []

def nameT : Expr := .const ``Lean.Name []

/-- A cons spine of `n` string literals, built in a loop. -/
def spineOf (n : Nat) : Expr := n.fold (fun _ _ acc => consE strT (strE "x") acc) (nilE strT)

/-- `Name.mkStrN s₁ … sₙ` (n ≤ 8), as Lean elaborates a double-backtick name. -/
def mkStrE (parts : List String) : Expr :=
  parts.foldl (fun acc s => .app acc (strE s))
    (.const (mkStrN.getD (parts.length - 1) .anonymous) [])

def moduleT : Expr := .const `Fvdep.Registry.Types.V1.Module []

def moduleMk (id ver : String) : Expr :=
  [strE id, strE ver, mkStrE ["Fvdep", "Base64", "Encode", "V1_0_0", "encode"],
        consE nameT (mkStrE ["Fvdep", "Base64", "Encode", "V1_0_0", "bits"]) (nilE nameT),
        .app (.const ``Option.none [.zero]) nameT, .app (.const ``Option.none [.zero]) strT].foldl
    .app (.const `Fvdep.Registry.Types.V1.Module.mk [])

def appendE (T xs ys : Expr) : Expr :=
  let l := .app (.const ``List [.zero]) T
  .app
    (.app
      (.app (.app (.app (.app (.const ``HAppend.hAppend [.zero, .zero, .zero]) l) l) l)
        (.app (.app (.const ``instHAppendOfAppend [.zero]) l)
          (.app (.const ``List.instAppend [.zero]) T)))
      xs)
    ys

def entryName : Name := `Fvdep.Registry.Base64.Encode.V1_0_0.entry

def decl (n m : Name) (v : Expr) : Decl :=
  ⟨n, m, .defn, some v, .sort .zero, [], .safe, false, false, false⟩

/-- A registry: `modules` = a root-module chunk constant `++ []`; the chunk = one entry
reference. -/
def facts (modules notices : Expr) (extra : List Decl := []) : Facts :=
  { decls :=
      [decl entryName `Fvdep.Registry.Base64.Encode.V1_0_0 (moduleMk "base64.encode" "1.0.0"),
          decl `Fvdep.Registry.part `Fvdep.Registry
            (consE moduleT (.const entryName []) (nilE moduleT)),
          decl `Fvdep.Registry.modules `Fvdep.Registry modules,
          decl `Fvdep.Registry.profiles `Fvdep.Registry (nilE (.const `P [])),
          decl `Fvdep.Registry.notices `Fvdep.Registry.Notices notices,
          decl `Fvdep.Registry.removed `Fvdep.Registry.Removed (nilE (.const `R []))] ++
        extra
    modules := []
    entryFiles := []
    abiType := []
    specDefeq := [] }

def okModules : Expr := appendE moduleT (.const `Fvdep.Registry.part []) (nilE moduleT)

def profileT : Expr := .const ``Fvdep.Registry.ProfileTypes.V1.Profile []

/-- A name literal as `Name.str` from `Name.anonymous` (the certificate's canonical form). -/
def nameE (parts : List String) : Expr :=
  parts.foldl (fun acc s => .app (.app (.const ``Name.str []) acc) (strE s))
    (.const ``Name.anonymous [])

def listE (T : Expr) (xs : List Expr) : Expr := xs.foldr (consE T) (nilE T)

/-- `Operation.mk` over R1's 13 fields (no deviation) + its decoded record. -/
def opMk : Expr :=
  mkAppN (.const ``Fvdep.Registry.ProfileTypes.V1.Operation.mk [])
    #[strE "fromByteArray", strE "fromByteArray(b)", strE "base64.encode@1.0.0", nameE ["M", "m"],
      strE "a port", nameE ["M", "d"], strE "all", nameE ["M", "i"], nameE ["M", "o"],
      strE "UTF-16", nameE ["M", "s"], nameE ["M", "c"],
      nilE (.const ``Fvdep.Registry.ProfileTypes.V1.Deviation [])]

def opRec : ProfileOp :=
  ⟨"fromByteArray", "fromByteArray(b)", "base64.encode@1.0.0", `M.m, "a port", `M.d, "all", `M.i,
    `M.o, "UTF-16", `M.s, `M.c, []⟩

/-- `Profile.mk` over R1's 8 fields. -/
def profileMk : Expr :=
  mkAppN (.const ``Fvdep.Registry.ProfileTypes.V1.Profile.mk [])
    #[strE "npm:x@1", strE "1.0.0", strE ("sha256:" ++ String.ofList (List.replicate 64 '0')),
      strE "node 26.14.0", listE strT [strE "k=v"], nilE strT,
      listE (.const ``Fvdep.Registry.ProfileTypes.V1.Operation []) [opMk],
      listE strT [strE "byteLength"]]

def okNotices : Expr := nilE (.const `N [])

def refused (F : Facts) :
    Option Name := match readRaw F with
  | .error n => some n
  | .ok _ => none

def cases : List (String × (Unit → Bool)) :=
  [("registry: a 10^6-element cons spine decodes in a loop", fun _ =>
      match
        decode ⟨[], [], [], [], [], [], none⟩ rootModule (.list .str) (spineOf 1000000) [] [`t] with
      | .ok v => v.elems.length == 1000000
      | .error _ => false),
    ("registry: Lean's `have` chunks of a long list literal (tail = a let-bound chunk)", fun _ =>
      let chunk := consE strT (strE "d") (consE strT (strE "e") (nilE strT))
      let body := consE strT (strE "a") (consE strT (strE "b") (.bvar 0))
      match
        decode ⟨[], [], [], [], [], [], none⟩ rootModule (.list .str)
          (.letE `y strT chunk body true) [] [`t] with
      | .ok v => v.elems.map Val.strD == ["a", "b", "d", "e"]
      | .error _ => false),
    ("registry: root-module chunk `++` + an entry reference → the entry + its module", fun _ =>
      match (readRaw (facts okModules okNotices)).map Lists.ofRaw with
      | .ok r =>
        r.entries.length == 1 && r.profiles.isEmpty && r.previews.isEmpty &&
          r.entries.all fun e =>
            e.module == `Fvdep.Registry.Base64.Encode.V1_0_0 && e.id == "base64.encode" &&
              e.version == "1.0.0" &&
              e.spec == `Fvdep.Base64.Encode.V1_0_0.encode &&
              e.obligations == [`Fvdep.Base64.Encode.V1_0_0.bits] &&
              e.abi.isNone &&
              e.compat.isNone
      | .error _ => false),
    ("registry: an inline record in `modules` → unreadable, naming `modules`", fun _ =>
      refused (facts (consE moduleT (moduleMk "base64.encode" "1.0.0") (nilE moduleT)) okNotices) ==
        some `Fvdep.Registry.modules),
    ("registry: a helper constant outside the root module → unreadable, naming the list", fun _ =>
      refused
          (facts okModules (.const `Fvdep.Registry.helper [])
            [decl `Fvdep.Registry.helper `Fvdep.Registry.Notices okNotices]) ==
        some `Fvdep.Registry.notices),
    ("registry: read order — `modules` before `notices`", fun _ =>
      refused (facts (strE "x") (strE "y")) == some `Fvdep.Registry.modules),
    ("registry: name literals (mkStr1, mkStr5, a 9-component `Name.str` chain); `Name.num` refused",
      fun _ =>
      let nine :=
        ["A", "B", "C", "D", "E", "F", "G", "H", "I"].foldl
          (fun acc s => .app (.app (.const ``Name.str []) acc) (strE s))
          (.const ``Name.anonymous [])
      nameLit? (mkStrE ["Nat"]) == some `Nat &&
        nameLit? (mkStrE ["Fvdep", "Base64", "Encode", "V1_0_0", "encode"]) ==
          some `Fvdep.Base64.Encode.V1_0_0.encode &&
        nameLit? nine == some `A.B.C.D.E.F.G.H.I &&
        nameLit?
            (.app (.app (.const ``Name.num []) (.const ``Name.anonymous [])) (.lit (.natVal 1))) ==
          none &&
        nameLit? (.app (.const ``Name.mkStr2 []) (strE "a")) == none &&
        nameLit? (.app (.const `Foo []) (strE "a")) == none),
    ("registry: a certificate list literal decodes back to the values written", fun _ =>
      let n (r : String) (repl : Val) : Val :=
        .app
          (.app
            (.app (.app (.const `Fvdep.Registry.Types.V1.Notice.mk) (.str "a.b")) (.str "1.0.0"))
            (.str r))
          repl
      let n₁ := n "r1" (.some (.str "1.0.1"))
      let n₂ := n "r2" .none
      match
        decode ⟨[], [], [], [], [], [], none⟩ rootModule (.list noticeForm)
          (listLiteral noticeForm [n₁, n₂]) [] [`t] with
      | .ok v => v == .cons n₁ (.cons n₂ .nil)
      | .error _ => false),
    ("registry: the certificate's lists (`modules` + `profiles` records without entry " ++
        "annotations) decode back from their literals",
      fun _ =>
      let F := facts okModules okNotices
      match readRaw F with
      | .ok r =>
        let cs := certificate r
        cs.map (·.1) == [modulesName, profilesName, noticesName, removedName] &&
          cs.all fun x =>
            (match decode F rootModule (.list x.2.1) (listLiteral x.2.1 x.2.2) [] [x.1] with
              | .ok v => v.elems == x.2.2
              | .error _ => false) &&
              x.2.2.all fun v =>
                match v with
                | .entry _ _ => false
                | _ => true
      | .error _ => false),
    ("registry: a `profiles` element that is no `<M>.entry` reference → C2's form refusal " ++
        "naming the list (U10 R4: the elements are read)",
      fun _ =>
      let F := facts okModules okNotices
      let ps := consE (.const `P []) (strE "p") (nilE (.const `P []))
      let F' :=
        { F with
          decls :=
            F.decls.map fun d => if d.name == profilesName then { d with value := some ps } else d }
      refused F' == some profilesName),
    ("registry: no `FvdepPreview.Registry` module → no preview list (its constant unread)", fun _ =>
      let F := facts okModules okNotices [decl previewProfilesName previewModule (strE "junk")]
      match readRaw F with
      | .ok r =>
        r.previews == none &&
          (certificate r).map (·.1) == [modulesName, profilesName, noticesName, removedName]
      | .error _ => false),
    ("registry: the preview list read through `FvdepPreview.Registry`'s helper → its records " ++
        "(R1's fields), certified; the same helper in `Fvdep.Registry` → refused",
      fun _ =>
      let pe : Name := `FvdepPreview.Registry.Profiles.Npm.X.V1_0_0.entry
      let part (m : Name) :=
        decl `FvdepPreview.Registry.part m (consE profileT (.const pe []) (nilE profileT))
      let base (m : Name) :=
        {
          facts okModules okNotices
            [decl pe `FvdepPreview.Registry.Profiles.Npm.X.V1_0_0 profileMk, part m,
              decl previewProfilesName previewModule
                (appendE profileT (.const `FvdepPreview.Registry.part []) (nilE profileT))] with
          modules := [⟨previewModule, [], none⟩] }
      (match readRaw (base previewModule) with
        | .ok r =>
          (Lists.ofRaw r).previews ==
              [⟨`FvdepPreview.Registry.Profiles.Npm.X.V1_0_0, "npm:x@1", "1.0.0",
                  "sha256:" ++ String.ofList (List.replicate 64 '0'), "node 26.14.0", ["k=v"], [],
                  [opRec], ["byteLength"]⟩] &&
            (certificate r).map (·.1) ==
              [modulesName, profilesName, previewProfilesName, noticesName, removedName]
        | .error _ => false) &&
        refused (base rootModule) == some previewProfilesName)]

end Registry

/-! ## U7 B5: the per-walk decode budget (`withinF`) -/

namespace Budget

open Lean FvdepCore.Index.Registry Registry

/-- `let x₀ := c; let x₁ := x₀ x₀; …; xₙ`: each `let` value names the previous one (`bvar 0`), so
the expanded size doubles per level. -/
def doublingGo : Nat → Expr
  | 0 => .bvar 0
  | k + 1 => .letE `x (.const `T []) (.app (.bvar 0) (.bvar 0)) (doublingGo k) false

def doubling (n : Nat) : Expr := .letE `x (.const `T []) (.const `c []) (doublingGo n) false

def fg : Expr := .app (.const `f []) (.const `g [])

/-- The registry facts + a registry-module definition `x := f g`, a self-referential `loop`, and
`Foo.y := f g` declared outside the registry module. -/
def bF : Facts :=
  facts okModules okNotices
    [decl `Fvdep.Registry.x `Fvdep.Registry fg,
      decl `Fvdep.Registry.loop `Fvdep.Registry (.const `Fvdep.Registry.loop []),
      decl `Foo.y `Foo fg]

def cases : List (String × (Unit → Bool)) :=
  [("budget: a node = 1; a registry-module definition counted at each reference, once per " ++
        "path; a definition outside the registry never unfolded",
      fun _ =>
      withinF bF rootModule 10 (.const `c []) [] [] == some 9 &&
        withinF bF rootModule 10 (.const `Fvdep.Registry.x []) [] [] == some 6 &&
        withinF bF rootModule 10 (.const `Fvdep.Registry.x []) [] [`Fvdep.Registry.x] == some 9 &&
        withinF bF rootModule 10 (.app (.const `Fvdep.Registry.x []) (.const `Fvdep.Registry.x []))
            [] [] ==
          some 1 &&
        withinF bF rootModule 10 (.const `Fvdep.Registry.loop []) [] [] == some 8 &&
        withinF bF rootModule 10 (.const `Foo.y []) [] [] == some 9),
    ("budget: an `<M>.entry` value counted at its reference (as C2 unfolds it)", fun _ =>
      let v := moduleMk "base64.encode" "1.0.0"
      withinF bF rootModule 1000 (.const entryName []) [] [] ==
          withinF bF rootModule 999 v [] [entryName] &&
        (withinF bF rootModule 1000 v [] [entryName]).isSome &&
        withinF bF rootModule 1000 (.const entryName []) [] [] != some 999),
    ("budget: a `let` value counted at each of its variables; the exact size fits, one node " ++
        "less refuses",
      fun _ =>
      let e : Expr := .letE `x (.const `T []) fg (.app (.bvar 0) (.bvar 0)) false
      withinF bF rootModule 100 e [] [] == some 90 && withinF bF rootModule 10 e [] [] == some 0 &&
        withinF bF rootModule 9 e [] [] == none &&
        withinF bF rootModule 0 (.const `c []) [] [] == none),
    ("budget: a shared-`let` blowup (2^30 expanded nodes) passes 10^6 + is refused within it; a " ++
        "small one fits",
      fun _ =>
      withinF bF rootModule 1000000 (doubling 30) [] [] == none &&
        (withinF bF rootModule 1000000 (doubling 10) [] []).isSome &&
        withinF bF rootModule 1000000 (doubling 19) [] [] == none)]

end Budget

/-! Compiled-code smoke for the entry rules (contract U4 C3, C4, C9): the proofs tie `validate` to
the rows written apart; these pin the rows against C9's text — a valid one-entry registry passes,
each plant refuses with its first failing row (flag-major order, then the least carrier; Lean's own
vs a hand-written `_unsafe_rec`; the load refusal before the entry rules). -/

namespace Rules

open Lean FvdepCore.Index.Registry FvdepCore.Index.Rules

def listT (t : Name) : Expr := .app (.const ``List [.zero]) (.const t [])

def specM : Name := `Fvdep.Base64.Encode.V1_0_0

def entryM : Name := `Fvdep.Registry.Base64.Encode.V1_0_0

def typesM : Name := `Fvdep.Registry.Types.V1

/-- A safe definition `specM.<s>`. -/
def defn (s : String) (v : Expr := .lit (.natVal 0)) (t : Expr := .sort 1) : Decl :=
  { name := .str specM s
    module := specM
    kind := .defn
    value := some v
    type := t
    levelParams := []
    safety := .safe
    implementedBy := false
    isExtern := false
    isNoncomputable := false }

/-- The spec `encode` (its value names each `reached` declaration) + the obligation `bits`, the
three modules of the entry's closure + its file. -/
def facts (reached : List Decl) (other : List Decl := []) : Facts :=
  { decls :=
      [defn "encode" (reached.foldl (fun acc d => .app acc (.const d.name [])) (.lit (.natVal 0)))
            (.forallE `x (listT ``UInt8) (listT ``Char) .default),
          defn "bits" (.const ``True []) (.sort .zero)] ++
        reached ++
        other
    modules :=
      [⟨entryM, [specM, typesM], some .empty⟩, ⟨specM, [`Init.Data.List.Basic], some .empty⟩,
        ⟨typesM, [], some .empty⟩]
    entryFiles := ["Fvdep/Registry/Base64/Encode/V1_0_0.lean"]
    abiType := []
    specDefeq := [] }

def entry : Entry :=
  { module := entryM
    id := "base64.encode"
    version := "1.0.0"
    spec := .str specM "encode"
    obligations := [.str specM "bits"]
    abi := none
    compat := none }

def lists (es : List Entry) : Lists := ⟨es, [], [], [], []⟩

def subj : String := "base64.encode@1.0.0"

def withSpecModule (F : Facts) (x : ModFacts) : Facts :=
  { F with modules := F.modules.map fun y => if y.name == specM then x else y }

def cases : List (String × (Unit → Bool)) :=
  [("rules: a valid one-entry registry passes", fun _ =>
      validate (facts []) (lists [entry]) == none),
    ("rules: an entry listed twice → the second one: `listed twice` (C9 text)", fun _ =>
      (validate (facts []) (lists [entry, entry])).map render ==
        some "Library error: base64.encode@1.0.0: listed twice."),
    ("rules: flags — the first listed flag a checked constant carries, then its least carrier",
      fun _ =>
      let a := { defn "a" with isNoncomputable := true }
      let b := { defn "b" with safety := .unsafe }
      let c := { defn "c" with safety := .unsafe }
      validate (facts [c, a, b]) (lists [entry]) == some (subj, .flagged (.str specM "b") .unsafe)),
    ("rules: an opaque constant + Lean's own `_unsafe_rec` (partial safety) → `partial`", fun _ =>
      let p :=
        { defn "p" with
          kind := .opaque, value := none }
      let rec' :=
        { defn "p" with
          name := .str (.str specM "p") "_unsafe_rec", safety := .partial }
      (validate (facts [p] [rec']) (lists [entry])).map render ==
        some "Library error: base64.encode@1.0.0: Fvdep.Base64.Encode.V1_0_0.p is partial."),
    ("rules: a hand-written `_unsafe_rec` (Lean compiles callers from it) → `implemented_by`",
      fun _ =>
      let q := defn "q"
      let rec' := { defn "q" with name := .str (.str specM "q") "_unsafe_rec" }
      validate (facts [q] [rec']) (lists [entry]) ==
        some (subj, .flagged (.str specM "q") .implementedBy)),
    ("rules: a listed entry's file missing from the entry files → load refusal (C9 text)", fun _ =>
      (validate { facts [] with entryFiles := [] } (lists [entry])).map render ==
        some "Could not load the built library: no entry file observed for base64.encode@1.0.0."),
    ("rules: a closure module without a regular file → C4 (C9 text)", fun _ =>
      (validate (withSpecModule (facts []) ⟨specM, [], none⟩) (lists [entry])).map render ==
        some
          ("Library error: base64.encode@1.0.0: the closure module Fvdep.Base64.Encode.V1_0_0 " ++
            "is not a regular file at Fvdep/Base64/Encode/V1_0_0.lean.")),
    ("rules: imports outside Init, Std + the library → the least imported module", fun _ =>
      let F :=
        withSpecModule (facts []) ⟨specM, [`Lean.Expr, `FvdepProofs.X, `Std.Data], some .empty⟩
      validate F (lists [entry]) == some (subj, .closureImports `FvdepProofs.X)),
    ("rules: unlisted entry files → the first in path byte order, its id@version from the path",
      fun _ =>
      let p := "Fvdep/Registry/Base64/DecodeUrl/V1_0_0.lean"
      let F := facts []
      validate
          { F with entryFiles := F.entryFiles ++ ["Fvdep/Registry/Semver/Parse/V1_0_0.lean", p] }
          (lists [entry]) ==
        some ("base64.decode_url@1.0.0", .unlisted p)),
    ("rules: V7 holds — an unversioned library module + `V01_0_0` (not canonical) → the least",
      fun _ =>
      let F := facts []
      let M' : ModFacts :=
        ⟨entryM, [specM, typesM, `Fvdep.Registry, `Fvdep.Base64.Rfc4648.V01_0_0], some .empty⟩
      validate { F with modules := F.modules.map fun y => if y.name == entryM then M' else y }
          (lists [entry]) ==
        some (subj, .closureHolds `Fvdep.Base64.Rfc4648.V01_0_0)),
    ("rules: V6 — compat naming a later listed version → `not an earlier listed version`", fun _ =>
      let later :=
        { entry with
          version := "1.1.0", module := `Fvdep.Registry.Base64.Encode.V1_1_0 }
      let F := facts []
      validate { F with entryFiles := F.entryFiles ++ ["Fvdep/Registry/Base64/Encode/V1_1_0.lean"] }
          (lists [{ entry with compat := some "1.1.0" }, later]) ==
        some (subj, .compatNotEarlier "1.1.0")),
    ("rules: a notice naming nothing → V8", fun _ =>
      validate (facts [])
          { lists [entry] with notices := [⟨"base64.encode", "9.9.9", "r", none⟩] } ==
        some ("base64.encode@9.9.9", .noticeNamesNothing)),
    ("rules: U11 B2 + B3 — a removed record's kind = its id's class; a notice may name it", fun _ =>
      let rp : Removed :=
        ⟨"npm:x@1", "1.0.0", .operation, String.ofList (List.replicate 64 'a'), "t",
          String.ofList (List.replicate 40 'b')⟩
      let l :=
        { lists [entry] with
          notices := [⟨"npm:x@1", "1.0.0", "r", none⟩], removed := [rp] }
      (validate (facts []) l).map render ==
          some "Library error: npm:x@1@1.0.0: the removed record must have kind profile." &&
        validate (facts []) { l with removed := [{ rp with kind := .profile }] } == none &&
        validate (facts [])
            { lists [entry] with
              notices := [⟨"base64.encode", "9.9.9", "r", none⟩]
              removed :=
                [{ rp with
                    id := "base64.encode"
                    version := "9.9.9"
                    kind := .profile }] } ==
          some ("base64.encode@9.9.9", .removedKind .operation)),
    ("rules: V4 — an obligation declared in S outside S's namespace → not a Prop definition in S",
      fun _ =>
      let p :=
        { defn "x" with
          name := `Foo.p, type := .sort .zero }
      validate (facts [] [p]) (lists [{ entry with obligations := [.str specM "bits", `Foo.p] }]) ==
        some (subj, .obligationNotProp `Foo.p specM))]

end Rules

/-! Compiled-code smoke for the profile rules (contract U10 P0–P10 + P·R) + S: the proofs tie
`validate` to the rows written apart; these pin each rule's first refusal + text on one valid
fixture (it passes every rule: U4's V10 retired at U10-C3) with one defect planted each,
clause-major order across operations included. -/

namespace ProfileRules

open Lean FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Package.Statement
open FvdepCore.Package.Algebra

def modelM : Name := `Fvdep.Profiles.Npm.Fixture.V1_0_0

def profM : Name := `Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0

def preM : Name := `FvdepPreview.Registry.Profiles.Npm.Fixture.V1_1_0

def ptypesM : Name := `Fvdep.Registry.ProfileTypes.V1

def bytesT : Expr := Rules.listT ``UInt8

def charsT : Expr := Rules.listT ``Char

def arr (a b : Expr) : Expr := .forallE `x a b .default

def boolT : Expr := .const ``Bool []

/-- A safe definition of module `m`. -/
def defIn (m n : Name) (t : Expr) (v : Expr := .lit (.natVal 0)) : Decl :=
  { name := n
    module := m
    kind := .defn
    value := some v
    type := t
    levelParams := []
    safety := .safe
    implementedBy := false
    isExtern := false
    isNoncomputable := false }

def mc (s : String) : Name := .str modelM s

def specC : Name := .str Rules.specM "encode"

def op : ProfileOp :=
  { name := "encode"
    api := "encode(bytes)"
    contract := "base64.encode@1.0.0"
    model := mc "model"
    modelSays := "A port."
    domain := mc "domain"
    domainSays := "Every input."
    input := mc "input"
    output := mc "output"
    adapterSays := "Identity."
    samples := mc "samples"
    claim := mc "exact"
    deviations := [] }

def prof : ProfileEntry :=
  { module := profM
    id := "npm:fixture@1"
    version := "1.0.0"
    artifact := "sha256:" ++ String.ofList (List.replicate 64 'a')
    runtime := "node 24.0.0"
    options := []
    notes := []
    operations := [op]
    uncovered := [] }

/-- The exact claim S builds for `o` (model type `mt`). -/
def exactFor (o : ProfileOp) (mt : Expr := arr bytesT charsT) : Expr :=
  ((build o specC mt (arr bytesT charsT)).map (·.1)).getD (.sort .zero)

def modelDecls : List Decl :=
  [defIn modelM (mc "model") (arr bytesT charsT), defIn modelM (mc "domain") (arr bytesT boolT),
    defIn modelM (mc "input") (arr bytesT (.app (.const ``Option [.zero]) bytesT)),
    defIn modelM (mc "output") (arr charsT charsT),
    defIn modelM (mc "samples") (.app (.const ``List [.zero]) bytesT),
    defIn modelM (mc "exact") (.sort .zero) (exactFor op)]

def pubFile : String := "Fvdep/Registry/Profiles/Npm/Fixture/V1_0_0.lean"

def preFile : String := "FvdepPreview/Registry/Profiles/Npm/Fixture/V1_1_0.lean"

/-- The valid fixture (`extra` declarations first: a lookup meets them before the defaults). -/
def facts (extra : List Decl := []) (files : List String := [pubFile]) : Facts :=
  let F := Rules.facts []
  { F with
    decls :=
      extra ++ F.decls ++ algebraConsts.map (fun c => defIn algebraModule c (.sort 1)) ++ modelDecls
    modules :=
      F.modules ++
        [⟨profM, [modelM, ptypesM], some .empty⟩, ⟨preM, [modelM, ptypesM], some .empty⟩,
          ⟨modelM, [Rules.specM, algebraModule], some .empty⟩, ⟨ptypesM, [], some .empty⟩,
          ⟨algebraModule, [], some .empty⟩]
    profileFiles := files
    algebraFile := some algebraText.toUTF8 }

def withMod (F : Facts) (x : ModFacts) : Facts := { F with modules := x :: F.modules }

def lists (ps : List ProfileEntry) (vs : List ProfileEntry := []) : Lists :=
  { Rules.lists [Rules.entry] with
    profiles := ps
    previews := vs }

def subj : String := "npm:fixture@1@1.0.0"

def one (o : ProfileOp) : ProfileEntry := { prof with operations := [o] }

def got (F : Facts) (l : Lists) (s : String) (v : Violation) : Bool := validate F l == some (s, v)

/-- The `before` argument of a witness claim (`@Witness X Y A B domain before d input output c
w`). -/
def beforeOf : Expr → Option Expr
  | .app (.app (.app (.app (.app (.app _ before) _) _) _) _) _ => some before
  | _ => none

def twoArgs : Bool :=
  let d0 : ProfileDev := ⟨"d0", "s", `g0, `b0, `w0, `c0⟩
  let d1 : ProfileDev := ⟨"d1", "s", `g1, `b1, `w1, `c1⟩
  let o : ProfileOp := { op with deviations := [d0, d1] }
  let t := arr bytesT (arr charsT charsT)
  let s : Shape := ⟨[bytesT, charsT], charsT, [bytesT, charsT], charsT⟩
  match build o specC t t with
  | some (ex, [w0, w1]) =>
    ex == exactOf s o specC && w0 == witnessOf s o specC 0 d0 && w1 == witnessOf s o specC 1 d1 &&
      curried [bytesT, charsT] charsT specC ==
        mkAppN (.const uncurry2Name []) #[bytesT, charsT, charsT, .const specC []] &&
      beforeOf w1 == some (devLit (prodOf [bytesT, charsT]) charsT [(`g0, `b0)]) &&
      beforeOf w0 == some (devLit (prodOf [bytesT, charsT]) charsT [])
  | _ => false

def arrowsCases : Bool :=
  arrows (.mdata {} (arr bytesT charsT)) == ([bytesT], charsT) &&
    (arrows (.forallE `n (.const ``Nat []) (.app (.const `Fin []) (.bvar 0)) .default)).1 == [] &&
    !specArity (arr bytesT (arr bytesT (arr bytesT charsT))) &&
    !specArity (.app (.bvar 0) bytesT)

def cases : List (String × (Unit → Bool)) :=
  [("profiles: a valid published entry passes every rule (U4's V10 retired)", fun _ =>
      validate (facts) (lists [prof]) == none),
    ("profiles: a valid preview passes every rule", fun _ =>
      validate (facts [] [preFile])
          (lists []
            [{ prof with
                module := preM, version := "1.1.0" }]) ==
        none),
    ("profiles: P0 — the algebra file differs (no regular file = empty bytes)", fun _ =>
      (validate { facts with algebraFile := some .empty } (lists [prof])).map render ==
        some "Library error: Fvdep.Profile.V1_0_0: the profile algebra differs from fvdep's."),
    ("profiles: P0 — no algebra observation = load", fun _ =>
      (validate { facts with algebraFile := none } (lists [prof])).map render ==
        some
          "Could not load the built library: no algebra file observed for Fvdep.Profile.V1_0_0."),
    ("profiles: P0 — an algebra constant undeclared → the first in P0's order", fun _ =>
      got { facts with decls := (facts).decls.filter (·.name != exactName) } (lists [prof])
        algebraSubject (.algebraUndeclared exactName)),
    ("profiles: P0 — an algebra constant's name declared in another module", fun _ =>
      got
        { facts with
          decls :=
            (facts).decls.map fun d =>
              if d.name == exactName then { d with module := `Fvdep.Other.V1_0_0 } else d }
        (lists [prof]) algebraSubject (.algebraUndeclared exactName)),
    ("profiles: P1 — the module form (version spelled) + its text", fun _ =>
      (validate (facts)
              (lists [{ prof with module := `Fvdep.Registry.Profiles.Npm.Fixture.V9_0_0 }])).map
          render ==
        some
          ("Library error: npm:fixture@1@1.0.0: its module " ++
            "Fvdep.Registry.Profiles.Npm.Fixture.V9_0_0 is not " ++
            "Fvdep.Registry.Profiles.<Eco>.<Name…>.V<x>_<y>_<z>.")),
    ("profiles: P1 — an entry module listed twice", fun _ =>
      got (facts) (lists [prof, prof]) subj .listedTwice),
    ("profiles: P1 — one <P> holds two ids → the earlier entry named", fun _ =>
      got
        { facts with
          profileFiles :=
            (facts).profileFiles ++ ["Fvdep/Registry/Profiles/Npm/Fixture/V1_1_0.lean"] }
        (lists
          [prof,
            { prof with
              id := "npm:other@1"
              version := "1.1.0"
              module := `Fvdep.Registry.Profiles.Npm.Fixture.V1_1_0 }])
        "npm:other@1@1.1.0" (.holdsEntry profM "npm:fixture@1")),
    ("profiles: P1 — the entry file unobserved = load", fun _ =>
      (validate { facts with profileFiles := [] } (lists [prof])).map render ==
        some "Could not load the built library: no entry file observed for npm:fixture@1@1.0.0."),
    ("profiles: P1 — an unlisted entry-form file, subject = its path", fun _ =>
      let p := "Fvdep/Registry/Profiles/Npm/Other/V1_0_0.lean"
      got { facts with profileFiles := (facts).profileFiles ++ [p] } (lists [prof]) p
        (.unlistedProfile p "Fvdep.Registry.profiles")),
    ("profiles: P1 — another .lean file under the preview tree", fun _ =>
      let p := "FvdepPreview/Registry/Profiles/Npm/Fixture/Helper.lean"
      got { facts with profileFiles := (facts).profileFiles ++ [p] } (lists [prof]) p
        (.notProfileEntry p)),
    ("profiles: P2 — the id (its ecosystem clause skipped)", fun _ =>
      got (facts) (lists [{ prof with id := "npm:fixture@1#a--b" }]) "npm:fixture@1#a--b@1.0.0"
        .idNotCanonical),
    ("profiles: P3 — the version (its module clause skipped)", fun _ =>
      got (facts) (lists [{ prof with version := "1.0" }]) "npm:fixture@1@1.0"
        .versionNotCanonical),
    ("profiles: P4 — an operation in both current areas", fun _ =>
      got (facts [] [pubFile, preFile])
        (lists [prof]
          [{ prof with
              module := preM, version := "1.1.0" }])
        "npm:fixture@1@1.1.0" (.bothAreas "encode")),
    ("profiles: P4 — another measured configuration (options)", fun _ =>
      got (facts [] [pubFile, preFile])
        (lists [{ prof with uncovered := ["decode"] }]
          [{ prof with
              module := preM
              version := "1.1.0"
              operations := [{ op with name := "decode" }]
              uncovered := ["encode"]
              options := ["a=1"] }])
        "npm:fixture@1@1.1.0" (.identityDiffers subj)),
    ("profiles: P5 — a published entry with no operation", fun _ =>
      got (facts) (lists [{ prof with operations := [] }]) subj .publishedOps),
    ("profiles: P5 — a contract outside modules", fun _ =>
      got (facts) (lists [one { op with contract := "base64.encode@9.0.0" }]) subj
        (.contractNotListed "encode" "base64.encode@9.0.0")),
    ("profiles: P5 — more than 1,024 uncovered names", fun _ =>
      got (facts) (lists [{ prof with uncovered := (List.range 1025).map fun i => s!"u{i}" }]) subj
        .uncoveredCount),
    ("profiles: P5 — an uncovered operation name", fun _ =>
      got (facts) (lists [{ prof with uncovered := ["encode"] }]) subj (.uncoveredOp "encode")),
    ("profiles: P6 — clause-major: (a) over every operation before (b)", fun _ =>
      got (facts)
        (lists
          [{ prof with
              operations :=
                [{ op with model := `Foo.x },
                  { op with
                    name := "decode", model := .anonymous }] }])
        subj (.notPlain "decode" .anonymous)),
    ("profiles: P6 — a constant outside the closure", fun _ =>
      got (facts) (lists [one { op with model := `Foo.x }]) subj (.notInClosure "encode" `Foo.x)),
    ("profiles: P6 — universe parameters", fun _ =>
      got (facts [{ defIn modelM (mc "model") (arr bytesT charsT) with levelParams := [`u] }])
        (lists [prof]) subj (.hasLevels "encode" (mc "model"))),
    ("profiles: P6 — a claim not of type Prop", fun _ =>
      got (facts [defIn modelM (mc "exact") (.sort 1) (exactFor op)]) (lists [prof]) subj
        (.claimNotProp "encode" (mc "exact"))),
    ("profiles: P6 — a flag reached through the model's value", fun _ =>
      got
        (facts
          [defIn modelM (mc "model") (arr bytesT charsT) (.const (mc "hidden") []),
            { defIn modelM (mc "hidden") bytesT with kind := .opaque }])
        (lists [prof]) subj (.opFlagged "encode" (mc "hidden") .opaque)),
    ("profiles: P6 — the contract's spec outside the closure", fun _ =>
      got (withMod (facts) ⟨modelM, [algebraModule], some .empty⟩) (lists [prof]) subj
        (.specNotImported "encode" specC profM)),
    ("profiles: P7 — the model's arity vs its contract's", fun _ =>
      got (facts [defIn modelM (mc "model") (arr bytesT (arr bytesT charsT))]) (lists [prof]) subj
        (.modelArity "encode" (mc "model") 2 1)),
    ("profiles: P7 — a role type (domain)", fun _ =>
      got (facts [defIn modelM (mc "domain") (arr bytesT charsT)]) (lists [prof]) subj
        (.roleType "encode" (mc "domain") "domain")),
    ("profiles: P8 — a claim stating another relation", fun _ =>
      got (facts [defIn modelM (mc "exact") (.sort .zero) (.const ``True [])]) (lists [prof]) subj
        (.notExact (mc "exact"))),
    ("profiles: P9 — an unversioned module in the closure", fun _ =>
      let h := `Fvdep.Profiles.Npm.Fixture.Helpers
      got
        (withMod (withMod (facts) ⟨profM, [modelM, ptypesM, h], some .empty⟩) ⟨h, [], some .empty⟩)
        (lists [prof]) subj (.closureHolds h)),
    ("profiles: P9 — an import outside Init, Std + the libraries", fun _ =>
      got (withMod (facts) ⟨modelM, [Rules.specM, algebraModule, `Lean.Meta], some .empty⟩)
        (lists [prof]) subj (.closureImports `Lean.Meta)),
    ("profiles: P10 — the artifact", fun _ =>
      got (facts) (lists [{ prof with artifact := "bad" }]) subj .badArtifact),
    ("profiles: P10 — options out of byte order", fun _ =>
      got (facts) (lists [{ prof with options := ["z=1", "a=2"] }]) subj .optionOrder),
    ("profiles: P10 — a note's text, numbered from 1", fun _ =>
      (validate (facts) (lists [{ prof with notes := ["line\nnext"] }])).map render ==
        some
          ("Library error: npm:fixture@1@1.0.0: note 1 must be 1 to 1024 bytes without control " ++
            "characters.")),
    ("S: two arguments → @uncurry2 on both sides; a deviation's witness lists the earlier ones",
      fun _ => twoArgs),
    ("S: arrows read through metadata + stop at a dependent binder; P7 refuses three arguments",
      fun _ => arrowsCases)]

def ioCases : List (String × IO Bool) :=
  [("profiles: P0's pin = Fvdep/Profile/V1_0_0.lean byte for byte", do
      return algebraText ==
          (← IO.FS.readFile (System.FilePath.mk ".." / "Fvdep" / "Profile" / "V1_0_0.lean")))]

end ProfileRules

/-! Compiled-code smoke for statuses + warnings (contract U4 C5, C9) and the digest's input files
(C4): the proofs cover the definitions (`StatusExact`, `closureFiles`); these cases pin C9's texts +
orders through the compiled code. -/

namespace Statuses

open Lean FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses

def nameT : Expr := .const ``Lean.Name []

def pairT : Expr := .app (.app (.const ``Prod [.zero, .zero]) nameT) nameT

/-- A proof registry literal `Proofs.mk [(o, t), …] compat` (C2's forms). -/
def proofsLit (obls : List (Name × Name)) (compat : Option Name := none) : Expr :=
  let pairE (x : Name × Name) : Expr :=
    .app (.app (.app (.app (.const ``Prod.mk [.zero, .zero]) nameT) nameT) (nameExpr x.1))
      (nameExpr x.2)
  let opt : Expr :=
    match compat with
    | none => .app (.const ``Option.none [.zero]) nameT
    | some t => .app (.app (.const ``Option.some [.zero]) nameT) (nameExpr t)
  .app
    (.app (.const ``Fvdep.Registry.Types.V1.Proofs.mk [])
      (obls.foldr (fun x acc => Registry.consE pairT (pairE x) acc) (Registry.nilE pairT)))
    opt

def proofsM : Name := `FvdepProofs.Base64.Encode.V1_0_0

def bits : Name := .str Rules.specM "bits"

/-- The theorem `FvdepProofs.Base64.Encode.V1_0_0.<s>` of type `ty`. -/
def thm (s : String) (ty : Expr := .const bits []) (m : Name := proofsM) : Decl :=
  { Rules.defn s with
    name := .str proofsM s
    module := m
    kind := .thm
    value := none
    type := ty }

/-- A proof registry constant `c` (`docs/library.md` Registry: entry module
`Fvdep.Registry.<Dep>.<Op>.V…` → `FvdepProofs.Registry.<Dep>.<Op>.V….proofs`), spelled apart from
the shipped `proofsName`. -/
def registry (c : Name) (v : Expr) : Decl :=
  { Rules.defn "proofs" v with
    name := c
    module := c.getPrefix }

def t : Name := .str proofsM "bits_eq"

/-- The one-entry library: `bits` mapped to `t`, + `extra` declarations (`reg := false` drops the
proof registry). -/
def lib (reg : Option Expr := some (proofsLit [(bits, t)])) (extra : List Decl := [thm "bits_eq"]) :
    Facts :=
  Rules.facts []
    ((reg.map (registry `FvdepProofs.Registry.Base64.Encode.V1_0_0.proofs)).toList ++ extra)

def statusOf (F : Facts) (ax : List (Name × List Name)) (es : List Entry := [Rules.entry]) :
    Option EntryStatus :=
  match statuses F ax (Rules.lists es) with
  | .ok xs => xs.getLast?.map (·.2)
  | .error _ => none

def warnings (F : Facts) (ax : List (Name × List Name)) (es : List Entry := [Rules.entry]) :
    List String :=
  ((statusOf F ax es).map fun s => s.warnings.map Warning.render).getD ["(refused)"]

def opened (why : String) : List String :=
  [s!"Warning: base64.encode@1.0.0: obligation {bits} counts as open: {why}."]

/-- The version-1.1.0 entry declaring compat with 1.0.0, its spec + the compat theorem `c` of type
`ty` (`none` = no compat theorem mapped). -/
def newEntry : Entry :=
  { Rules.entry with
    version := "1.1.0"
    module := `Fvdep.Registry.Base64.Encode.V1_1_0
    spec := `Fvdep.Base64.Encode.V1_1_0.encode
    obligations := []
    compat := some "1.0.0" }

def specT : Expr := .forallE `x (Rules.listT ``UInt8) (Rules.listT ``Char) .default

def eqNewOld (new old : Name) : Expr :=
  .app (.app (.app (.const ``Eq [.succ .zero]) specT) (.const new [])) (.const old [])

def compatLib (c : Option Name) (ty : Expr) : Facts :=
  let F := lib
  { F with
    decls :=
      F.decls ++
        [{ Rules.defn "encode" with
            name := newEntry.spec
            module := `Fvdep.Base64.Encode.V1_1_0
            type := specT },
          registry `FvdepProofs.Registry.Base64.Encode.V1_1_0.proofs (proofsLit [] c),
          thm "compat" ty] }

def cases : List (String × (Unit → Bool)) :=
  [("statuses: the standard axioms alone → proven, no axioms, no warning", fun _ =>
      statusOf lib [(t, [``propext, ``Quot.sound])] ==
        some
          { obligations := [(bits, .proven, [])], compat := none, warnings := [],
            counted := none }),
    ("statuses: other axioms → trusts, printed names strictly ascending, each once", fun _ =>
      (statusOf lib [(t, [`Z.ax, ``propext, `A.ax, `Z.ax])]).map (·.obligations) ==
        some [(bits, .trusts, ["A.ax", "Z.ax"])]),
    ("statuses: an axiom list observed twice for a theorem → the first one counts", fun _ =>
      (statusOf lib [(t, [``propext]), (t, [``sorryAx])]).map (·.obligations) ==
        some [(bits, .proven, [])]),
    ("statuses: `sorryAx` among the axioms → open with its axioms, no warning", fun _ =>
      statusOf lib [(t, [``sorryAx, `B.ax, ``Classical.choice])] ==
        some
          { obligations := [(bits, .«open», ["B.ax", "sorryAx"])], compat := none, warnings := [],
            counted := none }),
    ("statuses: no proof registry → open, no axioms + C9's warning", fun _ =>
      (statusOf (lib (reg := none)) []).map (·.obligations) == some [(bits, .«open», [])] &&
        warnings (lib (reg := none)) [] == opened "no proof registry"),
    ("statuses: a registry outside C2's forms → `its proof registry cannot be read`", fun _ =>
      warnings (lib (reg := some (.lit (.natVal 0)))) [] ==
        opened "its proof registry cannot be read"),
    ("statuses: no theorem mapped → `no theorem is mapped`", fun _ =>
      warnings (lib (reg := some (proofsLit []))) [] == opened "no theorem is mapped"),
    ("statuses: two theorems mapped → `two theorems are mapped`", fun _ =>
      warnings (lib (reg := some (proofsLit [(bits, t), (bits, .str proofsM "other")]))) [] ==
        opened "two theorems are mapped"),
    ("statuses: a mapped definition → `<t> is not a theorem`", fun _ =>
      warnings (lib (extra := [{ thm "bits_eq" with kind := .defn }])) [(t, [])] ==
        opened s!"{t} is not a theorem"),
    ("statuses: a theorem outside FvdepProofs or absent → `<t> is outside FvdepProofs`", fun _ =>
      warnings (lib (extra := [thm "bits_eq" (m := `Fvdep.X)])) [(t, [])] ==
          opened s!"{t} is outside FvdepProofs" &&
        warnings (lib (extra := [])) [(t, [])] == opened s!"{t} is outside FvdepProofs"),
    ("statuses: a theorem of another statement → `<t> proves another statement`", fun _ =>
      warnings (lib (extra := [thm "bits_eq" (.const `Other [])])) [(t, [])] ==
        opened s!"{t} proves another statement"),
    ("statuses: a counted theorem without an observed axiom list → load refusal (C9 text)", fun _ =>
      match statuses lib [] (Rules.lists [Rules.entry]) with
      | .error f =>
        render f ==
          s!"Could not load the built library: no axiom list of {t} observed for " ++
            "base64.encode@1.0.0."
      | .ok _ => false),
    ("statuses: the compat edge `@Eq T new old` (T = the new spec's type) → its status + version",
      fun _ =>
      let c := Name.str proofsM "compat"
      statusOf (compatLib (some c) (eqNewOld newEntry.spec Rules.entry.spec))
          [(t, []), (c, [``propext, `K.ax])] [Rules.entry, newEntry] ==
        some
          { obligations := [], compat := some ("1.0.0", .trusts, ["K.ax"]), warnings := [],
            counted := some c }),
    ("statuses: a compat theorem of another statement → compat open + C9's warning", fun _ =>
      let c := Name.str proofsM "compat"
      (warnings (compatLib (some c) (eqNewOld newEntry.spec newEntry.spec)) [(t, []), (c, [])]
          [Rules.entry, newEntry]) ==
        [s!"Warning: base64.encode@1.1.0: compat counts as open: {c} proves another statement."]),
    ("statuses: a mapped compat theorem with no compat declared → `ignored` (C9 text)", fun _ =>
      let c := Name.str proofsM "compat"
      warnings (lib (reg := some (proofsLit [(bits, t)] (some c)))) [(t, [])] ==
        [s!"Warning: base64.encode@1.0.0: the compat theorem {c} is ignored: " ++
            "no compat is declared."]),
    ("statuses: an obligation's warning before the ignored compat theorem's (C9's order)", fun _ =>
      let c := Name.str proofsM "compat"
      warnings (lib (reg := some (proofsLit [] (some c)))) [] ==
        opened "no theorem is mapped" ++
          [s!"Warning: base64.encode@1.0.0: the compat theorem {c} is ignored: " ++
              "no compat is declared."]),
    ("statuses: warnings in C9's order — obligations in entry order, then the compat edge", fun _ =>
      let e := { newEntry with obligations := [.str Rules.specM "z", .str Rules.specM "a"] }
      warnings (compatLib none (.sort .zero)) [(t, [])] [Rules.entry, e] ==
        [s!"Warning: base64.encode@1.1.0: obligation {Rules.specM}.z counts as open: " ++
            "no theorem is mapped.",
          s!"Warning: base64.encode@1.1.0: obligation {Rules.specM}.a counts as open: " ++
            "no theorem is mapped.",
          "Warning: base64.encode@1.1.0: compat counts as open: no theorem is mapped."]),
    ("closureFiles: each closure module with a file → (its path, its bytes), none without", fun _ =>
      let paths (F : Facts) := (closureFiles F Rules.entryM).map (·.1)
      let all :=
        ["Fvdep/Registry/Base64/Encode/V1_0_0.lean", "Fvdep/Base64/Encode/V1_0_0.lean",
          "Fvdep/Registry/Types/V1.lean"]
      let F := Rules.withSpecModule (Rules.facts []) ⟨Rules.specM, [], none⟩
      (paths (Rules.facts [])).length == 3 && all.all (paths (Rules.facts [])).contains &&
        paths F == (paths (Rules.facts [])).filter (· != "Fvdep/Base64/Encode/V1_0_0.lean"))]

end Statuses

/-! Compiled-code smoke for the index value (contract U4 C4, C6, C9): the proof covers the
definitions (`AssembleExact`); these cases pin the value's layout, C6's order, the warnings' order,
the toolchain trim + the schema walk's acceptance through the compiled code. -/

namespace Assemble

open Lean FvdepCore.Json FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses
open FvdepCore.Index.Assemble

/-- A digest stand-in (the claim holds for every `h`): the frame's size. -/
def hSize (b : ByteArray) : String := toString b.size

/-- One hash path: `fvdep index`'s entry digest = H3's `digest` under tag `entry`. -/
example (F : Facts) (M : Name) :
    FvdepCore.Cli.sha (entryFrame F M) = FvdepIO.Hash.digest .entry (closureFiles F M) := rfl

def tc : String := "leanprover/lean4:v4.35.0"

def run (F : Facts) (ax : List (Name × List Name)) (l : Lists) (raw : String := tc ++ "\n") :
    Option (Value × List Warning) :=
  match assemble F ax l raw hSize with
  | .ok x => some x
  | .error _ => none

/-- An entry of `id`@`version` (no proof registry: open + a warning). -/
def other (id version : String) : Entry :=
  { Rules.entry with
    id := id
    version := version
    module :=
      .str `Fvdep.Registry.X
        (String.ofList (version.toList.map fun c => if c = '.' then '_' else c)) }

/-- The operations' (id, version) in a value. -/
def opKeys (v : Value) : List (String × String) :=
  match FvdepCore.Doc.valueAt ["operations"] v with
  | some (.arr xs) =>
    xs.filterMap fun x =>
      (FvdepCore.Doc.strAt ["id"] x).bind fun i => (FvdepCore.Doc.strAt ["version"] x).map (i, ·)
  | _ => []

def toolchainOf (raw : String) : Option String :=
  (run Statuses.lib [(Statuses.t, [])] (Rules.lists [Rules.entry]) raw).bind fun x =>
    FvdepCore.Doc.strAt ["toolchain"] x.1

def cases : List (String × (Unit → Bool)) :=
  [("assemble: one entry → the C6 value (registry strings, statuses, digest, toolchain)", fun _ =>
      let F := Statuses.lib
      let digest :=
        toString (FvdepCore.Hash.frame "fvdep/entry/1" (closureFiles F Rules.entryM)).size
      run F [(Statuses.t, [])] (Rules.lists [Rules.entry]) ==
        some
          (.obj
              [("notices", .arr []),
                ("operations",
                  .arr
                    [.obj
                        [("compat", .null), ("digest", .str digest), ("id", .str "base64.encode"),
                          ("obligations",
                            .arr
                              [.obj
                                  [("axioms", .arr []), ("name", .str "bits"),
                                    ("status", .str "proven")]]),
                          ("version", .str "1.0.0")]]),
                ("profiles", .arr []), ("removed", .arr []), ("schema", .int 2),
                ("toolchain", .str tc)],
            [])),
    ("assemble: operations in C6's order — id bytes, then the version numerically", fun _ =>
      let es :=
        [other "semver.parse" "1.0.0", other "base64.encode" "1.10.0",
          other "base64.encode" "2.0.0", other "base64.encode" "1.9.0"]
      ((run (Rules.facts []) [] (Rules.lists es)).map fun x => opKeys x.1) ==
        some
          [("base64.encode", "1.9.0"), ("base64.encode", "1.10.0"), ("base64.encode", "2.0.0"),
            ("semver.parse", "1.0.0")]),
    ("assemble: warnings in `modules` order, not the operations' order", fun _ =>
      let es := [other "semver.parse" "1.0.0", other "base64.encode" "1.0.0"]
      ((run (Rules.facts []) [] (Rules.lists es)).map fun x => x.2.map Warning.render) ==
        some
          [s!"Warning: semver.parse@1.0.0: obligation {Statuses.bits} counts as open: " ++
              "no proof registry.",
            s!"Warning: base64.encode@1.0.0: obligation {Statuses.bits} counts as open: " ++
              "no proof registry."]),
    ("assemble: the toolchain = the `lean-toolchain` text without surrounding whitespace", fun _ =>
      toolchainOf (" \t" ++ tc ++ " \r\n") == some tc && toolchainOf " \n\t" == some "" &&
        toolchainOf ("a b") == some "a b"),
    ("assemble: notices + removed records in registry order, from the registry strings", fun _ =>
      let l :=
        { Rules.lists
            [Rules.entry] with
          notices := [⟨"base64.encode", "1.0.0", "r2", some "2.0.0"⟩, ⟨"x.y", "0.1.0", "r1", none⟩]
          removed := [⟨"x.y", "0.1.0", .profile, "d", "lean", "c"⟩] }
      match run Statuses.lib [(Statuses.t, [])] l with
      | some (v, _) =>
        FvdepCore.Doc.valueAt ["notices"] v ==
            some
              (.arr
                [.obj
                    [("id", .str "base64.encode"), ("reason", .str "r2"),
                      ("replacement", .str "2.0.0"), ("version", .str "1.0.0")],
                  .obj
                    [("id", .str "x.y"), ("reason", .str "r1"), ("replacement", .null),
                      ("version", .str "0.1.0")]]) &&
          FvdepCore.Doc.valueAt ["removed"] v ==
            some
              (.arr
                [.obj
                    [("digest", .str "d"), ("id", .str "x.y"), ("kind", .str "profile"),
                      ("last_commit", .str "c"), ("toolchain", .str "lean"),
                      ("version", .str "0.1.0")]])
      | none => false),
    ("assemble: a compat edge + an obligation's axioms in the operations' values", fun _ =>
      let c := Name.str Statuses.proofsM "compat"
      let F :=
        Statuses.compatLib (some c) (Statuses.eqNewOld Statuses.newEntry.spec Rules.entry.spec)
      match
        run F [(Statuses.t, [`Z.ax]), (c, [`K.ax])]
          (Rules.lists [Rules.entry, Statuses.newEntry]) with
      | some (v, _) =>
        match FvdepCore.Doc.valueAt ["operations"] v with
        | some (.arr [o₁, o₂]) =>
          FvdepCore.Doc.valueAt ["obligations"] o₁ ==
              some
                (.arr
                  [.obj
                      [("axioms", .arr [.str "Z.ax"]), ("name", .str "bits"),
                        ("status", .str "trusts")]]) &&
            FvdepCore.Doc.valueAt ["compat"] o₂ ==
              some
                (.obj
                  [("axioms", .arr [.str "K.ax"]), ("status", .str "trusts"),
                    ("version", .str "1.0.0")])
        | _ => false
      | none => false),
    ("assemble: a theorem without an observed axiom list → the load refusal passes through",
      fun _ =>
      match assemble Statuses.lib [] (Rules.lists [Rules.entry]) tc hSize with
      | .error f =>
        render f ==
          s!"Could not load the built library: no axiom list of {Statuses.t} observed for " ++
            "base64.encode@1.0.0."
      | .ok _ => false),
    ("assemble: the value passes C6's schema walk + encodes, decoding back", fun _ =>
      let hex (_ : ByteArray) : String := String.ofList (List.replicate 64 'a')
      match assemble Statuses.lib [(Statuses.t, [])] (Rules.lists [Rules.entry]) tc hex with
      | .ok (v, _) =>
        match FvdepCore.Index.IndexFile.ofJson v with
        | .ok i =>
          match FvdepCore.Index.encodeIndex i with
          | .ok b =>
            match FvdepCore.Index.decodeIndex b with
            | .ok i' => i' == i && i.operations.length == 1
            | .error _ => false
          | .error _ => false
        | .error _ => false
      | .error _ => false),
    ("entryFrame = the H3 `fvdep/entry/1` frame over `closureFiles`", fun _ =>
      let F := Rules.facts []
      (entryFrame F Rules.entryM).data ==
        (FvdepCore.Hash.frame "fvdep/entry/1" (closureFiles F Rules.entryM)).data)]

end Assemble

/-! Compiled-code smoke for the profile rows of the index (contract U10 I1–I4): the proofs cover the
definitions (`profileStatusesExact`, `AssembleExact`, `IndexExact`); these pin I2's statuses +
warnings per claim, I3's row through the compiled code + the schema walk, I4's cap. -/

namespace ProfileIndex

open Lean FvdepCore.Json FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses
open FvdepCore.Index.Assemble

/-- R3's proof registry of the published fixture + its module, spelled apart from the shipped
`profileProofsName`. -/
def proofM : Name := `FvdepProofs.Registry.Profiles.Npm.Fixture.V1_0_0

def pubProofs : Name := .str proofM "proofs"

def exactC : Name := ProfileRules.mc "exact"

/-- A theorem `proofM.<s>` of type `ty` (default: the fixture's exact claim). -/
def thm (s : String) (ty : Expr := .const exactC []) : Decl :=
  { Statuses.thm s ty proofM with name := .str proofM s }

def t : Name := .str proofM "exact_eq"

/-- The published fixture with its proof registry (`reg`; `none` = no registry) + `extra`. -/
def lib (reg : Option Expr := some (Statuses.proofsLit [(exactC, t)]))
    (extra : List Decl := [thm "exact_eq"]) : Facts :=
  ProfileRules.facts ((reg.map (Statuses.registry pubProofs)).toList ++ extra)

def statusOf (F : Facts) (ax : List (Name × List Name))
    (l : Lists := ProfileRules.lists [ProfileRules.prof]) : Option ProfileStatus :=
  match profileStatuses F ax l with
  | .ok xs => xs.getLast?.map (·.2.2)
  | .error _ => none

def warnings (F : Facts) (ax : List (Name × List Name)) : List String :=
  ((statusOf F ax).map fun s => s.warnings.map Warning.render).getD ["(refused)"]

def claimOpen (why : String) : List String :=
  [s!"Warning: npm:fixture@1@1.0.0: claim {exactC} counts as open: {why}."]

def hex (_ : ByteArray) : String := String.ofList (List.replicate 64 'a')

/-- A published row `npm:big<i>@1` of 512 uncovered 256-byte names (8 pass 1 MiB encoded). -/
def big (i : Nat) : ProfileEntry :=
  { ProfileRules.prof with
    id := s!"npm:big{i}@1"
    module := .str (.str `Fvdep.Registry.Profiles.Npm s!"Big{i}") "V1_0_0"
    uncovered :=
      (List.range 512).map fun j => toString (10000 + j) ++ String.ofList (List.replicate 251 'x') }

def stage (ps : List ProfileEntry) :
    Except (List String × String) (List String × ByteArray × ByteArray × Nat) :=
  FvdepCore.Index.Command.indexStage hex Assemble.tc
    ⟨ProfileRules.facts, [(Statuses.t, [])], [], []⟩ (ProfileRules.lists ps)

def cases : List (String × (Unit → Bool)) :=
  [("profile statuses: a mapped theorem of the claim's type → proven, no warning", fun _ =>
      statusOf (lib) [(t, [])] == some ⟨[[(exactC, .proven, [])]], []⟩),
    ("profile statuses: an axiom beyond the standard three → trusts; sorryAx → open", fun _ =>
      statusOf (lib) [(t, [`Z.ax, `propext])] == some ⟨[[(exactC, .trusts, ["Z.ax"])]], []⟩ &&
        statusOf (lib) [(t, [`sorryAx])] == some ⟨[[(exactC, .«open», ["sorryAx"])]], []⟩),
    ("profile statuses: no registry, unmapped, mapped twice, another statement → open + warning",
      fun _ =>
      warnings (lib none) [] == claimOpen "no proof registry" &&
        warnings (lib (some (Statuses.proofsLit []))) [] == claimOpen "no theorem is mapped" &&
        warnings (lib (some (Statuses.proofsLit [(exactC, t), (exactC, t)]))) [(t, [])] ==
          claimOpen "two theorems are mapped" &&
        warnings (lib (extra := [thm "exact_eq" (.const `True [])])) [(t, [])] ==
          claimOpen s!"{t} proves another statement"),
    ("profile statuses: a mapped compat theorem is ignored (a profile declares none)", fun _ =>
      warnings (lib (some (Statuses.proofsLit [(exactC, t)] (some t)))) [(t, [])] ==
        [s!"Warning: npm:fixture@1@1.0.0: the compat theorem {t} is ignored: " ++
            "no compat is declared."]),
    ("profile statuses: a preview reads FvdepProofs.Preview.Registry.Profiles.<P>.V….proofs",
      fun _ =>
      let pre : ProfileEntry :=
        { ProfileRules.prof with
          module := ProfileRules.preM, version := "1.1.0" }
      let reg := Name.str `FvdepProofs.Preview.Registry.Profiles.Npm.Fixture.V1_1_0 "proofs"
      let F :=
        ProfileRules.facts
          [Statuses.registry reg (Statuses.proofsLit [(exactC, t)]), thm "exact_eq"]
      statusOf F [(t, [])] (ProfileRules.lists [] [pre]) == some ⟨[[(exactC, .proven, [])]], []⟩),
    ("profile statuses: no axiom list for a mapped theorem → the load refusal", fun _ =>
      match profileStatuses (lib) [] (ProfileRules.lists [ProfileRules.prof]) with
      | .error f =>
        render f ==
          s!"Could not load the built library: no axiom list of {t} observed for " ++
            "npm:fixture@1@1.0.0."
      | .ok _ => false),
    ("assemble: a profile → its I3 row (registry strings, area, digest, claim status)", fun _ =>
      let F := lib
      let digest :=
        toString
          (FvdepCore.Hash.frame "fvdep/entry/1"
              (closureFilesIn F [`Fvdep, `FvdepPreview] ProfileRules.profM)).size
      let m (s : String) : Value := .str (toString (ProfileRules.mc s))
      match
        assemble F [(Statuses.t, []), (t, [])] (ProfileRules.lists [ProfileRules.prof]) Assemble.tc
          Assemble.hSize with
      | .ok (v, ws) =>
        ws.length == 1 &&
          FvdepCore.Doc.valueAt ["profiles"] v ==
            some
              (.arr
                [.obj
                    [("area", .str "published"), ("artifact", .str ProfileRules.prof.artifact),
                      ("digest", .str digest), ("id", .str "npm:fixture@1"),
                      ("module", .str "Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0"),
                      ("notes", .arr []),
                      ("operations",
                        .arr
                          [.obj
                              [("adapters",
                                  .obj
                                    [("input", m "input"), ("output", m "output"),
                                      ("says", .str "Identity.")]),
                                ("api", .str "encode(bytes)"),
                                ("contract", .str "base64.encode@1.0.0"), ("deviations", .arr []),
                                ("domain",
                                  .obj [("name", m "domain"), ("says", .str "Every input.")]),
                                ("exact",
                                  .obj
                                    [("axioms", .arr []), ("claim", m "exact"),
                                      ("status", .str "proven")]),
                                ("model", .obj [("name", m "model"), ("says", .str "A port.")]),
                                ("name", .str "encode")]]),
                      ("options", .arr []), ("runtime", .str "node 24.0.0"), ("uncovered", .arr []),
                      ("version", .str "1.0.0")]])
      | .error _ => false),
    ("assemble: profile rows by id bytes, then version, across both areas; schema 2 decodes",
      fun _ =>
      let a : ProfileEntry :=
        { ProfileRules.prof with
          id := "npm:a@1", module := `Fvdep.Registry.Profiles.Npm.A.V2_0_0, version := "2.0.0",
          uncovered := ["decode"] }
      let b : ProfileEntry :=
        { ProfileRules.prof with
          id := "npm:a@1", module := `FvdepPreview.Registry.Profiles.Npm.A.V10_0_0,
          version := "10.0.0", operations := [{ ProfileRules.op with name := "decode" }],
          uncovered := ["encode"] }
      match
        assemble (ProfileRules.facts) [(Statuses.t, [])]
          (ProfileRules.lists [ProfileRules.prof, a] [b]) Assemble.tc hex with
      | .ok (v, _) =>
        match FvdepCore.Index.IndexFile.ofJson v with
        | .ok i =>
          (i.profiles.getD []).map (fun r => (r.id, toString r.version, r.area.text)) ==
            [("npm:a@1", "2.0.0", "published"), ("npm:a@1", "10.0.0", "preview"),
              ("npm:fixture@1", "1.0.0", "published")]
        | .error _ => false
      | .error _ => false),
    ("assemble: I3's names = the string components joined by `.` (P6's spelling)", fun _ =>
      claimValue (ProfileRules.mc "fun", .proven, []) ==
        .obj
          [("axioms", .arr []), ("claim", .str "Fvdep.Profiles.Npm.Fixture.V1_0_0.fun"),
            ("status", .str "proven")]),
    ("admit: a profile history line names its profile (B5's subject)", fun _ =>
      FvdepCore.Admit.lineSubject (.profileVanished "c" .published "npm:x@1" Doc.ver) ==
          "npm:x@1@1.0.0" &&
        FvdepCore.Admit.lineSubject (.profileChanged "c" .preview "npm:y@2" Doc.ver) ==
          "npm:y@2@1.0.0"),
    ("index: I4 — an encoded index over 1 MiB refuses with its size; the entry count", fun _ =>
      match stage ((List.range 8).map big), stage [big 0] with
      | .error (_, m), .ok (_, b, _, n) =>
        m.startsWith "The index would pass 1 MiB (" && b.size ≤ 1048576 && n == 2
      | _, _ => false),
    ("index: U11 A2 — the stage's feed holds each profile row's (area, id, version)", fun _ =>
      match stage [big 0] with
      | .ok (_, _, fb, _) =>
        match FvdepCore.Lifecycle.decodeLifecycle fb with
        | .ok f => f.profiles == [⟨.published, "npm:big0@1", Doc.ver⟩]
        | .error _ => false
      | .error _ => false)]

end ProfileIndex

/-! Compiled-code smoke for the history gate (contract U4 C7 + C9): the proof covers the definition
(`HistoryExact`); these cases pin C9's texts, its order + C7's witness rule through the compiled
code. -/

namespace History

open FvdepCore.Ids FvdepCore.Index FvdepCore.Index.History

def sha (c : Char) : String := String.ofList (List.replicate 40 c)

def commitOf (c : Char) : Commit := (Commit.parse (sha c)).getD Doc.cm

def tcA : String := "leanprover/lean4:v4.35.0"

def tcB : String := "leanprover/lean4:v9.9.9"

def op (digest : Char := '1') : Operation :=
  ⟨Doc.mid "base64.encode", Doc.ver, Doc.d64 digest, [], none⟩

def rec' (last : Char) (toolchain : String := tcA) (digest : Char := '1') : Removed :=
  ⟨.operation (Doc.mid "base64.encode"), Doc.ver, Doc.d64 digest, commitOf last, toolchain⟩

def notice (reason : String := "r") : Notice :=
  ⟨.operation (Doc.mid "base64.encode"), Doc.ver, reason, none⟩

/-- U11 B5: a removed record of profile `npm:x@1` at `v`. -/
def prec (last : Char) (toolchain : String := tcA) (digest : Char := '1')
    (v : EntryVersion := Doc.ver) : Removed :=
  ⟨.profile "npm:x@1", v, Doc.d64 digest, commitOf last, toolchain⟩

def idx (ops : List Operation) (toolchain : String := tcA) (removed : List Removed := [])
    (notices : List Notice := []) : IndexFile := ⟨toolchain, ops, notices, removed, none⟩

def base (c : Char) (i : IndexFile) : Baseline := ⟨sha c, some (.ok i)⟩

def lines (w : Option IndexFile) (head : Baseline) (parents : List Baseline := []) : List String :=
  (history (.ok w) head parents).map Line.render

def subj : String := "base64.encode@1.0.0"

/-- U10 I5: a profile row of `npm:x@1`@1.0.0 in `area` with digest `digest`. -/
def prow (area : Area := .published) (digest : Char := '1') : ProfileRow :=
  ⟨area, "npm:x@1", Doc.ver, "Fvdep.Registry.Profiles.Npm.X.V1_0_0", Doc.d64 digest, "a", "r", [],
    [], [], []⟩

/-- A schema-2 index: the operation + `ps` (+ `notices` + `removed`). -/
def idx2 (ps : List ProfileRow) (notices : List Notice := []) (removed : List Removed := []) :
    IndexFile := ⟨tcA, [op], notices, removed, some ps⟩

def cases : List (String × (Unit → Bool)) :=
  [("history: I5 — profile rows keyed by (area, id, version): unchanged, changed, vanished",
      fun _ =>
      lines (some (idx2 [prow])) (base 'b' (idx2 [prow])) == [] &&
        lines (some (idx2 [prow .published '3'])) (base 'b' (idx2 [prow])) ==
          [s!"history: {sha 'b'}: published profile npm:x@1@1.0.0 changed its digest"] &&
        lines (some (idx2 [])) (base 'b' (idx2 [prow])) [base 'c' (idx2 [prow .preview])] ==
          [s!"history: {sha 'b'}: published profile npm:x@1@1.0.0 vanished",
            s!"history: {sha 'c'}: preview profile npm:x@1@1.0.0 vanished"]),
    ("history: I5 — a row moved to the other area vanished from its own; schema 1 holds none",
      fun _ =>
      lines (some (idx2 [prow .preview])) (base 'b' (idx2 [prow])) ==
          [s!"history: {sha 'b'}: published profile npm:x@1@1.0.0 vanished"] &&
        lines (some (idx2 [])) (base 'b' (idx [op])) == []),
    ("history: I5 — profile lines after the operations', before the logs' extension", fun _ =>
      lines (some (idx2 [] [notice "b"])) (base 'b' (idx2 [prow] [notice "a"] [rec' 'f'])) ==
        [s!"history: {sha 'b'}: published profile npm:x@1@1.0.0 vanished",
          s!"history: {sha 'b'}: the removed records do not extend this commit's",
          s!"history: {sha 'b'}: the notices do not extend this commit's"]),
    ("history: an unchanged index → no line", fun _ =>
      lines (some (idx [op])) (base 'b' (idx [op])) [base 'c' (idx [op])] == []),
    ("history: a changed digest → one line per baseline, HEAD first", fun _ =>
      lines (some (idx [op '3'])) (base 'b' (idx [op])) [base 'c' (idx [op])] ==
        [s!"history: {sha 'b'}: {subj} changed its digest",
          s!"history: {sha 'c'}: {subj} changed its digest"]),
    ("history: a vanished operation; an absent working index = an empty one", fun _ =>
      lines (some (idx [])) (base 'b' (idx [op])) == [s!"history: {sha 'b'}: {subj} vanished"] &&
        lines none (base 'b' (idx [op])) == [s!"history: {sha 'b'}: {subj} vanished"]),
    ("history: a removal record with another digest → changed its digest, checked first", fun _ =>
      lines (some (idx [] tcA [rec' 'b' tcA '3'] [notice])) (base 'b' (idx [op])) ==
        [s!"history: {sha 'b'}: {subj} changed its digest"]),
    ("history: a removal without a toolchain change", fun _ =>
      lines (some (idx [] tcA [rec' 'b'] [notice])) (base 'b' (idx [op])) ==
        [s!"history: {sha 'b'}: {subj} was removed without a toolchain change"]),
    ("history: an uncommitted removal names HEAD as its lastCommit (C7)", fun _ =>
      lines (some (idx [] tcB [rec' 'b'] [notice])) (base 'b' (idx [op])) == [] &&
        lines (some (idx [] tcB [rec' 'e'] [notice])) (base 'b' (idx [op])) ==
          [s!"history: {sha 'b'}: {subj}: the removal names lastCommit {sha 'e'}, " ++
              s!"expected {sha 'b'}"]),
    ("history: a removal record of another toolchain than its witness's", fun _ =>
      lines (some (idx [] tcB [rec' 'b' tcB] [notice])) (base 'b' (idx [op])) ==
        [s!"history: {sha 'b'}: {subj}: the removal names toolchain {tcB}, expected {tcA}"]),
    ("history: a committed removal — any parent listing the operation is a witness", fun _ =>
      let w := idx [] tcB [rec' 'd'] [notice]
      lines (some w) (base 'b' w) [base 'c' (idx [op]), base 'd' (idx [op])] == [] &&
        lines (some w) (base 'b' w) [base 'c' (idx [op]), base 'd' (idx [] tcA [] [])] ==
          [s!"history: {sha 'c'}: {subj}: the removal names lastCommit {sha 'd'}, " ++
              s!"expected {sha 'c'}"]),
    ("history: a parent already holding the record → no witness line (preserved)", fun _ =>
      let w := idx [] tcB [rec' 'e'] [notice]
      lines (some w) (base 'b' w) [base 'c' w, base 'd' (idx [op])] == []),
    ("history: removed records + notices not extending a baseline's, after its operations", fun _ =>
      lines (some (idx [op] tcA [] [notice "b"]))
          (base 'b' (idx [op] tcA [rec' 'f'] [notice "a"])) ==
        [s!"history: {sha 'b'}: the removed records do not extend this commit's",
          s!"history: {sha 'b'}: the notices do not extend this commit's"]),
    ("history: the parents' diverging notices → that line first", fun _ =>
      let l := idx [op] tcA [] [notice "l"]
      let r := idx [op] tcA [] [notice "r"]
      lines (some l) (base 'b' l) [base 'c' l, base 'd' r] ==
        [s!"history: {sha 'b'}: the parents' notices diverge: rebase to linearize",
          s!"history: {sha 'd'}: the notices do not extend this commit's"]),
    ("history: B5 — a profile removal: digest, same toolchain, the witness's lastCommit + " ++
        "toolchain",
      fun _ =>
      let w (r : Removed) (t : String) : IndexFile :=
        ⟨t, [op], [⟨.profile "npm:x@1", Doc.ver, "r", none⟩], [r], some []⟩
      let h := base 'b' (idx2 [prow])
      let pre := s!"history: {sha 'b'}: published profile npm:x@1@1.0.0"
      lines (some (w (prec 'b' tcB '3') tcB)) h == [pre ++ " changed its digest"] &&
        lines (some (w (prec 'b') tcA)) h == [pre ++ " was removed without a toolchain change"] &&
        lines (some (w (prec 'b') tcB)) h == [] &&
        lines (some (w (prec 'e') tcB)) h ==
          [pre ++ s!": the removal names lastCommit {sha 'e'}, expected {sha 'b'}"] &&
        lines (some (w (prec 'b' tcB) tcB)) h ==
          [pre ++ s!": the removal names toolchain {tcB}, expected {tcA}"]),
    ("history: B5 — a removed record no decoded baseline lists or holds → one line under HEAD's " ++
        "first parent (HEAD without one), after every baseline's; none when none decodes",
      fun _ =>
      let v9 : EntryVersion := ⟨9, 9, 9⟩
      let orr : Removed :=
        ⟨.operation (Doc.mid "base64.encode"), v9, Doc.d64 '1', commitOf 'b', tcB⟩
      let w : IndexFile := ⟨tcB, [op], [], [prec 'b' tcA '1' v9, orr], some [prow]⟩
      let msg (c : Char) : List String :=
        [s!"history: {sha c}: profile npm:x@1@9.9.9: the removal names no listed entry",
          s!"history: {sha c}: base64.encode@9.9.9: the removal names no listed entry"]
      lines (some w) (base 'b' (idx2 [prow])) [base 'c' (idx2 [prow])] == msg 'c' &&
        lines (some w) (base 'b' (idx2 [prow])) == msg 'b' &&
        (history (.ok (some w)) ⟨sha 'b', none⟩ []).map Line.render == []),
    ("history: B5 — a removed record every baseline holds + none lists → no line (held = seen)",
      fun _ =>
      let w := idx [] tcB [rec' 'e'] [notice]
      lines (some w) (base 'b' w) [base 'c' w] == []),
    ("history: B5's lines name their entry for admission's C7 refusals (lineSubject)", fun _ =>
      let opId : EntryId := .operation (Doc.mid "base64.encode")
      FvdepCore.Admit.lineSubject (.profileSameToolchain "c" .published "npm:x@1" Doc.ver) ==
          "npm:x@1@1.0.0" &&
        FvdepCore.Admit.lineSubject (.profileToolchain "c" .preview "npm:x@1" Doc.ver "a" "b") ==
          "npm:x@1@1.0.0" &&
        FvdepCore.Admit.lineSubject (.noWitness "c" (.profile "npm:x@1") Doc.ver) ==
          "npm:x@1@1.0.0" &&
        FvdepCore.Admit.lineSubject (.noWitness "c" opId Doc.ver) == subj),
    ("history: an undecodable baseline → its line alone; an undecodable working index → alone",
      fun _ =>
      (history (.ok (some (idx [op]))) ⟨sha 'b', some (.error "malformed")⟩ []).map Line.render ==
          [s!"history: {sha 'b'}: index.json does not decode: malformed"] &&
        (history (.error "malformed") (base 'b' (idx [op])) []).map Line.render ==
          ["history: working tree: index.json does not decode: malformed"])]

end History

/-! Compiled-code smoke for hashing (contract U3 S3, S5, H1–H3): FIPS 180-4 example digests through
HACL*'s C, streaming = one-shot over splits + shared states, hex + frame bytes, `unframe` refusals.
The blind suite (`tests/codec/`) carries NIST CAVP + the `sha256sum` differential. -/

namespace Hash

open FvdepCore.Hash FvdepIO.Hash

def bytes (xs : List Nat) : ByteArray := ⟨(xs.map Nat.toUInt8).toArray⟩

def text (s : String) : ByteArray := s.toUTF8

/-- `n < 256` as 8 big-endian bytes. -/
def be (n : Nat) : List Nat := [0, 0, 0, 0, 0, 0, 0, n]

/-- The shipped hash step (`FvdepIO.Hash.sha256Hex`), short for the known answers below. -/
def hexOf (b : ByteArray) : String := sha256Hex b

def million : ByteArray := ⟨(List.replicate 1000000 (97 : UInt8)).toArray⟩

/-- `b` fed in chunks of `n` bytes (the last shorter). -/
def chunked (b : ByteArray) (n : Nat) : ByteArray :=
  Sha256.finish <|
    (List.range ((b.size + n - 1) / n)).foldl
      (fun s i => Sha256.update s (b.extract (i * n) (i * n + n))) Sha256.init

def msg448 : String := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"

def cases : List (String × (Unit → Bool)) :=
  [("sha256: FIPS 180-4 examples (empty, abc, 448-bit, 10^6 × a)", fun _ =>
      hexOf .empty == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
        hexOf (text "abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
        hexOf (text msg448) == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" &&
        hexOf million == "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
    ("sha256: update over 1, 7, 55, 63, 64, 65, 4096-byte chunks = one-shot", fun _ =>
      let b := (text msg448).extract 0 56 ++ million.extract 0 9000
      [1, 7, 55, 63, 64, 65, 4096].all fun n => (chunked b n).data == (sha256 b).data),
    ("sha256: a shared state branches without interference + stays reusable", fun _ =>
      let s := Sha256.update Sha256.init (text "abc")
      let x := Sha256.finish (Sha256.update s (text msg448))
      let y := Sha256.finish (Sha256.update s million)
      x.data == (sha256 (text ("abc" ++ msg448))).data &&
        y.data == (sha256 (text "abc" ++ million)).data &&
        (Sha256.finish s).data == (sha256 (text "abc")).data),
    ("hex: two lowercase digits per byte, high nibble first", fun _ =>
      hex (bytes [0, 15, 16, 160, 255]) == "000f10a0ff" && hex .empty == ""),
    ("frame: H2 layout (multibyte tag + path, files in path order, UTF-8 lengths)", fun _ =>
      (frame "t\u00e9" [("b", bytes [1]), ("\u00e9", .empty), ("a", bytes [2, 3])]).data ==
        (bytes
            ([0, 0, 0, 0, 0, 0, 0, 3, 116, 195, 169, 0, 0, 0, 0, 0, 0, 0, 3] ++
              [0, 0, 0, 0, 0, 0, 0, 1, 97, 0, 0, 0, 0, 0, 0, 0, 2, 2, 3] ++
              [0, 0, 0, 0, 0, 0, 0, 1, 98, 0, 0, 0, 0, 0, 0, 0, 1, 1] ++
              [0, 0, 0, 0, 0, 0, 0, 2, 195, 169, 0, 0, 0, 0, 0, 0, 0, 0])).data),
    ("unframe: frame round trip; truncation, a trailing byte, unsorted + repeated paths → none",
      fun _ =>
      let fs := [("b", bytes [1]), ("a", bytes [2, 3])]
      let f := frame "tag" fs
      let sorted := [("a", bytes [2, 3]), ("b", bytes [1])]
      (match unframe f with
        | some (t, gs) =>
          t == "tag" && gs.map (fun g => (g.1, g.2.data)) == sorted.map (fun g => (g.1, g.2.data))
        | none => false) &&
        (unframe (f.extract 0 (f.size - 1))).isNone &&
        (unframe (f.push 0)).isNone &&
        (unframe
            (bytes
              (be 3 ++ [116, 97, 103] ++ be 2 ++ be 1 ++ [98] ++ be 0 ++ be 1 ++ [97] ++
                be 0))).isNone &&
        (unframe
            (bytes
              (be 3 ++ [116, 97, 103] ++ be 2 ++ be 1 ++ [97] ++ be 0 ++ be 1 ++ [97] ++
                be 0))).isNone),
    ("digest: hex SHA-256 of the tagged frame; adapter entries: argv first, named paths once",
      fun _ =>
      digest .entry [("x", text "y")] == hexOf (frame "fvdep/entry/1" [("x", text "y")]) &&
        (adapterEntries ["run", "a.py", "a.py"]
                [("a.py", text "1"), ("a.py", text "1"), ("", text "2")]).map
            (·.1) ==
          ["", "a.py"] &&
        (argvBytes ["ab", ""]).data ==
          (bytes
              [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 97, 98, 0, 0, 0, 0, 0, 0, 0,
                0]).data)]

end Hash

/-! Compiled-code checks for SHA-512 (contract `docs/contracts/U13-growth.md` I3 + A5; residue
`sha`): the FIPS 180-4 examples, NIST CAVP's byte-oriented short messages + Monte Carlo
checkpoints (`tests/sha512/nist`, each file's bytes pinned by its `SHA256SUMS`), the padding edges
+ 1 MiB ± 1 against coreutils' `sha512sum`, the borrowed input left unchanged. The chunked path
past the one-shot limit runs at lowered ceilings in fuzz target `sha512` (stage `fuzz-replay`:
gcc ASan + UBSan). -/

namespace Sha512T

open FvdepIO.Hash

/-- FIPS 180-4's two-block example (896 bits). -/
def msg896 : String :=
  "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
    "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"

/-- `n` bytes, byte `i` = (7 · i + n) mod 251: each length its own content. -/
def pattern (n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => ((7 * i + n) % 251).toUInt8).toArray⟩

/-- A lowercase hex digit's value. -/
def digit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

/-- Lowercase hex → its bytes, else `none`. -/
def unhexL : List Char → Option (List UInt8)
  | [] => some []
  | h :: l :: t => do
    let a ← digit h
    let b ← digit l
    let r ← unhexL t
    pure ((16 * a + b).toUInt8 :: r)
  | [_] => none

def unhex (s : String) : Option ByteArray := (unhexL s.toList).map fun xs => ⟨xs.toArray⟩

/-- A CAVP line `key = value` (CR dropped), else `none`. -/
def field (line : String) : Option (String × String) :=
  match (String.ofList (line.toList.filter (· != '\r'))).splitOn " = " with
  | [k, v] => some (k, v)
  | _ => none

/-- ShortMsg's records in order: `Len` (bits), `Msg`, `MD`. -/
def shortL : List (String × String) → List (Nat × String × String)
  | ("Len", n) :: ("Msg", m) :: ("MD", d) :: rest => (n.toNat!, m, d) :: shortL rest
  | _ :: rest => shortL rest
  | [] => []

/-- SHAVS 6.4's Monte Carlo step: three copies of the seed, then 1,000 hashes, each of the last
three digests joined. -/
def monteStep (seed : ByteArray) : ByteArray :=
  ((List.range 1000).foldl (fun (a, b, c) _ => (b, c, sha512 (a ++ b ++ c))) (seed, seed, seed)).2.2

/-- One `.rsp` file of `tests/sha512/nist`, its bytes = its `SHA256SUMS` line's. -/
def pinned (name : String) : IO String := do
  let dir : System.FilePath := ".." / "tests" / "sha512" / "nist"
  let sums ← IO.FS.readFile (dir / "SHA256SUMS")
  let b ← IO.FS.readBinFile (dir / name)
  unless (sums.splitOn "\n").contains (sha256Hex b ++ "  " ++ name) do
    throw (IO.userError s!"{name}: its bytes differ from SHA256SUMS")
  match String.fromUTF8? b with
  | some t =>
    pure t
  | none =>
    throw (IO.userError s!"{name} is not UTF-8")

/-- coreutils' `sha512sum` over `b` (a file in a fresh directory): its 128 hex digits. -/
def coreutils (b : ByteArray) : IO String := do
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeBinFile (dir / "m") b
    let o ← IO.Process.output { cmd := "sha512sum", args := #[(dir / "m").toString] }
    unless o.exitCode == 0 do
      throw (IO.userError s!"sha512sum exited {o.exitCode}: {o.stderr}")
    pure (String.ofList (o.stdout.toList.take 128))
  finally
    IO.FS.removeDirAll dir

def cases : List (String × (Unit → Bool)) :=
  [("sha512: FIPS 180-4 examples (empty, abc, 896-bit, 10^6 × a)", fun _ =>
      sha512Hex .empty ==
          "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
            "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e" &&
        sha512Hex (Hash.text "abc") ==
          "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
            "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" &&
        sha512Hex (Hash.text msg896) ==
          "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
            "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909" &&
        sha512Hex Hash.million ==
          "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb" ++
            "de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"),
    ("sha512: 64 bytes out; the borrowed input stays unchanged", fun _ =>
      let b := pattern 300
      (sha512 b).size == 64 && b.size == 300 &&
        (List.range 300).all fun i => b.get! i == ((7 * i + 300) % 251).toUInt8)]

def ioCases : List (String × IO Bool) :=
  [("sha512: NIST CAVP short messages (129 vectors, 0–1,024 bits; pinned bytes)", do
      let vs := shortL (((← pinned "SHA512ShortMsg.rsp").splitOn "\n").filterMap field)
      return vs.length == 129 &&
          vs.all fun (n, m, d) =>
            n % 8 == 0 &&
              (match unhex m with
              | some b => sha512Hex (b.extract 0 (n / 8)) == d
              | none => false)),
    ("sha512: NIST CAVP Monte Carlo (100 checkpoints of 1,000 chained hashes; pinned bytes)", do
      let fs := ((← pinned "SHA512Monte.rsp").splitOn "\n").filterMap field
      let mds := (fs.filter (·.1 == "MD")).map (·.2)
      match (fs.find? (·.1 == "Seed")).bind (unhex ·.2) with
      | some seed =>
        let (_, ok) :=
          mds.foldl
            (fun (s, acc) md =>
              let n := monteStep s
              (n, acc && FvdepCore.Hash.hex n == md))
            (seed, true)
        return mds.length == 100 && ok
      | none =>
        return false),
    ("sha512: padding edges + 1 MiB ± 1 = coreutils' sha512sum", do
      [0, 1, 111, 112, 113, 127, 128, 129, 239, 240, 255, 256, 257, 1048575, 1048576, 1048577].allM
          fun n => do
          let b := pattern n
          return sha512Hex b == (← coreutils b))]

end Sha512T

/-! Compiled-code smoke for `fvdep.toml` (contract U3 T1–T4): the text stage's order + offsets,
validation + refusal order, the canonical bytes, the read path through Lake's parser. The blind
suite (`tests/manifest/`) carries the T3 oracle, the T4 encoder + `tomllib`. -/

namespace Manifest

open FvdepCore.Manifest FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepIO.Toml

def bytes (xs : List Nat) : ByteArray := ⟨(xs.map Nat.toUInt8).toArray⟩

def textError? : Except TextError String → Option TextError
  | .error e => some e
  | .ok _ => none

def textOk? : Except TextError String → Option String
  | .ok s => some s
  | .error _ => none

def lib : String := "0123456789abcdef0123456789abcdef01234567"

def commit : Commit := (Commit.parse lib).getD FvdepCore.Doc.defaultCommit

def proofEntry : Entry :=
  { decl :=
      { module := (ModuleId.parse "base64.encode").getD FvdepCore.Doc.defaultModule
        version := ⟨1, 0, 0⟩
        shape := some .abi
        kind := .proof
        impl := some "Impl.encode"
        proof := some "Proof.encode_eq"
        adapter := none }
    implModules := ["Impl", "Impl.B"]
    proofModules := ["Proof"] }

def diffEntry : Entry :=
  { decl :=
      { module := (ModuleId.parse "base64.decode").getD FvdepCore.Doc.defaultModule
        version := ⟨1, 2, 3⟩
        shape := none
        kind := .differential
        impl := none
        proof := none
        adapter := some ["py\"th\\on\u0001", "", "é😀\x7f"] }
    implModules := []
    proofModules := [] }

def sample : ManifestFile := ⟨commit, .development, [diffEntry, proofEntry]⟩

/-- U11 T1: `proofEntry` whose proof proves 1.1.0's statement. -/
def forEntry : Entry := { proofEntry with proofFor := some ⟨1, 1, 0⟩ }

def forSample : ManifestFile := ⟨commit, .required, [forEntry]⟩

def sampleText : String :=
  "schema = 1\n\n[library]\ncommit = \"" ++ lib ++ "\"\n\n[policy]\nproof = \"development\"\n\n" ++
    "[modules.\"base64.decode\"]\nversion = \"1.2.3\"\nevidence = \"differential\"\n" ++
    "adapter = [\"py\\\"th\\\\on\\u0001\", \"\", \"é😀\\u007F\"]\n\n[modules.\"base64.encode\"]\n" ++
    "version = \"1.0.0\"\nshape = \"abi\"\nimpl_modules = [\"Impl\", \"Impl.B\"]\n" ++
    "proof_modules = [\"Proof\"]\nimpl = \"Impl.encode\"\nproof = \"Proof.encode_eq\"\n"

def root (ms : List (String × Tree)) : Tree :=
  .tbl ([("schema", .int 1), ("library", .tbl [("commit", .str lib)])] ++ ms)

def acceptsAs (t : Tree) (m : ManifestFile) : Bool :=
  match validate t with
  | .ok m' => m' == m
  | .error _ => false

def refusedAs (t : Tree) (e : ManifestError) : Bool :=
  match validate t with
  | .error e' => e' == e
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("manifest: text stage = size, then BOM, then the first UTF-8 offset, else the text", fun _ =>
      let big := bytes (List.replicate 65537 97)
      textError? (textStage big) == some .tooLarge &&
        textError? (textStage (bytes ([0xEF, 0xBB, 0xBF] ++ List.replicate 65534 97))) ==
          some .tooLarge &&
        textError? (textStage (bytes [0xEF, 0xBB, 0xBF, 0x61])) == some .bom &&
        textError? (textStage (bytes [0x61, 0xC3, 0x28])) == some (.utf8 1) &&
        textOk? (textStage (bytes (List.replicate 65536 97))) ==
          some (String.ofList (List.replicate 65536 'a'))),
    ("manifest: utf8ErrorOffset = the longest valid prefix (truncated, overlong, surrogate)",
      fun _ =>
      utf8ErrorOffset (bytes [0xE2, 0x82]) == some 0 &&
        utf8ErrorOffset (bytes [0x41, 0xE2, 0x82]) == some 1 &&
        utf8ErrorOffset (bytes [0xC0, 0x80]) == some 0 &&
        utf8ErrorOffset (bytes [0xED, 0xA0, 0x80]) == some 0 &&
        utf8ErrorOffset (bytes [0xF0, 0x9F, 0x98, 0x80, 0xFF]) == some 4 &&
        utf8ErrorOffset (bytes [0xF0, 0x9F, 0x98, 0x80]) == none),
    ("manifest: printManifest = the canonical bytes (escapes, \\u00XX, non-BMP)", fun _ =>
      (printManifest sample).data == sampleText.toUTF8.data),
    ("manifest: validate (toTree m) = m, member order free", fun _ =>
      let t :=
        root
          [("policy", .tbl [("proof", .str "development")]),
            ("modules",
              .tbl
                [("base64.encode", .tbl ((entryMembers proofEntry).reverse)),
                  ("base64.decode", .tbl (entryMembers diffEntry))])]
      acceptsAs (toTree sample) sample && acceptsAs t sample),
    ("manifest: refusal order: repeated key, schema, unknown (byte order), missing library",
      fun _ =>
      refusedAs (.tbl [("b", .int 1), ("a", .int 1), ("b", .int 2), ("a", .int 3)])
          ⟨[], .duplicateKey "a"⟩ &&
        refusedAs (.tbl [("library", .int 1)]) ⟨[.key "schema"], .missingField⟩ &&
        refusedAs (.tbl [("schema", .str "1")]) ⟨[.key "schema"], .wrongType .integer⟩ &&
        refusedAs (.tbl [("schema", .int 2)]) ⟨[.key "schema"], .badValue⟩ &&
        refusedAs (.tbl [("schema", .int 1), ("zeta", .int 1), ("alpha", .int 1)])
          ⟨[.key "alpha"], .unknownField⟩ &&
        refusedAs (.tbl [("schema", .int 1)]) ⟨[.key "library"], .missingField⟩ &&
        refusedAs (.arr []) ⟨[], .wrongType .table⟩),
    ("manifest: entry rules: evidence kinds, forbidden + missing keys, list repeats, overlap",
      fun _ =>
      let entry (ms : List (String × Tree)) := root [("modules", .tbl [("base64.encode", .tbl ms)])]
      let p := [FvdepCore.Json.PathSeg.key "modules", .key "base64.encode"]
      refusedAs (entry [("evidence", .str "proof")]) ⟨p ++ [.key "evidence"], .badValue⟩ &&
        refusedAs (entry [("evidence", .int 1)]) ⟨p ++ [.key "evidence"], .wrongType .string⟩ &&
        refusedAs
          (entry
            [("evidence", .str "differential"), ("version", .str "1.0.0"),
              ("adapter", .arr [.str "x"]), ("shape", .str "fn")])
          ⟨p ++ [.key "shape"], .forbiddenField⟩ &&
        refusedAs (entry [("version", .str "1.0.0")]) ⟨p ++ [.key "impl"], .missingField⟩ &&
        refusedAs
          (entry
            ((entryMembers proofEntry).map fun m =>
              if m.1 == "impl_modules" then (m.1, .arr [.str "A", .str "B", .str "A"]) else m))
          ⟨p ++ [.key "impl_modules", .index 2], .badValue⟩ &&
        refusedAs
          (entry
            ((entryMembers proofEntry).map fun m =>
              if m.1 == "proof_modules" then (m.1, .arr [.str "Impl.B", .str "Impl"]) else m))
          ⟨p, .inBothLists "Impl"⟩),
    ("manifest: keyPath quotes non-bare keys + renders indices", fun _ =>
      keyPath [.key "modules", .key "base64.encode", .key "impl_modules", .index 1] ==
          "modules.\"base64.encode\".impl_modules[1]" &&
        keyPath [.key "a-b_1"] == "a-b_1" &&
        keyPath [.key ""] == "\"\""),
    ("manifest: a Lake message's C1 + C0 controls render escaped (interface §1 line rule)", fun _ =>
      (ReadError.parse (.syntax 1 0 "bad \u0085\u009b\x1b token")).detail ==
        "syntax at 1:1: bad \\u0085\\u009B\\u001B token"),
    ("manifest: proof_for (U11 T1) printed after proof; validate (toTree m) = m; reads back",
      fun _ =>
      let text := String.fromUTF8! (printManifest forSample)
      text.endsWith "proof = \"Proof.encode_eq\"\nproof_for = \"1.1.0\"\n" &&
        acceptsAs (toTree forSample) forSample &&
        acceptsAs
          (root [("modules", .tbl [("base64.encode", .tbl ((entryMembers forEntry).reverse))])])
          forSample),
    ("manifest: proof_for rules: kind, spelling, equal to version after the overlap, " ++
        "forbidden in a differential entry (U11 T1)",
      fun _ =>
      let entry (ms : List (String × Tree)) := root [("modules", .tbl [("base64.encode", .tbl ms)])]
      let p := [FvdepCore.Json.PathSeg.key "modules", .key "base64.encode"]
      let withPf (v : Tree) := entryMembers proofEntry ++ [("proof_for", v)]
      refusedAs (entry (withPf (.str "1.0.0"))) ⟨p ++ [.key "proof_for"], .equalsVersion⟩ &&
        refusedAs (entry (withPf (.str "01.0.0"))) ⟨p ++ [.key "proof_for"], .badValue⟩ &&
        refusedAs (entry (withPf (.int 1))) ⟨p ++ [.key "proof_for"], .wrongType .string⟩ &&
        refusedAs
          (entry
            ((withPf (.str "1.0.0")).map fun m =>
              if m.1 == "proof_modules" then (m.1, .arr [.str "Impl"]) else m))
          ⟨p, .inBothLists "Impl"⟩ &&
        refusedAs (entry (entryMembers diffEntry ++ [("proof_for", .str "1.0.0")]))
          ⟨p ++ [.key "proof_for"], .forbiddenField⟩ &&
        (ManifestError.mk (p ++ [.key "proof_for"]) .equalsVersion).detail ==
          "modules.\"base64.encode\".proof_for equals_version")]

/-- Through Lake's parser (IO). -/
def ioCases : List (String × IO Bool) :=
  [("manifest: printManifest reads back through Lake's parser", do
      match ← readManifest (printManifest sample) with
      | .ok m =>
        return m == sample
      | .error _ =>
        return false),
    ("manifest: Lake syntax + repeated keys refuse with a 1-based line; code schema", do
      let a ← readManifest "schema = \n".toUTF8
      let b ← readManifest "a = 1\na = 2\n".toUTF8
      return match a, b with
        | .error (.parse (.syntax 1 _ _)), .error (.parse (.syntax 2 _ _)) => true
        | _, _ => false),
    ("manifest: a BOM refuses before Lake runs", do
      return match ← readManifest (bytes [0xEF, 0xBB, 0xBF, 0x61]) with
        | .error (.text .bom) => true
        | _ => false),
    ("manifest: proof_for reads back through Lake's parser (U11 T1)", do
      match ← readManifest (printManifest forSample) with
      | .ok m =>
        return m == forSample
      | .error _ =>
        return false)]

end Manifest

/-! ## U3 F: persistence through the shim (IO; residue `sys-shim`) -/

namespace Sys

open FvdepIO.Sys

/-- `f` on a fresh directory (removed after). -/
def withDir (f : Path → System.FilePath → IO Bool) : IO Bool := do
  let d ← IO.FS.createTempDir
  try
    match Path.ofString? d.toString with
    | some p =>
      f p d
    | none =>
      return false
  finally
    IO.FS.removeDirAll d

def nameOf! (s : String) :
    Name := match Name.ofString? s with
  | some n => n
  | none => ⟨"x", rfl⟩

def entries (d : System.FilePath) : IO (List String) := do
  return ((← d.readDir).map (·.fileName)).toList.mergeSort (· ≤ ·)

def ioCases : List (String × IO Bool) :=
  [("sys: replace writes an absent then a present target, readFile reads each back, no temp left",
      withDir fun dir d => do
        let name := nameOf! "fvdep.lock"
        let r1 ← replace dir name "one".toUTF8
        let b1 ← readFile dir name
        let r2 ← replace dir name "second".toUTF8
        let b2 ← readFile dir name
        let left ← entries d
        return r1 matches .ok () && r2 matches .ok () &&
            (match b1, b2 with
            | .ok (some x), .ok (some y) => x == "one".toUTF8 && y == "second".toUTF8
            | _, _ => false) &&
            left == ["fvdep.lock"]),
    ("sys: readFile: absent → none, empty file → empty bytes",
      withDir fun dir d => do
        let a ← readFile dir (nameOf! "absent")
        IO.FS.writeFile (d / "empty") ""
        let e ← readFile dir (nameOf! "empty")
        return a matches .ok none &&
            (match e with
            | .ok (some b) => b.isEmpty
            | _ => false)),
    ("sys: readFile cap: a file of `cap` bytes reads back; one byte more → read error tooLarge",
      withDir fun dir d => do
        IO.FS.writeFile (d / "f") "0123456789"
        let ok ← readFile dir (nameOf! "f") 10
        let over ← readFile dir (nameOf! "f") 9
        return (match ok with
            | .ok (some b) => b == "0123456789".toUTF8
            | _ => false) &&
            (match over with
            | .error e => e.op == .read && e.cause == .tooLarge && e.secondary.isEmpty
            | .ok _ => false)),
    ("sys: replace in a missing directory → create error ENOENT naming temp 0, nothing written",
      withDir fun _ d => do
        let some missing := Path.ofString? (d / "missing").toString | return false
        let r ← replace missing (nameOf! "f") "x".toUTF8
        let pid := (← IO.Process.getPID).toNat
        return (match r with
            | .error e =>
              e.op == .create && e.cause == .errno 2 && e.secondary.isEmpty && !e.durability &&
                e.path.toString == (d / "missing").toString ++ s!"/.f.tmp-{pid}-0"
            | .ok _ => false) &&
            (← entries d) == []),
    ("sys: replace over a non-empty directory → rename error naming the target, temp unlinked",
      withDir fun dir d => do
        IO.FS.createDirAll (d / "t" / "inner")
        let r ← replace dir (nameOf! "t") "x".toUTF8
        return (match r with
            | .error e =>
              e.op == .rename && e.path.toString == (d / "t").toString && e.secondary.isEmpty &&
                !e.durability
            | .ok _ => false) &&
            (← entries d) == ["t"]),
    ("sys: replace swaps a symlink at the target for a regular file; the link's file is kept",
      withDir fun dir d => do
        IO.FS.writeFile (d / "real") "old"
        let _ ← IO.Process.output { cmd := "ln", args := #["-s", "real", (d / "t").toString] }
        let r ← replace dir (nameOf! "t") "new".toUTF8
        let md ← (d / "t").symlinkMetadata
        return r matches .ok () && md.type == .file && (← IO.FS.readFile (d / "t")) == "new" &&
            (← IO.FS.readFile (d / "real")) == "old"),
    ("sys: a second writer lock on the same directory → busy, its act never runs; outer act runs",
      withDir fun dir d => do
        let ran ← IO.mkRef false
        let outer ←
          withWriterLock dir do
              let inner ← withWriterLock dir (ran.set true)
              return inner
        let again ← withWriterLock dir (pure 7)
        let lockFile ← IO.FS.readFile (d / ".fvdep-writer.lock")
        return (match outer with
            | .ok (.error e) =>
              e.op == .lock && e.cause == .busy &&
                e.path.toString == (d / ".fvdep-writer.lock").toString
            | _ => false) &&
            !(← ran.get) &&
            again matches .ok 7 &&
            lockFile == "" &&
            (← entries d) == [".fvdep-writer.lock"]),
    ("sys: an exception in the locked act propagates after the lock's close",
      withDir fun dir _ => do
        let r ← (withWriterLock dir (throw (IO.userError "boom") : IO Unit)).toBaseIO
        let again ← withWriterLock dir (pure 1)
        return (match r with
            | .error e => toString e == "boom"
            | .ok _ => false) &&
            again matches .ok 1),
    ("sys: Writer: create-exclusive, write, sync, close; closed → alreadyClosed; then EEXIST",
      withDir fun _ d => do
        let some p := Path.ofString? (d / "w").toString | return false
        match ← Writer.create p with
        | .error _ =>
          return false
        | .ok w =>
          let a ← w.write "abc".toUTF8
          let b ← w.sync
          let c ← w.close
          let e ← w.write "x".toUTF8
          let again ← Writer.create p
          return a matches .ok () && b matches .ok () && c matches .ok () &&
              (match e with
              | .error x => x.cause == .alreadyClosed && x.op == .write
              | _ => false) &&
              (match again with
              | .error x => x.op == .create && x.cause == .errno 17
              | _ => false) &&
              (← IO.FS.readFile (d / "w")) == "abc"),
    ("sys: Name refuses empty, `.`, `..`, `/`, NUL + the lock name; accepts a plain name", do
      return ["", ".", "..", "a/b", "/", "a\x00b", ".fvdep-writer.lock"].all
            (fun s => (Name.ofString? s).isNone) &&
          (Name.ofString? "fvdep.toml").isSome &&
          (Path.ofString? "a\x00b").isNone)]

end Sys

/-! ## U5 T3: the step limits' relation (A1) -/

namespace Sandbox

open FvdepCore.Sandbox

def cases : List (String × (Unit → Bool)) :=
  [("sandbox: the default limits hold T3's relation (the per-file cap = workBytes / 8)", fun _ =>
      ({} : Limits).check.isNone && ({} : Limits).fileCap == 134217728),
    ("sandbox: a per-file cap above workBytes / 8 is refused, at it accepted", fun _ =>
      ({ workBytes := 800000, fileBytes := some 100001 } : Limits).check.isSome &&
        ({ workBytes := 800000, fileBytes := some 100000 } : Limits).check.isNone),
    ("sandbox: workBytes below 8 leaves a per-file cap of 0, refused", fun _ =>
      ({ workBytes := 7 } : Limits).check.isSome && ({ workBytes := 8 } : Limits).check.isNone),
    ("sandbox: a tmpfs size above bwrap's cap (2^63 − 1) is refused, at it accepted", fun _ =>
      let cap := 9223372036854775807
      ({ workBytes := cap + 1 } : Limits).check.isSome &&
        ({ tmpBytes := cap + 1 } : Limits).check.isSome &&
        ({ workBytes := cap, tmpBytes := cap } : Limits).check.isNone)]

end Sandbox

/-! ## U5 R2 + R8: the spawn shim's own refusals (`c/fvdep_spawn.c`; signal 0 sends nothing) -/

namespace Spawn

def ioCases : List (String × IO Bool) :=
  [("spawn: kill refuses pid 0 (the caller's group) + -1 (every process it may signal): EINVAL", do
      let own ← IO.Process.getPID
      return (← FvdepIO.Spawn.kill 0 0) matches .error 22 &&
          (← FvdepIO.Spawn.kill 0xFFFFFFFF 0) matches .error 22 &&
          (← FvdepIO.Spawn.kill own 0) matches .ok ()),
    ("spawn: a string with an interior NUL is refused (EINVAL) before any spawn", do
      return (← FvdepIO.Spawn.bwrap "/nonexistent" #["bwrap", "a\x00b"]) matches .error 22 &&
          (← FvdepIO.Spawn.bwrap "/nonexistent\x00x" #["bwrap"]) matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["/nonexistent\x00x"] "" "") matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["true"] "" "out\x00x") matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["true"] "in\x00x" "") matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["/nonexistent"] "" "") matches .error 2)]

end Spawn

/-! ## U5 R8: the step helper's arguments (`FvdepIO.Step.plan`) -/

namespace Step

def cases : List (String × (Unit → Bool)) :=
  [("step: --file-bytes takes 1 … 2^64 − 2 (RLIMIT_FSIZE = n exactly; 2^64 − 1 = RLIM_INFINITY)",
      fun _ =>
      (FvdepIO.Step.plan ["--file-bytes", "18446744073709551614", "--", "true"]).toOption.map
            (·.fileBytes) ==
          some (some 18446744073709551614) &&
        ["0", "18446744073709551615", "18446744073709551616", "36893488147419103233"].all fun n =>
          FvdepIO.Step.plan ["--file-bytes", n, "--", "true"] matches .error _),
    ("step: --run <k> takes the next k arguments as a command before the final argv; k = 0, a " ++
        "k past the arguments or no number → refused; after -- every token is the argv (U9 C1)",
      fun _ =>
      (match FvdepIO.Step.plan ["--run", "2", "a", "b", "--run", "1", "c", "--", "d", "--run"] with
        | .ok r => r.runs == [["a", "b"], ["c"]] && r.argv == ["d", "--run"]
        | .error _ => false) &&
        [["--run", "0", "--", "b"], ["--run", "3", "a", "b", "--", "c"], ["--run", "x", "--", "c"],
              ["--run", "1"]].all
          fun a => FvdepIO.Step.plan a matches .error _)]

/-- U9 C1: the built `fvdep-step` outside a sandbox (no descriptor 4: no frame; its kill-all
refused off PID 2) — the exit code alone. -/
def stepExit (args : List String) : IO UInt32 := do
  let out ← IO.Process.output { cmd := ".lake/build/bin/fvdep-step", args := args.toArray }
  return out.exitCode

def ioCases : List (String × IO Bool) :=
  [("step: --run runs its commands in order before the final argv; the first nonzero exit ends " ++
        "the step with its code, no later command runs (U9 C1)",
      do
      let mark : System.FilePath := s!"/tmp/fvdep-step-run.{← IO.Process.getPID}"
      if ← mark.pathExists then
        IO.FS.removeFile mark
      let a ←
        stepExit
            ["--run", "3", "sh", "-c", "exit 3", "--run", "2", "touch", mark.toString, "--", "true"]
      let ranAfter ← mark.pathExists
      let b ←
        stepExit
            ["--run", "1", "true", "--run", "2", "touch", mark.toString, "--", "sh", "-c", "exit 5"]
      let ranBefore ← mark.pathExists
      if ranBefore then
        IO.FS.removeFile mark
      let c ← stepExit ["--run", "1", "true", "--", "true"]
      return a == 3 && !ranAfter && b == 5 && ranBefore && c == 0)]

end Step

/-! ## U5 K6 + T1: the manifest + fingerprint records (canonical intake), K2's ownership rule,
the cache shim (`c/fvdep_cache.c`) -/

namespace Cache

open FvdepCore.Build

/-- JSON's hard cases: escapes, control characters, non-ASCII, the metadata names. -/
def strs : Array String :=
  #["", "a", "Fvdep.A.B", "\"", "\\", "\n\t", "é∀", "\x01", "/", "x y", "manifest.json", "used",
    "𝔽"]

def nats : Array Nat := #[0, 1, 7, 4096, 9007199254740991]

/-- One draw from `xs` (nonempty) + the next state. -/
def pick {α : Type} [Inhabited α] (xs : Array α) (s : UInt64) : α × UInt64 :=
  let (r, s) := splitmix s
  (xs[(r % xs.size.toUInt64).toNat]!, s)

/-- A manifest from state `s`: every string + number drawn from the pools (within J's bounds). -/
def genManifest (s : UInt64) : Manifest × UInt64 :=
  Id.run do
    let mut s := s
    let mut draw : Array String := #[]
    for _ in [0:12] do
      let (x, s') := pick strs s
      draw := draw.push x
      s := s'
    let (n1, s1) := pick nats s
    let (n2, s2) := pick nats s1
    let (k, s3) := splitmix s2
    let imports :=
      (List.range (k % 4).toNat).map fun i =>
        { module := draw[i]!
          isPublic := i % 2 == 0
          isMeta := i % 3 == 0
          all := i == 1
          key := draw[i + 1]! : Import }
    let arts :=
      (List.range ((k >>> 8) % 4).toNat).map fun i =>
        { path := draw[i + 4]!, size := if i == 0 then n2 else i, sha256 := draw[i + 5]! : FileRec }
    let recipe : Recipe :=
      { id := draw[0]!
        release := draw[1]!
        fingerprint := draw[2]!
        argv := [draw[3]!, draw[4]!]
        leanPath := [draw[5]!]
        env := [(draw[6]!, draw[7]!)]
        options := [draw[8]!]
        threads := n1 }
    let input : KeyInput :=
      { recipe
        module := draw[9]!
        path := draw[10]!
        source := draw[11]!
        imports }
    return ({ schema := n1 % 3, input, artifacts := arts }, s3)

def sample : Manifest := (genManifest 7).1

def cases : List (String × (Unit → Bool)) :=
  [("cache: 500 generated manifests read back from their canonical text (manifestOf ∘ " ++
        "manifestText)",
      fun _ =>
      (List.range 500).foldl
          (fun (acc : Bool × UInt64) _ =>
            let (m, s) := genManifest acc.2
            (acc.1 && manifestOf (manifestText m) == some m, s))
          (true, 0x5EEDCAC4E0000001) |>.1),
    ("cache: a manifest spelled another way, with a member added or dropped, is no manifest",
      fun _ =>
      let t := FvdepCore.Index.Command.textOfBytes (manifestText sample)
      let spaced := (t.replace "\":" "\": ").toUTF8
      let ms :=
        match manifestValue sample with
        | .obj ms => ms
        | _ => []
      let added := FvdepCore.Json.print (.obj (ms ++ [("zzz", .str "x")]))
      let dropped := FvdepCore.Json.print (.obj (ms.filter (·.1 != "schema")))
      (manifestOf spaced).isNone && (manifestOf added).isNone && (manifestOf dropped).isNone &&
        (manifestOf (manifestText sample)).isSome),
    ("cache: the fingerprint record reads back; another spelling or schema does not", fun _ =>
      let f : Fingerprint :=
        { release := "4.35.0+eb6c"
          value := "ab"
          stamp := { files := 15284, bytes := 2859424511, sec := 1791823296, nsec := 7 } }
      let t := FvdepCore.Index.Command.textOfBytes (fingerprintRecord f)
      fingerprintOf (fingerprintRecord f) == some f &&
        (fingerprintOf (t.replace "\"schema\":1" "\"schema\":2").toUTF8).isNone &&
        (fingerprintOf (t ++ "\n").toUTF8).isNone),
    ("cache: the fingerprint's list is order-free (sorted by path)", fun _ =>
      let a : FileRec := { path := "lib/lean/Init.olean", size := 3, sha256 := "a" }
      let b : FileRec := { path := "bin/lean", size := 9, sha256 := "b" }
      fingerprintText [a, b] == fingerprintText [b, a]),
    ("cache: Init, Std, Lean + Lake modules are the toolchain's, every other the library's",
      fun _ =>
      ["Init", "Init.Data.List", "Std.Data", "Lean", "Lake.Build"].all toolchainModule &&
        !["Fvdep.Base64", "Initial", "LeanX.Y", "Fvdep.Init"].any toolchainModule)]

/-- K3 fixtures: the cache key of a module `mod` (the recipe of `e`) + a fill writing its entry into
the shared root — valid, or (`bad n` for the n-th call) an artifact whose digest disagrees with its
manifest: a fill whose entry does not validate; `fills` counts the calls. -/
def entryFill (e : FvdepIO.Cache.Env) (mod : String) (bad : Nat → Bool) (fills : IO.Ref Nat) :
    String × IO (Except FvdepIO.Cache.Failure Unit) :=
  let input : KeyInput :=
    { recipe := e.recipe
      module := mod
      path := mod.replace "." "/" ++ ".lean"
      source := FvdepIO.Hash.sha256Hex "x".toUTF8
      imports := [] }
  let key := keyOf FvdepIO.Hash.sha256Hex input
  (key, do
    let n ← fills.modifyGet fun n => (n, n + 1)
    let entry := e.entries / key
    IO.FS.createDirAll entry
    IO.FS.writeFile (entry / "M.olean") (if bad n then "bad" else "olean")
    IO.FS.writeFile (entry / "used") ""
    IO.FS.writeBinFile (entry / "manifest.json")
        (manifestText
          { schema := 1
            input
            artifacts :=
              [{ path := "M.olean", size := 5, sha256 := FvdepIO.Hash.sha256Hex "olean".toUTF8 }] })
    return .ok ())

def ioCases : List (String × IO Bool) :=
  [("cache: link + touch refuse an interior NUL (EINVAL)", do
      return (← FvdepIO.Cache.link "a\x00b" "c") matches .error 22 &&
          (← FvdepIO.Cache.link "a" "c\x00d") matches .error 22 &&
          (← FvdepIO.Cache.touch "a\x00b") matches .error 22),
    ("cache: touch stamps a file now; link gives its bytes a second name", do
      let dir ← IO.FS.createTempDir
      try
        let f := dir / "used"
        IO.FS.writeFile f "x"
        let old := (← f.metadata).modified
        IO.sleep 20
        let touched ← FvdepIO.Cache.touch f.toString
        let now := (← f.metadata).modified
        let linked ← FvdepIO.Cache.link f.toString (dir / "second").toString
        let again ← FvdepIO.Cache.link f.toString (dir / "second").toString
        return touched matches .ok () &&
            (old.sec < now.sec || (old.sec == now.sec && old.nsec < now.nsec)) &&
            linked matches .ok () &&
            again matches .error 17 &&
            (← IO.FS.readFile (dir / "second")) == "x"
      finally
        IO.FS.removeDirAll dir),
    ("cache: T1's record is believed while the toolchain's stamp holds, recomputed once it " ++
        "moves; " ++
        "a link in the toolchain refused",
      do
      let dir ← IO.FS.createTempDir
      try
        let sys := dir / "sys"
        let cache := dir / "cache"
        IO.FS.createDirAll (sys / "bin")
        IO.FS.createDirAll (sys / "lib" / "lean" / "Init")
        let files :=
          [("bin/lean", "lean"), ("bin/leanexport", "leanexport"),
            ("lib/lean/Init/Core.olean", "olean")]
        for (p, t) in files do
          IO.FS.writeFile (sys / p) t
        let want :=
          FvdepIO.Hash.sha256Hex
            (fingerprintText
              (files.map fun (p, t) =>
                { path := p, size := t.utf8ByteSize, sha256 := FvdepIO.Hash.sha256Hex t.toUTF8 }))
        let first ← FvdepIO.Toolchain.fingerprint cache sys
        let record := cache / "toolchains" / "v1" / (FvdepIO.Toolchain.release ++ ".json")
        let some f := fingerprintOf (← IO.FS.readBinFile record)
          | return false
        IO.FS.writeBinFile record (fingerprintRecord { f with value := "planted" })
        let believed ← FvdepIO.Toolchain.fingerprint cache sys
        IO.FS.writeFile (sys / "lib" / "lean" / "Init" / "Core.olean") "olean, rebuilt"
        let moved ← FvdepIO.Toolchain.fingerprint cache sys
        discard <|
            IO.Process.output
              { cmd := "ln",
                args :=
                  #["-s", "Core.olean", (sys / "lib" / "lean" / "Init" / "L.olean").toString] }
        let linked ← FvdepIO.Toolchain.fingerprint cache sys
        let ok (r : Except String String) (v : String) : Bool :=
          match r with
          | .ok w => w == v
          | .error _ => false
        return ok first want && ok believed "planted" &&
            (match moved with
            | .ok v => v != want && v != "planted"
            | .error _ => false) &&
            linked matches .error _
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 a command that missed an entry takes it under LOCK_SH once another command's " ++
        "fill made it valid, that command's pin still live (one fill, no wait for the unpin)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let limits : CacheLimits := { lockWait := 3 }
        let reader ← FvdepIO.Tools.env root (dir / "r0") limits
        let winner ← FvdepIO.Tools.env root (dir / "r1") limits
        let late ← FvdepIO.Tools.env root (dir / "r2") limits
        let input : KeyInput :=
          { recipe := winner.recipe
            module := "Wait.M"
            path := "Wait/M.lean"
            source := FvdepIO.Hash.sha256Hex "x".toUTF8
            imports := [] }
        let key := keyOf FvdepIO.Hash.sha256Hex input
        let fills ← IO.mkRef 0
        let fill (e : FvdepIO.Cache.Env) : IO (Except FvdepIO.Cache.Failure Unit) := do
          fills.modify (· + 1)
          let entry := e.entries / key
          IO.FS.createDirAll entry
          IO.FS.writeFile (entry / "M.olean") "olean"
          IO.FS.writeFile (entry / "used") ""
          IO.FS.writeBinFile (entry / "manifest.json")
              (manifestText
                { schema := 1
                  input
                  artifacts :=
                    [{ path := "M.olean", size := 5,
                       sha256 := FvdepIO.Hash.sha256Hex "olean".toUTF8 }] })
          return .ok ()
        -- Another command mid-check holds LOCK_SH ⇒ the late command misses, finds LOCK_EX taken +
        -- starts its wait before any fill (the state a near-simultaneous miss leaves it in).
        let h0 ← FvdepIO.Cache.handle reader key
        h0.lock (exclusive := false)
        let waiting ← IO.asTask (prio := .dedicated) (FvdepIO.Cache.resolve late key (fill late))
        let mut n := 0
        repeat
          if !(← late.handles.get).isEmpty || n ≥ 200 then
            break
          IO.sleep 10
          n := n + 1
        IO.sleep 300
        h0.unlock
        -- The winner misses, fills + keeps its pin (no `unpinAll` before the late command ends).
        let first ← FvdepIO.Cache.resolve winner key (fill winner)
        let second ← IO.ofExcept (← IO.wait waiting)
        FvdepIO.Cache.unpinAll winner
        FvdepIO.Cache.unpinAll late
        FvdepIO.Cache.unpinAll reader
        -- The late command's poll can land between `h0.unlock` + the winner's LOCK_EX: then it
        -- fills + the winner reuses. Either way: one fill, the other a reuse, within `lockWait`.
        let shared :=
          match first, second with
          | .ok (.built, _), .ok (.reused, _) => true
          | .ok (.reused, _), .ok (.built, _) => true
          | _, _ => false
        return shared && (← fills.get) == 1
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 a miss takes a valid entry another command pins at its first poll (LOCK_SH " ++
        "beside the pin, no wait for LOCK_EX)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let owner ← FvdepIO.Tools.env root (dir / "r1") { lockWait := 2 }
        let late ← FvdepIO.Tools.env root (dir / "r2") { lockWait := 2 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill owner "Pin.M" (fun _ => false) fills
        let first ← FvdepIO.Cache.resolve owner key fill
        let h ← FvdepIO.Cache.handle late key
        let t0 ← IO.monoMsNow
        let r ← FvdepIO.Cache.await late key h (t0 + 2000)
        let dt := (← IO.monoMsNow) - t0
        FvdepIO.Cache.unpinAll owner
        FvdepIO.Cache.unpinAll late
        let built :=
          match first with
          | .ok (.built, _) => true
          | _ => false
        return built && (r.bind id).isSome && dt < 1000 && (← fills.get) == 1
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 an entry that does not validate under the LOCK_SH taken after its fill (a lost " ++
        "handoff) resolves once more: the second fill pins a valid entry",
      do
      let dir ← IO.FS.createTempDir
      try
        let e ← FvdepIO.Tools.env (dir / "cache") (dir / "r1") { lockWait := 2 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill e "Lost.Once" (· == 0) fills
        let r ← FvdepIO.Cache.resolve e key fill
        FvdepIO.Cache.unpinAll e
        let built :=
          match r with
          | .ok (.built, _) => true
          | _ => false
        return built && (← fills.get) == 2
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 two lost handoffs = io naming the entry, its pin released (another command " ++
        "takes LOCK_EX at once)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let e ← FvdepIO.Tools.env root (dir / "r1") { lockWait := 2 }
        let other ← FvdepIO.Tools.env root (dir / "r2") { lockWait := 2 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill e "Lost.Twice" (fun _ => true) fills
        let r ← FvdepIO.Cache.resolve e key fill
        let h ← FvdepIO.Cache.handle other key
        let free ← h.tryLock (exclusive := true)
        FvdepIO.Cache.unpinAll other
        FvdepIO.Cache.unpinAll e
        let named :=
          match r with
          | .error f => f.detail == s!"entry {key} did not validate after its fill, twice"
          | _ => false
        return named && free && (← fills.get) == 2
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 the reader's LOCK_SH waits within lockWait (a stopped LOCK_EX holder = io, " ++
        "never a stall)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let holder ← FvdepIO.Tools.env root (dir / "r1") { lockWait := 1 }
        let late ← FvdepIO.Tools.env root (dir / "r2") { lockWait := 1 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill late "Hung.M" (fun _ => false) fills
        let h0 ← FvdepIO.Cache.handle holder key
        h0.lock (exclusive := true)
        let t ← IO.asTask (prio := .dedicated) (FvdepIO.Cache.resolve late key fill)
        IO.sleep 3000
        let finished ← IO.hasFinished t
        h0.unlock
        let r ← IO.wait t
        FvdepIO.Cache.unpinAll late
        FvdepIO.Cache.unpinAll holder
        let held :=
          match r with
          | .ok (.error f) => f.detail == s!"the lock of entry {key} stayed held past 1 s"
          | _ => false
        return finished && held && (← fills.get) == 0
      finally
        IO.FS.removeDirAll dir)]

end Cache

namespace Snapshot

open FvdepCore.Phase FvdepIO.Snapshot

def small : SourceLimits := { fileBytes := 10, totalBytes := 25 }

def cases : List (String × (Unit → Bool)) :=
  [("snapshot: T3's defaults = 1 MiB per source file + 16 MiB per snapshot", fun _ =>
      ({} : SourceLimits) == { fileBytes := 1048576, totalBytes := 16777216 }),
    ("snapshot: Linux's S_IF* values map to their kinds", fun _ =>
      [(0o040000, Kind.directory), (0o100000, .regular), (0o010000, .fifo), (0o140000, .socket),
            (0o020000, .charDevice), (0o060000, .blockDevice), (0o120000, .link), (7, .other 7)].all
        fun x => Kind.ofMode x.1 == x.2),
    ("snapshot: a directory on the way descends, any other kind there is refused", fun _ =>
      snapDecide small 0 false (.file .directory 4096) == .descend &&
        [Kind.regular, .fifo, .socket, .charDevice, .blockDevice, .link, .other 1].all fun k =>
          snapDecide small 0 false (.file k 0) == .refuse (.kind k)),
    ("snapshot: the module's file must be a regular file", fun _ =>
      [Kind.directory, .fifo, .socket, .charDevice, .blockDevice, .link, .other 1].all fun k =>
        snapDecide small 0 true (.file k 0) == .refuse (.kind k)),
    ("snapshot: an open error refuses at either position", fun _ =>
      [2, 6, 13, 40].all fun n =>
        snapDecide small 0 true (.error n) == .refuse (.unopened n) &&
          snapDecide small 0 false (.error n) == .refuse (.unopened n)),
    ("snapshot: the per-file cap is inclusive (n read, n + 1 refused)", fun _ =>
      snapDecide small 0 true (.file .regular 10) == .read 10 &&
        snapDecide small 0 true (.file .regular 11) == .refuse (.fileOver 11 10)),
    ("snapshot: the total is inclusive; a read's cap = the smaller remainder", fun _ =>
      snapDecide small 15 true (.file .regular 10) == .read 10 &&
        snapDecide small 20 true (.file .regular 5) == .read 5 &&
        snapDecide small 20 true (.file .regular 6) == .refuse (.totalOver 26 25)),
    ("snapshot: a read past its cap is refused by the cap that bound it", fun _ =>
      (match snapRead small 0 10 10 with
        | .ok 10 => true
        | _ => false) &&
        (match snapRead small 0 10 11 with
        | .error (.grewFile 10) => true
        | _ => false) &&
        (match snapRead small 20 5 6 with
        | .error (.grewTotal 25) => true
        | _ => false) &&
        match snapRead small 20 5 3 with
        | .ok 23 => true
        | _ => false),
    ("snapshot: a name outside T3's grammar or listed twice is refused before any open", fun _ =>
      ["A..B", "", ".A", "A.", "A/B", "/abs/A", "1A", "A-B", "A.B c"].all
          (fun m => snapNames ["Ok.A", m] == some (m, .notModuleName)) &&
        snapNames ["A.B", "C", "A.B"] == some ("A.B", .listedTwice) &&
        snapNames ["A.B", "C", "A.D'"] == none),
    ("snapshot: a module's path components (`.lean` on the last)", fun _ =>
      snapPath "A.B.C" == ["A", "B", "C.lean"] && snapPath "X" == ["X.lean"]),
    ("snapshot: a refusal's detail names the file, the component + the cause", fun _ =>
      detail "A/B.lean" "A/B.lean" (.unopened 40) == "A/B.lean is a symbolic link" &&
        detail "A/B.lean" "A" (.kind .regular) == "A/B.lean: A is not a directory" &&
        detail "A/B.lean" "A/B.lean" (.fileOver 11 10) ==
          "A/B.lean has 11 bytes, over the limit of 10 bytes per source file")]

/-- `d`'s tree removed without following a link (a link, FIFO or socket goes as itself). -/
partial def rmTree (d : System.FilePath) : IO Unit := do
  for e in ← d.readDir do
    if (← e.path.symlinkMetadata).type == .dir then
      rmTree e.path
    else
      IO.FS.removeFile e.path
  IO.FS.removeDir d

/-- `f` on a fresh project directory (2nd argument) inside a fresh directory (1st: room for files
outside the project). -/
def withProject (f : System.FilePath → System.FilePath → IO Bool) : IO Bool := do
  let d ← IO.FS.createTempDir
  try
    IO.FS.createDirAll (d / "p")
    f d (d / "p")
  finally
    rmTree d

def put (root : System.FilePath) (rel : String) (bytes : ByteArray) : IO Unit := do
  let f := root / rel
  if let some dir := f.parent then
    IO.FS.createDirAll dir
  IO.FS.writeBinFile f bytes

def spaces (n : Nat) : ByteArray := ⟨(List.replicate n 0x20).toArray⟩

/-- A fixture command's success (a failed `ln`, `mkfifo` or `python3` fails the case). -/
def sh (cmd : String) (args : Array String) : IO Bool := do
  return (← IO.Process.output { cmd, args }).exitCode == 0

def refusedWith (r : Except String Sources) (d : String) : Bool :=
  match r with
  | .error e => e == d
  | .ok _ => false

def openFds : IO Nat := do
  return (← System.FilePath.readDir "/proc/self/fd").size

def ioCases : List (String × IO Bool) :=
  [("snapshot: admission's capture — lean-toolchain + the roots + every .lean under the three " ++
        "trees, in path order, other files left out",
      withProject fun _ p => do
        put p "lean-toolchain" "tc\n".toUTF8
        put p "Fvdep.lean" "r".toUTF8
        put p "Fvdep/A.lean" "a".toUTF8
        put p "Fvdep/B/C.lean" "c".toUTF8
        put p "Fvdep/notes.txt" "n".toUTF8
        put p "FvdepProofs/X.lean" "x".toUTF8
        match ← FvdepIO.Snapshot.capture p with
        | .ok sg =>
          return sg.toolchain.toList == "tc\n".toUTF8.toList &&
              sg.files.map (fun x => (x.1, x.2.toList)) ==
                [("Fvdep.lean", "r".toUTF8.toList), ("Fvdep/A.lean", "a".toUTF8.toList),
                  ("Fvdep/B/C.lean", "c".toUTF8.toList), ("FvdepProofs/X.lean", "x".toUTF8.toList)]
        | .error _ =>
          return false),
    ("snapshot: the capture refuses a link (any name), a hard link + a FIFO in a tree, naming each",
      withProject fun d p => do
        put p "lean-toolchain" "tc\n".toUTF8
        put p "Fvdep/A.lean" "a".toUTF8
        put d "out.txt" "o".toUTF8
        let made ← sh "ln" #["-s", (d / "out.txt").toString, (p / "Fvdep" / "L.txt").toString]
        let r1 ← FvdepIO.Snapshot.capture p
        IO.FS.removeFile (p / "Fvdep" / "L.txt")
        let made2 ← sh "ln" #[(p / "Fvdep" / "A.lean").toString, (p / "Fvdep" / "H.lean").toString]
        let r2 ← FvdepIO.Snapshot.capture p
        IO.FS.removeFile (p / "Fvdep" / "H.lean")
        let made3 ← sh "mkfifo" #[(p / "Fvdep" / "F.lean").toString]
        let r3 ← FvdepIO.Snapshot.capture p
        let txt (r : Except String FvdepCore.Admit.Sigma) : String :=
          match r with
          | .error e => e
          | .ok _ => "accepted"
        return made && made2 && made3 && txt r1 == "Fvdep/L.txt is a symbolic link" &&
            txt r2 == "Fvdep/A.lean is a hard link (2 names: one file under two paths)" &&
            txt r3 == "Fvdep/F.lean is a named pipe (FIFO)"),
    ("snapshot: the capture refuses a hard-linked lean-toolchain like every captured file " ++
        "(B2: one name per file)",
      withProject fun d p => do
        put p "lean-toolchain" "tc\n".toUTF8
        put p "Fvdep/A.lean" "a".toUTF8
        let made ← sh "ln" #[(p / "lean-toolchain").toString, (d / "tc-alias").toString]
        let r ← FvdepIO.Snapshot.capture p
        let txt :=
          match r with
          | .error e => e
          | .ok _ => "accepted"
        return made && txt == "lean-toolchain is a hard link (2 names: one file under two paths)"),
    ("snapshot: each module's bytes, read once, in the listed order + split",
      withProject fun _ p => do
        put p "A/B.lean" "ab".toUTF8
        put p "C.lean" "c".toUTF8
        put p "A/D.lean" "ad".toUTF8
        match ← FvdepIO.Snapshot.read p ["A.B", "C"] ["A.D"] with
        | .ok s =>
          return s.impl.map (fun x => (x.1, x.2.toList)) ==
                [("A.B", "ab".toUTF8.toList), ("C", "c".toUTF8.toList)] &&
              s.proof.map (fun x => (x.1, x.2.toList)) == [("A.D", "ad".toUTF8.toList)]
        | .error _ =>
          return false),
    ("snapshot: a link at the module's file is refused (O_NOFOLLOW)",
      withProject fun d p => do
        put d "outside.lean" "x".toUTF8
        IO.FS.createDirAll (p / "A")
        let made ← sh "ln" #["-s", (d / "outside.lean").toString, (p / "A" / "B.lean").toString]
        return made &&
            refusedWith (← FvdepIO.Snapshot.read p ["A.B"] []) "A/B.lean is a symbolic link"),
    ("snapshot: a link at a directory on the way is refused, naming it",
      withProject fun d p => do
        put d "real/B.lean" "x".toUTF8
        let made ← sh "ln" #["-s", (d / "real").toString, (p / "A").toString]
        return made &&
            refusedWith (← FvdepIO.Snapshot.read p ["A.B"] []) "A/B.lean: A is a symbolic link"),
    ("snapshot: a FIFO is refused at once (O_NONBLOCK: no wait for a writer)",
      withProject fun _ p => do
        IO.FS.createDirAll (p / "A")
        let fifo := p / "A" / "B.lean"
        unless ← sh "mkfifo" #[fifo.toString] do
          return false
        -- A writer arrives after 3 s: an open that waits for one returns only then.
        let opener ←
          IO.Process.spawn
              { cmd := "python3"
                args :=
                  #["-c", "import os, sys, time; time.sleep(3); os.open(sys.argv[1], os.O_RDWR)",
                    fifo.toString] }
        let t0 ← IO.monoMsNow
        let r ← FvdepIO.Snapshot.read p ["A.B"] []
        let t1 ← IO.monoMsNow
        opener.kill
        discard opener.wait
        return t1 - t0 < 1500 && refusedWith r "A/B.lean is a named pipe (FIFO)"),
    ("snapshot: a socket is refused (ENXIO)",
      withProject fun _ p => do
        IO.FS.createDirAll (p / "A")
        let made ←
          sh "python3"
              #["-c", "import socket, sys; socket.socket(socket.AF_UNIX).bind(sys.argv[1])",
                (p / "A" / "B.lean").toString]
        return made &&
            refusedWith (← FvdepIO.Snapshot.read p ["A.B"] [])
              "A/B.lean is a socket or a device without a driver"),
    ("snapshot: a directory at the module's file is refused",
      withProject fun _ p => do
        IO.FS.createDirAll (p / "A" / "B.lean")
        return refusedWith (← FvdepIO.Snapshot.read p ["A.B"] []) "A/B.lean is a directory"),
    ("snapshot: a file where a directory belongs is refused",
      withProject fun _ p => do
        put p "A" "x".toUTF8
        return refusedWith (← FvdepIO.Snapshot.read p ["A.B"] []) "A/B.lean: A is not a directory"),
    ("snapshot: a missing file or directory is refused, naming it",
      withProject fun _ p => do
        IO.FS.createDirAll (p / "A")
        return refusedWith (← FvdepIO.Snapshot.read p ["A.B"] []) "A/B.lean does not exist" &&
            refusedWith (← FvdepIO.Snapshot.read p ["X.B"] []) "X/B.lean: X does not exist"),
    ("snapshot: a name outside T3's grammar is refused unread, a real file behind it",
      withProject fun d p => do
        put d "real/Impl.lean" "x".toUTF8
        put d "Abs.lean" "x".toUTF8
        let made ← sh "ln" #["-s", (d / "real").toString, (p / "Link").toString]
        let abs := (d / "Abs").toString
        return made &&
            refusedWith (← FvdepIO.Snapshot.read p ["Link/Impl"] [])
              "Link/Impl is not a module name" &&
            refusedWith (← FvdepIO.Snapshot.read p [abs] []) s!"{abs} is not a module name"),
    ("snapshot: the shim refuses a name other than one path component (EINVAL)",
      withProject fun _ p => do
        put p "A.lean" "x".toUTF8
        match ← FvdepIO.Sys.Native.openDir p.toString with
        | .error _ =>
          return false
        | .ok dir =>
          let dir := dir.toUInt32
          let refused ←
            ["", ".", "..", "x/A.lean", "./A.lean", "/etc/hostname", "A.lean\x00x"].allM fun n => do
                return (← openAt dir n) matches .error 22
          let good ←
            match ← openAt dir "A.lean" with
            | .ok #[fd, _, 1] =>
              discard <| FvdepIO.Sys.Native.close fd.toUInt32
              pure true
            | _ =>
              pure false
          discard <| FvdepIO.Sys.Native.close dir
          return refused && good),
    ("snapshot: the per-file cap holds at n bytes, refuses n + 1",
      withProject fun _ p => do
        put p "A.lean" (spaces 10)
        put p "B.lean" (spaces 11)
        let l : SourceLimits := { fileBytes := 10, totalBytes := 100 }
        let a ← FvdepIO.Snapshot.read p ["A"] [] l
        return a matches .ok _ &&
            refusedWith (← FvdepIO.Snapshot.read p ["A"] ["B"] l)
              "B.lean has 11 bytes, over the limit of 10 bytes per source file"),
    ("snapshot: the total over implementation + proof holds at n, refuses n + 1",
      withProject fun _ p => do
        put p "A.lean" (spaces 10)
        put p "B.lean" (spaces 10)
        put p "C.lean" (spaces 5)
        put p "D.lean" (spaces 6)
        let a ← FvdepIO.Snapshot.read p ["A", "B"] ["C"] small
        return a matches .ok _ &&
            refusedWith (← FvdepIO.Snapshot.read p ["A", "B"] ["D"] small)
              ("D.lean brings the sources to 26 bytes, over the limit of 25 bytes per " ++
                "project snapshot")),
    ("snapshot: the default cap: a 1 MiB file is read, one byte more is refused",
      withProject fun _ p => do
        put p "A.lean" (spaces 1048576)
        put p "B.lean" (spaces 1048577)
        let a ← FvdepIO.Snapshot.read p ["A"] []
        return a matches .ok _ &&
            refusedWith (← FvdepIO.Snapshot.read p ["B"] [])
              "B.lean has 1048577 bytes, over the limit of 1048576 bytes per source file"),
    ("snapshot: readCapped stops once past its limit (n + 1 bytes of a longer file)",
      withProject fun _ p => do
        put p "A.lean" (spaces 50)
        match ← FvdepIO.Sys.Native.openRead (p / "A.lean").toString with
        | .error _ =>
          return false
        | .ok fd =>
          let r ← readCapped fd.toUInt32 10
          discard <| FvdepIO.Sys.Native.close fd.toUInt32
          match r with
          | .ok b =>
            return b.size == 11
          | .error _ =>
            return false),
    ("snapshot: no descriptor outlives a read on any path (20 rounds after a warm-up)",
      withProject fun d p => do
        put p "Ok.lean" "x".toUTF8
        put p "Deep/Er/Ok.lean" "x".toUTF8
        put d "outside.lean" "x".toUTF8
        unless ← sh "ln" #["-s", (d / "outside.lean").toString, (p / "L.lean").toString] do
          return false
        IO.FS.createDirAll (p / "Dir.lean")
        put p "F" "x".toUTF8
        put p "Big.lean" (spaces 11)
        let l : SourceLimits := { fileBytes := 10, totalBytes := 100 }
        let reads :=
          [(["Ok"], ["Deep.Er.Ok"]), (["L"], []), (["Missing"], []), (["Dir"], []), (["F.X"], []),
            (["Big"], []), (["Ok"], ["Deep.Er.Missing"]), (["Deep.Er.Ok.X"], [])]
        let round : IO Unit := do
          for (impl, proof) in reads do
            discard <| FvdepIO.Snapshot.read p impl proof l
        round
        let before ← openFds
        for _ in [0:20] do
          round
        return before == (← openFds))]

end Snapshot

namespace PhaseIO

def ioCases : List (String × IO Bool) :=
  [("phase: a host I/O failure (the run directory or phase 1's sources a file) = infra io, " ++
        "never an " ++
        "exception",
      do
      let dir ← IO.FS.createTempDir
      try
        let run := dir / "run"
        IO.FS.writeFile run "a file where the run directory belongs"
        let e : FvdepIO.Cache.Env :=
          { root := dir / "cache"
            bwrap := "bwrap"
            sysroot := dir
            helper := dir
            recipe := FvdepCore.Build.library "r" "f"
            limits := {}
            step := {}
            trace := none
            run
            handles := ← IO.mkRef #[]
            counter := ← IO.mkRef 0 }
        let s : FvdepIO.Phase.Setup :=
          { cache := e
            recipe := FvdepCore.Build.consumer "r" "f"
            limits := {}
            library := dir }
        let r : FvdepIO.Phase.Request :=
          { impl := [("A", "def a := 1".toUTF8)]
            proof := []
            specModule := "S"
            spec := "S.s"
            abi := none
            roots1 := []
            roots2 := [] }
        let rep ← FvdepIO.Phase.check s r
        -- A run directory whose phase-1 sources directory is a file: the failure is phase 1's own.
        let run2 := dir / "run2"
        IO.FS.createDirAll run2
        IO.FS.writeFile (run2 / "sources1") "a file where phase 1's sources belong"
        let rep2 ← FvdepIO.Phase.check { s with cache := { e with run := run2 } } r
        return rep.runs.map (·.obs) matches [FvdepCore.Evidence.Obs.infra .io _] &&
            rep2.runs.map (·.obs) matches [FvdepCore.Evidence.Obs.infra .io _]
      finally
        IO.FS.removeDirAll dir)]

end PhaseIO

namespace PhaseD

open FvdepCore.Phase FvdepCore.Bundle FvdepCore.Sandbox

def jsonLine : String :=
  "{\"caption\":\"\",\"data\":\"Unknown identifier `u5`\\nsecond\"," ++
    "\"endPos\":{\"column\":35,\"line\":3}," ++
    "\"fileName\":\"./A/B.lean\",\"isSilent\":false,\"keepFullRange\":false," ++
    "\"kind\":\"lean.unknownIdentifier._namedError\",\"pos\":{\"column\":14,\"line\":3}," ++
    "\"severity\":\"error\"}"

def scanAll (chunks : List String) (cap : Nat := 4096) : Option Diag :=
  let s :=
    chunks.foldl
      (fun s c => s.push cap ofJson FvdepIO.Sandbox.jsonMarker FvdepIO.Sandbox.jsonSkip c.toUTF8)
      ({} : FvdepIO.Sandbox.Scan)
  s.finish ofJson FvdepIO.Sandbox.jsonMarker FvdepIO.Sandbox.jsonSkip

def info : String := "{\"data\":\"x\",\"severity\":\"information\"}"

def cases : List (String × (Unit → Bool)) :=
  [("phase: P1's window = the compiles in order, the roots check, the export", fun _ =>
      steps ["A", "B.C"] == [.compile "A", .compile "B.C", .consumerRoots, .exportStep] &&
        steps [] == [.consumerRoots, .exportStep]),
    ("phase: an import's class — listed, built, toolchain, library, else absent (first match)",
      fun _ =>
      let c := importClass ["P.A", "P.B"] ["Q.A"] (fun m => m == "Fvdep.X" || m == "P.A")
      c "P.A" == .listed && c "Q.A" == .built && c "Init.Data" == .toolchain &&
        c "Lean" == .toolchain &&
        c "Fvdep.X" == .library &&
        c "Fvdep.Y" == .absent &&
        c "External" == .absent),
    ("phase: the roots file puts root k on line imports + 1 + k; other lines name none", fun _ =>
      rootsSource ["A", "B"] ["x", "y"] == "import A\nimport B\n\n#check @x\n#check @y\n" &&
        rootAt ["A", "B"] ["x", "y"] 4 == some "x" &&
        rootAt ["A", "B"] ["x", "y"] 5 == some "y" &&
        (rootAt ["A", "B"] ["x", "y"] 3).isNone &&
        (rootAt ["A", "B"] ["x", "y"] 1).isNone &&
        (rootAt ["A", "B"] ["x", "y"] 6).isNone &&
        rootAt [] ["r"] 2 == some "r"),
    ("bundle: B1 reads Lean's JSON error line (file, line, message) + skips other severities",
      fun _ =>
      ofJson jsonLine ==
          some
            { file := some "./A/B.lean", line := some 3,
              message := "Unknown identifier `u5`\nsecond" } &&
        (ofJson info).isNone &&
        (ofJson "not json").isNone),
    ("bundle: B1 reads a marked stdout line nested to the capture cap (a step's bytes are " ++
        "untrusted) + returns, no diagnostic",
      fun _ =>
      let opens := String.ofList (List.replicate 65000 '[')
      let closes := String.ofList (List.replicate 65000 ']')
      (ofJson ("{\"severity\":\"error\",\"data\":" ++ opens)).isNone &&
        (ofJson ("{\"data\":" ++ opens ++ closes ++ ",\"severity\":\"error\"}")).isNone),
    ("bundle: B1 reads Lean's text-form error line (named error or not)", fun _ =>
      ofText "./A/B.lean:1:14: error(lean.unknownIdentifier): Unknown identifier `u5`" ==
          some
            { file := some "./A/B.lean", line := some 1, message := "Unknown identifier `u5`" } &&
        ofText "X.lean:7:0: error: a: b" ==
          some { file := some "X.lean", line := some 7, message := "a: b" } &&
        (ofText "plain text").isNone),
    ("bundle: B1's reason maps the path, keeps the first line, escapes controls last", fun _ =>
      reason "implementation" (ofJson jsonLine) "lean" 1 ==
          "implementation build failed (A/B.lean:3: Unknown identifier `u5`)" &&
        reason "proof" (some { file := some "/fvdep/src/P/Q.lean", line := some 2, message := "m" })
            "lean" 1 ==
          "proof build failed (P/Q.lean:2: m)" &&
        reason "proof"
            (some { file := some "/fvdep/lib/Fvdep/A/B.olean", line := some 1, message := "m" })
            "lean" 1 ==
          "proof build failed (Fvdep.A.B:1: m)" &&
        reason "proof" (some { file := none, line := none, message := "bare\nmore" }) "lean" 1 ==
          "proof build failed (bare)" &&
        reason "implementation" none "leanexport" 134 ==
          "implementation build failed (leanexport exited with code 134)" &&
        reason "proof" (some { file := none, line := none, message := "a\x1B\tb" }) "lean" 1 ==
          "proof build failed (a\\u001B\\tb)"),
    ("bundle: B2 omits the largest inputs first (ties by path) until the rest fits", fun _ =>
      omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 24 == [] &&
        omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 23 == ["b"] &&
        omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 6 == ["b", "c"] &&
        omitOrder [("a", 5), ("b", 9), ("c", 9), ("d", 1)] 0 == ["b", "c", "a", "d"]),
    ("bundle: B2 keeps the newest 16 by time, then name", fun _ =>
      let bs := (List.range 18).map fun i => (s!"n{i + 10}", if i < 2 then 0 else i)
      retainPick bs 16 == ["n10", "n11"] &&
        retainPick [("b", 1), ("a", 1), ("c", 2)] 1 == ["a", "b"] &&
        retainPick [("a", 1)] 16 == []),
    ("bundle: B2's record reads back from its canonical text alone (D4's intake; an input " ++
        "outside the roles src, lib, prior or at an unsafe path = no record)",
      fun _ =>
      let rc : Record :=
        { recipe := FvdepCore.Build.consumer "4.35.0+x" "fp"
          limits := { fileBytes := some 7, exportBytes := some 5 }
          phase := 2
          step := "compile"
          module := "A.B"
          imports := ["X"]
          roots := ["r"]
          presence := [("Y", "library")]
          inputs :=
            [{ role := "src", path := "A/B.lean", size := 3, sha256 := "ab", kept := true }] }
      let b := FvdepCore.Json.print rc.value
      let t := FvdepCore.Index.Command.textOfBytes b
      Record.ofBytes b == some rc &&
        (Record.ofBytes (t.replace "\"schema\":1" "\"schema\":2").toUTF8).isNone &&
        (Record.ofBytes (b ++ " ".toUTF8)).isNone &&
        (Record.ofBytes (t.replace "\"complete\":true" "\"complete\":false").toUTF8).isNone &&
        (Record.ofBytes (t.replace "\"phase\":2" "\"phase\": 2").toUTF8).isNone &&
        (Record.ofBytes
            (FvdepCore.Json.print
              { rc with
                  inputs :=
                    [{ role := "src", path := "../x", size := 3, sha256 := "ab",
                       kept := true }] }.value)).isNone &&
        (Record.ofBytes
            (FvdepCore.Json.print
              { rc with
                  inputs :=
                    [{ role := "etc", path := "x", size := 3, sha256 := "ab",
                       kept := true }] }.value)).isNone),
    ("sandbox: T3's zero bounds refused in order (deadline, /tmp, diagnostic, frame), each at 1 " ++
        "accepted; the defaults pass",
      fun _ =>
      ({} : Limits).check.isNone &&
        ({ deadline := 0 } : Limits).check == some "the step deadline is 0 s" &&
        ({ tmpBytes := 0 } : Limits).check == some "the /tmp size is 0" &&
        ({ diagnosticBytes := 0 } : Limits).check == some "the diagnostic cap is 0" &&
        ({ frameBytes := 0 } : Limits).check == some "the frame cap is 0" &&
        ({ deadline := 0, tmpBytes := 0, diagnosticBytes := 0, frameBytes := 0 } : Limits).check ==
          some "the step deadline is 0 s" &&
        ({ deadline := 1, tmpBytes := 1, diagnosticBytes := 1, frameBytes := 1 } :
            Limits).check.isNone),
    ("sandbox: T3's export cap ≥ 1 + ≤ the per-file cap (default = it)", fun _ =>
      ({} : Limits).exportCap == ({} : Limits).fileCap &&
        ({ exportBytes := some 0 } : Limits).check.isSome &&
        ({ fileBytes := some 100, exportBytes := some 101 } : Limits).check.isSome &&
        ({ fileBytes := some 100, exportBytes := some 100 } : Limits).check.isNone),
    ("sandbox: B1's scan finds the first error line across chunk boundaries, skipping the rest",
      fun _ =>
      let line := jsonLine ++ "\n"
      let n := line.length / 2
      let a := String.ofList (line.toList.take n)
      let b := String.ofList (line.toList.drop n)
      (scanAll [info ++ "\n" ++ a, b ++ info ++ "\n"]).map (·.line) == some (some 3) &&
        (scanAll [info ++ "\n", info]).isNone &&
        (scanAll [jsonLine]).map (·.line) == some (some 3) &&
        (scanAll
                (List.replicate 50 "x\nyy\n" ++
                  [jsonLine ++ "\n", jsonLine.replace "line\":3" "line\":9"])).map
            (·.line) ==
          some (some 3)),
    ("sandbox: an error line past the cap is never read; Horspool's search finds a marker exactly",
      fun _ =>
      (scanAll [jsonLine ++ "\n"] (cap := 20)).isNone &&
        (FvdepIO.Sandbox.find "abcab".toUTF8 "cab".toUTF8 (FvdepIO.Sandbox.skipOf "cab".toUTF8)
            0) ==
          some 2 &&
        (FvdepIO.Sandbox.find "ab".toUTF8 "abc".toUTF8 (FvdepIO.Sandbox.skipOf "abc".toUTF8)
            0).isNone &&
        (FvdepIO.Sandbox.find "zzbabb".toUTF8 "abb".toUTF8 (FvdepIO.Sandbox.skipOf "abb".toUTF8)
            0) ==
          some 3)]

end PhaseD

namespace ExportR

open FvdepCore.Export

def hdr (githash : String := Lean.githash) : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":" ++
    "{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"" ++
    githash ++
    "\",\"version\":\"" ++
    Lean.versionString ++
    "\"}}}"

def rdWith (h : String) (ls : List String) : Except Refusal (List Decl) :=
  read Lean.githash Lean.versionString ("\n".intercalate (h :: ls) ++ "\n").toUTF8

def rd (ls : List String) : Except Refusal (List Decl) := rdWith (hdr) ls

/-- name 1 = `a`, name 2 = `b`, level 1 = succ 0, expr 0 = Sort 1, expr 1 = const a. -/
def tables : List String :=
  ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}", "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}",
    "{\"il\":1,\"succ\":0}", "{\"ie\":0,\"sort\":1}", "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}"]

def axiomA : String := "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}"

def defB : String :=
  "{\"def\":{\"all\":[2],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":2," ++
    "\"safety\":\"safe\",\"type\":0,\"value\":1}}"

/-- The refusal's (line, class), or `none` when accepted. -/
def refusal (r : Except Refusal (List Decl)) : Option (Nat × Class) :=
  match r with
  | .error e => some (e.line, e.cls)
  | .ok _ => none

/-- Every name, level + expression form and every declaration kind (Q4). -/
def every : List String :=
  ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}", "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}",
    "{\"in\":3,\"num\":{\"i\":7,\"pre\":1}}", "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"u\"}}",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"T\"}}", "{\"in\":6,\"str\":{\"pre\":5,\"str\":\"mk\"}}",
    "{\"in\":7,\"str\":{\"pre\":5,\"str\":\"rec\"}}",
    "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"q\"}}", "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"o\"}}",
    "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"t\"}}", "{\"il\":1,\"succ\":0}",
    "{\"il\":2,\"param\":4}", "{\"il\":3,\"max\":[1,2]}", "{\"il\":4,\"imax\":[2,1]}",
    "{\"ie\":0,\"sort\":1}", "{\"const\":{\"name\":1,\"us\":[2,3]},\"ie\":1}",
    "{\"bvar\":0,\"ie\":2}",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":2,\"type\":0},\"ie\":3}",
    "{\"ie\":4,\"lam\":{\"binderInfo\":\"implicit\",\"body\":2,\"name\":2,\"type\":0}}",
    "{\"app\":{\"arg\":2,\"fn\":4},\"ie\":5}",
    "{\"ie\":6,\"letE\":{\"body\":2,\"name\":2,\"nondep\":true,\"type\":0,\"value\":0}}",
    "{\"ie\":7,\"proj\":{\"idx\":0,\"struct\":2,\"typeName\":5}}", "{\"ie\":8,\"natVal\":\"42\"}",
    "{\"ie\":9,\"strVal\":\"s\"}", "{\"ie\":10,\"sort\":4}",
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[4],\"name\":1,\"type\":8}}",
    "{\"def\":{\"all\":[2],\"hints\":{\"regular\":3},\"levelParams\":[],\"name\":2," ++
      "\"safety\":\"partial\",\"type\":3,\"value\":4}}",
    "{\"thm\":{\"all\":[10],\"levelParams\":[3],\"name\":10,\"type\":0,\"value\":6}}",
    "{\"opaque\":{\"all\":[9],\"isUnsafe\":true,\"levelParams\":[],\"name\":9,\"type\":1," ++
      "\"value\":7}}",
    "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[4],\"name\":8,\"type\":10}}", block 6]
where
  /-- An inductive block whose constructor is named `n`. -/
  block (n : Nat) : String :=
    "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":5,\"isUnsafe\":false,\"levelParams\":[]," ++
      "\"name\":" ++
      toString n ++
      ",\"numFields\":0,\"numParams\":0,\"type\":9}],\"recs\":" ++
      "[{\"all\":[5],\"isUnsafe\":false,\"k\":true,\"levelParams\":[4],\"name\":7," ++
      "\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":" ++
      "[{\"ctor\":6,\"nfields\":0,\"rhs\":2}],\"type\":5}],\"types\":[{\"all\":[5]," ++
      "\"ctors\":[6],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false," ++
      "\"levelParams\":[],\"name\":5,\"numIndices\":0,\"numNested\":0,\"numParams\":0," ++
      "\"type\":0}]}}"

/-- A declaration's projection, `Expr`s compared with binder names + annotations. -/
def projects (d : Decl) (n : Lean.Name) (k : Kind) (lps : List Lean.Name) (ty : Lean.Expr)
    (v : Option Lean.Expr) : Bool :=
  d.name == n && d.kind == k && d.levelParams == lps && d.type.equal ty &&
    match d.value, v with
    | some a, some b => a.equal b
    | none, none => true
    | _, _ => false

def cases : List (String × (Unit → Bool)) :=
  [("export: a hand-made export reads back (names, levels, exprs, an axiom + a def)", fun _ =>
      match rd (tables ++ [axiomA, defB]) with
      | .ok [a, b] =>
        a.name == `a && a.kind == .axiom && a.type == .sort (.succ .zero) && a.value.isNone &&
          b.name == `b &&
          b.kind == .defn &&
          b.type == .sort (.succ .zero) &&
          b.value == some (.const `a [])
      | _ => false),
    ("export: every record form + declaration kind reads back (types, constructors, recursors)",
      fun _ =>
      let s1 : Lean.Expr := .sort (.succ .zero)
      let u : Lean.Level := .param `u
      let lam : Lean.Expr := .lam `b s1 (.bvar 0) .implicit
      match rd every with
      | .ok [a, b, t, o, q, ty, mk, rc] =>
        projects a `a .axiom [`u] (.lit (.natVal 42)) none &&
          projects b `b .defn [] (.forallE `b s1 s1 .default) (some lam) &&
          projects t `t .thm [.num `a 7] s1 (some (.letE `b s1 s1 (.bvar 0) true)) &&
          projects o `o .opaque [] (.const `a [u, .max (.succ .zero) u])
            (some (.proj `T 0 (.bvar 0))) &&
          projects q `q .quot [`u] (.sort (.imax u (.succ .zero))) none &&
          projects ty `T .induct [] s1 none &&
          projects mk `T.mk .ctor [] (.lit (.strVal "s")) none &&
          projects rc `T.rec .recursor [`u] (.app lam (.bvar 0)) none
      | _ => false),
    ("export: a block member named like its type, a missing or extra member, a non-natural " ++
        "mdata index, an integer beyond J's bound + a def height past 32 bits refuse (malformed)",
      fun _ =>
      let n := every.length + 1
      let tall := every[26]!.replace "\"regular\":3" "\"regular\":4294967296"
      refusal (rd (every.dropLast ++ [every.block 5])) == some (n, .malformed) &&
        refusal (rd ["{\"il\":1,\"succ\":0,\"x\":1}"]) == some (2, .malformed) &&
        refusal (rd ["{\"axiom\":{\"levelParams\":[],\"name\":0,\"type\":0}}"]) ==
          some (2, .malformed) &&
        refusal (rd ["{\"ie\":\"x\",\"mdata\":{}}"]) == some (2, .malformed) &&
        refusal (rd ["{\"ie\":9007199254740992,\"sort\":0}"]) == some (2, .malformed) &&
        refusal (rd (every.take 25 ++ [tall])) == some (27, .malformed)),
    ("export: lines — empty = no header, a final LF optional, an empty line refused at its line",
      fun _ =>
      let ended := fun (ls : List String) (tail : String) =>
        read Lean.githash Lean.versionString ("\n".intercalate (hdr :: ls) ++ tail).toUTF8
      refusal (read Lean.githash Lean.versionString .empty) == some (1, .malformed) &&
        refusal (read Lean.githash Lean.versionString "\n".toUTF8) == some (1, .malformed) &&
        refusal (ended tables "") == none &&
        refusal (ended tables "\n") == none &&
        refusal (ended (tables.take 2 ++ [""] ++ tables.drop 2) "\n") == some (4, .malformed) &&
        refusal (ended tables "\n\n") == some (7, .malformed)),
    ("export: dense profile — a skipped index refuses at its line (profile)", fun _ =>
      refusal (rd ["{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}"]) == some (2, .profile)),
    ("export: a bound variable index 1048574 reads; 1048575 + J's largest integer refuse at " ++
        "their line (profile: Lean's Expr aborts the process past 1048574)",
      fun _ =>
      let bv := fun (k : Nat) =>
        rd
          (tables ++
            ["{\"bvar\":" ++ toString k ++ ",\"ie\":2}",
              "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":2}}"])
      let why := fun (r : Except Refusal (List Decl)) =>
        match r with
        | .error e => some (e.line, e.cls, e.reason)
        | .ok _ => none
      (match bv 1048574 with
        | .ok [d] => d.type == .bvar 1048574
        | _ => false) &&
        why (bv 1048575) == some (7, .profile, "a bound variable index exceeds 1048574") &&
        why (bv 9007199254740991) == some (7, .profile, "a bound variable index exceeds 1048574")),
    ("export: a dense level 16777215 applies, 16777216 refuses (profile: Lean's Level aborts " ++
        "the process past depth 16777215; a level's depth ≤ its index)",
      fun _ =>
      let sized := fun (n : Nat) => ({ levels := (Array.replicate (n + 1) .zero).pop } : Tables)
      (match FvdepCore.Export.apply (sized 16777215) (.level 16777215 (.succ 0)) with
        | .ok t => t.levels.size == 16777216
        | .error _ => false) &&
        match FvdepCore.Export.apply (sized 16777216) (.level 16777216 (.succ 0)) with
        | .error (.profile, w) => w == "a level index exceeds 16777215"
        | _ => false),
    ("export: an unbound reference refuses at its line (malformed)", fun _ =>
      refusal (rd ["{\"const\":{\"name\":5,\"us\":[]},\"ie\":0}"]) == some (2, .malformed)),
    ("export: a declaration declared twice refuses (malformed)", fun _ =>
      refusal (rd (tables ++ [axiomA, axiomA])) == some (8, .malformed)),
    ("export: one name declared through two name records refuses (malformed; U7 X8 by name)",
      fun _ =>
      refusal
          (rd
            ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
              "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}", "{\"il\":1,\"succ\":0}",
              "{\"ie\":0,\"sort\":1}",
              "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}",
              "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}"]) ==
        some (7, .malformed)),
    ("export: mdata is outside the profile", fun _ =>
      refusal (rd (tables ++ ["{\"ie\":2,\"mdata\":{\"data\":{},\"expr\":0}}"])) ==
        some (7, .profile)),
    ("export: another Lean build's header is outside the profile; a header member more = malformed",
      fun _ =>
      refusal (rdWith (hdr "0000") tables) == some (1, .profile) &&
        refusal (rdWith ("{\"extra\":1," ++ (hdr).drop 1) tables) == some (1, .malformed)),
    ("export: a string over J's 64 KiB bound is outside the profile", fun _ =>
      refusal
          (rd
            (tables ++
              ["{\"ie\":2,\"strVal\":\"" ++ String.ofList (List.replicate 65537 'x') ++ "\"}"])) ==
        some (7, .profile)),
    ("export: natural literals — 0 + digits read, a leading zero, empty or non-digit refused",
      fun _ =>
      let lit := fun (s : String) =>
        rd
          (tables ++
            ["{\"ie\":2,\"natVal\":\"" ++ s ++ "\"}",
              "{\"axiom\":{\"isUnsafe\":false," ++ "\"levelParams\":[],\"name\":1,\"type\":2}}"])
      let typeOf := fun (r : Except Refusal (List Decl)) =>
        match r with
        | .ok [d] => some d.type
        | _ => none
      typeOf (lit "0") == some (.lit (.natVal 0)) &&
        typeOf (lit "120") == some (.lit (.natVal 120)) &&
        refusal (lit "012") == some (7, .malformed) &&
        refusal (lit "") == some (7, .malformed) &&
        refusal (lit "1a") == some (7, .malformed)),
    ("export: an unknown record + an unknown expression form refuse (malformed)", fun _ =>
      refusal (rd ["{\"zz\":1,\"yy\":2}"]) == some (2, .malformed) &&
        refusal (rd ["{\"ie\":0,\"zzz\":1}"]) == some (2, .malformed))]

end ExportR

namespace JudgeX

open FvdepCore.Export FvdepCore.Judge ExportR

/-- The final tables of a hand-made export (`hdr` + `ls`), `none` when refused. -/
def tbl (ls : List String) : Option Tables :=
  match
    readTables Lean.githash Lean.versionString ("\n".intercalate (hdr :: ls) ++ "\n").toUTF8 with
  | .ok t => some t
  | .error _ => none

/-- `every` with line `i` edited (`none` when the edit changes nothing: no vacuous variant). -/
def vary (i : Nat) (old new : String) : Option (List String) :=
  let l := every[i]!
  if l.replace old new == l then none else some (every.set i (l.replace old new))

/-- `eqExpr` on expression `i` of `a` vs expression `j` of `b`, a fresh memo. -/
def cmp (a b : Option (List String)) (i j : Nat) (fuel : Nat := 1000) : Option Cmp := do
  let t1 ← tbl (← a)
  let t2 ← tbl (← b)
  return (eqExpr t1 i t2 j fuel {}).1

/-- `declEq` on constant `k` of `a` vs constant `k'` of `b` (record order), a fresh memo. -/
def cmpDecl (a b : Option (List String)) (k : Nat) (k' : Nat := k) (fuel : Nat := 1000) :
    Option Cmp := do
  let t1 ← tbl (← a)
  let t2 ← tbl (← b)
  let e1 ← (t1.rawDecls.toList.flatMap entries)[k]?
  let e2 ← (t2.rawDecls.toList.flatMap entries)[k']?
  return (declEq t1 e1 t2 e2 fuel {}).1

/-- Name `a` + the chain `e₀ = leaf`, `eₖ₊₁ = eₖ eₖ`: a tree of `2 ^ depth` leaves over
`depth + 1` records. -/
def chain (depth : Nat) (leaf : String := "{\"ie\":0,\"sort\":1}") : List String :=
  ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}", "{\"il\":1,\"succ\":0}", leaf] ++
    (List.range depth).map fun k =>
      "{\"app\":{\"arg\":" ++ toString k ++ ",\"fn\":" ++ toString k ++ "},\"ie\":" ++
        toString (k + 1) ++
        "}"

def cases : List (String × (Unit → Bool)) :=
  [("judge: readTables keeps every record beside its denotation (U7 X6)", fun _ =>
      match tbl every with
      | some t =>
        t.rawNames.size == t.names.size && t.rawLevels.size == t.levels.size &&
          t.rawExprs.size == t.exprs.size &&
          t.rawNames[0]? == some none &&
          t.rawLevels[0]? == some none &&
          t.rawDecls.size == 6 &&
          (t.rawDecls.toList.flatMap entries).length == t.decls.size
      | none => false),
    ("judge: every expression of an export equals itself; a memo hit costs one unit", fun _ =>
      match tbl every with
      | some t =>
        (List.range t.exprs.size).all (fun i => (eqExpr t i t i 1000 {}).1 == .equal) &&
          (eqExpr t 2 t 2 10 {}).2.1 == 9 &&
          let r := eqExpr t 6 t 6 1000 {}
          (eqExpr t 6 t 6 1000 r.2.2).2.1 == 999
      | none => false),
    ("judge: binder names, binder info + nondep are not compared (U4's alpha-equivalence)", fun _ =>
      cmp (some every) (vary 18 "\"binderInfo\":\"implicit\"" "\"binderInfo\":\"default\"") 4 4 ==
          some .equal &&
        cmp (some every) (vary 18 "\"name\":2" "\"name\":1") 4 4 == some .equal &&
        cmp (some every) (vary 20 "\"nondep\":true" "\"nondep\":false") 6 6 == some .equal),
    ("judge: a different constant, level, literal, bound variable, head, level-argument count " ++
        "or projection index differs",
      fun _ =>
      cmp (some every) (vary 15 "\"name\":1" "\"name\":2") 1 1 == some .differ &&
        cmp (some every) (vary 14 "\"sort\":1" "\"sort\":2") 0 0 == some .differ &&
        cmp (some every) (vary 22 "\"42\"" "\"43\"") 8 8 == some .differ &&
        cmp (some every) (vary 23 "\"s\"" "\"t\"") 9 9 == some .differ &&
        cmp (some every) (vary 16 "\"bvar\":0" "\"bvar\":1") 2 2 == some .differ &&
        cmp (some every) (some every) 4 5 == some .differ &&
        cmp (some every) (vary 15 "[2,3]" "[2]") 1 1 == some .differ &&
        cmp (some every) (vary 21 "\"idx\":0" "\"idx\":1") 7 7 == some .differ &&
        cmp (some every) (vary 11 "\"param\":4" "\"param\":1") 10 10 == some .differ &&
        cmp (some every) (vary 11 "\"param\":4" "\"param\":1") 1 1 == some .differ),
    ("judge: each child of an application, binder, let + projection is compared", fun _ =>
      cmp (some every) (vary 16 "\"bvar\":0" "\"bvar\":1") 5 5 == some .differ &&
        cmp (some every) (vary 19 "\"arg\":2" "\"arg\":0") 5 5 == some .differ &&
        cmp (some every) (vary 18 "\"body\":2" "\"body\":0") 5 5 == some .differ &&
        cmp (some every) (vary 18 "\"body\":2" "\"body\":0") 4 4 == some .differ &&
        cmp (some every) (vary 17 "\"type\":0" "\"type\":2") 3 3 == some .differ &&
        cmp (some every) (vary 20 "\"value\":0" "\"value\":2") 6 6 == some .differ &&
        cmp (some every) (vary 21 "\"typeName\":5" "\"typeName\":1") 7 7 == some .differ),
    ("judge: names compare by what they denote, not by index", fun _ =>
      let a :=
        ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
          "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}",
          "{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}"]
      let b :=
        ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"b\"}}",
          "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}",
          "{\"const\":{\"name\":2,\"us\":[]},\"ie\":0}",
          "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}"]
      cmp (some a) (some b) 0 0 == some .equal && cmp (some a) (some b) 0 1 == some .differ),
    ("judge: the budget — a 64-deep shared DAG (2^64 tree leaves) compares within 2 × depth + 4 " ++
        "units, fewer = exhausted, a differing leaf found",
      fun _ =>
      cmp (some (chain 64)) (some (chain 64)) 64 64 (2 * 64 + 4) == some .equal &&
        cmp (some (chain 64)) (some (chain 64)) 64 64 64 == some .exhausted &&
        cmp (some (chain 64)) (some (chain 64 "{\"ie\":0,\"sort\":0}")) 64 64 200 == some .differ),
    ("judge: an unbound index differs, never a pass", fun _ =>
      cmp (some every) (some every) 999 999 == some .differ &&
        cmp (some every) (some every) 0 999 == some .differ),
    ("judge: declEq — every constant equals itself; binder info in a value is not compared",
      fun _ =>
      (List.range 8).all (fun k => cmpDecl (some every) (some every) k == some .equal) &&
        cmpDecl (some every) (vary 18 "\"binderInfo\":\"implicit\"" "\"binderInfo\":\"default\"")
            1 ==
          some .equal),
    ("judge: declEq — a flag, hint, safety, quotient kind, number, list length, " ++
        "level parameter, type or recursor rule differing → differ",
      fun _ =>
      cmpDecl (some every) (vary 25 "\"isUnsafe\":false" "\"isUnsafe\":true") 0 == some .differ &&
        cmpDecl (some every) (vary 25 "\"levelParams\":[4]" "\"levelParams\":[1]") 0 ==
          some .differ &&
        cmpDecl (some every) (vary 26 "{\"regular\":3}" "\"abbrev\"") 1 == some .differ &&
        cmpDecl (some every) (vary 26 "\"partial\"" "\"safe\"") 1 == some .differ &&
        cmpDecl (some every) (vary 27 "\"all\":[10]" "\"all\":[10,1]") 2 == some .differ &&
        cmpDecl (some every) (vary 28 "\"type\":1" "\"type\":0") 3 == some .differ &&
        cmpDecl (some every) (vary 29 "\"lift\"" "\"ind\"") 4 == some .differ &&
        cmpDecl (some every) (vary 30 "\"isRec\":false" "\"isRec\":true") 5 == some .differ &&
        cmpDecl (some every) (vary 30 "\"numFields\":0" "\"numFields\":1") 6 == some .differ &&
        cmpDecl (some every) (vary 30 "\"k\":true" "\"k\":false") 7 == some .differ &&
        cmpDecl (some every) (vary 30 "\"nfields\":0" "\"nfields\":1") 7 == some .differ &&
        cmpDecl (some every) (vary 30 "\"rhs\":2" "\"rhs\":0") 7 == some .differ &&
        cmpDecl (some every) (vary 30 "\"cidx\":0" "\"cidx\":1") 6 == some .differ &&
        cmpDecl (some every) (some every) 0 1 == some .differ &&
        cmpDecl (some every) (vary 25 "\"type\":8" "\"type\":9") 0 == some .differ &&
        cmpDecl (some every) (vary 2 "\"i\":7" "\"i\":8") 2 == some .differ &&
        cmpDecl (some every) (vary 30 "\"levelParams\":[4]" "\"levelParams\":[1]") 7 ==
          some .differ &&
        cmpDecl (some every) (vary 28 "\"value\":7" "\"value\":2") 3 == some .differ)]

/-! ## S (statement) fixtures: name 1 = Eq, 2 = T, 3 = spec, 4 = impl, 5 = proof, 6 = shape,
7 = v; level 1 = succ 0; expr 0 = Sort 1, 1 = T, 2 = bvar 0, 3 = T → T, 4–9 = the template. -/

def sNames : List String :=
  ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Eq\"}}", "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"T\"}}",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"spec\"}}",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"impl\"}}",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"proof\"}}",
    "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"shape\"}}",
    "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"v\"}}", "{\"il\":1,\"succ\":0}",
    "{\"ie\":0,\"sort\":1}", "{\"const\":{\"name\":2,\"us\":[]},\"ie\":1}", "{\"bvar\":0,\"ie\":2}",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":7,\"type\":1},\"ie\":3}"]

/-- `@Eq.{1} T impl rhs`: exprs 4–7, then `rhs`'s records (from 8), then the type at `final`. -/
def sTemplate (rhs : List String) (r final : Nat) : List String :=
  ["{\"const\":{\"name\":1,\"us\":[1]},\"ie\":4}", "{\"app\":{\"arg\":1,\"fn\":4},\"ie\":5}",
      "{\"const\":{\"name\":4,\"us\":[]},\"ie\":6}", "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}"] ++
    rhs ++
    ["{\"app\":{\"arg\":" ++ toString r ++ ",\"fn\":7},\"ie\":" ++ toString final ++ "}"]

def sDef (name type : Nat) (safety : String := "safe") (lps : String := "[]") : String :=
  "{\"def\":{\"all\":[" ++ toString name ++ "],\"hints\":\"abbrev\",\"levelParams\":" ++ lps ++
    ",\"name\":" ++
    toString name ++
    ",\"safety\":\"" ++
    safety ++
    "\",\"type\":" ++
    toString type ++
    ",\"value\":1}}"

def sAxiom (name type : Nat) : String :=
  "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++ toString name ++ ",\"type\":" ++
    toString type ++
    "}}"

def sThm (name type : Nat) (lps : String := "[]") : String :=
  "{\"thm\":{\"all\":[" ++ toString name ++ "],\"levelParams\":" ++ lps ++ ",\"name\":" ++
    toString name ++
    ",\"type\":" ++
    toString type ++
    ",\"value\":1}}"

/-- fn: `@Eq T impl spec` (rhs = expr 8 = `spec`, the type at 9). -/
def sFnRhs : List String := ["{\"const\":{\"name\":3,\"us\":[]},\"ie\":8}"]

def e1Fn : List String := sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 1, sDef 4 1]

def e2Fn : List String := e1Fn ++ [sThm 5 9]

/-- abi: `@Eq T impl (shape spec)` (8 = shape, 9 = spec, 10 = `shape spec`, the type at 11); the
shape's type = expr 3 = `T → T`. -/
def sAbiRhs : List String :=
  ["{\"const\":{\"name\":6,\"us\":[]},\"ie\":8}", "{\"const\":{\"name\":3,\"us\":[]},\"ie\":9}",
    "{\"app\":{\"arg\":9,\"fn\":8},\"ie\":10}"]

def e1Abi : List String :=
  sNames ++ sTemplate sAbiRhs 10 11 ++ [sAxiom 2 0, sDef 3 1, sDef 4 1, sDef 6 3]

def e2Abi : List String := e1Abi ++ [sThm 5 11]

/-- abi with a shape type `(∀ x : Sort 1, x) → T` (expr 12 + 13: a binder inside A, closed). -/
def e1AbiNested : List String :=
  sNames ++ sTemplate sAbiRhs 10 11 ++
    ["{\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":7,\"type\":0},\"ie\":12}",
      "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":7,\"type\":12},\"ie\":13}"] ++
    [sAxiom 2 0, sDef 3 1, sDef 4 1, sDef 6 13]

/-- abi with a shape type `x → T`, A = a loose bound variable (expr 12). -/
def e1AbiLoose : List String :=
  sNames ++ sTemplate sAbiRhs 10 11 ++
    ["{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":7,\"type\":2},\"ie\":12}"] ++
    [sAxiom 2 0, sDef 3 1, sDef 4 1, sDef 6 12]

def reqFn : FvdepCore.Judge.Request :=
  { impl := `impl, spec := `spec, proof := `proof, abi := none }

def reqAbi : FvdepCore.Judge.Request := { reqFn with abi := some `shape }

/-- Part B `prop`: the obligation `spec` a safe definition of type `Prop` (expr 4 = `Sort 0`);
expr 5 = `spec`, the theorem's type; `impl` (name 4) undeclared — `prop` never reads it. -/
def e1Prop : List String :=
  sNames ++ ["{\"ie\":4,\"sort\":0}", "{\"const\":{\"name\":3,\"us\":[]},\"ie\":5}"] ++
    [sAxiom 2 0, sDef 3 4]

def e2Prop : List String := e1Prop ++ [sThm 5 5]

def reqProp : FvdepCore.Judge.Request := { reqFn with kind := .prop }

/-- Part B `compat`: `impl` = the new spec, `spec` = the old (`@Eq T new old` = `sTemplate`). -/
def reqCompat : FvdepCore.Judge.Request := { reqFn with kind := .compat }

/-- compat where only the new spec has type `T` (the old: `T → T`, expr 3). -/
def e1CompatT : List String := sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 3, sDef 4 1]

/-- S over two hand-made exports (`none` = one refused by the reader). -/
def stmt (a b : List String) (r : FvdepCore.Judge.Request := reqFn) (fuel : Nat := 1000) :
    Option FvdepCore.Judge.Outcome := do
  let t1 ← tbl a
  let t2 ← tbl b
  return (FvdepCore.Judge.statement (FvdepCore.Judge.viewOf t1) (FvdepCore.Judge.viewOf t2) r fuel
        {}).1

def edit (ls : List String) (i : Nat) (old new : String) : List String :=
  ls.set i ((ls[i]!).replace old new)

def isInfra : Option FvdepCore.Judge.Outcome → Bool
  | some (.infra _) => true
  | _ => false

def isMismatch (why : String) : Option FvdepCore.Judge.Outcome → Bool
  | some (.mismatch w) => w == why
  | _ => false

def sCases : List (String × (Unit → Bool)) :=
  [("judge S: an fn proof of `@Eq T impl spec` + an abi proof of `@Eq T impl (shape spec)` match",
      fun _ =>
      stmt e1Fn e2Fn == some .matched && stmt e1Abi e2Abi reqAbi == some .matched &&
        isMismatch "the proof does not prove the required statement" (stmt e1Abi e2Abi)),
    ("judge S: a closed binder inside the shape's domain is fine; abi's rhs = `shape spec` exactly",
      fun _ =>
      stmt e1AbiNested (e1AbiNested ++ [sThm 5 11]) reqAbi == some .matched &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Abi (edit e2Abi 16 "\"name\":6" "\"name\":2") reqAbi) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Abi (edit e2Abi 17 "\"name\":3" "\"name\":4") reqAbi)),
    ("judge S: an ABI shape whose domain is not closed → infrastructure", fun _ =>
      isInfra (stmt e1AbiLoose (e1AbiLoose ++ [sThm 5 11]) reqAbi)),
    ("judge S: an ABI shape missing, not an arrow or a dependent arrow → infrastructure", fun _ =>
      isInfra (stmt e1Fn e2Fn reqAbi) &&
        isInfra (stmt (e1Abi.dropLast ++ [sDef 6 1]) e2Abi reqAbi) &&
        isInfra
          (stmt (edit e1Abi 11 "\"body\":1" "\"body\":2") (edit e2Abi 11 "\"body\":1" "\"body\":2")
            reqAbi)),
    ("judge S: the trusted side breaks first — spec missing, unsafe, polymorphic → infrastructure",
      fun _ =>
      isInfra (stmt (e1Fn.take (e1Fn.length - 2) ++ [sDef 4 1]) e2Fn) &&
        isInfra
          (stmt (sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 1 "partial", sDef 4 1])
            e2Fn) &&
        isInfra
          (stmt (sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 1 "safe" "[7]", sDef 4 1])
            e2Fn)),
    ("judge S: the implementation missing or unsafe, the proof missing, not a theorem, " ++
        "polymorphic or named like a trusted constant → mismatch",
      fun _ =>
      isMismatch "the implementation impl is missing" (stmt (e1Fn.dropLast) e2Fn) &&
        isMismatch "the implementation impl is not a safe definition without level parameters"
          (stmt (e1Fn.dropLast ++ [sDef 4 1 "partial"]) e2Fn) &&
        isMismatch "the solution lacks proof" (stmt e1Fn e1Fn) &&
        isMismatch "the proof proof is not a theorem" (stmt e1Fn (e1Fn ++ [sDef 5 9])) &&
        isMismatch "the proof proof has level parameters" (stmt e1Fn (e1Fn ++ [sThm 5 9 "[7]"])) &&
        isMismatch "the proof's name proof is a trusted constant" (stmt e2Fn e2Fn)),
    ("judge S: a type that is not `@Eq.{u} _ _ _`, the wrong impl or spec, another T → mismatch",
      fun _ =>
      isMismatch "the proof's type is not an equation" (stmt e1Fn (e1Fn ++ [sThm 5 1])) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 14 "\"name\":4" "\"name\":3")) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 16 "\"name\":3" "\"name\":4")) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 13 "\"arg\":1" "\"arg\":0")) &&
        isMismatch "the proof's type is not an equation"
          (stmt e1Fn (edit e2Fn 12 "\"us\":[1]" "\"us\":[]")) &&
        isMismatch "the proof's type is not an equation"
          (stmt e1Fn (edit e2Fn 12 "\"name\":1" "\"name\":2")) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 14 "\"us\":[]" "\"us\":[1]"))),
    ("judge S prop: a theorem of the obligation constant itself matches (`impl` unread); " ++
        "another type, a level on it, a missing or trusted-named proof → mismatch",
      fun _ =>
      stmt e1Prop e2Prop reqProp == some .matched &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Prop (e1Prop ++ [sThm 5 1]) reqProp) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Prop (edit e2Prop 13 "\"us\":[]" "\"us\":[1]") reqProp) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Prop (e1Prop ++ [sThm 5 4]) reqProp) &&
        isMismatch "the solution lacks proof" (stmt e1Prop e1Prop reqProp) &&
        isMismatch "the proof's name proof is a trusted constant" (stmt e2Prop e2Prop reqProp)),
    ("judge S prop: the obligation absent → infrastructure; present but not of type `Prop`, " ++
        "unsafe or polymorphic → mismatch (B7: the candidate's own construction)",
      fun _ =>
      let notProp :=
        "the obligation spec is not a safe definition of type Prop without level " ++ "parameters"
      isInfra (stmt (e1Prop.dropLast) e2Prop reqProp) &&
        isMismatch notProp (stmt (e1Prop.dropLast ++ [sDef 3 1]) e2Prop reqProp) &&
        isMismatch notProp (stmt (e1Prop.dropLast ++ [sDef 3 4 "partial"]) e2Prop reqProp) &&
        isMismatch notProp (stmt (e1Prop.dropLast ++ [sDef 3 4 "safe" "[7]"]) e2Prop reqProp) &&
        isInfra (stmt (e1Prop.dropLast) e2Prop reqFn)),
    ("judge S compat: `@Eq T new old` matches, T = the new spec's type, the ABI shape unread; " ++
        "the reversed equation → mismatch",
      fun _ =>
      stmt e1Fn e2Fn reqCompat == some .matched &&
        stmt e1Fn e2Fn { reqCompat with abi := some `shape } == some .matched &&
        stmt e1CompatT (e1CompatT ++ [sThm 5 9]) reqCompat == some .matched &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1CompatT (e1CompatT ++ [sThm 5 9])) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit (edit e2Fn 14 "\"name\":4" "\"name\":3") 16 "\"name\":3" "\"name\":4")
            reqCompat)),
    ("judge S compat: a spec absent → infrastructure; present but unsafe or polymorphic → mismatch",
      fun _ =>
      isInfra (stmt (e1Fn.dropLast) e2Fn reqCompat) &&
        isInfra (stmt (e1Fn.take (e1Fn.length - 2) ++ [sDef 4 1]) e2Fn reqCompat) &&
        isMismatch "the spec impl is not a safe definition without level parameters"
          (stmt (e1Fn.dropLast ++ [sDef 4 1 "partial"]) e2Fn reqCompat) &&
        isMismatch "the spec spec is not a safe definition without level parameters"
          (stmt (e1Fn.take (e1Fn.length - 2) ++ [sDef 3 1 "safe" "[7]", sDef 4 1]) e2Fn reqCompat)),
    ("judge G1: the roots per kind — prop = the obligation, compat = `Eq` + new + old (no " ++
        "shape), eq = part A's",
      fun _ =>
      FvdepCore.Judge.graphRoots reqProp == `spec :: FvdepCore.Judge.mandatory &&
        FvdepCore.Judge.graphRoots { reqCompat with abi := some `shape } ==
          [`Eq, `impl, `spec] ++ FvdepCore.Judge.mandatory &&
        FvdepCore.Judge.graphRoots reqAbi ==
          [`Eq, `impl, `spec, `shape] ++ FvdepCore.Judge.mandatory),
    ("judge S: a budget too small for the template's type = exhausted (no verdict), never a pass",
      fun _ =>
      stmt e1Fn e2Fn reqFn 0 == some .exhausted && stmt e1Fn e2Fn reqFn 3 == some .matched),
    ("judge S0: the template's bytes = the canonical J text over the names as written; distinct " ++
        "requests → distinct bytes",
      fun _ =>
      let x : FvdepCore.Judge.Template :=
        { shape := .fn, impl := "impl", spec := "spec", proof := "proof", abi := none }
      let y :=
        { x with
          shape := .abi, abi := some "Fvdep.Abi.V1_0_0.encoder" }
      String.fromUTF8? (FvdepCore.Judge.templateBytes x) ==
          some
            ("{\"abi\":null,\"form\":\"fvdep/statement/1\",\"impl\":\"impl\",\"proof\":" ++
              "\"proof\",\"shape\":\"fn\",\"spec\":\"spec\"}") &&
        FvdepCore.Judge.templateBytes x != FvdepCore.Judge.templateBytes y &&
        FvdepCore.Judge.templateBytes x != FvdepCore.Judge.templateBytes { x with shape := .abi } &&
        FvdepCore.Judge.templateBytes x !=
          FvdepCore.Judge.templateBytes { x with impl := "impl2" }),
    ("judge S0: each kind's form tag + a compat's target are framed; no two kinds share bytes",
      fun _ =>
      let x : FvdepCore.Judge.Template :=
        { shape := .fn, impl := "new", spec := "old", proof := "P.p", abi := none }
      let p :=
        { x with
          kind := .prop, impl := "" }
      let c :=
        { x with
          kind := .compat, target := some "base64.encode@1.0.0" }
      String.fromUTF8? (FvdepCore.Judge.templateBytes p) ==
          some
            ("{\"abi\":null,\"form\":\"fvdep/statement/prop/1\",\"impl\":\"\",\"proof\":" ++
              "\"P.p\",\"shape\":\"fn\",\"spec\":\"old\"}") &&
        String.fromUTF8? (FvdepCore.Judge.templateBytes c) ==
          some
            ("{\"abi\":null,\"form\":\"fvdep/statement/compat/1\",\"impl\":\"new\"," ++
              "\"proof\":\"P.p\",\"shape\":\"fn\",\"spec\":\"old\",\"target\":" ++
              "\"base64.encode@1.0.0\"}") &&
        FvdepCore.Judge.templateBytes x != FvdepCore.Judge.templateBytes { x with kind := .prop } &&
        FvdepCore.Judge.templateBytes x !=
          FvdepCore.Judge.templateBytes { x with kind := .compat } &&
        FvdepCore.Judge.templateBytes { x with kind := .prop } !=
          FvdepCore.Judge.templateBytes { x with kind := .compat } &&
        FvdepCore.Judge.templateBytes { x with kind := .compat } !=
          FvdepCore.Judge.templateBytes c)]

/-! ## G (graph) fixtures: names = the mandatory inventory + `gExtra` (prefixes first, from 1);
level 1 = succ 0; exprs 0 = Sort 1, 1 = T, 2 = aux, 3 = op, 4 = ax, 5–10 = `@Eq.{1} T impl spec`,
11 = shape, 12–71 = per k < 20 two `const d_k` records + their application, 72 = `d_20`, 73–112 =
`T T` doubled 39 times (2^40 leaves), 113–116 = `Box`, `aux2`, `Box.rec`, `Box.mk`, 117–125 =
`∀ _ : C5, fun _ : C1 => let _ : C2 := C3; (C4).S.0`; every name `axiom _ : Sort 1` unless a case
says otherwise. -/

def gDepth : Nat := 20

/-- `d_k` (`d_0` = `T`). -/
def dName (k : Nat) : Lean.Name := if k == 0 then `T else .str .anonymous ("d" ++ toString k)

def gExtra : List Lean.Name :=
  [`Eq, `T, `spec, `impl, `proof, `aux, `op, `ax, `shape, `Box, `Box.mk, `Box.rec, `aux2, `C1, `C2,
      `C3, `C4, `C5, `S] ++
    (List.range gDepth).map fun k => dName (k + 1)

/-- Name records for `ns` + their prefixes (parents first, from index 1), each name's index. -/
def nameRecs (ns : List Lean.Name) : List String × List (Lean.Name × Nat) :=
  ns.foldl (fun acc n => go n acc) ([], [])
where go : Lean.Name → List String × List (Lean.Name × Nat) → List String × List (Lean.Name × Nat)
    | .str p s, acc =>
      if acc.2.any (·.1 == .str p s) then acc
      else
        let acc := go p acc
        let pre := ((acc.2.find? (·.1 == p)).map (·.2)).getD 0
        let k := acc.2.length + 1
        (acc.1 ++
            ["{\"in\":" ++ toString k ++ ",\"str\":{\"pre\":" ++ toString pre ++ ",\"str\":\"" ++
                s ++
                "\"}}"],
          acc.2 ++ [(.str p s, k)])
    | _, acc => acc

def gIdx (n : Lean.Name) : String :=
  toString
    ((((nameRecs (FvdepCore.Judge.mandatory ++ gExtra)).2.find? (·.1 == n)).map (·.2)).getD 0)

def gConst (k : Nat) (n : Lean.Name) (us : String := "[]") : String :=
  "{\"const\":{\"name\":" ++ gIdx n ++ ",\"us\":" ++ us ++ "},\"ie\":" ++ toString k ++ "}"

def gApp (k f a : Nat) : String :=
  "{\"app\":{\"arg\":" ++ toString a ++ ",\"fn\":" ++ toString f ++ "},\"ie\":" ++ toString k ++ "}"

def gAxiom (n : Lean.Name) (ty : Nat := 0) : String :=
  "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++ gIdx n ++ ",\"type\":" ++
    toString ty ++
    "}}"

def gDef (n : Lean.Name) (ty v : Nat) : String :=
  "{\"def\":{\"all\":[" ++ gIdx n ++ "],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":" ++
    gIdx n ++
    ",\"safety\":\"safe\",\"type\":" ++
    toString ty ++
    ",\"value\":" ++
    toString v ++
    "}}"

def gOpaque (n : Lean.Name) (ty v : Nat) : String :=
  "{\"opaque\":{\"all\":[" ++ gIdx n ++ "],\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++
    gIdx n ++
    ",\"type\":" ++
    toString ty ++
    ",\"value\":" ++
    toString v ++
    "}}"

def gThm (n : Lean.Name) (ty v : Nat) : String :=
  "{\"thm\":{\"all\":[" ++ gIdx n ++ "],\"levelParams\":[],\"name\":" ++ gIdx n ++ ",\"type\":" ++
    toString ty ++
    ",\"value\":" ++
    toString v ++
    "}}"

/-- e1: the mandatory inventory, `Eq` + `T` as axioms, `spec := aux`, `aux` (`:= T` unless given),
`impl := T`, `shape := T`. -/
def gBase (aux : List String := [gDef `aux 1 1]) : List String :=
  (nameRecs (FvdepCore.Judge.mandatory ++ gExtra)).1 ++
    ["{\"il\":1,\"succ\":0}", "{\"ie\":0,\"sort\":1}", gConst 1 `T, gConst 2 `aux, gConst 3 `op,
      gConst 4 `ax, gConst 5 `Eq "[1]", gApp 6 5 1, gConst 7 `impl, gApp 8 6 7, gConst 9 `spec,
      gApp 10 8 9, gConst 11 `shape] ++
    ((List.range gDepth).flatMap fun k =>
      [gConst (12 + 3 * k) (dName k), gConst (13 + 3 * k) (dName k),
        gApp (14 + 3 * k) (12 + 3 * k) (13 + 3 * k)]) ++
    [gConst 72 (dName gDepth), gApp 73 1 1] ++
    ((List.range 39).map fun k => gApp (74 + k) (73 + k) (73 + k)) ++
    [gConst 113 `Box, gConst 114 `aux2, gConst 115 `Box.rec, gConst 116 `Box.mk, gConst 117 `C4,
      "{\"ie\":118,\"proj\":{\"idx\":0,\"struct\":117,\"typeName\":" ++ gIdx `S ++ "}}",
      gConst 119 `C2, gConst 120 `C3,
      "{\"ie\":121,\"letE\":{\"body\":118,\"name\":" ++ gIdx `T ++
        ",\"nondep\":false,\"type\":119,\"value\":120}}",
      gConst 122 `C1,
      "{\"ie\":123,\"lam\":{\"binderInfo\":\"default\",\"body\":121,\"name\":" ++ gIdx `T ++
        ",\"type\":122}}",
      gConst 124 `C5,
      "{\"forallE\":{\"binderInfo\":\"default\",\"body\":123,\"name\":" ++ gIdx `T ++
        ",\"type\":124},\"ie\":125}"] ++
    (FvdepCore.Judge.mandatory ++ [`Eq, `T]).map (gAxiom ·) ++
    [gDef `spec 1 2] ++
    aux ++
    [gDef `impl 1 1, gDef `shape 1 1]

/-- e2 = `base` + the proof `proof : @Eq.{1} T impl spec := v`. -/
def gProof (base : List String := gBase) (v : Nat := 1) : List String := base ++ [gThm `proof 10 v]

def gSwap (ls : List String) (old new : String) : List String :=
  ls.map fun l => if l == old then new else l

/-- `d_(k+1) := d_k d_k` over two records of `d_k`. -/
def gChain : List String := (List.range gDepth).map fun k => gDef (dName (k + 1)) 1 (14 + 3 * k)

/-- The block `Box : Sort 1`, `Box.mk : e_ctorTy` (`fields` fields), `Box.rec : Box` with one rule
(`Box.mk`, right side `aux2`); `Box` listing itself in `all`. -/
def gBlock (ctorTy : Nat := 113) (fields : Nat := 0) (isRec : Bool := false) : String :=
  "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":" ++ gIdx `Box ++
    ",\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++
    gIdx `Box.mk ++
    ",\"numFields\":" ++
    toString fields ++
    ",\"numParams\":0,\"type\":" ++
    toString ctorTy ++
    "}],\"recs\":[{\"all\":[" ++
    gIdx `Box ++
    "],\"isUnsafe\":false,\"k\":true,\"levelParams\":[],\"name\":" ++
    gIdx `Box.rec ++
    ",\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":" ++
    gIdx `Box.mk ++
    ",\"nfields\":0,\"rhs\":114}],\"type\":113}],\"types\":[{\"all\":[" ++
    gIdx `Box ++
    "],\"ctors\":[" ++
    gIdx `Box.mk ++
    "],\"isRec\":" ++
    toString isRec ++
    ",\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++
    gIdx `Box ++
    ",\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}"

/-- `gBase` with `spec := e_v`, the block + `aux2 := T` declared. -/
def gInd (v : Nat) (block : String := gBlock) (aux2 : String := gDef `aux2 1 1) : List String :=
  gSwap gBase (gDef `spec 1 2) (gDef `spec 1 v) ++ [block, aux2]

/-- `gBase` with `spec := e_125` (every expression form) + `C1`…`C5`, `S` declared. -/
def gForms : List String :=
  gSwap gBase (gDef `spec 1 2) (gDef `spec 1 125) ++ [`C1, `C2, `C3, `C4, `C5, `S].map (gAxiom ·)

/-- G over two hand-made exports (`none` = one refused by the reader): the outcome + the axioms. -/
def gRun (a b : List String) (r : FvdepCore.Judge.Request := reqFn) (opaques : List Lean.Name := [])
    (fuel : Nat := 100000) : Option (FvdepCore.Judge.Outcome × List Lean.Name) := do
  let t1 ← tbl a
  let t2 ← tbl b
  let o :=
    FvdepCore.Judge.graph (FvdepCore.Judge.viewOf t1) (FvdepCore.Judge.viewOf t2) r opaques fuel {}
  return (o.1, o.2.1)

def gIs (o : FvdepCore.Judge.Outcome) : Option (FvdepCore.Judge.Outcome × List Lean.Name) → Bool
  | some (x, _) => x == o
  | none => false

def gOpaqueCause : String :=
  "the checked declaration graph reaches aux, an opaque definition outside this profile's " ++
    "exceptions"

def gCases : List (String × (Unit → Bool)) :=
  [("judge G: e1's closure declared alike in e2 → matched; the axioms = the proof's, in the " ++
        "walk's first-reach order",
      fun _ =>
      gRun gBase gProof == some (.matched, [`T, `Eq]) &&
        gRun gBase (gProof (gBase ++ [gAxiom `ax]) 4) == some (.matched, [`ax, `T, `Eq]) &&
        gRun gBase gProof reqAbi == some (.matched, [`T, `Eq])),
    ("judge G3: a name e1's closure reaches that e1 lacks → infrastructure naming it", fun _ =>
      gIs (.infra "the trusted export lacks aux") (gRun (gBase []) (gProof (gBase [])))),
    ("judge G3: a reached name e2 lacks or redefines (another value, another kind) → mismatch " ++
        "naming it",
      fun _ =>
      gIs (.mismatch "the solution lacks aux") (gRun gBase (gProof (gBase []))) &&
        gIs (.mismatch "the solution redefines aux")
          (gRun gBase (gProof (gBase [gDef `aux 1 2]))) &&
        gIs (.mismatch "the solution redefines aux")
          (gRun gBase (gProof (gBase [gOpaque `aux 1 1])))),
    ("judge G1: every root compared whatever the proof uses — Eq, impl, spec, the ABI shape " ++
        "(abi alone) + each mandatory name, declared with another type in e2 → mismatch naming it",
      fun _ =>
      gIs (.mismatch "the solution redefines Eq")
          (gRun gBase (gSwap gProof (gAxiom `Eq) (gAxiom `Eq 1))) &&
        gIs (.mismatch "the solution redefines impl")
          (gRun gBase (gSwap gProof (gDef `impl 1 1) (gDef `impl 1 2))) &&
        gIs (.mismatch "the solution redefines spec")
          (gRun gBase (gSwap gProof (gDef `spec 1 2) (gDef `spec 1 1))) &&
        gIs (.mismatch "the solution redefines shape")
          (gRun gBase (gSwap gProof (gDef `shape 1 1) (gDef `shape 1 2)) reqAbi) &&
        gIs .matched (gRun gBase (gSwap gProof (gDef `shape 1 1) (gDef `shape 1 2))) &&
        FvdepCore.Judge.mandatory.length == 33 &&
        FvdepCore.Judge.mandatory.all fun n =>
          gIs (.mismatch ("the solution redefines " ++ toString n))
            (gRun gBase (gSwap gProof (gAxiom n) (gAxiom n 1)))),
    ("judge G5: an opaque the implementation reaches → mismatch naming it, unless the reviewed " ++
        "list holds it",
      fun _ =>
      let a := gBase [gOpaque `aux 1 1]
      gIs (.mismatch gOpaqueCause) (gRun a (gProof a)) &&
        gRun a (gProof a) reqFn [`aux] == some (.matched, [`T, `Eq]) &&
        gIs (.mismatch gOpaqueCause) (gRun a (gProof a) reqFn [`op])),
    ("judge G6: a name the proof reaches that e2 lacks → mismatch naming it", fun _ =>
      gIs (.mismatch "the solution lacks op") (gRun gBase (gProof gBase 3))),
    ("judge G: G3's failure is named before G5's, G5's before G6's", fun _ =>
      let a := gBase [gOpaque `aux 1 1]
      gIs (.mismatch "the solution redefines impl")
          (gRun a (gSwap (gProof a) (gDef `impl 1 1) (gDef `impl 1 2))) &&
        gIs (.mismatch gOpaqueCause) (gRun a (gProof a 3))),
    ("judge G2: a shared expression is scanned once per export (2^40 leaves within a " ++
        "100,000-unit budget)",
      fun _ =>
      let a := gBase [gDef `aux 1 112]
      gIs .matched (gRun a (gProof a))),
    ("judge G3 + G6: a name reached twice is checked once (2^20 paths within the budget)", fun _ =>
      let a := gSwap gBase (gDef `spec 1 2) (gDef `spec 1 72) ++ gChain
      gIs .matched (gRun a (gProof a))),
    ("judge G2: an inductive's constructors + `all`, a constructor's inductive, a recursor's " ++
        "rules are uses — each name checked once (a self-listing block within the budget); a " ++
        "redefinition reached only through each → mismatch naming it",
      fun _ =>
      gIs .matched (gRun (gInd 115) (gProof (gInd 115))) &&
        gIs (.mismatch "the solution redefines Box.mk")
          (gRun (gInd 113) (gProof (gInd 113 (gBlock 113 1)))) &&
        gIs (.mismatch "the solution redefines aux2")
          (gRun (gInd 115) (gProof (gInd 115 gBlock (gDef `aux2 1 2)))) &&
        gIs (.mismatch "the solution redefines Box")
          (gRun (gInd 116 (gBlock 0)) (gProof (gInd 116 (gBlock 0 0 true))))),
    ("judge G2: an expression's constants = each `const` + each `proj`'s structure name, " ++
        "through binder types, `let` types, values + bodies (a redefinition reached only " ++
        "through each → mismatch naming it)",
      fun _ =>
      gIs .matched (gRun gForms (gProof gForms)) &&
        [`C1, `C2, `C3, `C4, `C5, `S].all fun n =>
          gIs (.mismatch ("the solution redefines " ++ toString n))
            (gRun gForms (gProof (gSwap gForms (gAxiom n) (gAxiom n 1))))),
    ("judge G2: an opaque's value is scanned (the reviewed list admits the opaque, not its uses)",
      fun _ =>
      gIs (.mismatch "the solution redefines aux2")
        (gRun (gBase [gOpaque `aux 1 114, gDef `aux2 1 1])
          (gProof (gBase [gOpaque `aux 1 114, gDef `aux2 1 2])) reqFn [`aux])),
    ("judge G3: a name e1's closure reaches but the proof never does, missing in e2 → mismatch " ++
        "(G3, not G6, names it)",
      fun _ =>
      gIs (.mismatch "the solution lacks Nat.gcd")
        (gRun gBase (gProof (gBase.filter (· != gAxiom `Nat.gcd))))),
    ("judge G3: the walk out of budget = exhausted (no verdict), never a pass", fun _ =>
      match tbl gBase with
      | some t =>
        let v := FvdepCore.Judge.viewOf t
        (FvdepCore.Judge.graphWalk v v 1 (FvdepCore.Judge.walkStart reqFn 0 {})).1 == .exhausted &&
          (FvdepCore.Judge.graphWalk v v 0 (FvdepCore.Judge.walkStart reqFn 5 {})).1 == .exhausted
      | none => false),
    ("judge G: a budget too small = exhausted (no verdict), never a pass", fun _ =>
      gIs .exhausted (gRun gBase gProof reqFn [] 0) &&
        gIs .exhausted (gRun gBase gProof reqFn [] 40) &&
        gIs .matched (gRun gBase gProof reqFn [] 100000)),
    ("judge A2: an allowlisted axiom → its plain name; any other → `«…»` over its escaped " ++
        "components, at most 255 characters inside",
      fun _ =>
      FvdepCore.Index.Statuses.std.map FvdepCore.Judge.axiomText ==
          ["propext", "Classical.choice", "Quot.sound"] &&
        FvdepCore.Judge.axiomText `sorryAx == "«sorryAx»" &&
        FvdepCore.Judge.axiomText (.str .anonymous "Classical.choice") == "«Classical\\.choice»" &&
        FvdepCore.Judge.axiomText (.str (.str .anonymous "a«") "\\»") == "«a\\«.\\\\\\»»" &&
        FvdepCore.Judge.axiomText (.num `x 3) == "«x.3»" &&
        FvdepCore.Judge.axiomText (.str .anonymous (String.ofList (List.replicate 300 'z'))) ==
          "«" ++ String.ofList (List.replicate 255 'z') ++ "»")]

/-! ### K + V (contract U7 K1–K3, V1–V2, D3): the kernel step's layout, status table + config; the
profile's persisted form. Each expected text = K2's measured kernel output. -/

def kText (s : String) : ByteArray := s.toUTF8

/-- One kernel step: bwrap's exit = the frame's child status, no data file, no full tmpfs. -/
def kExit (c : Nat) (out err : String) (whole : Bool := true) : KernelRun :=
  ⟨.exited c, .ok (.exited c) 0 false, kText out, kText err, whole, 600⟩

def kShape (k : FvdepCore.Evidence.Kernel) (r : KernelRun) : KShape := (kernelStatus k r).shape

/-- D3: a stub kernel (a shell script) in `dir`. -/
def kStub (dir : System.FilePath) (name body : String) : IO System.FilePath := do
  let p := dir / name
  IO.FS.writeFile p ("#!/bin/sh\n" ++ body ++ "\n")
  return p

/-- `fvdep-dev judge <args>`: its exit code + stdout's lines. -/
def kSeam (args : Array String) : IO (UInt32 × List String) := do
  let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
  let o ← IO.Process.output { cmd := dev.toString, args := #["judge"] ++ args }
  return (o.exitCode, (o.stdout.splitOn "\n").filter (· != ""))

def leanAcc : String := "Lean default kernel accepts the solution\n"

def kCases : List (String × (Unit → Bool)) :=
  [("judge K2: each kernel's exact accept → accept (leanchecker's line, con-leche's count line, " ++
        "NanoDa silent; stderr empty)",
      fun _ =>
      kShape .lean (kExit 0 leanAcc "") == .accept &&
        kShape .conLeche (kExit 0 "con-leche: accepted 3509 declarations (--verified)\n" "") ==
          .accept &&
        kShape .conLeche (kExit 0 "con-leche: accepted 0 declarations (--verified)\n" "") ==
          .accept &&
        kShape .nanoda (kExit 0 "" "") == .accept),
    ("judge K2: an accept needs the exact text, exit 0, stderr empty + both streams whole " ++
        "(else crash)",
      fun _ =>
      kShape .lean (kExit 0 (leanAcc ++ "Quotient post-check rejects the solution: e\n") "") ==
          .crash &&
        kShape .lean (kExit 0 "Lean default kernel accepts the solution" "") == .crash &&
        kShape .lean (kExit 0 leanAcc "warning\n") == .crash &&
        kShape .lean (kExit 0 leanAcc "" false) == .crash &&
        kShape .lean (kExit 1 leanAcc "") == .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted  declarations (--verified)\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted -3 declarations (--verified)\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 12a declarations (--verified)\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 7 declarations (--verified)\nx\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 7 declarations\n" "") == .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 7 declarations (--verified)\n" "" false) ==
          .crash &&
        kShape .nanoda (kExit 0 "x" "") == .crash &&
        kShape .nanoda (kExit 0 "" "x") == .crash &&
        kShape .nanoda (kExit 0 "" "" false) == .crash &&
        kShape .lean (kExit 0 "" "") == .crash),
    ("judge K2: rejects — leanchecker's multi-line rejection or its post-check's on stdout, " ++
        "con-leche's + NanoDa's on stderr, each at exit 1; a truncated stream still rejects",
      fun _ =>
      let forged :=
        "Lean default kernel rejects the solution: while replaying declaration " ++
          "'KernelProbe.forged':\n(kernel) declaration type mismatch, 'KernelProbe.forged' has " ++
          "type\n  True\nbut it is expected to have type\n  False\n"
      kShape .lean (kExit 1 forged "") == .reject &&
        kShape .lean (kExit 1 forged "" false) == .reject &&
        kShape .lean (kExit 1 forged "trailing\n") == .reject &&
        kShape .lean (kExit 1 (leanAcc ++ "Quotient post-check rejects the solution: e\nf\n") "") ==
          .reject &&
        kShape .lean (kExit 1 "" "uncaught exception: bad export\n") == .crash &&
        kShape .lean (kExit 0 forged "") == .crash &&
        kShape .lean (kExit 1 "Quotient post-check rejects the solution: e\n" "") == .crash &&
        kShape .conLeche (kExit 1 "" "con-leche: invalid: type mismatch t=0.0s\n") == .reject &&
        kShape .conLeche (kExit 1 "" "") == .crash &&
        kShape .conLeche (kExit 1 "con-leche: invalid: x\n" "") == .crash &&
        kShape .nanoda (kExit 1 "" "Error: export file declares unpermitted axiom \"sorryAx\"\n") ==
          .reject &&
        kShape .nanoda (kExit 1 "" "Error: something else\n") == .crash &&
        kShape .nanoda (kExit 101 "" "thread 'main' panicked\n") == .crash),
    ("judge K2: con-leche's decline (exit 2) → decline, its first stderr line without the run " ++
        "time; other exits + kernels → crash",
      fun _ =>
      let d1 := kExit 2 "" "con-leche: not implemented yet: nested inductives t=0.1s\nmore\n"
      let d2 := kExit 2 "" "con-leche: not implemented yet: nested inductives t=2.7s\n"
      let head := "con-leche: not implemented yet: "
      let decl (e : String) : KernelRun := kExit 2 "" (head ++ e)
      let says (e : String) : KResult := .status (.decline (head ++ e))
      kernelStatus .conLeche d1 ==
          .status (.decline "con-leche: not implemented yet: nested inductives") &&
        kernelStatus .conLeche d1 == kernelStatus .conLeche d2 &&
        kernelStatus .conLeche (kExit 2 "" "con-leche: not implemented yet: a t=1 b t=2\n") ==
          .status (.decline "con-leche: not implemented yet: a t=1 b") &&
        kernelStatus .conLeche (decl "x\nmore\n") == says "x" &&
        kernelStatus .conLeche
            ⟨.exited 2, .ok (.exited 2) 0 false, .empty,
              ((kText (head ++ "π t=0.1s\n")).push 0xff).push 0x0a, true, 600⟩ ==
          says "π" &&
        kernelStatus .conLeche (decl "x t=1s\nsecond t=2s\n") == says "x" &&
        kernelStatus .conLeche (decl (String.ofList (List.replicate 2000 'y'))) ==
          says (String.ofList (List.replicate 989 'y') ++ "...") &&
        kShape .conLeche (kExit 2 "" "") == .crash &&
        kShape .lean (kExit 2 "" "con-leche: not implemented yet: x\n") == .crash &&
        kShape .conLeche (kExit 3 "" "con-leche: fuel exhausted\n") == .crash &&
        kShape .conLeche (kExit 3 "" "con-leche: not implemented yet: x\n") == .crash &&
        kShape .conLeche (kExit 1 "" "con-leche: not implemented yet: x\n") == .crash &&
        kShape .conLeche (kExit 2 "con-leche: not implemented yet: x\n" "") == .crash),
    ("judge K2: con-leche's statistics lines ahead of its verdict's line — an accept over them " ++
        "alone, its reject + decline after them (the detail = its own line); another line, an " ++
        "unended one or another kernel's → crash",
      fun _ =>
      let stats :=
        "con-leche: stats: phases: parse 0.0s (index 0.0s), check 0.0s\n" ++
          "con-leche: stats: check (one worker): 0.001s wall, 1 worker, 12 records, busy 0.001s " ++
          "(81.4%)\ncon-leche: stats: peak RSS 0.02 GiB\n"
      let line := "con-leche: accepted 15 declarations (--verified)\n"
      let bad := "con-leche: invalid: type mismatch in definition d (--verified) t=0.0s\n"
      let part := "con-leche: not implemented yet: non-standard axiom (C.x) (--verified) t=0.0s\n"
      kShape .conLeche (kExit 0 line stats) == .accept &&
        kShape .conLeche (kExit 0 line (stats ++ "warning\n")) == .crash &&
        kShape .conLeche (kExit 0 line ("warning\n" ++ stats)) == .crash &&
        kShape .conLeche (kExit 0 line (stats ++ "\n")) == .crash &&
        kShape .conLeche (kExit 0 line (stats ++ "con-leche: stats: peak")) == .crash &&
        kShape .conLeche (kExit 0 line (stats ++ bad)) == .crash &&
        kShape .conLeche (kExit 0 line stats false) == .crash &&
        kShape .conLeche (kExit 0 "" stats) == .crash &&
        kShape .conLeche (kExit 1 "" (stats ++ bad)) == .reject &&
        kShape .conLeche (kExit 1 "" stats) == .crash &&
        kShape .conLeche (kExit 1 "" (stats ++ "x\n" ++ bad)) == .crash &&
        kernelStatus .conLeche (kExit 2 "" (stats ++ part)) ==
          .status
            (.decline
              "con-leche: not implemented yet: non-standard axiom (C.x) (--verified)") &&
        kShape .conLeche (kExit 2 "" (stats ++ "x\n" ++ part)) == .crash &&
        kShape .conLeche (kExit 3 "" (stats ++ "con-leche: internal error: x\n")) == .crash &&
        kShape .lean (kExit 0 leanAcc stats) == .crash &&
        kShape .nanoda (kExit 0 "" stats) == .crash),
    ("judge K2: con-leche's receipt (the records moved ahead of the pinned Nat operations) = a " ++
        "note like its statistics; a line short of its exact text = crash; its read-time decline",
      fun _ =>
      let receipt (n : String) :=
        "con-leche: " ++ n ++ " declarations hoisted ahead of the pinned Nat operations they " ++
          "ground: Nat.mul._f, Nat.mul\n"
      let stats := "con-leche: stats: peak RSS 0.02 GiB\n"
      let line := "con-leche: accepted 15 declarations (--verified)\n"
      let bad := "con-leche: invalid: type mismatch in definition d (--verified) t=0.0s\n"
      let part := "con-leche: declined: a mutual block of 3 types (--verified)\n"
      kShape .conLeche (kExit 0 line (receipt "2" ++ stats)) == .accept &&
        kShape .conLeche (kExit 0 line (receipt "120")) == .accept &&
        kShape .conLeche (kExit 0 line (receipt "")) == .crash &&
        kShape .conLeche (kExit 0 line (receipt "2x")) == .crash &&
        kShape .conLeche (kExit 0 line "con-leche: 2 declarations hoisted\n") == .crash &&
        kShape .conLeche (kExit 0 line ((receipt "2").dropEnd 1).copy) == .crash &&
        kShape .conLeche (kExit 1 "" (receipt "2" ++ stats ++ bad)) == .reject &&
        kShape .conLeche (kExit 1 "" (receipt "2")) == .crash &&
        kernelStatus .conLeche (kExit 2 "" (receipt "2" ++ part)) ==
          .status (.decline "con-leche: declined: a mutual block of 3 types (--verified)") &&
        kShape .conLeche (kExit 0 line part) == .crash),
    ("judge K2/D3: the step's observation first — setup, protocol, a bad or over-cap frame, a " ++
        "contradicting status, a data file, a full tmpfs, a child never started → " ++
        "infrastructure; the deadline → timeout; a signal → crash",
      fun _ =>
      let run (o : FvdepCore.Sandbox.Outcome) (f : KFrame) : KernelRun :=
        ⟨o, f, kText leanAcc, kText "", true, 600⟩
      let ok (c : FvdepCore.Phase.Child) (files : Nat) (full : Bool) : KFrame := .ok c files full
      kShape .lean (run (.setupFailed "bwrap: x") (ok (.exited 0) 0 false)) ==
          .infra .sandboxSetup &&
        kShape .lean (run .protocol (ok (.exited 0) 0 false)) == .infra .sandboxSetup &&
        kernelStatus .nanoda (run .timedOut .invalid) == .status (.timeout 600) &&
        kShape .lean (run (.exited 0) .invalid) == .infra .io &&
        kShape .lean (run (.exited 0) .overflow) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 1) 0 false)) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 0) 1 false)) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 0) 0 true)) == .infra .io &&
        kernelStatus .lean (run (.exited 127) (ok (.notStarted "exec failed") 0 false)) ==
          .infra .io "the step did not start: exec failed" &&
        kShape .lean (run (.exited 137) (ok (.signaled 9) 0 false)) == .crash &&
        kShape .lean (run (.exited 0) (ok (.signaled 9) 0 false)) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 0) 0 false)) == .accept),
    ("judge J1: the stages' stops — a trusted export unread or unreadable = infrastructure, the " ++
        "solution's unreadable export = a statement mismatch with its line; past A the kernel " ++
        "observations in K's order, none when a stage stopped",
      fun _ =>
      let r : Request := { impl := `I.impl, spec := `S.spec, proof := `P.proof, abi := none }
      let go (e1 e2 : Read) : Pre := stages verification "g" "v" r "d1" "d2" e1 e2
      let junk : Read := .ok (kText "x")
      (match (go (.error "gone") junk).obs with
        | [.infra .io d] => d == "the trusted export could not be read: gone"
        | _ => false) &&
        (match (go junk junk).obs with
          | [.infra .io d] => d.startsWith "the trusted export is unreadable: line 1: "
          | _ => false) &&
        !(go junk junk).kernels &&
        (let hdr : Read :=
          .ok
            (kText
              ("{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}," ++
                "\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"g\"," ++
                "\"version\":\"v\"}}}\n"))
        let pre := go hdr junk
        pre.obs == [.statement "d1" "d2" false] &&
          (pre.details.head?.getD "").startsWith "the solution export is unreadable: line 1: ") &&
        (go (.error "gone") junk).details.isEmpty &&
        judgeObs ⟨[.statement "a" "b" false], ["c"], false, 0⟩ "b" [(.lean, .status .accept)] ==
          [.statement "a" "b" false] &&
        judgeObs ⟨[.axioms "b" []], [], true, 0⟩ "b"
            [(.lean, .status .accept), (.conLeche, .infra .io "x"), (.nanoda, .status .reject)] ==
          [.axioms "b" [], .kernel "b" .lean .accept, .infra .io "x", .kernel "b" .nanoda .reject]),
    ("judge K5: the memo answers a key with its first completed answer — one hit + two misses, " ++
        "a distinct invocation (another deadline) misses, a timeout + infrastructure are never " ++
        "kept (the retry runs), a later answer for a kept key changes nothing",
      fun _ =>
      let spec : FvdepCore.Sandbox.Spec := ⟨[], [], 1, 1, []⟩
      let inv (d : Nat) : Invocation := ⟨"fp", "pin", spec, { deadline := d }, ""⟩
      let key (d : Nat) (k : FvdepCore.Evidence.Kernel) (e : String) : ReuseKey := ⟨inv d, k, e⟩
      let acc : Answer := (.status .accept, "ok")
      let rej : Answer := (.status .reject, "no")
      let m := Memo.ofEvents [(key 60 .lean "e", acc), (key 60 .lean "e", rej)]
      m.lookup (key 60 .lean "e") == some acc &&
        m.lookup (key 60 .nanoda "e") == none &&
        m.lookup (key 60 .lean "f") == none &&
        m.lookup (key 61 .lean "e") == none &&
        let timedOut : Answer := (.status (.timeout 60), "t")
        (Memo.ofEvents [(key 60 .lean "e", timedOut)]).lookup (key 60 .lean "e") == none &&
        (Memo.ofEvents [(key 60 .lean "e", (.infra .io "x", "x")), (key 60 .lean "e", acc)]).lookup
            (key 60 .lean "e") ==
          some acc),
    ("judge J4: a kernel's own line = the first nonblank line of stderr, else of stdout, cut in " ++
        "bytes before decoding (a later invalid byte never re-decodes it), capped",
      fun _ =>
      let run (out err : ByteArray) : KernelRun :=
        ⟨.exited 1, .ok (.exited 1) 0 false, out, err, true, 9⟩
      let notes := "con-leche: stats: a\ncon-leche: stats: b\n"
      kernelLine (kExit 1 "out line\n" "") == "out line" &&
        kernelLine (kExit 1 "o\n" "\n  \nerr line\nmore") == "err line" &&
        kernelLine (kExit 1 "" "") == "(no output)" &&
        kernelLine (kExit 1 "" (notes ++ "con-leche: invalid: c\n")) == "con-leche: invalid: c" &&
        kernelLine (kExit 0 "o\n" "con-leche: stats: a\n") == "o" &&
        kernelLine (run .empty ((kText "e π\n").push 0xff)) == "e π" &&
        kernelLine (run ((kText "o π\n").push 0xff) .empty) == "o π" &&
        kernelLine (kExit 1 "" (String.ofList (List.replicate 2000 'z'))) ==
          String.ofList (List.replicate 1021 'z') ++ "..."),
    ("judge K1: each kernel's argv + the step's layout (toolchain, helper, staged e2 + config; " ++
        "`LEAN_ABORT_ON_PANIC=1` alone; the helper's per-file cap)",
      fun _ =>
      let e2 := "/fvdep/src/e2.ndjson"
      kernelArgv 2 .lean == ["/fvdep/sysroot/bin/leanchecker", "--from-export", e2] &&
        kernelArgv 3 .conLeche == ["/fvdep/sysroot/bin/con-leche", "--verified", "--jobs=3", e2] &&
        kernelArgv 2 .nanoda == ["/fvdep/sysroot/bin/nanoda_bin", "/fvdep/src/nanoda.json"] &&
        kernelSpec "/t" "/h" "/x" {} 1 .lean ==
          { ro := [("/t", .sysroot), ("/h", .step), ("/x", .src)]
            env := [("LEAN_ABORT_ON_PANIC", "1")]
            workBytes := 1073741824
            tmpBytes := 268435456
            argv :=
              ["--file-bytes", "134217728", "--", "/fvdep/sysroot/bin/leanchecker", "--from-export",
                e2] }),
    ("judge K3: NanoDa's config = canonical J: the staged export, the allowlist, strict axioms, " ++
        "the threads, both extensions, no stdin",
      fun _ =>
      String.fromUTF8! (nanodaConfig ["propext", "Classical.choice", "Quot.sound"] 2) ==
        "{\"export_file_path\":\"/fvdep/src/e2.ndjson\",\"nat_extension\":true," ++
          "\"num_threads\":2,\"permitted_axioms\":[\"propext\",\"Classical.choice\"," ++
          "\"Quot.sound\"],\"string_extension\":true,\"unpermitted_axiom_hard_error\":true," ++
          "\"use_stdin\":false}"),
    ("judge V1: the profile's kernels in U2's order, each step under its own deadline; " ++
        "its text = canonical J (decode then print = the same bytes)",
      fun _ =>
      let p :=
        { verification with
          step :=
            { verification.step with
              deadline := 5, workBytes := 77 } }
      FvdepCore.Evidence.kernels.map (fun k => (verification.kernel k).threads) == [1, 2, 2] &&
        (p.limits .conLeche).deadline == (p.kernel .conLeche).deadline &&
        (p.limits .nanoda).workBytes == 77 &&
        match FvdepCore.Json.decode (FvdepCore.Json.print verification.toJson) with
        | .ok v => (FvdepCore.Json.print v).data == (FvdepCore.Json.print verification.toJson).data
        | .error _ => false),
    ("judge K4: the pins — T1's fingerprint first, then each kernel binary in U2's order; a " ++
        "stub's own pin skipped (D3), never the fingerprint",
      fun _ =>
      let p := verification
      let pin (k : FvdepCore.Evidence.Kernel) : Option String := some (p.kernel k).sha256
      let lc := "437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0"
      pinCheck p p.fingerprint pin == none &&
        pinCheck p "ab" pin ==
          some
            ("the toolchain fingerprint is ab; the verification profile pins " ++ p.fingerprint) &&
        pinCheck p p.fingerprint (fun k => if k == .conLeche then some "cd" else pin k) ==
          some
            ("the kernel binary bin/con-leche has SHA-256 cd; the verification profile pins " ++
              "4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06") &&
        pinCheck p p.fingerprint (fun k => if k == .conLeche then pin k else some "ef") ==
          some
            ("the kernel binary bin/leanchecker has SHA-256 ef; the verification profile pins " ++
              lc) &&
        pinCheck p p.fingerprint (fun k => if k == .lean then none else pin k) == none &&
        pinCheck p p.fingerprint (fun _ => none) == none &&
        (pinCheck p "ab" fun _ => none).isSome &&
        p.fingerprint == "d6ee3fd1c7c12ed735596ce837f62b5ef982ddf6f4512c7bf7978c9d9dd90bbd"),
    ("judge K1/K2: U5's frame → K2's view (the child, the files it carried, either tmpfs full); " ++
        "both streams whole exactly when no byte was dropped",
      fun _ =>
      let st (c : FvdepCore.Phase.Child) (w t : Bool) : FvdepCore.Step.Status := ⟨c, w, t⟩
      let o (r : FvdepIO.Sandbox.Received) (out : FvdepIO.Sandbox.Retained) :
        FvdepIO.Sandbox.Observation :=
        { outcome := .exited 0, stdout := out, stderr := {}, frame := r }
      let whole : FvdepIO.Sandbox.Retained := { head := kText "ab", total := 2 }
      let cut : FvdepIO.Sandbox.Retained := { head := kText "a", tail := kText "b", total := 3 }
      FvdepIO.Judge.kframeOf (.ok ⟨st (.exited 0) false false, []⟩) == .ok (.exited 0) 0 false &&
        FvdepIO.Judge.kframeOf (.ok ⟨st (.signaled 9) false true, [("x", .empty)]⟩) ==
          .ok (.signaled 9) 1 true &&
        FvdepIO.Judge.kframeOf (.ok ⟨st (.exited 1) true false, []⟩) == .ok (.exited 1) 0 true &&
        FvdepIO.Judge.kframeOf .overflow == .overflow &&
        FvdepIO.Judge.kframeOf .invalid == .invalid &&
        (FvdepIO.Judge.kernelRunOf 7 (o .invalid whole)).whole &&
        !(FvdepIO.Judge.kernelRunOf 7 (o .invalid cut)).whole &&
        (FvdepIO.Judge.kernelRunOf 7 (o .invalid cut)).stdout.data == (kText "ab").data &&
        (FvdepIO.Judge.kernelRunOf 7 (o .invalid cut)).deadline == 7 &&
        !(FvdepIO.Judge.kernelRunOf 7 { o .invalid whole with stderr := cut }).whole)]

def ioCases : List (String × IO Bool) :=
  [("sandbox: an invalid step limit refuses before any spawn (the run names the limit, never " ++
        "bwrap)",
      do
      match ← FvdepIO.Sandbox.run "/nonexistent/bwrap" ⟨[], [], 1, 1, []⟩ { deadline := 0 } with
      | .error e =>
        return e == "the step limits are invalid: the step deadline is 0 s"
      | .ok _ =>
        return false),
    ("judge: fvdep's reader = Lean's own reader (`LeanExport.parseStream`) on every accepted " ++
        "export-decode corpus input, every field (U7 X9)",
      do
      let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
      let dir : System.FilePath := ".." / "tests" / "fuzz" / "export-decode"
      let paths := ((← dir.readDir).map (·.path.toString)).qsort (· < ·)
      let o ← IO.Process.output { cmd := dev.toString, args := #["export", "compare"] ++ paths }
      let lines := o.stdout.splitOn "\n"
      return o.exitCode == 0 && (lines.filter (·.startsWith "same ")).length ≥ 10 &&
          (lines.filter (·.startsWith "differ ")).isEmpty),
    ("judge V2: `docs/verification-profile.json` = the profile's persisted form; it pins the " ++
        "implementation profile's recorded freeze (`docs/profile-freeze.txt`)",
      do
      let file ← IO.FS.readBinFile (".." / "docs" / "verification-profile.json")
      let freeze ← IO.FS.readFile (".." / "docs" / "profile-freeze.txt")
      return file.data == verification.text.data &&
          freeze ==
            FvdepCore.Profile.profileId ++ " " ++ verification.implementationFreeze ++ "\n"),
    ("judge K1: a kernel step's exception = that kernel's infrastructure; the next kernels " ++
        "still run (an injected runner: the first step throws, the others accept)",
      do
      let calls ← IO.mkRef 0
      let ok (out : String) : FvdepIO.Sandbox.Observation :=
        { outcome := .exited 0
          stdout := { head := kText out, total := (kText out).size }
          stderr := {}
          frame := .ok ⟨⟨.exited 0, false, false⟩, []⟩ }
      let step : FvdepIO.Judge.StepRunner := fun spec _ => do
        calls.modify (· + 1)
        if (← calls.get) == 1 then
          throw (IO.userError "poll: injected")
        if spec.argv.any (·.endsWith "con-leche") then
          return .ok (ok "con-leche: accepted 1 declarations (--verified)\n")
        return .ok (ok "")
      let rs ←
        tryCatch (some <$> FvdepIO.Judge.kernelPhaseWith step "/s" "/h" "/x" verification [])
            fun _ => pure none
      return (← calls.get) == 3 &&
          let got : Option (List (FvdepCore.Evidence.Kernel × KResult)) :=
            rs.map fun xs => xs.map fun x => (x.kernel, x.result)
          match got with
          |
          some [(.lean, .infra .io _), (.conLeche, .status .accept), (.nanoda, .status .accept)] =>
            true
          | _ => false),
    ("judge K5: one command's memo — a second phase on the same e2 (other host directories) " ++
        "starts no step for a recorded answer + reruns the unrecorded timeout; another e2 misses",
      do
      let calls ← IO.mkRef 0
      let ok (out : String) : FvdepIO.Sandbox.Observation :=
        { outcome := .exited 0
          stdout := { head := kText out, total := (kText out).size }
          stderr := {}
          frame := .ok ⟨⟨.exited 0, false, false⟩, []⟩ }
      let step : FvdepIO.Judge.StepRunner := fun spec _ => do
        calls.modify (· + 1)
        if spec.argv.any (·.endsWith "con-leche") then
          return .ok (ok "con-leche: accepted 1 declarations (--verified)\n")
        if spec.argv.any (·.endsWith "nanoda_bin") then
          return .ok { ok "" with outcome := .timedOut }
        return .ok (ok FvdepCore.Judge.leanAccept)
      let (a, m1) ← FvdepIO.Judge.kernelPhaseMemo step "/s" "/h" "/x" "fp" verification "d1" []
      let n1 ← calls.get
      let (b, m2) ← FvdepIO.Judge.kernelPhaseMemo step "/s" "/h2" "/x2" "fp" verification "d1" m1
      let n2 ← calls.get
      let (_, m3) ← FvdepIO.Judge.kernelPhaseMemo step "/s" "/h" "/x" "fp" verification "d2" m2
      let n3 ← calls.get
      let res (xs : List FvdepIO.Judge.KernelOut) : List (FvdepCore.Evidence.Kernel × KResult) :=
        xs.map fun x => (x.kernel, x.result)
      let shape (xs : List (FvdepCore.Evidence.Kernel × KResult)) : Bool :=
        match xs with
        |
        [(.lean, .status .accept), (.conLeche, .status .accept), (.nanoda, .status (.timeout _))] =>
          true
        | _ => false
      return n1 == 3 && n2 == 4 && n3 == 7 && m1.length == 2 && m2.length == 2 && m3.length == 4 &&
          shape (res a) &&
          shape (res b)),
    ("judge K4: the pins in K4's order while acquired — T1's fingerprint first, then each " ++
        "kernel binary hashed + compared in turn (a mismatch named before a later missing binary)",
      do
      let dir ← IO.FS.createTempDir
      IO.FS.createDirAll (dir / "bin")
      IO.FS.writeFile (dir / "bin" / "leanchecker") "a"
      IO.FS.writeFile (dir / "bin" / "nanoda_bin") "c"
      let ha := FvdepCore.Hash.hex (FvdepIO.Hash.sha256 "a".toUTF8)
      let p :=
        { verification with
          fingerprint := "fp", lean := { verification.lean with sha256 := "00" } }
      let never : FvdepIO.Judge.StepRunner := fun _ _ => throw (IO.userError "no step")
      let e2 := dir / "e2"
      IO.FS.writeFile e2 "{}"
      let r1 ← FvdepIO.Judge.runWith never dir (dir / "h") (dir / "src") "fp" p e2 "" []
      let r2 ← FvdepIO.Judge.runWith never dir (dir / "h") (dir / "src") "other" p e2 "" []
      IO.FS.removeDirAll dir
      let want1 :=
        "the kernel binary bin/leanchecker has SHA-256 " ++ ha ++
          "; the verification profile pins 00"
      return (match r1 with
          | .error (.toolMissing, d) => d == want1
          | _ => false) &&
          match r2 with
          | .error (.toolMissing, d) => d.startsWith "the toolchain fingerprint is other"
          | _ => false),
    ("judge J1: an export read against its phase's digest — the recorded digest = its bytes', " ++
        "else the read fails naming both; J3's trusted roots = phase 1's but the implementation",
      do
      let dir ← IO.FS.createTempDir
      IO.FS.writeFile (dir / "e.ndjson") "{}\n"
      let h := FvdepCore.Hash.hex (FvdepIO.Hash.sha256 "{}\n".toUTF8)
      let good ← FvdepIO.Judge.readExport (dir / "e.ndjson") h
      let bad ← FvdepIO.Judge.readExport (dir / "e.ndjson") "00"
      let gone ← FvdepIO.Judge.readExport (dir / "none.ndjson") h
      IO.FS.removeDirAll dir
      let r : Request :=
        { impl := `I.impl
          spec := `S.spec
          proof := `P.proof
          abi := some `A.shape }
      return (match good with
          | .ok b => b.data == "{}\n".toUTF8.data
          | .error _ => false) &&
          (match bad with
          | .error d => d == s!"e.ndjson has SHA-256 {h}; its phase recorded 00"
          | .ok _ => false) &&
          (match gone with
          | .error _ => true
          | .ok _ => false) &&
          exportRoots1 r ==
            [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq, `I.impl, `S.spec, `A.shape] ++
              mandatory.drop 4 &&
          exportRoots2 r ==
            [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `P.proof] ++ mandatory.drop 4 &&
          trustedRoots r == (exportRoots1 r).filter (· != `I.impl) &&
          !(trustedRoots r).contains `I.impl &&
          (trustedRoots r).contains `A.shape),
    ("judge J1: an export read stops at its cap — `cap` bytes read whole, a `cap + 1`-th byte " ++
        "= over the cap, no size looked up first (what is read is what is judged)",
      do
      let dir ← IO.FS.createTempDir
      IO.FS.writeFile (dir / "e.ndjson") "12345"
      let h := FvdepCore.Hash.hex (FvdepIO.Hash.sha256 "12345".toUTF8)
      let fits ← FvdepIO.Judge.readCapped (dir / "e.ndjson") 5
      let over ← FvdepIO.Judge.readCapped (dir / "e.ndjson") 4
      let read ← FvdepIO.Judge.readExport (dir / "e.ndjson") h 4
      let whole ← FvdepIO.Judge.readExport (dir / "e.ndjson") h 5
      IO.FS.removeDirAll dir
      return (match fits with
          | .ok b => b.data == "12345".toUTF8.data
          | .error _ => false) &&
          (match over with
          | .error d => d == "e.ndjson passes the export cap of 4 bytes"
          | .ok _ => false) &&
          (match read with
          | .error d => d == "e.ndjson passes the export cap of 4 bytes"
          | .ok _ => false) &&
          match whole with
          | .ok b => b.size == 5
          | .error _ => false),
    ("judge C1: the profile's canary digest = the SHA-256 of `tests/canaries/MANIFEST.tsv` " ++
        "(the raw controls' pins + their expected vectors)",
      do
      let b ← IO.FS.readBinFile (".." / "tests" / "canaries" / "MANIFEST.tsv")
      return FvdepCore.Hash.hex (FvdepIO.Hash.sha256 b) == verification.canaries),
    ("judge K4: fvdep's toolchain = the profile's pins " ++
        "(the three kernel binaries + T1's fingerprint; on every host the gate runs: vflab + CI)",
      do
      let (rc, ls) ← kSeam #["pins"]
      return rc == 0 && ls == ["pins hold"]),
    ("judge D3: stub kernels through U5's runner — exact accepts → accept ×3 under " ++
        "SIMULATION; a signal, a rejection, the deadline, a decline, extra output each judged; " ++
        "every kernel runs",
      do
      let dir ← IO.FS.createTempDir
      let e2 := dir / "e2.ndjson"
      IO.FS.writeFile e2 "{}\n"
      let lc ← kStub dir "lc" "printf 'Lean default kernel accepts the solution\\n'"
      let cl ←
        kStub dir "cl"
            ("echo 'con-leche: stats: peak RSS 0.02 GiB' >&2; " ++
              "printf 'con-leche: accepted 3 declarations (--verified)\\n'")
      let nd ← kStub dir "nd" "exit 0"
      let stubs (a b c : System.FilePath) : Array String :=
        #["--kernel-binary", s!"lean={a}", "--kernel-binary", s!"con-leche={b}", "--kernel-binary",
          s!"nanoda={c}"]
      let (rc1, ls1) ← kSeam (#["kernels", e2.toString] ++ stubs lc cl nd)
      let sig ← kStub dir "sig" "kill -9 $$"
      let rej ← kStub dir "rej" "echo 'con-leche: invalid: type mismatch t=0.0s' >&2; exit 1"
      let slow ← kStub dir "slow" "sleep 30"
      let (rc2, ls2) ←
        kSeam
            (#["kernels", e2.toString] ++ stubs sig rej slow ++
              #["--limit", "kernel.nanoda.deadline=1"])
      let extra ← kStub dir "extra" "printf 'Lean default kernel accepts the solution\\nx\\n'"
      let dec ← kStub dir "dec" "echo 'con-leche: not implemented yet: nested t=0.1s' >&2; exit 2"
      let err ← kStub dir "err" "echo note >&2; exit 0"
      let (rc3, ls3) ← kSeam (#["kernels", e2.toString] ++ stubs extra dec err)
      IO.FS.removeDirAll dir
      let sim :=
        "SIMULATION (overrides: --kernel-binary lean, --kernel-binary con-leche, " ++
          "--kernel-binary nanoda"
      return rc1 == 0 &&
          ls1 ==
            [sim ++ ")", "kernel lean accept", "kernel con-leche accept", "kernel nanoda accept"] &&
          rc2 == 1 &&
          ls2 ==
            [sim ++ ", --limit kernel.nanoda.deadline)", "kernel lean crash",
              "kernel con-leche reject", "kernel nanoda timeout 1"] &&
          rc3 == 1 &&
          ls3 ==
            [sim ++ ")", "kernel lean crash",
              "kernel con-leche decline con-leche: not implemented yet: nested",
              "kernel nanoda crash"]),
    ("judge D3: a stub that never starts, one writing a data file → infrastructure (exit 2), " ++
        "the other kernel still runs; a staged copy is the bytes given; K4 inside the phase: " ++
        "a real binary off its pin → infrastructure before any step, a stub's own pin skipped",
      do
      let dir ← IO.FS.createTempDir
      let e2 := dir / "e2.ndjson"
      IO.FS.writeFile e2 "{}\n"
      let bad ← kStub dir "bad" "exit 0"
      IO.FS.writeFile bad "#!/nonexistent/sh\nexit 0\n"
      let file ←
        kStub dir "file"
            ("mkdir -p /fvdep/work/out && printf x > /fvdep/work/out/x; " ++
              "printf 'con-leche: accepted 1 declarations (--verified)\\n'")
      let nd ← kStub dir "nd" "test \"$(cat /fvdep/src/e2.ndjson)\" = '{}' || exit 9"
      let (rc, ls) ←
        kSeam
            #["kernels", e2.toString, "--kernel-binary", s!"lean={bad}", "--kernel-binary",
              s!"con-leche={file}", "--kernel-binary", s!"nanoda={nd}"]
      let (rc2, ls2) ←
        kSeam #["kernels", e2.toString, "--kernel-binary", s!"nanoda={nd}", "--e2-digest", "00"]
      let (rc4, ls4) ←
        kSeam #["kernels", e2.toString, "--kernel-binary", s!"nanoda={nd}", "--pin", "con-leche=00"]
      let lc ← kStub dir "lc" "printf 'Lean default kernel accepts the solution\\n'"
      let cl ← kStub dir "cl" "printf 'con-leche: accepted 3 declarations (--verified)\\n'"
      let (rc5, ls5) ←
        kSeam
            #["kernels", e2.toString, "--kernel-binary", s!"lean={lc}", "--kernel-binary",
              s!"con-leche={cl}", "--kernel-binary", s!"nanoda={nd}", "--pin", "lean=00"]
      IO.FS.removeDirAll dir
      let want := FvdepCore.Hash.hex (FvdepIO.Hash.sha256 "{}\n".toUTF8)
      return rc4 == 2 &&
          ls4 ==
            ["SIMULATION (overrides: --kernel-binary nanoda, --pin con-leche)",
              "infra tool_missing: the kernel binary bin/con-leche has SHA-256 " ++
                (verification.kernel .conLeche).sha256 ++
                "; the verification profile pins 00"] &&
          rc5 == 0 &&
          ls5.getLast? == some "kernel nanoda accept" &&
          ls5.length == 4 &&
          rc2 == 2 &&
          ls2 ==
            ["SIMULATION (overrides: --kernel-binary nanoda)",
              s!"infra io: the staged e2 has SHA-256 {want}; the frozen export's is 00"] &&
          rc == 2 &&
          ls.length == 4 &&
          (ls.getD 1 "").startsWith "kernel lean infra io the step did not start: " &&
          ls.getD 2 "" == "kernel con-leche infra io the kernel step wrote a file" &&
          ls.getD 3 "" == "kernel nanoda accept")]

end JudgeX

/-! ## U7 B4a: the observation documents, intake + join -/

namespace ObserveT

open Lean FvdepCore.Admit FvdepCore.Index.Registry FvdepCore.Index.Rules

def qs : Questions :=
  { names := [`Nat.add, .num `x 3, .str (.num .anonymous 7) "y", `«end».«def»]
    abi := [(`Fvdep.Abi.V1_0_0.encoder, `S.encode)]
    compat := [(`S2.f, `S1.f)]
    certificate := [(`Fvdep.Registry.notices, [.const `List.nil 1, .const `N 0, .app 0 1])]
    records := [`T.Module] }

def an : NameAnswer :=
  { module := `Init.Prelude
    kind := .defn
    safety := .safe
    implementedBy := false
    isExtern := true
    isNoncomputable := false
    companion := some (`M, .defn, .partial) }

def as (d : String := "ab") : Answers :=
  { request := d
    names := [some an, none, some { an with companion := none }, none]
    abi := [.bytes]
    compat := [some true]
    certificate := [false]
    records := [some ["id", "version"]] }

def bytesOf (s : String) : ByteArray := s.toUTF8

def cases : List (String × (Unit → Bool)) :=
  [("observe: the questions + answers read back exactly (numeric + keyword name components)",
      fun _ =>
      qs.ok && readQuestions (FvdepCore.Json.print qs.toJson) == some qs && (as).ok &&
        readAnswers (FvdepCore.Json.print (as).toJson) == some (as)),
    ("observe: another spelling, a member more or another format is refused", fun _ =>
      let t := String.fromUTF8! (FvdepCore.Json.print (as).toJson)
      readAnswers (bytesOf (" " ++ t)) == none &&
        readAnswers (bytesOf (t.replace "\"request\"" "\"zrequest\"")) == none &&
        readAnswers (bytesOf (t.replace "fvdep/observe/1" "fvdep/observe/2")) == none &&
        readAnswers (bytesOf (t.replace "\"defn\"" "\"def\"")) == none &&
        readQuestions (bytesOf (String.fromUTF8! (FvdepCore.Json.print qs.toJson) ++ "\n")) ==
          none &&
        nameOf (.arr [.str "a", .int (-1)]) == none &&
        nameOf (.arr [.null]) == none &&
        nameOf (.arr [.str "a", .int 3]) == some (.num `a 3)),
    ("observe: a certificate literal's table denotes it; a form outside the subset has none",
      fun _ =>
      let lit := listLiteral noticeForm []
      (match table lit with
        | some ns => literal ns == some lit
        | none => false) &&
        table (.bvar 0) == none &&
        table (.const `c [.succ .zero]) == none &&
        literal [.app 0 0] == none &&
        literal [] == none),
    ("observe: the intake binds the digest + one answer per question, in that order", fun _ =>
      let b := FvdepCore.Json.print (as).toJson
      (match observeRead qs "ab" b with
        | .ok a => a == as
        | .error _ => false) &&
        (match observeRead qs "cd" b with
        | .error .digest => true
        | _ => false) &&
        (match observeRead { qs with names := qs.names.take 3 } "ab" b with
        | .error (.count "name" 3 4) => true
        | _ => false) &&
        (match observeRead { qs with abi := [] } "ab" b with
        | .error (.count "ABI" 0 1) => true
        | _ => false) &&
        (match
          observeRead
            { qs with
              names := qs.names.take 3, abi := [] }
            "ab" b with
        | .error (.count "name" 3 4) => true
        | _ => false) &&
        (match observeRead qs "ab" (bytesOf "{}") with
        | .error .malformed => true
        | _ => false)),
    ("observe: V5's class by V5's own criterion + its facts slot", fun _ =>
      AbiType.classOf (some bytesFn) == .bytes && AbiType.classOf (some bytesOptFn) == .bytesOpt &&
        AbiType.classOf (some (.sort .zero)) == .other &&
        AbiType.classOf none == .illTyped &&
        AbiType.classOf
            (some (.forallE `x (.const ``ByteArray []) (.const ``ByteArray []) .implicit)) ==
          .bytes &&
        (AbiType.toFacts .other).isSome &&
        (AbiType.toFacts .illTyped).isNone),
    ("observe: the join — e1's types + values, O's origins + marks, a companion, the slots; a " ++
        "missing answer or another kind = the observation's fault",
      fun _ =>
      match JudgeX.tbl JudgeX.e1Fn with
      | none => false
      | some t =>
        let ns := e1Names t
        let ans (k : DKind) (c : Option (Name × DKind × DSafety)) : NameAnswer :=
          { an with
            kind := k, companion := c, module := `Fvdep.X }
        let q : Questions := { qs with names := ns }
        let a : Answers :=
          { as with
            names :=
              [some (ans .axiom none), some (ans .defn (some (`M, .defn, .partial))),
                some (ans .defn none)] }
        ns == [`T, `spec, `impl] &&
          (match observed t q a [] ["e"] with
          | .ok o =>
            o.facts.decls.map (·.name) == [`T, `spec, `impl, .str `spec "_unsafe_rec"] &&
              o.facts.decls.all (·.module != .anonymous) &&
              (o.facts.decls.find? (·.name == `spec)).any (·.value.isSome) &&
              o.facts.abiType.length == 1 &&
              o.facts.specDefeq.length == 1 &&
              o.fields == [(`T.Module, some ["id", "version"])] &&
              o.certified == [(`Fvdep.Registry.notices, false)] &&
              o.facts.entryFiles == ["e"]
          | .error _ => false) &&
          (match observed t q { a with compat := [none] } [] [] with
          | .ok o => o.facts.specDefeq.isEmpty
          | .error _ => false) &&
          (match observed t q { a with names := [none, none, none] } [] [] with
          | .error w => w.startsWith "the observation lacks T"
          | .ok _ => false) &&
          (match observed t q { a with names := [some (ans .defn none), none, none] } [] [] with
          | .error w => w == "the observation disagrees with the export on T's kind"
          | .ok _ => false)),
    ("observe: B5's join puts the real rows first + drops a synthetic companion a real row " ++
        "names (reviewer-26 J11-2)",
      fun _ =>
      let d (n m : Name) : FvdepCore.Index.Registry.Decl :=
        { name := n
          module := m
          kind := .defn
          value := none
          type := .sort .zero
          levelParams := []
          safety := .safe
          implementedBy := false
          isExtern := false
          isNoncomputable := false }
      let u : Name := .str `b "_unsafe_rec"
      (withCompanions [d `a `M, d u `M] [d u `S, d `c `S]).map (fun x => (x.name, x.module)) ==
        [(`a, `M), (u, `M), (`c, `S)])]

end ObserveT

/-! ## U7 B4a: the observation driver (residue `observe-driver`) -/

namespace ObserveDriverT

open Lean FvdepCore.Admit FvdepCore.Index.Registry

def withDir (f : System.FilePath → IO Bool) : IO Bool := do
  let d ← IO.FS.createTempDir
  try
    f d
  finally
    IO.FS.removeDirAll d

/-- A request over the built library: present + absent names, an ABI pair of each class, a compat
pair + one with a spec absent, the `notices` certificate, a structure + a non-structure. -/
def request : Questions :=
  { names :=
      [`Fvdep.Base64.Encode.V1_0_0.encode, `Fvdep.Registry.modules, `Nat.add, `No.Such,
        `Nat.toSuperDigitsAux]
    abi :=
      [(`Fvdep.Abi.V1_0_0.encoder, `Fvdep.Base64.Encode.V1_0_0.encode),
        (`Fvdep.Abi.V1_0_0.encoder, `Fvdep.Semver.Compare.V1_0_0.compare)]
    compat :=
      [(`Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl, `Fvdep.Base64.Encode.V1_0_0.encode),
        (`No.Such, `Nat.add)]
    certificate :=
      [(noticesName, (table (listLiteral noticeForm [])).getD []),
        (modulesName, (table (listLiteral moduleForm [])).getD [])]
    records := [`Fvdep.Registry.Types.V1.Module, `Nat] }

def ioCases : List (String × IO Bool) :=
  [("observe driver: Q4 — the program embeds J's codec, Alpha, Wire, CompiledCode + Observe " ++
        "exactly",
      do
      let es := FvdepIO.Admit.Driver.embedded
      let same ←
        es.allM fun m => do
            return m.2 == (← IO.FS.readFile ⟨(m.1.toString.replace "." "/") ++ ".lean"⟩)
      return same &&
          es.map (·.1) ==
            [`FvdepCore.Json.Value, `FvdepCore.Json.Decode, `FvdepCore.Json.Print,
              `FvdepCore.Index.Alpha, `FvdepCore.Admit.Wire, `FvdepIO.CompiledCode,
              `FvdepIO.Observe]),
    ("observe: implemented_by = another constant's code; Lean's own constructor index of a " ++
        "library type is its definition's",
      do
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := `Fvdep }] {}
      let marked (n : Name) : Option Bool :=
        (FvdepIO.Observe.nameAnswer env n).map (·.implementedBy)
      let index := `Fvdep.Semver.Version.V1_0_0.Ident.ctorIdx
      return (Compiler.getImplementedBy? env index).isSome && marked index == some false &&
          marked ``Array.foldlM == some true &&
          marked ``List.map == some false),
    ("observe driver: `lean --run` of the program over the built library prints the bytes the " ++
        "same queries answer in process",
      do
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := `Fvdep }, { module := `FvdepPreview }] {}
      let a := FvdepIO.Observe.answers env request "d0"
      let expected := FvdepCore.Json.print a.toJson
      withDir fun dir => do
          IO.FS.writeBinFile (dir / "request.json") (FvdepCore.Json.print request.toJson)
          IO.FS.writeFile (dir / "Driver.lean")
              (FvdepIO.Admit.Driver.driverText "d0" (dir / "observe.json").toString)
          let out ←
            IO.Process.output { cmd := "lean", args := #["--run", "Driver.lean"], cwd := dir }
          let got ← IO.FS.readBinFile (dir / "observe.json")
          return out.exitCode == 0 && got.data == expected.data &&
              a.names.map Option.isSome == [true, true, true, false, true] &&
              (a.names.head?.bind id).any
                (fun x =>
                  x.module == `Fvdep.Base64.Encode.V1_0_0 && x.kind == .defn && x.safety == .safe &&
                    x.companion.isNone) &&
              ((a.names.getD 4 none).any fun x =>
                x.kind == .opaque &&
                  x.companion.any fun c => c.2.1 == .defn && c.2.2 == .partial) &&
              a.certificate == [true, false] &&
              a.abi == [.bytes, .illTyped] &&
              a.compat.map Option.isSome == [true, false] &&
              a.records.map Option.isSome == [true, false])]

end ObserveDriverT

/-! `fvdep admit`'s plan over scripted observations (contract U7 Part B B1–B10; B-P1): the global
stage's stops + their texts, the effects' arguments (B2's projections), each entry's early stops,
the loop's infrastructure stop, B8's rendering + exit precedence, the synthetic key's
attribution. -/

namespace AdmitT

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
open FvdepCore.Index FvdepCore.Index.Registry

def sha : ByteArray → String := FvdepIO.Hash.sha256Hex

/-- A run's effect names + its stdout + stderr texts + its exit (fuel-bounded). -/
def trace (answer : Admit.Eff → Admit.Response) :
    Nat → Plan UInt32 → List String × String × String × Option UInt32
  | 0, _ => ([], "", "", none)
  | _ + 1, .pure a => ([], "", "", some a)
  | n + 1, .step e k =>
    let (name, r) : String × FvdepCore.Response :=
      match e with
      | .admit a =>
        (match a with
          | .dest _ => "dest"
          | .base .. => "base"
          | .tools => "tools"
          | .capture _ => "capture"
          | .barrier .. => "barrier"
          | .fill _ => "fill"
          | .roots .. => "roots"
          | .leanexport .. => "export"
          | .observe .. => "observe"
          | .compile .. => "compile"
          | .kernels .. => "kernels",
          .admit (answer a))
      | .out _ => ("out", .done)
      | .err _ => ("err", .done)
      | _ => ("other", .done)
    let (es, o, er, x) := trace answer n (k r)
    let o :=
      match e with
      | .out s => s ++ o
      | _ => o
    let er :=
      match e with
      | .err s => s ++ er
      | _ => er
    (name :: es, o, er, x)

def tc : ByteArray := (FvdepCore.Index.Command.toolchain ++ "\n").toUTF8

def files : List (String × ByteArray) :=
  [("Fvdep.lean", "import Fvdep.X\n".toUTF8), ("Fvdep/X.lean", "def x := 1\n".toUTF8),
    ("FvdepPreview.lean", "".toUTF8),
    ("FvdepProofs/Y.lean", "theorem y : True := trivial\n".toUTF8)]

def sigma : Sigma := ⟨tc, files⟩

def dest : Admit.Response := .dest (.ok ⟨"/lib", ["/cache/runs", "/cache/locks"]⟩)

/-- The barrier's request as the plan builds it from `sigma` + fingerprint `fp`. -/
def req (fp : String) : FvdepCore.Profile.Request :=
  FvdepCore.Profile.requestOf .library [] {}
    [("Fvdep", sha "import Fvdep.X\n".toUTF8), ("Fvdep.X", sha "def x := 1\n".toUTF8),
      ("FvdepPreview", sha "".toUTF8)]
    fp

/-- A P5b record for `req fp` with outcome `o`. -/
def record (fp : String) (o : FvdepCore.Profile.Outcome) : ByteArray :=
  let r := req fp
  FvdepCore.Json.print
    ({    modules := r.modules.map fun m => ⟨m.module, m.sha256, []⟩
          outcome := o
          profile := FvdepCore.Profile.profileId
          recipe := r.recipe
          request := sha (FvdepCore.Json.print r.toJson) } : FvdepCore.Profile.Record).toJson

/-- The global stage's answers up to the fills (`fill`), the registry roots (`regRoots`), e1a. -/
def early (fill : Admit.Response := .fill (.ok (.candidate "Fvdep.X" "Fvdep/X.lean:1:4: oops")))
    (regRoots : Admit.Response := .roots (.ok none))
    (exA : Admit.Response := .leanexport (.ok (.ok "junk".toUTF8))) : Admit.Eff → Admit.Response
  | .dest _ => dest
  | .base .. => .base (.error (.usage "--base main names no commit of /lib"))
  | .tools => .tools (.ok "fp")
  | .capture _ => .capture (.ok sigma)
  | .barrier .. => .barrier (.ok (record "fp" .accepted))
  | .fill _ => fill
  | .roots .. => regRoots
  | .leanexport .. => exA
  | _ => .tools (.error ⟨.io, "unexpected"⟩)

def run (a : Admit.Eff → Admit.Response) (rev : Option String := none) :
    List String × String × String × Option UInt32 :=
  trace a 100 (plan sha {} verification "/lib" rev)

/-- An entry record (`<id>@1.0.0`, spec `S.f`). -/
def ent (id : String) (obls : List Name) (compat : Option String := none) : Registry.Entry :=
  { module := s!"Fvdep.Registry.{id}.V1_0_0".toName
    id
    version := "1.0.0"
    spec := `S.f
    obligations := obls
    abi := none
    compat }

def ctx (es : List Registry.Entry) : Ctx :=
  { mods := []
    digest := String.ofList (List.replicate 64 'a')
    view := "view1"
    d1 := "d1"
    w1 := viewOf {}
    facts := ⟨[], [], [], [], [], [], none⟩
    lists := ⟨es, [], [], [], []⟩
    index := ⟨"", [], [], [], none⟩ }

def runE (es : List Registry.Entry) (a : Admit.Eff → Admit.Response) :
    List String × String × String × Option UInt32 :=
  trace a 100 (entries sha {} verification (ctx es))

/-- A profile operation (contract `trial.step@1.0.0`) with claim `c` + one deviation per witness
claim in `wc`. -/
def pop (n : String) (c : Name) (wc : List Name := []) : ProfileOp :=
  ⟨n, "api", "trial.step@1.0.0", `M.m, "m", `M.d, "d", `M.i, `M.o, "a", `M.s, c,
    wc.map fun w => ⟨"dev", "says", `M.g, `M.b, `M.w, w⟩⟩

/-- Profile `npm:x@1` at version `v` in the preview area (`pre`) or the published one. -/
def prof (v : String) (ops : List ProfileOp) (pre : Bool := true) : ProfileEntry :=
  ⟨((if pre then "FvdepPreview" else "Fvdep") ++ ".Registry.Profiles.Npm.X.V" ++
        v.replace "." "_").toName,
    "npm:x@1", v, "sha256:" ++ String.ofList (List.replicate 64 'a'), "python 3.14.0", [], [], ops,
    []⟩

/-- The entries' run over registry lists `l`. -/
def runL (l : Lists) (a : Admit.Eff → Admit.Response) :
    List String × String × String × Option UInt32 :=
  trace a 100 (entries sha {} verification { ctx [] with lists := l })

def regMod (id : String) : String := s!"FvdepProofs.Registry.{id}.V1_0_0"

def compiled (ms : List (String × ModResult)) : Admit.Response := .compile (.ok ⟨"view2", ms⟩)

def scope : String := scopeLine (String.ofList (List.replicate 64 'a')) verification.id ++ "\n"

def pfacts (v : Expr) : Facts :=
  { decls :=
      [{  name := `P.proofs
          module := .anonymous
          kind := .defn
          value := some v
          type := .sort .zero
          levelParams := []
          safety := .safe
          implementedBy := false
          isExtern := false
          isNoncomputable := false }]
    modules := []
    entryFiles := []
    abiType := []
    specDefeq := [] }

def mapped (v : Expr) (ss : List Stmt) : Except MapFail (List Name) :=
  (mapping 1000000 (pfacts v) `P.proofs ss).map (·.2)

def isOk (r : Except MapFail (List Name)) (xs : List Name) : Bool :=
  match r with
  | .ok ys => ys == xs
  | .error _ => false

def isErr (r : Except MapFail (List Name)) (m : MapFail) : Bool :=
  match r with
  | .error n => n == m
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("admit B10: a cache path inside the library or holding it stops before any other effect",
      fun _ =>
      inside "/a/b" "/a" && inside "/a" "/a" && !inside "/ab" "/a" && inside "/a" "/" &&
        overlap ⟨"/lib", ["/x", "/lib/.c"]⟩ == some "/lib/.c" &&
        overlap ⟨"/lib/sub", ["/lib"]⟩ == some "/lib" &&
        overlap ⟨"/lib", ["/libx", "/l"]⟩ == none &&
        run (fun _ => .dest (.ok ⟨"/lib", ["/lib/.cache/runs"]⟩)) ==
          (["dest", "err"], "", "the cache directory /lib/.cache/runs overlaps the library /lib\n",
            some 2)),
    ("admit B9: --base is read right after the destinations; a bad revision = exit 2 alone",
      fun _ =>
      run (early) (some "main") ==
        (["dest", "base", "err"], "", "--base main names no commit of /lib\n", some 2)),
    ("admit B9 + U10 I4: a base index neither schema decodes = infra io naming both schemas",
      fun _ =>
      let dflt : Admit.Eff → Admit.Response := early
      let r :=
        run
          (fun
            | .base .. => .base (.ok ("0123", some "{}".toUTF8))
            | e => dflt e)
          (some "main")
      r.1 == ["dest", "base", "err"] && r.2.1 == "" && r.2.2.2 == some 2 &&
        r.2.2.1.startsWith "infra io: the index.json of 0123 is outside schemas 1 and 2: "),
    ("admit T1 + K4: a tools failure = its infrastructure line, nothing captured", fun _ =>
      run
          (fun
            | .dest _ => dest
            | _ => .tools (.error ⟨.toolMissing, "bwrap is missing"⟩)) ==
        (["dest", "tools", "err"], "", "infra tool_missing: bwrap is missing\n", some 2)),
    ("admit B2: another toolchain = C9's text; a path outside the module grammar = infra io",
      fun _ =>
      run
            (fun
              | .dest _ => dest
              | .tools => .tools (.ok "fp")
              | _ => .capture (.ok ⟨"leanprover/lean4:v4.0.0\n".toUTF8, files⟩)) ==
          (["dest", "tools", "capture", "err"], "",
            FvdepCore.Index.Command.mismatch "leanprover/lean4:v4.0.0" ++ "\n", some 2) &&
        (run
              (fun
                | .dest _ => dest
                | .tools => .tools (.ok "fp")
                | _ => .capture (.ok ⟨tc, [("Fvdep/a-b.lean", .empty)]⟩))).2.2 ==
          ("infra io: Fvdep/a-b.lean is outside the library's module grammar\n", some 2) &&
        moduleOfPath "Fvdep/A/B.lean" == some "Fvdep.A.B" &&
        moduleOfPath ".lean" == none &&
        moduleOfPath "Fvdep/A.lea" == none &&
        moduleOfPath "Fvdep//A.lean" == none),
    ("admit B2 + B3: the barrier gets Σ's phase-1 projection + its request", fun _ =>
      let seen : List (ByteArray × List (String × ByteArray)) :=
        match plan sha {} verification "/lib" none with
        | .step _ k =>
          match k (.admit dest) with
          | .step _ k =>
            match k (.admit (.tools (.ok "fp"))) with
            | .step _ k =>
              match k (.admit (.capture (.ok sigma))) with
              | .step (.admit (.barrier rb fs)) _ => [(rb, fs)]
              | _ => []
            | _ => []
          | _ => []
        | _ => []
      (match seen with
      | [(rb, fs)] =>
        rb.data == (FvdepCore.Json.print (req "fp").toJson).data &&
          fs.map (·.1) == ["Fvdep", "Fvdep.X", "FvdepPreview"] &&
          fs.map (fun x => x.2.data) == [files[0]!.2.data, files[1]!.2.data, files[2]!.2.data]
      | _ => false)),
    ("admit B3: a profile refusal = REFUSED library at its location + cause, no build", fun _ =>
      let refused : FvdepCore.Profile.Refusal := ⟨"Fvdep.X", 3, 4, "atom", ["termKind", "!"]⟩
      let e0 : Admit.Eff → Admit.Response := early
      run
            (fun a =>
              if a matches .barrier .. then .barrier (.ok (record "fp" (.refused refused)))
              else e0 a) ==
          (["dest", "tools", "capture", "barrier", "out"],
            "REFUSED library: Fvdep.X 3:4 atom termKind !\n", "", some 1) &&
        let g := sha (FvdepCore.Json.print (req "gp").toJson)
        let e := sha (FvdepCore.Json.print (req "fp").toJson)
        (run
              (fun a =>
                if a matches .barrier .. then .barrier (.ok (record "gp" .accepted))
                else e0 a)).2.2 ==
          (s!"infra io: profile, the result record names request {g}, expected {e}\n", some 2)),
    ("admit B4: a candidate's build failure = REFUSED library; an absent registry constant = " ++
        "C2's " ++
        "form refusal before e1a",
      fun _ =>
      run early ==
          (["dest", "tools", "capture", "barrier", "fill", "out"],
            "REFUSED library: Fvdep.X failed to build: Fvdep/X.lean:1:4: oops\n", "", some 1) &&
        run (early (.fill (.ok (.ok "view1" []))) (.roots (.ok (some (some 4))))) ==
          (["dest", "tools", "capture", "barrier", "fill", "roots", "out"],
            "REFUSED library: the registry uses a form fvdep cannot read: Fvdep.Registry.modules\n",
            "", some 1) &&
        let r := run (early (.fill (.ok (.ok "view1" []))))
        r.1 == ["dest", "tools", "capture", "barrier", "fill", "roots", "export", "err"] &&
          r.2.1 == "" &&
          r.2.2.2 == some 2 &&
          r.2.2.1.startsWith "infra io: the registry export is unreadable: line 1: "),
    ("admit B4: the candidate roots keep the entry naming them; a non-plain name or the argv " ++
        "bound " ++
        "refuses that entry",
      fun _ =>
      let r : RawLists := ⟨[], [], none, [], []⟩
      candidateRoots r == [] &&
        firstBadName 0 [("a@1.0.0", `S.f), ("b@1.0.0", .num `S 3)] == some ("b@1.0.0", .num `S 3) &&
        firstBadName 0 [("a@1.0.0", `S.f), ("b@1.0.0", `T.g)] == none &&
        firstBadName 1048573 [("a@1.0.0", `S.f)] == some ("a@1.0.0", `S.f) &&
        firstBadName 1048572 [("a@1.0.0", `S.f)] == none &&
        FvdepCore.Package.Grammar.isPlainName (.str .anonymous "a.b") == false &&
        FvdepCore.Package.Grammar.isPlainName `«end».x),
    ("admit B5: the countdown counts every node of a tree (a shared subterm at each use)", fun _ =>
      let rec dbl : Nat → Expr
        | 0 => .const `c []
        | n + 1 =>
          let e := dbl n;
          .app e e
      withinTree 10 (.app (.const `f []) (.lam `x (.sort .zero) (.bvar 0) .default)) == some 5 &&
        withinTree 4 (.app (.const `f []) (.lam `x (.sort .zero) (.bvar 0) .default)) == none &&
        withinTree 1000000 (dbl 40) == none &&
        withinTree (2 ^ 11) (dbl 10) == some 1),
    ("admit B6: zero statements = REFUSED before any proof build; no entry = exit 0 + its line",
      fun _ =>
      runE [ent "a" []] (fun _ => .compile (.error ⟨.io, "x"⟩)) ==
          (["out", "err"], "REFUSED a@1.0.0: no statement to prove\n", scope, some 1) &&
        runE [] (fun _ => .compile (.error ⟨.io, "x"⟩)) ==
          (["err"], "", "no entry to admit\n", some 0)),
    ("admit B6: one build for every stating entry; an absent, failed or skipped registry module " ++
        "refuses its entry alone",
      fun _ =>
      let es := [ent "a" [], ent "b" [`S.p], ent "c" [`S.p], ent "d" [`S.p]]
      runE es
          (fun _ =>
            compiled
              [(regMod "c", .failed "FvdepProofs/C.lean:2: bad"),
                (regMod "d", .skipped "x:1: y")]) ==
        (["compile", "out", "err"],
          "REFUSED a@1.0.0: no statement to prove\nREFUSED b@1.0.0: no proof registry\n" ++
            "REFUSED c@1.0.0: proof build failed (FvdepProofs/C.lean:2: bad)\n" ++
            "REFUSED d@1.0.0: proof build failed (x:1: y)\n",
          scope, some 1)),
    ("admit B6: the registry's roots check + P_E's export failures; an entry's infrastructure " ++
        "ends " ++
        "the loop (its block + stderr's last line)",
      fun _ =>
      let es := [ent "a" [`S.p], ent "b" [`S.p], ent "c" [`S.p]]
      runE es
          (fun
            | .compile .. => compiled [(regMod "a", .ok), (regMod "b", .ok), (regMod "c", .ok)]
            | .roots _ _ rs =>
              if rs == ["FvdepProofs.Registry.a.V1_0_0.proofs"] then .roots (.ok (some none))
              else .roots (.ok none)
            | .leanexport _ is _ =>
              if is == [regMod "b"] then .leanexport (.ok (.error "exit 1"))
              else .leanexport (.error ⟨.io, "signal 9"⟩)
            | _ => .tools (.error ⟨.io, "unexpected"⟩)) ==
        (["compile", "roots", "roots", "export", "roots", "export", "out", "err"],
          "REFUSED a@1.0.0: no proof registry\n" ++
            "REFUSED b@1.0.0: the export of its proofs failed: exit 1\n" ++
            "infra io: c@1.0.0: signal 9\n",
          scope ++ "infra io: c@1.0.0: signal 9\n", some 2)),
    ("admit B6: the proof build's infrastructure = a global stop (no entry line)", fun _ =>
      runE [ent "a" [`S.p]] (fun _ => .compile (.error ⟨.sandboxSetup, "bwrap: setup"⟩)) ==
        (["compile", "err"], "", "infra sandbox_setup: bwrap: setup\n", some 2)),
    ("admit B6 (2): the map's checks in statement order; a compat theorem without a compat = " ++
        "C5's " ++
        "warning",
      fun _ =>
      let lit := Statuses.proofsLit [(`S.p, `T.p), (`S.q, `T.q), (`S.q, `T.q2)] (some `T.c)
      isOk (mapped lit [.prop `S.p]) [`T.p] &&
        isOk (mapped lit [.prop `S.p, .compat "x@1.0.0" `O.f]) [`T.p, `T.c] &&
        isErr (mapped lit [.prop `S.r]) (.unmapped `S.r) &&
        isErr (mapped lit [.prop `S.p, .prop `S.q]) (.twice `S.q) &&
        isErr (mapped (Statuses.proofsLit [(`S.p, `T.p)]) [.compat "x@1.0.0" `O.f]) .noCompat &&
        isErr (mapped (.const `Nat.zero []) [.prop `S.p]) .unreadable &&
        (mapping 3 (pfacts lit) `P.proofs [.prop `S.p]).toOption.isNone &&
        ignoredCompat "a@1.0.0" [.prop `S.p] ⟨[], some `T.c⟩ ==
          some "Warning: a@1.0.0: the compat theorem T.c is ignored: no compat is declared." &&
        ignoredCompat "a@1.0.0" [.compat "x@1.0.0" `O.f] ⟨[], some `T.c⟩ == none),
    ("admit B6 (2) + (4): one theorem mapped by two obligations = the later one's " ++
        "`mapped twice`",
      fun _ =>
      let shared := Statuses.proofsLit [(`S.p, `T.t), (`S.q, `T.t)] none
      isErr (mapped shared [.prop `S.p, .prop `S.q]) (.twice `S.q) &&
        isOk (mapped shared [.prop `S.p]) [`T.t]),
    ("admit U10 B2 (ii): a preview's map — an unmapped claim allowed, two pairs or a shared " ++
        "theorem = mapped twice, a pair naming no claim ignored",
      fun _ =>
      let lit := Statuses.proofsLit [(`S.p, `T.p), (`S.q, `T.q), (`S.q, `T.q2), (`X.x, `X.x)] none
      let pm (v : Expr) (cs : List Name) :=
        (previewMapping 1000000 (pfacts v) `P.proofs cs).map (·.2)
      (match pm lit [`S.p, `S.r] with
        | .ok ts => ts == [some `T.p, none]
        | .error _ => false) &&
        (match pm lit [`S.r] with
        | .ok ts => ts == [none]
        | .error _ => false) &&
        (match pm lit [`S.p, `S.q] with
        | .error m => m == .twice `S.q
        | .ok _ => false) &&
        (match pm (Statuses.proofsLit [(`S.p, `T.t), (`S.q, `T.t)] none) [`S.p, `S.q] with
        | .error m => m == .twice `S.q
        | .ok _ => false) &&
        (match pm (.const `Nat.zero []) [`S.p] with
        | .error m => m == .unreadable
        | .ok _ => false) &&
        (previewMapping 3 (pfacts lit) `P.proofs [`S.p]).toOption.isNone),
    ("admit U10 B2: each claim's result — unmapped `has no proof`, ADMITTED = proven, REFUSED = " ++
        "its reason, the first infrastructure (statement order) ends it; S's + G's recorded " ++
        "cause, A's verdict reason",
      fun _ =>
      let f : Option ChallengeKey × Pre → Admit.Outcome := fun x =>
        if x.2.kernels then .admitted "s"
        else if x.2.used == 1 then .infra "s" ⟨.io, "x"⟩ [] else .refused "s" "bad" []
      let pr (k : Bool) (w : Nat) : Option (Option ChallengeKey × Pre) :=
        some (none, ⟨[], [], k, w⟩)
      (match claimResults f [(`A, none), (`B, pr true 0), (`C, pr false 0)] with
        | .ok rs => rs == [(`A, some "has no proof"), (`B, none), (`C, some "bad")]
        | .error _ => false) &&
        (match claimResults f [(`A, pr false 0), (`B, pr false 1), (`C, pr false 1)] with
        | .error o => o == .infra "s" ⟨.io, "x"⟩ []
        | .ok _ => false) &&
        stageReason ⟨[.statement "d1" "d2" false], ["cause S"], false, 0⟩
            (.refused "s" "the proof does not prove the required statement" ["cause S"]) ==
          .refused "s" "cause S" ["cause S"] &&
        stageReason ⟨[.statement "d1" "d2" true, .graph "d1" "d2" false], ["cause G"], false, 0⟩
            (.refused "s" "the implementation changed between phases" ["cause G"]) ==
          .refused "s" "cause G" ["cause G"] &&
        stageReason
            ⟨[.statement "d1" "d2" true, .graph "d1" "d2" true, .axioms "d2" ["sorryAx"]],
              ["sorryAx"], false, 0⟩
            (.refused "s" "the proof depends on axiom sorryAx" ["sorryAx"]) ==
          .refused "s" "the proof depends on axiom sorryAx" ["sorryAx"] &&
        stageReason ⟨[], [], false, 0⟩ (.refused "s" "r" []) == .refused "s" "r" []),
    ("admit U10 B1 + B2: the carrier, a profile operation's roots, the publish warnings (the " ++
        "current preview alone, every claim of the operation proven), Σ's profile files",
      fun _ =>
      let a := prof "1.0.0" [pop "first" `C.a, pop "second" `C.b [`C.w]]
      let b := prof "2.0.0" [pop "third" `C.c]
      let c := carrier sha true a
      let o : Observed := ⟨⟨[], [], [], [], [], [], none⟩, [], [], []⟩
      let ms : List (String × String × ByteArray) :=
        [("Fvdep/Profile/V1_0_0.lean", "Fvdep.Profile.V1_0_0", "abc".toUTF8),
          ("Fvdep/Registry/Base64/Encode/V1_0_0.lean", "Fvdep.Registry.Base64.Encode.V1_0_0",
            .empty),
          ("Fvdep/Registry/Profiles/Npm/X/V1_0_0.lean", "Fvdep.Registry.Profiles.Npm.X.V1_0_0",
            .empty),
          ("FvdepPreview/Registry/Profiles/Npm/X/V1_0_0.lean",
            "FvdepPreview.Registry.Profiles.Npm.X.V1_0_0", .empty)]
      c.id == "profile.p" ++ sha "preview:npm:x@1@1.0.0".toUTF8 && c.version == "1.0.0" &&
        c.obligations == [`C.a, `C.b, `C.w] &&
        c.compat == none &&
        (FvdepCore.Ids.ModuleId.parse c.id).isSome &&
        (carrier sha false a).id != c.id &&
        opRoots ⟨[ent "trial.step" []], [], [], [], []⟩ (pop "first" `C.a [`C.w]) ==
          [`M.m, `M.d, `M.i, `M.o, `M.s, `C.a, `M.g, `M.b, `M.w, `C.w, `S.f] &&
        opRoots ⟨[], [], [], [], []⟩ (pop "first" `C.a) == [`M.m, `M.d, `M.i, `M.o, `M.s, `C.a] &&
        publishWarnings ⟨[], [], [a, b], [], []⟩ "npm:x@1@2.0.0" b [`C.c] ==
          ["Warning: npm:x@1@2.0.0: every claim of third is proven; publish it."] &&
        publishWarnings ⟨[], [], [a, b], [], []⟩ "npm:x@1@1.0.0" a [`C.a, `C.b, `C.w] == [] &&
        publishWarnings ⟨[], [], [a], [], []⟩ "npm:x@1@1.0.0" a [`C.a, `C.b] ==
          ["Warning: npm:x@1@1.0.0: every claim of first is proven; publish it."] &&
        (withFiles ms o).facts.profileFiles ==
          ["Fvdep/Registry/Profiles/Npm/X/V1_0_0.lean",
            "FvdepPreview/Registry/Profiles/Npm/X/V1_0_0.lean"] &&
        (withFiles ms o).facts.algebraFile.map (·.data) == some "abc".toUTF8.data &&
        (withFiles [] o).facts.algebraFile.map (·.size) == some 0 &&
        capText 1048577 == "the index would pass 1 MiB (1048577 bytes)"),
    ("admit U10 B1 + B2: targets in order (operations, published, previews); an emptied preview " ++
        "= its line with no registry read; no stating target = no proof build",
      fun _ =>
      runL ⟨[ent "a" []], [], [prof "2.0.0" []], [], []⟩ (fun _ => .tools (.error ⟨.io, "x"⟩)) ==
          (["out", "err"],
            "REFUSED a@1.0.0: no statement to prove
PREVIEW npm:x@1@2.0.0: no operations
",
            scope, some 1) &&
        runL
            ⟨[ent "a" [`S.p]], [prof "1.1.0" [pop "first" `C.a] false],
              [prof "2.0.0" [pop "second" `C.b]], [], []⟩
            (fun
              | .compile .. =>
                compiled
                  [(regMod "a", .ok),
                    ("FvdepProofs.Preview.Registry.Profiles.Npm.X.V2_0_0", .failed "F.lean:1: bad")]
              | .roots .. => .roots (.ok (some none))
              | _ => .tools (.error ⟨.io, "unexpected"⟩)) ==
          (["compile", "roots", "out", "err"],
            "REFUSED a@1.0.0: no proof registry
REFUSED npm:x@1@1.1.0: no proof registry
" ++
              "REFUSED npm:x@1@2.0.0: proof build failed (F.lean:1: bad)
",
            scope, some 1)),
    ("admit U10 B2 (iv): a mapped claim failed — a failed claim's S cause, an unmapped one's " ++
        "`has no proof`, a passing one `not judged`; an infrastructure keeps the failed claims' " ++
        "lines after its own (U2: a finding is never hidden)",
      fun _ =>
      match FvdepCore.Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
      | none => false
      | some lib =>
        let kb : KeyBase :=
          { specClosure := "s"
            implSources := "i"
            proofSources := "p"
            library := lib
            profile := verification.evidence }
        let e := ent "base64.encode" [`S.p]
        match keyOf sha kb e `T.p (templateOf e.spec `T.p (.prop `S.p)) with
        | none => false
        | some key =>
          let neg : Pre := ⟨[.statement "d1" "d2" false], ["cause S"], false, 0⟩
          let bad : Pre := ⟨[.infra .io "trusted fault"], [], false, 0⟩
          let pass : Pre :=
            ⟨[.statement "d1" "d2" true, .graph "d1" "d2" true, .axioms "d2" []], [], true, 0⟩
          let ps1 : List (Name × Option (Option ChallengeKey × Pre)) :=
            [(`C.a, some (some key, neg)), (`C.b, none), (`C.c, some (some key, pass))]
          let ps2 : List (Name × Option (Option ChallengeKey × Pre)) :=
            [(`C.a, some (some key, neg)), (`C.b, some (some key, bad)),
              (`C.c, some (some key, pass))]
          let j : Job :=
            ⟨sha, {}, verification, ctx [], ⟨"view2", []⟩, carrier sha true (prof "1.0.0" []), "s",
              "R", `R.proofs, "sc"⟩
          let out (x : Except Admit.Outcome (List (Name × Option String))) :
            Option (Admit.Outcome × List String) :=
            match previewOut j (prof "1.0.0" []) ["w"] x with
            | .pure v => some v
            | _ => none
          (match failedResults "s" "d1" "d2" `C.a ps1 with
            | .ok rs =>
              rs ==
                [(`C.a, some "cause S"), (`C.b, some "has no proof"),
                  (`C.c, some "not judged: C.a failed")]
            | .error _ => false) &&
            (match out (failedResults "s" "d1" "d2" `C.a ps2) with
            | some (.infra "s" _ ds, ["w"]) => ds == ["C.a: cause S"]
            | _ => false) &&
            out (.ok [(`C.a, some "bad")]) == some (.preview "s" 1 [("C.a", "bad")], ["w"]) &&
            (withNegs ["n"]
                (.error (.infra "s" ⟨.io, "x"⟩ ["d"]) : Except Admit.Outcome Unit) matches
              .error (.infra "s" ⟨.io, "x"⟩ ["d", "n"])) &&
            (withNegs ["n"] (.error (.refused "s" "r" []) : Except Admit.Outcome Unit) matches
              .error (.refused "s" "r" []))),
    ("admit U10 B2 + B8: a preview's lines; a preview never exits 1; the infrastructure " ++
        "precedence holds",
      fun _ =>
      render "dg" "v1"
            [(.preview "p@1" 2 [("M.c", "has no proof")], ["w"]), (.previewEmpty "q@1", []),
              (.preview "r@1" 1 [], [])] ==
          (["PREVIEW p@1: 1 of 2 claims unproven", "  detail: M.c: has no proof",
              "PREVIEW q@1: no operations", "PREVIEW r@1: every claim proven"],
            ["w", scopeLine "dg" "v1"], 0) &&
        (render "dg" "v1" [(.preview "p@1" 1 [], []), (.refused "b@1" "r" [], [])]).2.2 == 1 &&
        (render "dg" "v1" [(.preview "p@1" 1 [], []), (.infra "c@1" ⟨.io, "x"⟩ [], [])]).2.2 == 2),
    ("admit B5: the declaration countdown = every type + the definitions' values (a theorem's " ++
        "or an opaque's body is never walked)",
      fun _ =>
      let decl (k : Registry.DeclKind) (v : Expr) (ty : Expr := .sort .zero) : Registry.Decl :=
        { name := `Fvdep.t
          module := `Fvdep.M
          kind := k
          value := some v
          type := ty
          levelParams := []
          safety := .safe
          implementedBy := false
          isExtern := false
          isNoncomputable := false }
      let facts (d : Registry.Decl) : Facts :=
        { decls := [d]
          modules := []
          entryFiles := []
          abiType := []
          specDefeq := [] }
      let body : Expr := .app (.const `f []) (.const `g [])
      largeDecl 1 (facts (decl .thm body)) == none &&
        largeDecl 1 (facts (decl .opaque body)) == none &&
        largeDecl 1 (facts (decl .defn body)) == some `Fvdep.t &&
        largeDecl 1 (facts (decl .thm (.sort .zero) body)) == some `Fvdep.t),
    ("admit B7: the synthetic key's honest observations attribute + pass (E6's order)", fun _ =>
      match FvdepCore.Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
      | none => false
      | some lib =>
        let kb : KeyBase :=
          { specClosure := "s"
            implSources := "i"
            proofSources := "p"
            library := lib
            profile := verification.evidence }
        let e := ent "base64.encode" [`S.p]
        match keyOf sha kb e `T.p (templateOf e.spec `T.p (.prop `S.p)) with
        | none => false
        | some key =>
          let pre : Pre :=
            ⟨[.statement "d1" "d2" true, .graph "d1" "d2" true, .axioms "d2" []], [], true, 0⟩
          let ks : List (Kernel × KResult) :=
            [(.lean, .status .accept), (.conLeche, .status .accept), (.nanoda, .status .accept)]
          statementObs "d1" "d2" pre ks == passing "d1" "d2" [] &&
            result key ((statementObs "d1" "d2" pre ks).map (⟨key, ·⟩)) == .verdict .proven [] &&
            judged "s" "d1" "d2" [(some key, pre)] ks [] == .admitted "s" &&
            judged "s" "d1" "d2" [(some key, pre)]
                [(.lean, .status .reject), (.conLeche, .status .accept), (.nanoda, .status .accept)]
                ["lean: no"] ==
              .refused "s" "kernel lean rejected the proof" ["lean: no"] &&
            judged "s" "d1" "d2" [(none, pre)] ks [] ==
              .infra "s" ⟨.internal, "a statement's challenge key is outside its grammar"⟩ []),
    ("admit B8: the results' lines + exit precedence (2 > 1 > 0) + the scope line", fun _ =>
      render "dg" "v1" [(.admitted "a@1", []), (.admitted "b@1", ["w"])] ==
          (["ADMITTED a@1", "ADMITTED b@1"], ["w", scopeLine "dg" "v1"], 0) &&
        render "dg" "v1" [(.admitted "a@1", []), (.refused "b@1" "r" ["d"], [])] ==
          (["ADMITTED a@1", "REFUSED b@1: r", "  detail: d"], [scopeLine "dg" "v1"], 1) &&
        render "dg" "v1" [(.refused "b@1" "r" [], []), (.infra "c@1" ⟨.io, "x"⟩ ["n"], [])] ==
          (["REFUSED b@1: r", "infra io: c@1: x", "  detail: n"],
            [scopeLine "dg" "v1", "infra io: c@1: x"], 2))]

end AdmitT

/-! Admission's step runner guards stage `admit` cannot reach through a library (contract U7 Part
B; residues `cache-fs` + `sandbox-spawn`). -/

namespace AdmitIO

def ioCases : List (String × IO Bool) :=
  [("admit B6: an already-expired phase window starts no step (U5 P1: the phase deadline's own " ++
        "infrastructure, nothing staged)",
      do
      let dir ← IO.FS.createTempDir
      try
        let run := dir / "run"
        IO.FS.createDirAll run
        let e : FvdepIO.Cache.Env :=
          { root := dir / "cache"
            bwrap := "bwrap"
            sysroot := dir
            helper := dir
            recipe := FvdepCore.Build.library "r" "f"
            limits := {}
            step := {}
            trace := none
            run
            handles := ← IO.mkRef #[]
            counter := ← IO.mkRef 0 }
        let o ←
          FvdepIO.Admit.step {} e run (dir / "view").toString (.compile "M") [] ["true"] [] [] {}
              (fun _ => pure ()) "" (some 0)
        let staged ← (run / "step-0").pathExists
        let expired :=
          match o with
          | .infra c => c.code == .io && c.detail == "the phase deadline was exceeded"
          | _ => false
        return expired && !staged
      finally
        IO.FS.removeDirAll dir)]

end AdmitIO

namespace LibraryT

open FvdepCore.Library FvdepCore.Project

/-- `n` pseudo-random tokens over `alphabet`, each 1–8 characters (an LCG over `seed`). -/
def tokens (seed : UInt64) (n : Nat) (alphabet : List Char) : List String :=
  Id.run do
    let mut s := seed
    let mut out := #[]
    for _ in [0:n] do
      s := s * 6364136223846793005 + 1442695040888963407
      let len := (s >>> 33).toNat % 8 + 1
      let mut t := ""
      for _ in [0:len] do
        s := s * 6364136223846793005 + 1442695040888963407
        t := t.push (alphabet.getD ((s >>> 33).toNat % alphabet.length) 'x')
      out := out.push t
    return out.toList

def oidA : String := "8a86ca5622e1112a7e5df7e2d2e6dd63516d5640"

def oidB : String := "9e5aa9c65f9cbe28045f10463d324ee242412242"

/-- One `ls-tree -z -l` record as git 2.53 prints it (`%06o %s %s %7s\t%s\0`). -/
def rec (mode kind oid size path : String) : String :=
  mode ++ " " ++ kind ++ " " ++ oid ++ " " ++
    String.ofList (List.replicate (7 - size.length) ' ') ++
    size ++
    "\t" ++
    path ++
    "\x00"

def blob (path : String) (n : Nat := 3) : String := rec "100644" "blob" oidA (toString n) path

def dir (path : String) : String := rec "040000" "tree" oidB "-" path

/-- A minimal library listing: its required files + one module under `Fvdep`. -/
def library : List String :=
  [blob "Fvdep.lean", dir "Fvdep", blob "Fvdep/Registry.lean", blob "index.json",
    blob "lakefile.lean", blob "lean-toolchain"]

def tree (rs : List String) : Option (List TreeEntry) := parseTree (String.join rs).toUTF8

def plan (rs : List String) : Option (Except String (List Blob)) := (tree rs).map (planTree {})

def refused (r : Option (Except String (List Blob))) (needle : String) : Bool :=
  match r with
  | some (.error why) => (why.splitOn needle).length > 1
  | _ => false

def head : Head := ⟨oidA, "2026-11-20T08:00:00Z", String.ofList (List.replicate 64 'a')⟩

def cases (seed : UInt64) : List (String × (Unit → Bool)) :=
  [("library: the source — FVDEP_LIBRARY_URL unset or empty = the default", fun _ =>
      sourceOf none == defaultSource && sourceOf (some "") == defaultSource &&
        sourceOf (some "/srv/lib") == "/srv/lib"),
    ("library: git's URL rule + anchoring (a URL as written, a local path made absolute)", fun _ =>
      isUrl "https://h/p" && isUrl "file:///srv/lib" && isUrl "git@h:p" && !isUrl "/srv/lib" &&
        !isUrl "rel/lib" &&
        !isUrl "./a:b" &&
        anchor "/w" "rel" == "/w/rel" &&
        anchor "/" "rel" == "/rel" &&
        anchor "/w" "/abs" == "/abs" &&
        anchor "/w" "https://h/p" == "https://h/p" &&
        anchor "/w" "h:p" == "h:p"),
    ("library: redaction — userinfo → ***, a local path unchanged", fun _ =>
      redact ("https://u:" ++ "pw@h/p") == "https://***@h/p" &&
        redact "https://h/p" == "https://h/p" &&
        redact "ssh://u@h:22/p" == "ssh://***@h:22/p" &&
        redact "u@h:p" == "***@h:p" &&
        redact "/srv/a@b" == "/srv/a@b" &&
        redact ("https://u:" ++ "p@x@h/p") == "https://***@h/p" &&
        redact "https://h/a@b" == "https://h/a@b"),
    (s!"library: redaction — 150 generated credentials never reach the text", fun _ =>
      let alpha := "abcXYZ019-_.~!$&'()*+,;=%".toList
      (tokens seed 150 alpha).zip (tokens (seed + 1) 150 alpha) |>.all fun (u, pw) =>
        let r := redact ("https://" ++ u ++ ":" ++ pw ++ "secret" ++ "@host/path")
        r == "https://***@host/path" && (r.splitOn "secret").length == 1),
    ("library: head.json round trip; a changed byte, other spacing or schema = damaged", fun _ =>
      let b := headText head
      headOf b == some head && headOf ((b.toList.set 2 32).toByteArray) == none &&
        headOf (("{ " ++ String.fromUTF8! (b.extract 1 b.size)).toUTF8) == none &&
        headOf ((String.fromUTF8! b).replace "\"schema\":1" "\"schema\":2").toUTF8 == none &&
        headOf (headText { head with commit := oidA.toUpper }) == none &&
        headOf (headText { head with fetched := "2026-13-01T00:00:00Z" }) == none &&
        headOf (headText { head with source := String.ofList (List.replicate 63 'a') }) == none),
    ("library: ls-tree records read exactly (sizes, -, paths with TAB + LF)", fun _ =>
      match tree [blob "a\tb\nc" 103, dir "Fvdep"] with
      | some [x, y] =>
        x.kind == .blob && x.size == some 103 && x.path == "a\tb\nc" && y.kind == .tree &&
          y.size == none &&
          y.path == "Fvdep"
      | _ => false),
    ("library: ls-tree refusals — unterminated, padding, uppercase hex, a tree's size", fun _ =>
      (parseTree ((blob "a").toUTF8.extract 0 ((blob "a").utf8ByteSize - 1))).isNone &&
        (tree [(blob "a").replace "      3" "     3"]).isNone &&
        (tree [rec "100644" "blob" oidA.toUpper "3" "a"]).isNone &&
        (tree [rec "040000" "tree" oidB "5" "Fvdep"]).isNone &&
        tree [] == some []),
    ("library: the tree policy plans a library's blobs in listing order", fun _ =>
      match plan library with
      | some (.ok bs) =>
        bs.map (·.path) ==
          ["Fvdep.lean", "Fvdep/Registry.lean", "index.json", "lakefile.lean", "lean-toolchain"]
      | _ => false),
    ("library: the tree policy refuses a link, a submodule, a dot path, a misplaced root", fun _ =>
      refused (plan (library ++ [rec "120000" "blob" oidA "4" "Fvdep/l"])) "a link" &&
        refused (plan (library ++ [rec "160000" "commit" oidA "-" "Fvdep/s"])) "a submodule" &&
        refused (plan (library ++ [blob "Fvdep/.hidden"])) "unsafe path" &&
        refused (plan (library ++ [dir "index.json"])) "unexpected entry" &&
        refused (plan (library ++ [blob "README.md"])) "unexpected entry" &&
        refused (plan (library ++ [rec "100600" "blob" oidA "1" "Fvdep/m"])) "mode 100600"),
    ("library: the tree policy — a missing required file, the per-file cap", fun _ =>
      refused (plan (library.filter (· != blob "Fvdep/Registry.lean"))) "no fvdep library" &&
        refused (plan (library ++ [blob "Fvdep/big.lean" 1048577])) "size limits" &&
        refused ((tree library).map (planTree { entries := 3 })) "limit of 3 tree entries" &&
        refused ((tree library).map (planTree { depth := 1 })) "deeper than 1 components" &&
        refused ((tree library).map (planTree { pathBytes := 12 })) "over 12 bytes" &&
        refused ((tree library).map (planTree { pathTotal := 20 })) "limit of 20 path bytes"),
    ("library: batch replies read in plan order; a missing object or extra byte refuses", fun _ =>
      let x : Blob := ⟨"a", oidA.toUTF8.toList, 2⟩
      let y : Blob := ⟨"b", oidB.toUTF8.toList, 0⟩
      let reply := s!"{oidA} blob 2\x00hi\x00{oidB} blob 0\x00\x00"
      parseBatch [x, y] reply.toUTF8 == some ["hi".toUTF8, ByteArray.empty] &&
        (parseBatch [x, y] (reply ++ "x").toUTF8).isNone &&
        (parseBatch [x] s!"{oidA} missing\x00".toUTF8).isNone),
    ("library: toolchain — equal after trimming, else the interface §1 refusal", fun _ =>
      toolchainRefusal oidA "leanprover/lean4:v4.35.0\n" "leanprover/lean4:v4.35.0" == none &&
        match toolchainRefusal oidA "leanprover/lean4:v4.36.0" "leanprover/lean4:v4.35.0" with
        | some m => m.startsWith s!"Library commit {oidA} uses Lean leanprover/lean4:v4.36.0;"
        | none => false),
    ("library: selection — pin never falls back; the head falls back on transport alone", fun _ =>
      start (some oidA) true == .serve oidA && start (some oidA) false == .fetchPin oidA &&
        start none true == .fetchHead &&
        afterPin oidA (.transport "down") == .refuse (.failed "down") &&
        afterHead (.valid head) (.transport "down") ==
          .serve oidA (some "Fetch failed: down. Last successful fetch: 2026-11-20T08:00:00Z.") &&
        afterHead .absent (.transport "down") == .refuse (.never "down") &&
        afterHead (.damaged "d") (.transport "down") == .refuse (.store "d") &&
        afterHead (.valid head) (.received "fsck") == .refuse (.failed "fsck") &&
        afterHead (.valid head) (.ok oidB) == .serve oidB none),
    ("library: a refusal's line (L6's text) + its stop's code (U8 Q5: Fetch failed = " ++
        "fetch_failed, a store fault = io)",
      fun _ =>
      (FvdepCore.Library.Refusal.failed "down").line == "Fetch failed: down." &&
        (FvdepCore.Library.Refusal.never "down").line ==
          "Fetch failed: down. Last successful fetch: never." &&
        (FvdepCore.Library.Refusal.store "d").line == "infra io: d" &&
        FvdepCore.Workflow.snapStop (.failed "down") ==
          ⟨.fetchFailed, "Fetch failed: down.", "Fetch failed: down."⟩ &&
        FvdepCore.Workflow.snapStop (.never "down") ==
          ⟨.fetchFailed, "Fetch failed: down. Last successful fetch: never.",
            "Fetch failed: down. Last successful fetch: never."⟩ &&
        FvdepCore.Workflow.snapStop (.store "d") == ⟨.io, "d", "infra io: d"⟩),
    ("project: --project decides alone; the nearest manifest decides; links never followed",
      fun _ =>
      selectProject (.explicit "/p" .file) == .project "/p" &&
        selectProject (.explicit "/p" .link) == .refuse (.irregular "/p" .link) &&
        selectProject (.explicit "/p" .absent) == .refuse (.notFound "/p") &&
        selectProject (.ancestors [("/a/b", .absent), ("/a", .file), ("/", .file)]) ==
          .project "/a" &&
        selectProject (.ancestors [("/a/b", .absent), ("/a", .special), ("/", .file)]) ==
          .refuse (.irregular "/a" .special) &&
        selectProject (.ancestors [("/a", .absent)]) == .none &&
        FvdepCore.Oracle.Command.refusedLine (.irregular "/p" .link) ==
          "infra io: /p/fvdep.toml is a link (never followed)" &&
        FvdepCore.Oracle.Command.refusedLine (.irregular "/a" .special) ==
          "infra io: /a/fvdep.toml is not a regular file (special file)" &&
        FvdepCore.Oracle.Command.refusedLine (.notFound "/p") == "No fvdep.toml found in /p."),
    ("project: an lstat fault stops the search + names its candidate (U8 Q1)", fun _ =>
      selectProject (.explicit "/p" (.fault "EACCES")) == .refuse (.fault "/p" "EACCES") &&
        selectProject (.ancestors [("/a/b", .absent), ("/a", .fault "EIO"), ("/", .file)]) ==
          .refuse (.fault "/a" "EIO") &&
        FvdepCore.Oracle.Command.refusedLine (.fault "/a" "EIO") ==
          "infra io: /a/fvdep.toml could not be examined: EIO"),
    ("project: Q2's decision — ENOENT absent, ELOOP a link, a regular file within its cap read",
      fun _ =>
      let isAbsent : FileStep → Bool
        | .done .absent => true
        | _ => false
      let isLink : FileStep → Bool
        | .done (.nonregular .link) => true
        | _ => false
      let isFifo : FileStep → Bool
        | .done (.nonregular .fifo) => true
        | _ => false
      let isSocket : FileStep → Bool
        | .done (.nonregular .socket) => true
        | _ => false
      let isLarge : FileStep → Bool
        | .done .tooLarge => true
        | _ => false
      let isRead : FileStep → Bool
        | .read => true
        | _ => false
      let isFault : FileStep → Bool
        | .fault 13 => true
        | _ => false
      isAbsent (fileDecide 10 (.error 2)) && isLink (fileDecide 10 (.error 40)) &&
        isFault (fileDecide 10 (.error 13)) &&
        isSocket (fileDecide 10 (.error 6)) &&
        isSocket (fileDecide 10 (.file .socket 0)) &&
        isFifo (fileDecide 10 (.file .fifo 0)) &&
        isLarge (fileDecide 10 (.file .regular 11)) &&
        isRead (fileDecide 10 (.file .regular 10)) &&
        (match fileRead 2 "abc".toUTF8 with
        | .tooLarge => true
        | _ => false) &&
        match fileRead 3 "abc".toUTF8 with
        | .bytes b => b == "abc".toUTF8
        | _ => false)]

/-- Q2's observation kind (a test's view). -/
def obsKind : FileObs → String
  | .absent => "absent"
  | .bytes b => s!"bytes {b.size}"
  | .nonregular .link => "link"
  | .nonregular .fifo => "fifo"
  | .nonregular .directory => "directory"
  | .nonregular _ => "nonregular"
  | .tooLarge => "tooLarge"
  | .fault _ => "fault"

def foundKind : Found → String
  | .absent => "absent"
  | .file => "file"
  | .link => "link"
  | .special => "special"
  | .fault _ => "fault"

/-- The committed `git-tree` seed (byte 0 = the fuzz mode) = git 2.53.0's real `ls-tree -r -t -l -z
--full-tree` output of this repository's library paths. -/
def ioCases : List (String × IO Bool) :=
  [("project: Q2's reader over real files + P1's lstat (U8 Q1 + Q2): bytes, absent, a link, " ++
        "a FIFO (never blocks), a directory, over the cap; ENOTDIR = absent, EACCES = a fault",
      do
      let d ← IO.FS.createTempDir
      tryFinally
          (do
            IO.FS.writeFile (d / "f") "abc"
            IO.FS.createDirAll (d / "sub")
            let sh (args : Array String) : IO Unit :=
              discard <| IO.Process.output { cmd := args[0]!, args := args.extract 1 args.size }
            sh #["ln", "-s", "f", (d / "l").toString]
            sh #["mkfifo", (d / "p").toString]
            sh #["mkdir", "-m", "600", (d / "locked").toString]
            let kinds ←
              ["f", "nope", "l", "p", "sub"].mapM fun n => do
                  return obsKind (← FvdepIO.Project.file d.toString n 3)
            let over := obsKind (← FvdepIO.Project.file d.toString "f" 2)
            let f1 := foundKind (← FvdepIO.Project.found d)
            IO.FS.writeFile (d / "fvdep.toml") "schema = 1\n"
            let f2 := foundKind (← FvdepIO.Project.found d)
            let f3 := foundKind (← FvdepIO.Project.found (d / "f"))
            let f4 := foundKind (← FvdepIO.Project.found (d / "locked"))
            sh #["chmod", "700", (d / "locked").toString]
            return kinds == ["bytes 3", "absent", "link", "fifo", "directory"] &&
                over == "tooLarge" &&
                [f1, f2, f3, f4] == ["absent", "file", "absent", "fault"])
          (IO.FS.removeDirAll d)),
    ("library: git 2.53.0's real listing of the library reads + plans (82 entries, 40 blobs)", do
      let b ← IO.FS.readBinFile "../tests/fuzz/git-tree/library-listing"
      match parseTree (b.extract 1 b.size) with
      | some es =>
        match planTree {} es with
        | .ok bs =>
          return es.length == 82 && bs.length == 40
        | .error _ =>
          return false
      | none =>
        return false)]

end LibraryT

/-! ## U5b W: the internal wire codec -/

namespace WireT

open FvdepCore.Protocol FvdepCore.Oracle.Wire Fvdep.Semver.Version.V1_0_0

/-- An LCG step: the next state + a draw below `m` (`m ≥ 1`). -/
def draw (s : UInt64) (m : Nat) : UInt64 × Nat :=
  let s := s * 6364136223846793005 + 1442695040888963407
  (s, (s >>> 33).toNat % m)

/-- `n` draws below `m`. -/
def draws (s : UInt64) (n m : Nat) : UInt64 × List Nat :=
  n.fold
    (fun _ _ (acc : UInt64 × List Nat) =>
      let (s', d) := draw acc.1 m
      (s', d :: acc.2))
    (s, [])

/-- Characters across UTF-8's 1–4 byte forms + the line's separators. -/
def chars : List Char := ['a', 'Z', '0', ' ', ':', '/', '.', '-', '\n', 'é', '中', '😀', '\x00']

def charsOf (s : UInt64) (n : Nat) : UInt64 × List Char :=
  let (s, ds) := draws s n chars.length
  (s, ds.map fun d => chars.getD d 'a')

/-- A generated value of type `t` (atypical shapes included: empty lists + identifiers, 0, a
negative int, large numbers). -/
def valOf (s : UInt64) : Ty → UInt64 × Val
  | .bytes =>
    let (s, n) := draw s 5
    let (s, ds) := draws s n 256
    (s, .bytes (ds.map (·.toUInt8)))
  | .text =>
    let (s, n) := draw s 5
    let (s, cs) := charsOf s n
    (s, .text cs)
  | .utf16 =>
    let (s, n) := draw s 4
    let (s, ds) := draws s n 65536
    (s, .utf16 (ds.map (·.toUInt16)))
  | .nat =>
    let (s, d) := draw s 4
    let (s, n) := draw s 1000000007
    (s, .nat (if d == 0 then 0 else n * 10 ^ (d * 7)))
  | .int =>
    let (s, d) := draw s 3
    let (s, n) := draw s 1000000007
    (s, .int (if d == 0 then 0 else if d == 1 then -(n : Int) - 1 else n))
  | .ordering =>
    let (s, d) := draw s 3
    (s, .ordering (if d == 0 then .lt else if d == 1 then .eq else .gt))
  | .version =>
    let (s, a) := draw s 100
    let (s, np) := draw s 3
    let (s, pre) :=
      np.fold
        (fun _ _ (acc : UInt64 × List Ident) =>
          let (s, k) := draw acc.1 2
          let (s, n) := draw s 30
          let (s, cs) := charsOf s (n % 3)
          (s, (if k == 0 then .num n else .alnum cs) :: acc.2))
        (s, [])
    let (s, nb) := draw s 3
    let (s, build) :=
      nb.fold
        (fun _ _ (acc : UInt64 × List (List Char)) =>
          let (s, cs) := charsOf acc.1 (acc.2.length % 3)
          (s, cs :: acc.2))
        (s, [])
    (s, .version ⟨a, a * 7, 0, pre, build⟩)

def tys : List Ty := [.bytes, .text, .utf16, .nat, .int, .ordering, .version]

/-- `n` generated argument lists (1–3 values of drawn types). -/
def argLists (seed : UInt64) (n : Nat) : List (List Val) :=
  (n.fold
      (fun _ _ (acc : UInt64 × List (List Val)) =>
        let (s, k) := draw acc.1 3
        let (s, xs) :=
          (k + 1).fold
            (fun _ _ (b : UInt64 × List Val) =>
              let (s, t) := draw b.1 tys.length
              let (s, v) := valOf s (tys.getD t .nat)
              (s, v :: b.2))
            (s, [])
        (s, xs :: acc.2))
      (seed, [])).2

def decodes (ts : List Ty) (s : String) (xs : List Val) : Bool :=
  match decodeArgs ts s with
  | some ys => ys == xs
  | none => false

def refused (t : Ty) (s : String) : Bool := (decodeArgs [t] s).isNone

def cases (seed : UInt64) : List (String × (Unit → Bool)) :=
  [("wire: 400 generated argument lists round-trip (encodeArgs → decodeArgs)", fun _ =>
      (argLists seed 400).all fun xs => decodes (xs.map Val.ty) (encodeArgs xs) xs),
    ("wire: tokens are canonical — lowercase hex, decimals without a leading zero, no -0", fun _ =>
      encodeArgs [.bytes [0xAB, 0], .nat 0, .int (-5), .int 0, .utf16 [0xD800]] ==
          "b:ab00 n:0 i:-5 i:0 u:d800" &&
        refused .bytes "b:AB" &&
        refused .bytes "b:abc" &&
        refused .nat "n:01" &&
        refused .nat "n:" &&
        refused .int "i:-0" &&
        refused .int "i:-" &&
        refused .int "i:+1" &&
        refused .utf16 "u:d80" &&
        refused .ordering "o:LT" &&
        refused .nat "x:1"),
    ("wire: text = hex of UTF-8 — invalid UTF-8 + surrogate encodings refused", fun _ =>
      encodeArgs [.text ['é']] == "t:c3a9" && refused .text "t:ff" && refused .text "t:eda080" &&
        refused .text "t:c0af" &&
        decodes [.text] "t:" [.text []]),
    ("wire: versions — empty lists, an empty identifier keeps its tag, the three parts exact",
      fun _ =>
      let v : Version := ⟨1, 0, 2, [.num 0, .alnum []], [[]]⟩
      encodeArgs [.version v] == "v:1.0.2/n0.a/x" &&
        decodes [.version] "v:1.0.2//" [.version ⟨1, 0, 2, [], []⟩] &&
        decodes [.version] "v:1.0.2/n0.a/x" [.version v] &&
        refused .version "v:1.0/n0/" &&
        refused .version "v:1.0.2/n/" &&
        refused .version "v:1.0.2/n01/" &&
        refused .version "v:1.0.2/b/" &&
        refused .version "v:1.0.2//y" &&
        refused .version "v:1.0.2/./" &&
        refused .version "v:1.0.2///"),
    ("wire: argument count + types — a missing, extra or mistyped token refused", fun _ =>
      (decodeArgs [.nat, .nat] "n:1").isNone && (decodeArgs [.nat] "n:1 n:2").isNone &&
        (decodeArgs [.nat] "t:31").isNone &&
        (decodeArgs [.nat] "n:1 ").isNone &&
        (decodeArgs [.nat] " n:1").isNone &&
        (decodeArgs [] "").isSome &&
        (decodeArgs [] "n:1").isNone),
    ("wire: results — ok <token> for a value, err for an optional none alone", fun _ =>
      parseResult (.plain .nat) (printResult (.nat 7)) == some (.ok (.nat 7)) &&
        parseResult (.option .nat) printNone == some .err &&
        parseResult (.plain .nat) printNone == none &&
        parseResult (.plain .nat) "ok n:7 " == none &&
        parseResult (.option .text) (printResult (.nat 7)) == none &&
        (argLists seed 200).all fun xs =>
          xs.all fun v => parseResult (.plain v.ty) (printResult v) == some (.ok v)),
    ("wire: native bridge — ofVal ∘ toVal = some, another type = none", fun _ =>
      Native.ofVal (Native.toVal ([1, 2] : List UInt8)) == some ([1, 2] : List UInt8) &&
        (Native.ofVal (Native.toVal (ByteArray.mk #[3])) : Option ByteArray).map (·.toList) ==
          some [3] &&
        Native.ofVal (Native.toVal (-3 : Int)) == some (-3 : Int) &&
        (Native.ofVal (Val.nat 1) : Option Int) == none &&
        (Native.ofVal (Val.text ['a']) : Option (List UInt8)) == none &&
        Native.ty (List UInt16) == .utf16 &&
        Native.ty Version == .version),
    ("wire: serve — arguments through ofVal in order, the result through printResult", fun _ =>
      answer (fun (a b : Nat) => a - b) "n:5 n:2" == "ok n:3" &&
        answer (fun (a : Int) (b : List Char) (c : Ordering) => (a, b, c).1) "i:-1 t:61 o:gt" ==
          "ok i:-1" &&
        answer (fun (s : List Char) => if s.isEmpty then none else some s) "t:" == "err" &&
        answer (fun (s : List Char) => if s.isEmpty then none else some s) "t:61" == "ok t:61" &&
        answer (fun (b : ByteArray) => b.size) "b:00ff" == "ok n:2" &&
        answer (fun (a b : Nat) => a + b) "n:1" == "malformed" &&
        Serve.args (Nat → List Char → Option Version) == [.nat, .text] &&
        Serve.rty (Nat → List Char → Option Version) == .option .version),
    ("merge: refusals stay where they stand, each valid request takes the next reply line", fun _ =>
      let rt : RTy := .plain .nat
      let merged (reqs : List FvdepCore.Oracle.Req) (b : String) (out : List Reply) : Bool :=
        match FvdepCore.Oracle.merge rt reqs b.toUTF8 with
        | Except.ok rs => rs == out
        | Except.error _ => false
      merged [.valid, .valid] "ok n:3\nok n:5\n" [Reply.ok (.nat 3), Reply.ok (.nat 5)] &&
        merged [.invalid "x", .valid, .invalid "y"] "ok n:1\n"
          [Reply.invalid "x", Reply.ok (.nat 1), Reply.invalid "y"] &&
        merged [.invalid "x"] "" [Reply.invalid "x"] &&
        merged [] "" []),
    ("merge: a missing, extra, unterminated, malformed, mistyped or non-UTF-8 line → its rank",
      fun _ =>
      let rt : RTy := .plain .nat
      let err (reqs : List FvdepCore.Oracle.Req) (b : ByteArray) (k : Nat) : Bool :=
        match FvdepCore.Oracle.merge rt reqs b with
        | Except.ok _ => false
        | Except.error j => j == k
      err [.valid, .valid] "ok n:1\n".toUTF8 2 && err [.valid] "ok n:1\nok n:2\n".toUTF8 2 &&
        err [.valid] "ok n:1".toUTF8 1 &&
        err [.valid] "ok x:1\n".toUTF8 1 &&
        err [.valid] "ok t:61\n".toUTF8 1 &&
        err [.valid] ⟨#[0xff, 0x0a]⟩ 1 &&
        err [.invalid "x"] "ok n:1\n".toUTF8 1 &&
        err [.valid, .invalid "x", .valid] "ok n:1\nerr\n".toUTF8 2)]

end WireT

/-! ## U5b E + V + O: entry resolution, staging, the driver text, the oracle plan -/

/-! ## U8-B2: `fvdep check`'s plan (scripted runs: each stop's line + the exit) -/

namespace CheckT

open FvdepCore FvdepCore.Workflow.Check

/-- A run's writes (`out:` / `err:` + the text, in order) + its exit, each effect answered by
`answer` (fuel-bounded). -/
def writes (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | _ => []
    let (ws, r) := writes answer n (k (answer e))
    (w ++ ws, r)

def runCheck (a : Args) (answer : Eff → Response) : List String × Option UInt32 :=
  writes answer 60 (FvdepCore.Workflow.Check.plan (fun _ => "") {} a)

def noProjectLine : String := "No fvdep.toml found. Run \"fvdep init\" in your project directory.\n"

/-- J2's envelope bytes around a `result` + status commit (`null` or a quoted pin). -/
def envText (error exit result commit trusted : String) : String :=
  "{\"command\":\"check\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++ ",\"result\":" ++
    result ++
    ",\"schema\":1,\"status\":{\"commit\":" ++
    commit ++
    ",\"fetch_error\":null,\"fetched\":null},\"trusted\":" ++
    trusted ++
    "}\n"

def emptyResultText : String := "{\"library\":null,\"modules\":[],\"wrote\":[]}"

def retr (v : Option String) : FvdepCore.Status.Retraction :=
  ⟨"r", v.bind FvdepCore.Ids.EntryVersion.parse⟩

def declOf (kind : FvdepCore.Evidence.Kind) : FvdepCore.Evidence.Decl :=
  { module := Core.modId
    version := ⟨1, 0, 0⟩
    shape := if kind == .proof then some .fn else none
    kind
    impl := if kind == .proof then some "Impl.encode" else none
    proof := if kind == .proof then some "Proof.encode_eq" else none
    adapter := if kind == .proof then none else some ["python3", "a.py"] }

/-- A check context over one proof entry (`Core.decl`): the saved policy, a lock, the pinned
snapshot's notices. -/
def ctxOf (policy : FvdepCore.Status.Policy) (lock : Option FvdepCore.Status.Lock)
    (notices : List FvdepCore.Index.Notice := []) : Ctx :=
  let e : FvdepCore.Manifest.Entry := ⟨Core.decl, ["Impl"], ["Proof"], none⟩
  { dir := "/p"
    mf := ⟨Core.commit, policy, [e]⟩
    lock
    snap := ⟨toString Core.commit, "/t", none, .empty, .empty⟩
    index := ⟨FvdepCore.Index.Command.toolchain, [], notices, [], none⟩
    entries := [e] }

/-- A digest-shaped value: 64 hex digits of one repeated digit (D2). -/
def hexOf (c : Char) : String := String.ofList (List.replicate 64 c)

/-- `Core.key` with D2-valid digests: a receipt over it + `hexOf` exports is within D3. -/
def vkey : FvdepCore.Evidence.ChallengeKey :=
  { Core.key with
    request :=
      { Core.request with
        specClosure := hexOf 'a'
        implSources := some (hexOf 'b')
        proofSources := some (hexOf 'c') } }

def cases : List (String × (Unit → Bool)) :=
  [("check: phase 2's pair counts after phase 1's ok handoff alone (U8 C6, " ++ "reviewer-29 R5.2)",
      fun _ =>
      let b := FvdepCore.Workflow.Check.built2
      b [.phase1 (.failed "x"), .phase2 "a" (.ok "b")] == none &&
        b [.phase1 (.ok "a"), .phase2 "a" (.ok "b")] == some ("a", "b") &&
        b [.phase1 (.ok "a"), .phase2 "c" (.ok "b")] == none &&
        b [.phase2 "a" (.ok "b")] == none),
    ("check: Q6's lakeRev = the first fvdep git entry with a 40-lowercase-hex rev " ++
        "(tested extraction, reviewer-29 R4)",
      fun _ =>
      let a := String.ofList (List.replicate 40 'a')
      let b := String.ofList (List.replicate 40 'b')
      let pkg (n t r : String) : FvdepCore.Json.Value :=
        .obj [("name", .str n), ("rev", .str r), ("type", .str t)]
      let doc (ps : List FvdepCore.Json.Value) : FvdepCore.Json.Value :=
        .obj [("packages", .arr ps)]
      let r := FvdepCore.Workflow.lakeRev
      r (doc [pkg "fvdep" "git" a, pkg "fvdep" "git" b]) == some a &&
        r (doc [pkg "other" "git" b, pkg "fvdep" "git" a]) == some a &&
        r (doc [pkg "fvdep" "path" a]) == none &&
        r (doc [pkg "fvdep" "git" (String.ofList (List.replicate 40 'A'))]) == none &&
        r (doc [pkg "fvdep" "git" "abc"]) == none &&
        r (.obj [("packages", .str "x")]) == none),
    ("check: no project (search or --project) = interface §1's line, exit 2 (U8 Q1)", fun _ =>
      runCheck {}
            (fun
              | .project _ => .project (.ancestors [("/a/b", .absent), ("/a", .absent)])
              | _ => .done) ==
          (["err:" ++ noProjectLine], some 2) &&
        runCheck { project := some "/p" }
            (fun
              | .project _ => .project (.explicit "/p" .absent)
              | _ => .done) ==
          (["err:" ++ noProjectLine], some 2)),
    ("check: a linked manifest + an lstat fault = io naming the file, exit 2 (U8 Q1)", fun _ =>
      runCheck { project := some "/p" }
            (fun
              | .project _ => .project (.explicit "/p" .link)
              | _ => .done) ==
          (["err:infra io: /p/fvdep.toml is a link (never followed)\n"], some 2) &&
        runCheck {}
            (fun
              | .project _ => .project (.ancestors [("/a", .fault "EACCES")])
              | _ => .done) ==
          (["err:infra io: /a/fvdep.toml could not be examined: EACCES\n"], some 2)),
    ("check --json: a stop = its line on stderr, then its envelope, the last write (U8 J1, J2)",
      fun _ =>
      runCheck { json := true }
          (fun
            | .project _ => .project (.ancestors [("/a", .absent)])
            | _ => .done) ==
        (["err:" ++ noProjectLine,
            "bytes:" ++
              envText
                ("{\"code\":\"no_project\",\"detail\":\"No fvdep.toml found. Run \\\"fvdep " ++
                  "init\\\" in your project directory.\"}")
                "2" emptyResultText "null" "[]"],
          some 2)),
    ("check: §5's policy reasons — required adds retracted (PROVEN, MATCHED) + proof " ++
        "(MATCHED); development adds none (U8 J2)",
      fun _ =>
      let pr := FvdepCore.Workflow.Check.policyReasons
      let r := retr none
      pr .required .proven (some r) == [.retracted r] && pr .required .proven none == [] &&
        pr .development .proven (some r) == [] &&
        pr .required .matched none == [.proofRequired] &&
        pr .required .matched (some r) == [.retracted r, .proofRequired] &&
        pr .development .matched (some r) == [] &&
        pr .required .notProven (some r) == [] &&
        pr .required .mismatch (some r) == []),
    ("check: §6's module object — keys ascending, codes, the policy reasons after the verdict's " ++
        "(U8 J2)",
      fun _ =>
      let m : ModReport :=
        { decl := declOf .proof
          verdict := .notProven
          reasons := [⟨.kernelReject, "kernel lean rejected the proof"⟩]
          policy := [.retracted (retr (some "1.1.0"))]
          policyMet := false
          retracted := some (retr (some "1.1.0"))
          lock := some (.outOfDate [.policy])
          receipt := none
          details := ["ignored"] }
      FvdepCore.Index.Command.textOfBytes (FvdepCore.Json.print m.toJson) ==
        "{\"evidence\":\"proof\",\"impl\":\"Impl.encode\",\"lock\":\"out_of_date\"," ++
          "\"module\":\"" ++
          toString Core.modId ++
          "\",\"policy_met\":false,\"reasons\":[{\"code\":\"kernel_reject\",\"detail\":" ++
          "\"kernel lean rejected the proof\"},{\"code\":\"retracted\",\"detail\":" ++
          "\"retracted (r); replacement 1.1.0\"}],\"receipt\":null,\"retracted\":" ++
          "{\"reason\":\"r\",\"replacement\":\"1.1.0\"},\"verdict\":\"not_proven\"," ++
          "\"version\":\"1.0.0\"}"),
    ("check: J2's layout check — an envelope outside schema 1 = internal, exit 2, the default " ++
        "result; a well-formed one passes unchanged (U8 J2)",
      fun _ =>
      let ok : FvdepCore.Doc.Envelope :=
        { command := .check
          exit := .ok
          error := none
          result := FvdepCore.Workflow.Check.emptyResult
          status := ⟨none, none, none⟩
          trusted := [] }
      let big := { ok with result := [("x", .str (String.ofList (List.replicate 70000 'a')))] }
      let c0 := FvdepCore.Workflow.Check.checked ok true
      let c := FvdepCore.Workflow.Check.checked big true
      let pinned := { ok with status := ⟨some Core.commit, none, some "e"⟩ }
      let r := FvdepCore.Workflow.Check.checked pinned false
      ok.wellFormed && c0.exit == .ok && c0.error.isNone &&
        c0.result == FvdepCore.Workflow.Check.emptyResult &&
        !big.wellFormed &&
        c.wellFormed &&
        c.exit == .failure &&
        (c.error.map (·.code)) == some .internal &&
        c.result == FvdepCore.Workflow.Check.emptyResult &&
        r.wellFormed &&
        r.exit == .failure &&
        (r.error.map (·.code)) == some .internal &&
        r.status.commit == some Core.commit &&
        r.status.fetched.isNone &&
        r.status.fetchError.isNone),
    ("check: J2's receipt check — a report whose receipt is outside D3 (a check time outside " ++
        "D2's UTC) = the internal fallback, the pin as its status; a D3 receipt passes " ++
        "(U8 J2, reviewer-30 M2)",
      fun _ =>
      let e : FvdepCore.Manifest.Entry := ⟨Core.decl, ["Impl"], ["Proof"], none⟩
      let proven : ModOut := .judged vkey (.verdict .proven []) [] (some (hexOf 'd', hexOf 'e'))
      let bad := envelope (report (ctxOf .required none) "" [(e, proven)])
      let good := envelope (report (ctxOf .required none) "2026-12-01T00:00:00Z" [(e, proven)])
      bad.exit == .failure && (bad.error.map (·.code)) == some .internal &&
        bad.result == FvdepCore.Workflow.Check.emptyResult &&
        bad.trusted.isEmpty &&
        bad.status.commit == some Core.commit &&
        bad.status.fetched.isNone &&
        bad.status.fetchError.isNone &&
        good.exit == .ok &&
        good.error.isNone),
    ("check: the report — a PROVEN module's receipt + lock state + trusted base, §5's clauses, " ++
        "an exit-2 module with negatives (block + cause) + without (cause alone), P5's " ++
        "disagreement (U8 C8, C11, J2)",
      fun _ =>
      let e : FvdepCore.Manifest.Entry := ⟨Core.decl, ["Impl"], ["Proof"], none⟩
      let t := "2026-12-01T00:00:00Z"
      let proven : ModOut := .judged vkey (.verdict .proven []) [] (some (hexOf 'd', hexOf 'e'))
      let common (p : FvdepCore.Status.Policy) (ts : String) : FvdepCore.Status.Common :=
        ⟨vkey.request, Core.commit, FvdepCore.Judge.verification.id, p, ts⟩
      let rc (p : FvdepCore.Status.Policy) : FvdepCore.Status.Receipt :=
        .proof (common p "2020-01-01T00:00:00Z") (hexOf 'd') (hexOf 'e')
      let one (c : Ctx) (o : ModOut) : Report := report c t [(e, o)]
      let first (r : Report) : Option ModReport := r.modules.head?
      let r0 := one (ctxOf .required none) proven
      let ok0 :=
        (first r0).any
            (fun m =>
              m.verdict == .proven && m.reasons.isEmpty && m.policy.isEmpty && m.policyMet &&
                m.retracted.isNone &&
                m.lock.isNone &&
                m.receipt == some (.proof (common .required t) (hexOf 'd') (hexOf 'e'))) &&
          r0.errs.isEmpty &&
          r0.disagreement.isNone &&
          r0.proven &&
          r0.exit == .ok &&
          (envelope r0).trusted == trustedIds &&
          (envelope r0).error.isNone &&
          (envelope r0).status.commit == some Core.commit
      let cur := one (ctxOf .required (some ⟨Core.commit, [rc .required]⟩)) proven
      let old := one (ctxOf .required (some ⟨Core.commit, [rc .development]⟩)) proven
      let noEntry := one (ctxOf .required (some ⟨Core.commit, []⟩)) proven
      let okLock :=
        (first cur).any (fun m => m.lock == some .current) && cur.disagreement.isNone &&
          (first old).any (fun m => m.lock == some (.outOfDate [.policy])) &&
          (first noEntry).any (fun m => m.lock == some .noEntry) &&
          noEntry.disagreement == some (.missing Core.modId)
      let n : FvdepCore.Index.Notice := ⟨.operation Core.modId, ⟨1, 0, 0⟩, "bad", none⟩
      let retReq := one (ctxOf .required none [n]) proven
      let retDev := one (ctxOf .development none [n]) proven
      let okRet :=
        (first retReq).any
            (fun m =>
              m.policy == [.retracted ⟨"bad", none⟩] && !m.policyMet &&
                m.retracted == some ⟨"bad", none⟩) &&
          retReq.exit == .negative &&
          retReq.proven &&
          (first retDev).any (fun m => m.policy.isEmpty && m.policyMet && m.retracted.isSome) &&
          retDev.exit == .ok
      let neg : FvdepCore.Evidence.Reason := ⟨.buildFailed, "proof build failed"⟩
      let infraNeg : ModOut := .judged Core.key (.infra ⟨.io, "disk"⟩ [neg]) ["cause"] none
      let infraBare : ModOut := .judged Core.key (.infra ⟨.io, "disk"⟩ []) [] none
      let st : FvdepCore.Workflow.Stop := .infra .schema "s"
      let subj := s!"{Core.modId}@1.0.0"
      let cause : FvdepCore.Workflow.Stop := ⟨.io, s!"{subj}: disk", s!"infra io: {subj}: disk"⟩
      let withNeg := one (ctxOf .required (some ⟨Core.commit, [rc .required]⟩)) infraNeg
      let bare := one (ctxOf .required none) infraBare
      let stopped := one (ctxOf .required none) (.stop st)
      let two := report (ctxOf .required none) t [(e, .stop st), (e, infraBare)]
      let okInfra :=
        (first withNeg).any
            (fun m =>
              m.verdict == .notProven && m.reasons == [neg] && !m.policyMet && m.lock.isNone &&
                m.receipt.isNone &&
                m.details == ["cause"]) &&
          withNeg.errs == [cause] &&
          withNeg.exit == .failure &&
          !withNeg.proven &&
          (envelope withNeg).error.map (·.code) == some .io &&
          (envelope withNeg).error.map (·.detail) == some s!"{subj}: disk" &&
          (envelope withNeg).wellFormed &&
          (envelope withNeg).trusted.isEmpty &&
          bare.modules.isEmpty &&
          bare.errs == [cause] &&
          bare.exit == .failure &&
          stopped.modules.isEmpty &&
          stopped.errs == [st] &&
          stopped.exit == .failure &&
          (envelope stopped).error.map (·.code) == some .schema &&
          two.errs == [st, cause] &&
          (envelope two).error.map (·.code) == some .schema
      ok0 && okLock && okRet && okInfra),
    ("check: C4's reason — an import the header may not name, a reserved module name, another " ++
        "rule's source fragment; the code by U6's rule (U8 C4)",
      fun _ =>
      let impl := [("Impl", "import Lean\nunsafe def f := 1\n".toUTF8)]
      let imp := refusedReason impl ⟨"Impl", 1, 0, "header", ["import", "Lean"]⟩
      let name := refusedReason [] ⟨"Fvdep.X", 1, 0, "header", ["name", "Fvdep.X"]⟩
      let other := refusedReason impl ⟨"Impl", 2, 0, "kind", ["Lean.Parser.Command.unsafe"]⟩
      imp ==
          (⟨.importNotAllowed, "implementation uses import Lean (Impl.lean:1)"⟩ :
            FvdepCore.Evidence.Reason) &&
        name ==
          (⟨.reservedModule, "implementation uses a reserved module name (Fvdep/X.lean:1)"⟩ :
            FvdepCore.Evidence.Reason) &&
        other ==
          (⟨.profileConstruct, "implementation uses unsafe (Impl.lean:2)"⟩ :
            FvdepCore.Evidence.Reason)),
    ("check: a manifest over 64 KiB = schema naming it, before any other read (U8 Q3)", fun _ =>
      match
        runCheck { project := some "/p" }
          (fun
            | .project _ => .project (.explicit "/p" .file)
            | .file _ _ _ => .file .tooLarge
            | _ => .done) with
      | ([w], some 2) => w.startsWith "err:infra schema: /p/fvdep.toml: "
      | _ => false)]

/-- `fvdep.toml` text → Lake's parse (IO), then a scripted run over it. -/
def manifestRun (a : Args) (toml : String) (lock : Project.FileObs) (snap : Oracle.Snap)
    (clock : String := "2026-11-30T00:00:00Z") : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  return runCheck a fun
      | .project _ => .project (.explicit "/p" .file)
      | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
      | .parse _ => .parse tree
      | .file _ "fvdep.lock" _ => .file lock
      | .file _ _ _ => .file .absent
      | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
      | .snapshot _ _ => .snapshot (.ok snap)
      | .workflow .store =>
        .workflow (.store (.ok ⟨"/l", String.ofList (List.replicate 64 'b'), "/s"⟩))
      | .workflow (.tools false) => .workflow (.tools (.ok "fp"))
      | .workflow .clock => .workflow (.clock clock)
      | _ => .done

def pin : String := "0123456789abcdef0123456789abcdef01234567"

def emptyToml : String := s!"schema = 1\n\n[library]\ncommit = \"{pin}\"\n"

def snapOf (idx : ByteArray) : Oracle.Snap :=
  ⟨pin, "/t", none, FvdepCore.Index.Command.toolchain.toUTF8, idx⟩

def ioCases : List (String × IO Bool) :=
  [("check: an empty manifest, no lock = the status line alone, exit 0 (U8 C2, C8)", do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let r ← manifestRun {} emptyToml .absent (snapOf idx)
        return r == ([s!"out:Status as of library commit {pin} (never fetched)\n"], some 0)),
    ("check: a clock answer outside D2's UTC (the interpreter's empty answer on a failing " ++
        "clock) = the clock's stop, exit 2, no receipt; --json: then the stop's envelope (U8 O2)",
      do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let r ← manifestRun {} emptyToml .absent (snapOf idx) ""
        let j ← manifestRun { json := true } emptyToml .absent (snapOf idx) "2026-13-01T00:00:00Z"
        let line := "err:infra io: the clock gave no UTC time\n"
        return r == ([line], some 2) &&
            match j with
            | ([l, b], some 2) => l == line && b.startsWith "bytes:"
            | _ => false),
    ("check --json: an empty manifest = the envelope alone, the pin as its status, exit 0 " ++
        "(U8 J1, J2)",
      do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let r ← manifestRun { json := true } emptyToml .absent (snapOf idx)
        return r == (["bytes:" ++ envText "null" "0" emptyResultText s!"\"{pin}\"" "[]"], some 0)),
    ("check: a requested id outside the manifest = usage naming it, exit 2 (U8 C1)", do
      match FvdepCore.Ids.ModuleId.parse "base64.decode" with
      | none =>
        return false
      | some m =>
        let r ← manifestRun { ids := [m] } emptyToml .absent (snapOf .empty)
        return r == (["err:base64.decode is not a module of fvdep.toml\n"], some 2)),
    ("check: a lock over its cap = schema too_large; another toolchain = §1's message (Q4, Q5)", do
      let r1 ← manifestRun {} emptyToml .tooLarge (snapOf .empty)
      let r2 ←
        manifestRun {} emptyToml .absent ⟨pin, "/t", none, "leanprover/lean4:v4.0.0".toUTF8, .empty⟩
      return r1 == (["err:infra schema: /p/fvdep.lock: too_large\n"], some 2) &&
          match r2 with
          | ([w], some 2) =>
            w.startsWith s!"err:Library commit {pin} uses Lean leanprover/lean4:v4.0.0"
          | _ => false)]

end CheckT

namespace LockT

open FvdepCore FvdepCore.Workflow.Check

/-- A `lock` run's trace: the guard, each project-file read, each replace + each write, in order;
its exit (each effect answered by `answer`, fuel-bounded). -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | .workflow (.guard d) => ["guard:" ++ d]
      | .file _ name _ => ["read:" ++ name]
      | .replace f b =>
        ["replace:" ++ FvdepCore.Status.fileName f ++ ":" ++ FvdepCore.Index.Command.textOfBytes b]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep lock` over a project whose manifest is `toml`: the guard's + the replace's answers
given, Lake's parse real, the pinned snapshot an empty library. -/
def lockRun (a : FvdepCore.Workflow.Lock.Args) (toml : String) (g : FvdepCore.Workflow.GuardObs)
    (rep : Except String Unit) (lock : Project.FileObs := .absent)
    (clock : String := "2026-12-01T00:00:00Z") : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
  | .error _ =>
    return ([], none)
  | .ok idx =>
    return trace
        (fun
          | .project _ => .project (.explicit "/p" .file)
          | .workflow (.guard _) => .workflow (.guard g)
          | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
          | .parse _ => .parse tree
          | .file _ "fvdep.lock" _ => .file lock
          | .file _ _ _ => .file .absent
          | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
          | .snapshot _ _ => .snapshot (.ok (CheckT.snapOf idx))
          | .workflow .store =>
            .workflow (.store (.ok ⟨"/l", String.ofList (List.replicate 64 'b'), "/s"⟩))
          | .workflow (.tools false) => .workflow (.tools (.ok "fp"))
          | .workflow .clock => .workflow (.clock clock)
          | .replace _ _ => .replace rep
          | _ => .done)
        60 (FvdepCore.Workflow.Lock.plan (fun _ => "") {} a)

def busy : String :=
  "Another fvdep command is writing this project. Wait for it to finish, then run the command " ++
    "again."

/-- The canonical lock of the empty manifest pinned at `p`. -/
def emptyLock (p : String) : String := "{\"library\":\"" ++ p ++ "\",\"modules\":[],\"schema\":1}"

/-- The reads of C2's chain after the guard, in order. -/
def reads : List String :=
  ["read:fvdep.toml", "read:fvdep.lock", "read:lifecycle.json", "read:lake-manifest.json"]

def statusLine : String := s!"Status as of library commit {CheckT.pin} (never fetched)\n"

/-- A 64-digit hex digest of one repeated digit. -/
def hex (c : Char) : String := String.ofList (List.replicate 64 c)

/-- A PROVEN outcome of module `m` with well-formed digests. -/
def provenOut (m : FvdepCore.Ids.ModuleId) : FvdepCore.Manifest.Entry × ModOut :=
  let d : FvdepCore.Evidence.Decl := { Core.decl with module := m }
  (⟨d, ["Impl"], ["Proof"], none⟩,
    .judged
      ⟨⟨d, hex 'a', some (hex 'b'), some (hex 'c'), none⟩, Core.commit, Core.profile, "statement"⟩
      (.verdict .proven []) [] (some (hex 'd', hex 'e')))

/-- The commit step alone (`Lock.commit`, text) over hand-built outcomes, each replace
acknowledged. -/
def commitRun (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
    List String × Option UInt32 :=
  trace
    (fun
      | .replace _ _ => .replace (.ok ())
      | _ => .done)
    10 (FvdepCore.Workflow.Lock.commit false c t outs)

/-- Module ids `a.x<c>` for the letters `cs`. -/
def idsOf (cs : List Char) : List FvdepCore.Ids.ModuleId :=
  cs.filterMap fun c => FvdepCore.Ids.ModuleId.parse ("a.x" ++ String.singleton c)

/-- J2's envelope bytes under `lock`. -/
def envText (error exit wrote commit : String) : String :=
  "{\"command\":\"lock\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++
    ",\"result\":{\"library\":null,\"modules\":[],\"wrote\":" ++
    wrote ++
    "},\"schema\":1,\"status\":{\"commit\":" ++
    commit ++
    ",\"fetch_error\":null,\"fetched\":null},\"trusted\":[]}\n"

def diffToml : String :=
  CheckT.emptyToml ++
    "\n[modules.\"base64.decode\"]\nversion = \"1.0.0\"\nevidence = \"differential\"\n" ++
    "adapter = [\"python3\", \"a.py\"]\n"

def ioCases : List (String × IO Bool) :=
  [("lock: the guard precedes every project-file read; another writer = §2's line, exit 2, no " ++
        "replace (U8 K1)",
      do
      let r ← lockRun {} CheckT.emptyToml .busy (.ok ())
      return r == (["guard:/p", "err:" ++ busy ++ "\n"], some 2)),
    ("lock: a node at the lock file that is no regular file = io naming it, nothing read (U8 K1)",
      do
      let fifo ← lockRun {} CheckT.emptyToml (.nonregular .fifo) (.ok ())
      let link ← lockRun {} CheckT.emptyToml (.nonregular .link) (.ok ())
      let fault ← lockRun {} CheckT.emptyToml (.fault "EIO") (.ok ())
      return fifo ==
            (["guard:/p", "err:infra io: /p/.fvdep-writer.lock is not a regular file\n"], some 2) &&
          link ==
            (["guard:/p", "err:infra io: /p/.fvdep-writer.lock is a link (never followed)\n"],
              some 2) &&
          fault == (["guard:/p", "err:infra io: /p/.fvdep-writer.lock: EIO\n"], some 2)),
    ("lock: an empty manifest commits the pinned empty lock before any output, then §3's line " ++
        "(U8 K1, K2)",
      do
      let r ← lockRun {} CheckT.emptyToml .held (.ok ())
      return r ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin,
                "out:" ++ statusLine ++ "Wrote fvdep.lock (0 modules)\n"],
            some 0)),
    ("lock: a clock answer outside D2's UTC = the clock's stop before any replace, exit 2 (U8 O2)",
      do
      let r ← lockRun {} CheckT.emptyToml .held (.ok ()) .absent ""
      return r ==
          (["guard:/p"] ++ reads ++ ["err:infra io: the clock gave no UTC time\n"], some 2)),
    ("check + lock: a clock answer outside D2's UTC after a module's exit-2 cause = that " ++
        "cause's line, then the clock's, exit 2, no replace; --json: the earliest cause = the " ++
        "envelope's error (U8 O2, J2; reviewer-30 M2)",
      do
      match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
      | .error _ =>
        return false
      | .ok idx =>
        let ct ← CheckT.manifestRun {} diffToml .absent (CheckT.snapOf idx) ""
        let cj ← CheckT.manifestRun { json := true } diffToml .absent (CheckT.snapOf idx) ""
        let lt ← lockRun {} diffToml .held (.ok ()) .absent ""
        let lj ← lockRun { json := true } diffToml .held (.ok ()) .absent ""
        let d := "base64.decode@1.0.0 is no operation of library commit " ++ CheckT.pin
        let errs := "err:infra schema: " ++ d ++ "\ninfra io: the clock gave no UTC time\n"
        let err := "{\"code\":\"schema\",\"detail\":\"" ++ d ++ "\"}"
        return ct == ([errs], some 2) &&
            cj ==
              ([errs, "bytes:" ++ CheckT.envText err "2" CheckT.emptyResultText "null" "[]"],
                some 2) &&
            lt == (["guard:/p"] ++ reads ++ [errs], some 2) &&
            lj ==
              (["guard:/p"] ++ reads ++ [errs, "bytes:" ++ envText err "2" "[]" "null"], some 2)),
    ("lock: the guard's lstat — absent or a regular file = none, another kind = its kind, any " ++
        "other fault = a fault, never taken for absent (U8 K1, reviewer-30 L11)",
      do
      let dir ← IO.FS.createTempDir
      try
        let g (d : System.FilePath) := FvdepIO.Workflow.guardNode d.toString FvdepIO.Sys.lockName
        let absent ← g dir
        IO.FS.writeFile (dir / ".fvdep-writer.lock") ""
        let regular ← g dir
        IO.FS.removeFile (dir / ".fvdep-writer.lock")
        IO.FS.createDirAll (dir / ".fvdep-writer.lock")
        let asDir ← g dir
        IO.FS.writeFile (dir / "file") ""
        let notDir ← g (dir / "file")
        return (match absent with
            | .ok none => true
            | _ => false) &&
            (match regular with
            | .ok none => true
            | _ => false) &&
            (match asDir with
            | .ok (some .directory) => true
            | _ => false) &&
            match notDir with
            | .error _ => true
            | _ => false
      finally
        IO.FS.removeDirAll dir),
    ("lock: a lock that disagrees with the manifest is rewritten whole (U8 K2)", do
      let old := emptyLock ("f" ++ (CheckT.pin.drop 1).toString)
      let r ← lockRun {} CheckT.emptyToml .held (.ok ()) (.bytes old.toUTF8)
      return r.1.contains ("replace:fvdep.lock:" ++ emptyLock CheckT.pin) && r.2 == some 0),
    ("lock: a failed replace = §2's line, exit 2, no Wrote line (U8 K2)", do
      let r ← lockRun {} CheckT.emptyToml .held (.error "EIO")
      return r ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin, "out:" ++ statusLine,
                "err:Could not finish writing fvdep.lock: EIO. Run \"fvdep status\" to see " ++
                  "the state.\n"],
            some 2)),
    ("lock: a module with an exit-2 cause (a differential entry outside the pinned index: C7's " ++
        "row) = its line, the exit, no replace (U8 K2)",
      do
      let r ← lockRun {} diffToml .held (.ok ())
      return r ==
          (["guard:/p"] ++ reads ++
              ["out:" ++ statusLine,
                "err:infra schema: base64.decode@1.0.0 is no operation of library commit " ++
                  CheckT.pin ++
                  "\n"],
            some 2)),
    ("lock --json: a commit = the envelope after the replace, wrote fvdep.lock (U8 J1, J2)", do
      let ok ← lockRun { json := true } CheckT.emptyToml .held (.ok ())
      return ok ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin,
                "bytes:" ++ envText "null" "0" "[\"fvdep.lock\"]" ("\"" ++ CheckT.pin ++ "\"")],
            some 0)),
    ("lock --json: a failed replace = its line, then commit_io with wrote empty (U8 J2, K2)", do
      let bad ← lockRun { json := true } CheckT.emptyToml .held (.error "EIO")
      return bad ==
          (["guard:/p"] ++ reads ++
              ["replace:fvdep.lock:" ++ emptyLock CheckT.pin,
                "err:Could not finish writing fvdep.lock: EIO. Run \"fvdep status\" to see " ++
                  "the state.\n",
                "bytes:" ++
                  envText "{\"code\":\"commit_io\",\"detail\":\"fvdep.lock: EIO\"}" "2" "[]"
                    ("\"" ++ CheckT.pin ++ "\"")],
            some 2)),
    ("lock --json: another writer = its line, then the busy stop's envelope (U8 J1, K1)", do
      let held ← lockRun { json := true } CheckT.emptyToml .busy (.ok ())
      return held ==
          (["guard:/p", "err:" ++ busy ++ "\n",
              "bytes:" ++
                envText ("{\"code\":\"busy\",\"detail\":\"" ++ busy ++ "\"}") "2" "[]" "null"],
            some 2)),
    ("lock: the commit writes each receipt with the clock's time, ids ascending; its blocks " ++
        "take no lock line (U8 K1)",
      do
      match idsOf ['a', 'b'] with
      | [a, b] =>
        let t := "2026-12-01T00:00:00Z"
        let old : FvdepCore.Status.Lock :=
          ⟨Core.commit,
            (freshOf (CheckT.ctxOf .required none) "2020-01-01T00:00:00Z" (provenOut a).2).toList⟩
        match commitRun (CheckT.ctxOf .required (some old)) t [provenOut b, provenOut a] with
        | ([rep, out], code) =>
          return code == some 0 && rep.startsWith "replace:fvdep.lock:" &&
              (((rep.splitOn "\"module\":\"a.xa\"").headD "").splitOn
                    "\"module\":\"a.xb\"").length ==
                1 &&
              (rep.splitOn "\"module\":\"a.xb\"").length == 2 &&
              (rep.splitOn ("\"checked\":\"" ++ t ++ "\"")).length == 3 &&
              (out.splitOn "fvdep.lock:").length == 1 &&
              out.endsWith "Wrote fvdep.lock (2 modules)\n"
        | _ =>
          return false
      | _ =>
        return false),
    ("lock: a lock that would pass 1 MiB = the schema stop, nothing replaced; one receipt fewer " ++
        "commits (U8 K1)",
      do
      -- D3 caps a module id at 64 KiB: 18 receipts with 60,000-byte ids pass 1 MiB, 17 stay under.
      let big := String.ofList (List.replicate 60000 'x')
      let outs :=
        ("abcdefghijklmnopqr".toList.filterMap fun c =>
              FvdepCore.Ids.ModuleId.parse ("a." ++ big ++ String.singleton c)).map
          provenOut
      let over := commitRun (CheckT.ctxOf .required none) "2026-12-01T00:00:00Z" outs
      let under := commitRun (CheckT.ctxOf .required none) "2026-12-01T00:00:00Z" (outs.drop 1)
      return outs.length == 18 && over.2 == some 2 &&
          !(over.1.any fun w => w.startsWith "replace:") &&
          over.1.getLast? == some "err:infra schema: fvdep.lock would pass 1 MiB\n" &&
          under.2 == some 0 &&
          (under.1.any fun w => w.startsWith "replace:fvdep.lock:"))]

end LockT

namespace StatusT

open FvdepCore

/-- A run's observable effects: the writes, the project-file reads, the capture + discovery (their
absence = no source read), any build-side or write effect named. -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | .file _ name _ => ["read:" ++ name]
      | .workflow (.capture _ ms) => ["capture:" ++ ",".intercalate ms]
      | .workflow (.closure i _ _) => [s!"closure:{i}"]
      | .workflow (.tools _) => ["tools"]
      | .workflow (.rows _) => ["rows"]
      | .workflow .clock => ["clock"]
      | .workflow (.guard d) => ["guard:" ++ d]
      | .replace _ _ => ["replace"]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep status` over a project whose manifest is `toml` + whose lock is `lock`: Lake's parse
real, the pinned snapshot an empty library, the capture's answer `cap`. -/
def statusRun (a : FvdepCore.Workflow.Status.Args) (toml : String) (lock : Project.FileObs)
    (cap : Except String (List (String × ByteArray)) := .ok []) :
    IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
  | .error _ =>
    return ([], none)
  | .ok idx =>
    return trace
        (fun
          | .project _ => .project (.explicit "/p" .file)
          | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
          | .parse _ => .parse tree
          | .file _ "fvdep.lock" _ => .file lock
          | .file _ _ _ => .file .absent
          | .workflow (.dest _) => .workflow (.dest (.ok ⟨"/p", ["/c"]⟩))
          | .snapshot _ _ => .snapshot (.ok (CheckT.snapOf idx))
          | .workflow .store =>
            .workflow (.store (.ok ⟨"/l", String.ofList (List.replicate 64 'b'), "/s"⟩))
          | .workflow (.capture _ _) => .workflow (.capture cap)
          | _ => .done)
        60 (FvdepCore.Workflow.Status.plan (fun _ => "") {} a)

def proofToml : String :=
  CheckT.emptyToml ++ "\n[modules.\"base64.encode\"]\nversion = \"1.0.0\"\nshape = \"fn\"\n" ++
    "impl_modules = [\"Impl\"]\nproof_modules = [\"Proof\"]\nimpl = \"Impl.encode\"\n" ++
    "proof = \"Proof.encode_eq\"\n"

/-- The lock of `toml`'s manifest: its pin + one proof receipt per module under `profile`. -/
def lockOf (toml : String) (profile : String) : IO (Option ByteArray) := do
  let tree ← FvdepIO.Toml.parseTree toml
  match FvdepCore.Workflow.manifestOf "/p" tree with
  | .error _ =>
    return none
  | .ok mf =>
    let rs : List FvdepCore.Status.Receipt :=
      mf.modules.map fun e =>
        .proof
          ⟨⟨e.decl, LockT.hex 'a', some (LockT.hex 'b'), some (LockT.hex 'c'), none⟩, mf.library,
            profile, .required, "2026-12-01T00:00:00Z"⟩
          (LockT.hex 'd') (LockT.hex 'e')
    return some (FvdepCore.Doc.encodeLock ⟨mf.library, rs⟩)

def ref : String := "base64.encode@1.0.0"

/-- J2's status envelope bytes around a `result` + the status commit (`null` or a quoted pin). -/
def envText (error exit result commit : String) : String :=
  "{\"command\":\"status\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++ ",\"result\":" ++
    result ++
    ",\"schema\":1,\"status\":{\"commit\":" ++
    commit ++
    ",\"fetch_error\":null,\"fetched\":null},\"trusted\":[]}\n"

def moduleText (code detail : String) : String :=
  "{\"delivered\":false,\"impl\":\"Impl.encode\",\"module\":\"base64.encode\",\"reason\":" ++
    "{\"code\":\"" ++
    code ++
    "\",\"detail\":\"" ++
    detail ++
    "\"},\"version\":\"1.0.0\"}"

def pinQ : String := "\"" ++ CheckT.pin ++ "\""

def cases : List (String × (Unit → Bool)) :=
  [("status: the trusted base = the ledger's 33 residues in order but the differential arm's " ++
        "(oracle-driver, adapter-step), the C arm's (c-shim, c-build, bindings) + growth's " ++
        "(growth-io, http), " ++
        "lock-receipts last; check's + lock's = its first 25 " ++
        "(U8 S2, S3, C8, J2)",
      fun _ =>
      let all :=
        ["interpreter", "profile-table", "lean-parser", "runtime", "os", "sha", "toml-parse",
          "sys-shim", "lean-env", "literal", "bwrap", "lean-toolchain", "cache-fs", "kernels",
          "export-parse", "toolchain-install", "kernel-steps", "sandbox-spawn", "step-helper",
          "project-snapshot", "failure-bundle", "git", "library-store", "oracle-driver",
          "observe-driver", "workflow-io", "lock-receipts", "adapter-step", "c-shim", "c-build",
          "bindings", "growth-io", "http"]
      let delivery :=
        ["interpreter", "profile-table", "lean-parser", "runtime", "os", "sha", "toml-parse",
          "sys-shim", "lean-env", "literal", "bwrap", "lean-toolchain", "cache-fs", "kernels",
          "export-parse", "toolchain-install", "kernel-steps", "sandbox-spawn", "step-helper",
          "project-snapshot", "failure-bundle", "git", "library-store", "observe-driver",
          "workflow-io", "lock-receipts"]
      FvdepCore.Trust.residues.map (·.1) == all &&
        FvdepCore.Workflow.Status.trustedIds == delivery &&
        FvdepCore.Workflow.Check.trustedIds == delivery.take 25),
    ("status: a reason's detail = D1's clip of its composed text — a 65,537-byte retraction " ++
        "text → its first 65,520 bytes + ` [truncated]` inside the report's own envelope " ++
        "(exit 0, no internal fallback); a 65,536-byte one kept byte for byte (U8 J2, U3 D1)",
      fun _ =>
      let reason (n : Nat) : FvdepCore.Status.StatusReason :=
        .retracted ⟨String.ofList (List.replicate n 'a'), none⟩
      let env (n : Nat) : FvdepCore.Doc.Envelope :=
        FvdepCore.Workflow.Status.envelope
          { modules := [⟨CheckT.declOf .proof, some (reason n)⟩]
            errs := []
            disagreement := none
            delivered := false
            head := .pinned Core.commit
            exit := .ok }
      let json (n : Nat) : String :=
        FvdepCore.Index.Command.textOfBytes (FvdepCore.Workflow.Check.jsonLine (env n))
      let rt := FvdepCore.Workflow.Status.reasonText
      let as (k : Nat) : String := String.ofList (List.replicate k 'a')
      let field (s : String) : String := "\"detail\":\"" ++ s ++ "\""
      (rt (reason 65509)).utf8ByteSize == 65537 && (rt (reason 65508)).utf8ByteSize == 65536 &&
        (env 65509).exit == .ok &&
        (env 65509).error.isNone &&
        (env 65508).exit == .ok &&
        (env 65508).error.isNone &&
        ((json 65509).splitOn (field ("retracted (" ++ as 65509 ++ " [truncated]"))).length == 2 &&
        ((json 65508).splitOn (field ("retracted (" ++ as 65508 ++ "); no replacement"))).length ==
          2),
    ("status: the disagreement = D1's clip of its composed text (a 65,497-byte module id inside " ++
        "`fvdep.lock lists …`) → its first 65,520 bytes + ` [truncated]` inside the report's " ++
        "own envelope (U8 J2, U3 D1)",
      fun _ =>
      match FvdepCore.Ids.ModuleId.parse ("a." ++ String.ofList (List.replicate 65495 'x')) with
      | none => false
      | some m =>
        let env :=
          FvdepCore.Workflow.Status.envelope
            { modules := []
              errs := []
              disagreement := some (.extra m)
              delivered := false
              head := .pinned Core.commit
              exit := .negative }
        let json := FvdepCore.Index.Command.textOfBytes (FvdepCore.Workflow.Check.jsonLine env)
        let xs := String.ofList (List.replicate 65495 'x')
        let field := "\"disagreement\":\"fvdep.lock lists a." ++ xs ++ ", whic [truncated]\""
        (FvdepCore.Workflow.Check.disagreementText (.extra m)).utf8ByteSize > 65536 &&
          env.exit == .negative &&
          env.error.isNone &&
          (json.splitOn field).length == 2),
    ("status: §3's reason texts + §6's codes (U8 S2, J2)", fun _ =>
      let rt := FvdepCore.Workflow.Status.reasonText
      let rc := FvdepCore.Workflow.Status.reasonCode
      rt .noEntry == "no lock entry" &&
        rt .olderProfile == "the proof was checked under an older verification profile" &&
        rt (.stale [.implSources, .proofSources]) ==
          "lock entry is stale (the implementation sources, the proof sources)" &&
        rt .testEvidenceOnly == "test evidence only" &&
        rt (.disagree [.library]) ==
          "fvdep.lock and fvdep.toml disagree (the library commits differ)" &&
        rc .olderProfile == .staleReceipt &&
        rc (.stale []) == .staleReceipt &&
        rc .noEntry == .notDelivered &&
        rc .testEvidenceOnly == .notDelivered &&
        rc (.disagree []) == .notDelivered &&
        rc (.retracted ⟨"r", none⟩) == .retracted)]

def ioCases : List (String × IO Bool) :=
  [("status: no lock = every module `no lock entry`, exit 1, no source read (U8 S1)", do
      let r ← statusRun {} proofToml .absent
      return r ==
          (LockT.reads ++ ["out:NOT DELIVERED " ++ ref ++ ": no lock entry\n" ++ LockT.statusLine],
            some 1)),
    ("status: an empty manifest + no lock = the status line alone, exit 0 (U8 S1)", do
      let r ← statusRun {} CheckT.emptyToml .absent
      return r == (LockT.reads ++ ["out:" ++ LockT.statusLine], some 0)),
    ("status: a disagreement first = every module not delivered with it, exit 1, nothing else " ++
        "read (U8 S1, U2 P5)",
      do
      let other := "1123456789abcdef0123456789abcdef01234567"
      let r ← statusRun {} proofToml (.bytes (LockT.emptyLock other).toUTF8)
      let e ← statusRun {} CheckT.emptyToml (.bytes (LockT.emptyLock other).toUTF8)
      let d := "fvdep.lock and fvdep.toml disagree (the library commits differ)"
      return r ==
            (LockT.reads ++ ["out:NOT DELIVERED " ++ ref ++ ": " ++ d ++ "\n" ++ LockT.statusLine],
              some 1) &&
          e == (LockT.reads ++ ["out:" ++ d ++ "\n" ++ LockT.statusLine], some 1)),
    ("status: an older verification profile = its reason before any source read, exit 1 (U8 S1)", do
      match ← lockOf proofToml "fvdep/verification/0" with
      | none =>
        return false
      | some lk =>
        let r ← statusRun {} proofToml (.bytes lk)
        return r ==
            (LockT.reads ++
                ["out:NOT DELIVERED " ++ ref ++
                    ": the proof was checked under an older verification profile\n" ++
                    LockT.statusLine],
              some 1)),
    ("status: a current receipt = one capture of the modules, then C3's inputs (here: a module " ++
        "the pinned library lacks = exit 2, its line on stderr) (U8 S1)",
      do
      match ← lockOf proofToml FvdepCore.Judge.verification.id with
      | none =>
        return false
      | some lk =>
        let r ← statusRun {} proofToml (.bytes lk)
        return r ==
            (LockT.reads ++
                ["capture:Impl,Proof", "out:" ++ LockT.statusLine,
                  "err:infra schema: " ++ ref ++ " is no operation of library commit " ++
                    CheckT.pin ++
                    "\n"],
              some 2)),
    ("status: a failed capture = its stop, exit 2; --json: then the stop's envelope (U8 S1, J1)", do
      match ← lockOf proofToml FvdepCore.Judge.verification.id with
      | none =>
        return false
      | some lk =>
        let why := "Impl.lean is a link (never followed)"
        let r ← statusRun {} proofToml (.bytes lk) (.error why)
        let j ← statusRun { json := true } proofToml (.bytes lk) (.error why)
        return r ==
              (LockT.reads ++ ["capture:Impl,Proof", "err:infra io: " ++ why ++ "\n"], some 2) &&
            j ==
              (LockT.reads ++
                  ["capture:Impl,Proof", "err:infra io: " ++ why ++ "\n",
                    "bytes:" ++
                      envText ("{\"code\":\"io\",\"detail\":\"" ++ why ++ "\"}") "2"
                        "{\"disagreement\":null,\"modules\":[]}" "null"],
                some 2)),
    ("status --json: no lock + a disagreement = §6's status objects, the pin (U8 J2)", do
      let other := "1123456789abcdef0123456789abcdef01234567"
      let a ← statusRun { json := true } proofToml .absent
      let d ← statusRun { json := true } proofToml (.bytes (LockT.emptyLock other).toUTF8)
      let dt := "fvdep.lock and fvdep.toml disagree (the library commits differ)"
      return a ==
            (LockT.reads ++
                ["bytes:" ++
                    envText "null" "1"
                      ("{\"disagreement\":null,\"modules\":[" ++
                        moduleText "not_delivered" "no lock entry" ++
                        "]}")
                      pinQ],
              some 1) &&
          d ==
            (LockT.reads ++
                ["bytes:" ++
                    envText "null" "1"
                      ("{\"disagreement\":\"the library commits differ\",\"modules\":[" ++
                        moduleText "not_delivered" dt ++
                        "]}")
                      pinQ],
              some 1))]

end StatusT

namespace InitT

open FvdepCore

/-- `fvdep init` over scripted answers: the working directory `/p`, the guard's answer, Q2's
observation of `fvdep.toml`, the head snapshot, the replace's result. -/
def initRun (a : FvdepCore.Workflow.Init.Args) (guard : FvdepCore.Workflow.GuardObs := .held)
    (toml : Project.FileObs := .absent)
    (snap : Except FvdepCore.Library.Refusal Oracle.Snap := .ok (CheckT.snapOf .empty))
    (rep : Except String Unit := .ok ())
    (cache : Except String FvdepCore.Admit.Dest := .ok ⟨"/p", ["/c"]⟩) :
    List String × Option UInt32 :=
  StatusT.trace
    (fun
      | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
      | .workflow (.guard _) => .workflow (.guard guard)
      | .workflow (.dest _) => .workflow (.dest cache)
      | .file _ _ _ => .file toml
      | .snapshot _ _ => .snapshot snap
      | .replace _ _ => .replace rep
      | _ => .done)
    20 (FvdepCore.Workflow.Init.plan {} a)

def exists' : List String × Option UInt32 :=
  (["guard:/p", "read:fvdep.toml", "err:fvdep.toml already exists in /p.\n"], some 2)

def cases : List (String × (Unit → Bool)) :=
  [("init: a fresh head + an absent fvdep.toml = one replace, then the created line (U8 I1)",
      fun _ =>
      initRun {} ==
          (["guard:/p", "read:fvdep.toml", "replace", "out:Created fvdep.toml (proof required)\n"],
            some 0) &&
        initRun { development := true } ==
          (["guard:/p", "read:fvdep.toml", "replace",
              "out:Created fvdep.toml (development: test evidence accepted, never delivered)\n"],
            some 0)),
    ("init: the bytes = U3 T's canonical text of (the head, the policy, no module) (U8 I1)",
      fun _ =>
      match Ids.Commit.parse CheckT.pin with
      | none => false
      | some c =>
        FvdepCore.Manifest.printText ⟨c, .development, []⟩ ==
          "schema = 1\n\n[library]\ncommit = \"" ++ CheckT.pin ++
            "\"\n\n[policy]\nproof = \"development\"\n"),
    ("init: any entry at fvdep.toml = I1's refusal under the guard, no fetch, no replace (U8 I1)",
      fun _ =>
      initRun {} (toml := .bytes .empty) == exists' && initRun {} (toml := .tooLarge) == exists' &&
        initRun {} (toml := .nonregular .link) == exists' &&
        initRun {} (toml := .nonregular .fifo) == exists' &&
        initRun {} (toml := .fault "EIO") ==
          (["guard:/p", "read:fvdep.toml", "err:infra io: /p/fvdep.toml could not be read: EIO\n"],
            some 2)),
    ("init: a cache at or below fvdep.toml's or fvdep.lock's path = io before the fetch, no " ++
        "replace; a cache elsewhere in the directory = the created run (U8 I1, W1)",
      fun _ =>
      let at' (c f : String) : List String × Option UInt32 :=
        (["guard:/p", "read:fvdep.toml",
            "err:infra io: the cache directory " ++ c ++ " lies at the path of /p/" ++ f ++ "\n"],
          some 2)
      initRun {} (cache := .ok ⟨"/p", ["/p/fvdep.toml"]⟩) == at' "/p/fvdep.toml" "fvdep.toml" &&
        initRun {} (cache := .ok ⟨"/p", ["/c", "/p/fvdep.toml/library/v1"]⟩) ==
          at' "/p/fvdep.toml/library/v1" "fvdep.toml" &&
        initRun {} (cache := .ok ⟨"/p", ["/p/fvdep.lock"]⟩) == at' "/p/fvdep.lock" "fvdep.lock" &&
        initRun {} (cache := .ok ⟨"/p", ["/c", "/p/fvdep.lock/library"]⟩) ==
          at' "/p/fvdep.lock/library" "fvdep.lock" &&
        initRun {} (cache := .ok ⟨"/p", ["/p/cache", "/p/fvdep.tomlx", "/p/fvdep.lockx"]⟩) ==
          (["guard:/p", "read:fvdep.toml", "replace", "out:Created fvdep.toml (proof required)\n"],
            some 0) &&
        initRun {} (cache := .error "no cache") ==
          (["guard:/p", "read:fvdep.toml", "err:infra io: no cache\n"], some 2)),
    ("init: K1's refusal before any project file is read (U8 I1, K1)", fun _ =>
      initRun {} (guard := .busy) ==
        (["guard:/p", "err:" ++ FvdepCore.Workflow.Lock.busyLine ++ "\n"], some 2)),
    ("init: the head must be fresh — L6's fallback, a head never fetched, a failed fetch, " ++
        "another toolchain = their lines, exit 2, no replace (U8 I1)",
      fun _ =>
      let n := "Fetch failed: x. Last successful fetch: 2026-12-01T00:00:00Z."
      initRun {} (snap := .ok { CheckT.snapOf .empty with notice := some n }) ==
          (["guard:/p", "read:fvdep.toml", "err:" ++ n ++ "\n"], some 2) &&
        initRun {} (snap := .error (.never "x")) ==
          (["guard:/p", "read:fvdep.toml", "err:Fetch failed: x. Last successful fetch: never.\n"],
            some 2) &&
        initRun {} (snap := .error (.failed "x")) ==
          (["guard:/p", "read:fvdep.toml", "err:Fetch failed: x.\n"], some 2) &&
        (initRun {} (snap := .ok { CheckT.snapOf .empty with toolchain := "lean4:v0".toUTF8 })).2 ==
          some 2),
    ("init: a failed replace = §2's commit line, exit 2 (U8 I1, W1)", fun _ =>
      initRun {} (rep := .error "boom") ==
        (["guard:/p", "read:fvdep.toml", "replace",
            "err:Could not finish writing fvdep.toml: boom. " ++
              "Run \"fvdep status\" to see the state.\n"],
          some 2))]

end InitT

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
    20 (Workflow.Report.showPlan (fun _ => "") {} ⟨target, none⟩)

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
      20 (Workflow.Report.showPlan (fun _ => "") {} ⟨target, none⟩)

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
      (if cmd == "show" then Workflow.Report.showPlan (fun _ => "") {} ⟨"base64.encode", none⟩
      else Workflow.Report.briefPlan (fun _ => "") {} ⟨"base64.encode", none⟩)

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
    20 (Workflow.Report.briefPlan (fun _ => "") {} ⟨target, none⟩)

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
      20 (Workflow.Report.briefPlan (fun _ => "") {} ⟨target, none⟩)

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

namespace TransportT

open FvdepCore FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle

def ver (s : String) : EntryVersion := (EntryVersion.parse s).getD ⟨0, 0, 0⟩

def enc : ModuleId := (ModuleId.parse "base64.encode").getD defaultModule

def cm : Commit := (Commit.parse (String.ofList (List.replicate 40 'a'))).getD defaultCommit

def reg (v : String) : String :=
  "FvdepProofs.Registry.Base64.Encode.V" ++
    String.ofList (v.toList.map fun c => if c == '.' then '_' else c)

def loc (v : String) : String := reg v ++ ".compatible"

/-- tester-14's variants forest: siblings 1.1.0 + 1.2.0 under 1.0.0, 1.10.0 under 1.1.0, 1.3.0
open, 1.6.0 without a locator, 2.0.0 alone. -/
def ops : List Op :=
  [⟨enc, ver "1.0.0", none⟩, ⟨enc, ver "1.1.0", some ⟨ver "1.0.0", .proven, some (loc "1.1.0")⟩⟩,
    ⟨enc, ver "1.2.0", some ⟨ver "1.0.0", .proven, some (loc "1.2.0")⟩⟩,
    ⟨enc, ver "1.3.0", some ⟨ver "1.0.0", .«open», some (loc "1.3.0")⟩⟩,
    ⟨enc, ver "1.6.0", some ⟨ver "1.0.0", .«open», none⟩⟩,
    ⟨enc, ver "1.10.0", some ⟨ver "1.1.0", .proven, some (loc "1.10.0")⟩⟩, ⟨enc, ver "2.0.0", none⟩]

def tc : String := "leanprover/lean4:v4.35.0"

def feed (os : List Op := ops) : Feed :=
  { toolchain := tc
    notices := []
    operations := os
    profiles := []
    removed := [] }

def ns : List Node := nodesOf (feed) enc

def idx : FvdepCore.Index.IndexFile :=
  ⟨tc, ops.map fun o => ⟨o.id, o.version, "", [], o.compat.map fun c => ⟨c.version, c.status, []⟩⟩,
    [], [], none⟩

def bytesOf (f : Feed) : ByteArray := (Json.print f.toJson).push 0x0A

def up (v : String) : FvdepCore.Lifecycle.Step := ⟨.up, ver v⟩

def dn (v : String) : FvdepCore.Lifecycle.Step := ⟨.down, ver v⟩

def path (u v : String) : Option (List FvdepCore.Lifecycle.Step) := transportPath ns (ver u) (ver v)

def entry (v : String) (pm : List String := ["Proof"]) (proof : String := "Proof.encode_eq") :
    FvdepCore.Manifest.Entry :=
  { decl :=
      { module := enc
        version := ver v
        shape := some .fn
        kind := .proof
        impl := some "Impl.encode"
        proof := some proof
        adapter := none }
    implModules := ["Impl"]
    proofModules := pm }

/-- T3's outcome: the descriptor's bytes as text, else the stop's code + detail. -/
def desc (e : FvdepCore.Manifest.Entry) (u : String) (o : FvdepCore.Project.FileObs) : String :=
  match descriptorOf idx cm "/t" e (ver u) o with
  | .ok d => String.fromUTF8! d.bytes
  | .error st => st.code.spelling ++ ": " ++ st.detail

def pin : String := String.ofList (List.replicate 40 'a')

def src (m : String) (b : ByteArray) (imports : List String) : FvdepCore.Oracle.Src :=
  ⟨m, b, imports⟩

def b1 : ByteArray := "one".toUTF8

def big : ByteArray := ⟨Array.replicate 1048576 0⟩

def sel (roots : List String) (srcs : List FvdepCore.Oracle.Src) : String :=
  match selection cm roots srcs with
  | .ok xs => ", ".intercalate (xs.map (·.1))
  | .error st => st.code.spelling ++ ": " ++ st.detail

def helper : String := reg "1.1.0" ++ ".Helper"

def found : List FvdepCore.Oracle.Src :=
  [src (reg "1.1.0") b1 ["Fvdep.Registry.Base64.Encode.V1_1_0", helper],
    src "Fvdep.Registry.Base64.Encode.V1_1_0" b1 [], src helper b1 []]

def d12 : Descriptor :=
  ⟨enc, ver "1.1.0", ver "1.2.0", ["Proof"], [(up "1.1.0", loc "1.1.0"), (dn "1.2.0", loc "1.2.0")]⟩

def fnText : String :=
  "import Proof\nimport " ++ reg "1.1.0" ++ "\nimport " ++ reg "1.2.0" ++ "\n\n" ++
    "theorem FvdepTransport.proof : @Eq (type_of% @_root_.Fvdep.Base64.Encode.V1_2_0.encode) " ++
    "@_root_.Impl.encode @_root_.Fvdep.Base64.Encode.V1_2_0.encode :=\n  Eq.trans " ++
    "@_root_.Proof.encode_eq (Eq.trans @_root_." ++
    loc "1.1.0" ++
    " (Eq.symm @_root_." ++
    loc "1.2.0" ++
    "))\n"

def abiText : String :=
  "import Proof\nimport " ++ reg "1.1.0" ++ "\n\ntheorem FvdepTransport.proof : @Eq (type_of% " ++
    "(@_root_.Fvdep.Abi.V1_0_0.encoder @_root_.Fvdep.Base64.Encode.V1_1_0.encode)) " ++
    "@_root_.Impl.encode (@_root_.Fvdep.Abi.V1_0_0.encoder " ++
    "@_root_.Fvdep.Base64.Encode.V1_1_0.encode) :=\n  Eq.trans @_root_.Proof.encode_eq " ++
    "(congrArg " ++
    "@_root_.Fvdep.Abi.V1_0_0.encoder (Eq.symm @_root_." ++
    loc "1.1.0" ++
    "))\n"

def d01 : Descriptor := ⟨enc, ver "1.0.0", ver "1.1.0", ["Proof"], [(dn "1.1.0", loc "1.1.0")]⟩

def cases : List (String × (Unit → Bool)) :=
  [("transport: path between siblings = up, then down", fun _ =>
      path "1.1.0" "1.2.0" == some [up "1.1.0", dn "1.2.0"]),
    ("transport: path down two steps", fun _ =>
      path "1.0.0" "1.10.0" == some [dn "1.1.0", dn "1.10.0"]),
    ("transport: path up two steps", fun _ =>
      path "1.10.0" "1.0.0" == some [up "1.10.0", up "1.1.0"]),
    ("transport: path across subtrees", fun _ =>
      path "1.10.0" "1.2.0" == some [up "1.10.0", up "1.1.0", dn "1.2.0"]),
    ("transport: path over an open edge", fun _ => path "1.0.0" "1.3.0" == some [dn "1.3.0"]),
    ("transport: a path to an ancestor stops there", fun _ =>
      path "1.10.0" "1.1.0" == some [up "1.10.0"]),
    ("transport: no path from an unlisted version to itself", fun _ =>
      path "9.0.0" "9.0.0" == none),
    ("transport: no path between trees", fun _ => path "1.0.0" "2.0.0" == none),
    ("transport: no path from an unlisted version", fun _ => path "9.0.0" "1.1.0" == none),
    ("transport: the path to itself is empty", fun _ => path "1.1.0" "1.1.0" == some []),
    ("transport: an edge to an unlisted version is none", fun _ =>
      transportPath [⟨ver "1.0.0", none⟩, ⟨ver "1.1.0", some (ver "0.9.0", .proven)⟩] (ver "1.1.0")
          (ver "1.0.0") ==
        none),
    ("transport: an edge to a higher version is none", fun _ =>
      transportPath [⟨ver "1.0.0", some (ver "1.1.0", .proven)⟩, ⟨ver "1.1.0", none⟩] (ver "1.0.0")
          (ver "1.1.0") ==
        none),
    ("transport: origin unlisted", fun _ =>
      (originStop idx cm enc (ver "9.0.0")).map (·.detail) ==
        some s!"base64.encode@9.0.0 is no operation of library commit {pin}"),
    ("transport: origin listed", fun _ => (originStop idx cm enc (ver "1.0.0")).isNone),
    ("transport: feed absent", fun _ =>
      desc (entry "1.1.0") "1.0.0" .absent ==
        s!"schema: library commit {pin} holds no lifecycle-v1.json: proof_for needs it"),
    ("transport: feed over 1 MiB", fun _ =>
      desc (entry "1.1.0") "1.0.0" .tooLarge ==
        s!"schema: library commit {pin} holds a lifecycle-v1.json over 1 MiB"),
    ("transport: feed read fault", fun _ =>
      desc (entry "1.1.0") "1.0.0" (.fault "EIO") ==
        "io: /t/lifecycle-v1.json could not be read: EIO"),
    ("transport: feed outside schema 1", fun _ =>
      (desc (entry "1.1.0") "1.0.0" (.bytes "nope".toUTF8)).startsWith
        s!"schema: library commit {pin} holds a lifecycle-v1.json outside schema 1: "),
    ("transport: feed incoherent", fun _ =>
      desc (entry "1.1.0") "1.0.0"
          (.bytes
            (bytesOf
              (feed
                (ops.map fun o =>
                  if o.version == ver "1.1.0" then
                    { o with compat := o.compat.map fun c => { c with status := .«open» } }
                  else o)))) ==
        s!"schema: library commit {pin}'s lifecycle-v1.json disagrees with its index.json"),
    ("transport: no compat chain", fun _ =>
      desc (entry "2.0.0") "1.0.0" (.bytes (bytesOf feed)) ==
        s!"schema: base64.encode: 1.0.0 and 2.0.0 share no compat chain in library commit {pin}"),
    ("transport: a step without a locator", fun _ =>
      desc (entry "1.6.0") "1.0.0" (.bytes (bytesOf feed)) ==
        s!"schema: base64.encode@1.6.0's compat has no usable theorem in library commit {pin}"),
    ("transport: a name that is not plain", fun _ =>
      desc (entry "1.2.0" (proof := "Proof.«x y»")) "1.1.0" (.bytes (bytesOf feed)) ==
        "schema: Proof.«x y» is no plain name: proof_for cannot transport it"),
    ("transport: the descriptor's bytes", fun _ =>
      desc (entry "1.2.0" ["Proof", "Aux"]) "1.1.0" (.bytes (bytesOf feed)) ==
        "{\"from\":\"1.1.0\",\"id\":\"base64.encode\",\"proof_modules\":[\"Aux\",\"Proof\"]," ++
          "\"recipe\":\"fvdep/transport/1\",\"steps\":[{\"direction\":\"up\",\"theorem\":\"" ++
          loc "1.1.0" ++
          "\",\"version\":\"1.1.0\"},{\"direction\":\"down\",\"theorem\":\"" ++
          loc "1.2.0" ++
          "\",\"version\":\"1.2.0\"}],\"to\":\"1.2.0\"}\n"),
    ("transport: the proof modules' order never reaches the descriptor", fun _ =>
      desc (entry "1.2.0" ["Proof", "Aux"]) "1.1.0" (.bytes (bytesOf feed)) ==
        desc (entry "1.2.0" ["Aux", "Proof"]) "1.1.0" (.bytes (bytesOf feed))),
    ("transport: selection keeps the library proof sources in discovery order", fun _ =>
      sel [reg "1.1.0"] found == reg "1.1.0" ++ ", " ++ helper),
    ("transport: selection lacks an imported proof module", fun _ =>
      sel [reg "1.1.0"] (found.take 2) == s!"schema: library commit {pin} lacks {helper}"),
    ("transport: selection lacks a registry module (roots first)", fun _ =>
      sel [reg "1.1.0", reg "1.2.0"] (found.take 2) ==
        s!"schema: library commit {pin} lacks {reg "1.2.0"}"),
    ("transport: selection over the file cap", fun _ =>
      sel [reg "1.1.0"] [src (reg "1.1.0") (big.push 0) []] ==
        s!"io: library commit {pin}'s {reg "1.1.0"} has 1048577 bytes, over the 1 MiB file cap"),
    ("transport: selection over the total cap", fun _ =>
      sel [reg "1.1.0"]
          ((List.range 17).map fun k =>
            src (if k == 0 then reg "1.1.0" else reg "1.1.0" ++ s!".M{k}") big []) ==
        s!"io: library commit {pin}'s transport sources pass the 16 MiB total cap"),
    ("transport: proof files without a transport = the proof files", fun _ =>
      (proofFiles [("Proof", b1)] none).map (·.1) == ["Proof.lean"]),
    ("transport: proof files with a transport", fun _ =>
      (proofFiles [("Proof", b1)] (some ⟨d12, [(reg "1.1.0", b1)]⟩)).map (·.1) ==
        ["Proof.lean", "FvdepProofs/Registry/Base64/Encode/V1_1_0.lean", ".fvdep/transport"]),
    ("transport: a transport changes the proof sources' frame", fun _ =>
      Hash.frame "fvdep/proof-sources/1" (proofFiles [("Proof", b1)] none) !=
        Hash.frame "fvdep/proof-sources/1" (proofFiles [("Proof", b1)] (some ⟨d12, []⟩))),
    ("transport: the generated fn module", fun _ =>
      transportSource d12 "Impl.encode" "Proof.encode_eq" "Fvdep.Base64.Encode.V1_2_0.encode"
          none ==
        fnText),
    ("transport: the generated abi module", fun _ =>
      transportSource d01 "Impl.encode" "Proof.encode_eq" "Fvdep.Base64.Encode.V1_1_0.encode"
          (some "Fvdep.Abi.V1_0_0.encoder") ==
        abiText),
    ("transport: no step = rfl", fun _ => chainTerm [] == "rfl"),
    ("transport: a down step before another nests in parentheses", fun _ =>
      chainTerm [(dn "1.1.0", loc "1.1.0"), (dn "1.10.0", loc "1.10.0")] ==
        "Eq.trans (Eq.symm @_root_." ++ loc "1.1.0" ++ ") (Eq.symm @_root_." ++ loc "1.10.0" ++
          ")")]

end TransportT

/-! ## U11 T3 + T4: the transport stage (`transportWith`) + T5's `transported` -/

namespace TransportStageT

open FvdepCore FvdepCore.Ids FvdepCore.Workflow.Check FvdepCore.Lifecycle TransportT

/-- A run's effects + its value, each effect answered by `answer` (fuel-bounded). -/
def trace {α : Type} (answer : Eff → Response) : Nat → Plan α → List Eff × Option α
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let (es, r) := trace answer n (k (answer e))
    (e :: es, r)

def ctx : Ctx :=
  { dir := "/p"
    mf := ⟨cm, .required, []⟩
    lock := none
    snap := ⟨pin, "/t", none, .empty, .empty⟩
    index := idx
    entries := [] }

/-- The feed read answers `fo`; the discovery answers `cl`. -/
def answer (fo : FvdepCore.Project.FileObs) (cl : Except String (List FvdepCore.Oracle.Src)) :
    Eff → Response
  | .file _ _ _ => .file fo
  | .workflow (.closure _ _ _) => .workflow (.closure cl)
  | _ => .done

/-- The stage over one entry: its effects + its outcome (the transport's selected modules + its
descriptor's bytes, none, or the stop's code + detail). -/
def stage (e : FvdepCore.Manifest.Entry) (fo : FvdepCore.Project.FileObs)
    (cl : Except String (List FvdepCore.Oracle.Src)) : List String × String :=
  let (es, r) :=
    trace (answer fo cl) 8
      (transportWith ctx 3 e "s" (fun st => .pure (Except.error st)) fun tr => .pure (.ok tr))
  (es.map fun
      | .file d n c => s!"file {d} {n} {c}"
      | .workflow (.closure i t rs) => s!"closure {i} {t} {rs}"
      | _ => "other",
    match r with
    | some (.ok none) => "none"
    | some (.ok (some t)) =>
      ", ".intercalate (t.library.map (·.1)) ++ " | " ++ String.fromUTF8! t.descriptor.bytes
    | some (.error st) => st.code.spelling ++ ": " ++ st.detail
    | none => "fuel")

def forE (v u : String) : FvdepCore.Manifest.Entry := { entry v with proofFor := some (ver u) }

def found2 : List FvdepCore.Oracle.Src := found ++ [src (reg "1.2.0") b1 []]

def feedRead : String := s!"file /t lifecycle-v1.json {FvdepCore.Index.Command.feedCap}"

def cases : List (String × (Unit → Bool)) :=
  [("transport stage: no proof_for = no effect, no transport", fun _ =>
      stage (entry "1.2.0") .absent (.ok []) == ([], "none")),
    ("transport stage: an unlisted origin stops before any effect", fun _ =>
      stage (forE "1.2.0" "9.0.0") (.bytes (bytesOf feed)) (.ok found2) ==
        ([], s!"schema: base64.encode@9.0.0 is no operation of library commit {cm}")),
    ("transport stage: the feed's read, then its stop, no discovery", fun _ =>
      stage (forE "1.2.0" "1.1.0") .absent (.ok found2) ==
        ([feedRead],
          s!"schema: library commit {cm} holds no lifecycle-v1.json: proof_for needs it")),
    ("transport stage: the feed's read + one discovery over the steps' registry modules", fun _ =>
      stage (forE "1.2.0" "1.1.0") (.bytes (bytesOf feed)) (.ok found2) ==
        ([feedRead, s!"closure 3 /t {[reg "1.1.0", reg "1.2.0"]}"],
          ", ".intercalate [reg "1.1.0", helper, reg "1.2.0"] ++ " | " ++
            String.fromUTF8! (Descriptor.bytes d12))),
    ("transport stage: a failed discovery = io naming the subject", fun _ =>
      stage (forE "1.2.0" "1.1.0") (.bytes (bytesOf feed)) (.error "boom") ==
        ([feedRead, s!"closure 3 /t {[reg "1.1.0", reg "1.2.0"]}"], "io: s: the library: boom")),
    ("transport stage: the selection's stop after the discovery", fun _ =>
      (stage (forE "1.2.0" "1.1.0") (.bytes (bytesOf feed)) (.ok found)).2 ==
        s!"schema: library commit {cm} lacks {reg "1.2.0"}"),
    ("transported: none = the manifest's proof + no extra source", fun _ =>
      match
        transported none "Impl.encode" "Proof.encode_eq" `Fvdep.Base64.Encode.V1_2_0.encode
          none with
      | .ok (p, x) => p == "Proof.encode_eq" && x.isEmpty
      | .error _ => false),
    ("transported: a transport = FvdepTransport.proof + the library + T5's module", fun _ =>
      let lib := [(reg "1.1.0", b1)]
      match
        transported (some ⟨d12, lib⟩) "Impl.encode" "Proof.encode_eq"
          `Fvdep.Base64.Encode.V1_2_0.encode none with
      | .ok (p, x) =>
        p == "FvdepTransport.proof" && x.map (·.1) == [reg "1.1.0", "FvdepTransport"] &&
          x.getLast?.map (fun y => y.2.data) == some fnText.toUTF8.data
      | .error _ => false),
    ("transported: a spec or shape name that is no plain name = schema", fun _ =>
      let bad := Lean.Name.mkStr .anonymous "a b"
      let out (spec : Lean.Name) (shape : Option Lean.Name) : String :=
        match transported (some ⟨d12, []⟩) "Impl.encode" "Proof.encode_eq" spec shape with
        | .ok _ => "ok"
        | .error st => st.code.spelling ++ ": " ++ st.detail
      out bad none == "schema: «a b» is no plain name: proof_for cannot transport it" &&
        out `Fvdep.Base64.Encode.V1_2_0.encode (some bad) ==
          "schema: «a b» is no plain name: proof_for cannot transport it")]

end TransportStageT

/-! ## U8 C7 + C10: the differential arm's pure parts + the adapter's named files -/

namespace DiffT

open FvdepCore FvdepCore.Protocol FvdepCore.Evidence FvdepCore.Workflow
open FvdepCore.Workflow.Differential

def encodeSig : Sig := ⟨"encode", [.bytes], .plain .text⟩

/-- `s` occurs in `d`. -/
def has (d s : String) : Bool := (d.splitOn s).length > 1

/-- The adapter step's observation: frame `f`, the named files unchanged unless `after` says so. -/
def obs (out : String) (ended : AdapterEnd := .exited 0) (after : Option String := some "f")
    (diag : String := "") : AdapterObs := ⟨"f", after, ended, out.toUTF8, diag⟩

def reqs : List (List Val) := [[.bytes []], [.bytes [0]], [.bytes [1]]]

def oracle : List Reply := [.ok (.text []), .ok (.text "AA==".toList), .ok (.text "AQ==".toList)]

def good : String := "{\"ok\":\"\"}\n{\"ok\":\"AA==\"}\n{\"ok\":\"AQ==\"}\n"

def cmp (o : Obs) (c : Comparison) : Bool :=
  match o with
  | .compare "f" "encode" _ c' => c' == c
  | _ => false

def fault (o : Obs) (s : String) : Bool :=
  match o with
  | .infra .adapter d => has d "ad.py: " && has d s
  | _ => false

def run (o : AdapterObs) : List Obs := pair encodeSig ["ad.py", "x"] reqs oracle o

def lines (s : String) (whole : Bool) : List (List UInt8) :=
  (replyLines s.toUTF8 whole).map (·.toList)

def spec : FvdepCore.Sandbox.AdapterSpec :=
  { project := "/tmp/p"
    pathDirs := ["/tmp/bin", "/usr/bin"]
    requests := "/c/run/m0/adapter/requests"
    step := "/c/step"
    workBytes := limits.workBytes
    tmpBytes := limits.tmpBytes
    argv := helperArgs ["py", "a.py"] }

/-- The index of the first operation `p` holds of. -/
def at? (p : FvdepCore.Sandbox.Op → Bool) : Option Nat :=
  (FvdepCore.Sandbox.adapterOps spec).findIdx? p

def cases : List (String × (Unit → Bool)) :=
  [("differential: the helper reads its arguments — out/ made, stdin = the staged request " ++
        "lines, stdout = out/replies, the per-file cap one past 8 MiB, the adapter's argv (U8 C10)",
      fun _ =>
      (match FvdepIO.Step.plan (helperArgs ["py", "a.py"]) with
        | .ok r =>
          r.mkdirs == ["out"] && r.stdinPath == some "/fvdep/in/requests" &&
            r.stdoutPath == some "out/replies" &&
            r.fileBytes == some 8388609 &&
            r.argv == ["py", "a.py"]
        | .error _ => false) &&
        (match FvdepIO.Step.plan ["--stdin", "/etc/passwd", "--", "x"] with
        | .error _ => true
        | .ok _ => false) &&
        match
          FvdepIO.Step.plan ["--stdin", "/fvdep/in/requests", "--stdin", "/fvdep/in/requests"] with
        | .error _ => true
        | .ok _ => false),
    ("differential: the adapter step's limits pass T3's check (U8 C10)", fun _ =>
      limits.check == none && limits.fileCap == replyBytes + 1),
    ("differential: adapterArgs — both tmpfs before every host bind, the project + PATH " ++
        "directories read-only at their own paths, the requests at /fvdep/in/requests, cwd = " ++
        "the project, the environment = PATH + HOME (U8 C10)",
      fun _ =>
      let ops := FvdepCore.Sandbox.adapterOps spec
      let tmp := at? (· == .sizedTmpfs limits.tmpBytes "/tmp")
      let work := at? (· == .sizedTmpfs limits.workBytes "/fvdep/work")
      let proj := at? (· == .roBind "/tmp/p" "/tmp/p")
      let bin := at? (· == .roBind "/tmp/bin" "/tmp/bin")
      let args := FvdepCore.Sandbox.adapterArgs spec
      (match tmp, work, proj, bin with
        | some t, some w, some p, some b => t < p && t < b && w < p && w < b
        | _, _, _, _ => false) &&
        ops.contains (.roBind "/c/run/m0/adapter/requests" "/fvdep/in/requests") &&
        ops.contains (.roBind "/usr/bin" "/usr/bin") &&
        ops.contains (.chdir "/tmp/p") &&
        ops.contains (.setenv "PATH" "/tmp/bin:/usr/bin") &&
        ops.contains (.setenv "HOME" "/tmp") &&
        (ops.filter fun o => o matches .sizedTmpfs ..).length == 2 &&
        args.drop (args.length - (spec.argv.length + 2)) ==
          "--" :: FvdepCore.Sandbox.helper :: spec.argv),
    ("differential: PATH entries — absolute, plain components, outside /bin, /lib, /lib64, " ++
        "/tmp itself, /fvdep, /proc, /dev, /sys, not / (U8 C10)",
      fun _ =>
      ["/usr/bin", "/opt/tools/bin", "/bin2", "/usr/lib/x", "/tmp/a b"].all pathCandidate &&
        !(["", "/", "bin", "./x", "/bin", "/lib", "/lib64", "/usr/bin/", "/usr/./bin",
                "/usr/../bin", "//usr", "/fvdep", "/fvdep/step", "/tmp", "/proc", "/proc/self",
                "/dev", "/dev/shm", "/sys", "/sys/x"].any
            pathCandidate)),
    ("differential: an argv path names no file when absent, too long to exist, past a file, or " ++
        "a directory; a link, a special file, a cap, a fault = a refusal (U8 C10)",
      fun _ =>
      [FvdepCore.Phase.Refusal.unopened 2, .unopened 20, .unopened 36, .kind .directory,
              .kind .regular].all
          FvdepCore.Phase.unnamed &&
        !([FvdepCore.Phase.Refusal.unopened 40, .unopened 6, .unopened 13, .kind .fifo, .kind .link,
                .fileOver 2 1, .totalOver 2 1, .unread 5].any
            FvdepCore.Phase.unnamed)),
    ("differential: reply lines — LF-separated, a final LF ends the last line, a final fragment " ++
        "kept for a clean run alone (U8 C10)",
      fun _ =>
      lines "a\nb\n" true == ["a".toUTF8.toList, "b".toUTF8.toList] &&
        lines "a\nb" true == ["a".toUTF8.toList, "b".toUTF8.toList] &&
        lines "a\nb" false == ["a".toUTF8.toList] &&
        lines "" true == [] &&
        lines "\n" false == [[]]),
    ("differential: a clean run, every reply equal = one matched comparison per input, no fault " ++
        "(U8 C10, E7)",
      fun _ =>
      match run (obs good) with
      | [a, b, c] => cmp a .matched && cmp b .matched && cmp c .matched
      | _ => false),
    ("differential: a mismatch kept before a later invalid reply; the fault names that reply's " ++
        "input (U8 C10)",
      fun _ =>
      match run (obs "{\"ok\":\"x\"}\n{\"invalid\":\"no\"}\n") with
      | [a, b] => cmp a (.mismatch "\"x\"" "\"\"") && fault b "answered input [\"00\"] invalid (no)"
      | _ => false),
    ("differential: a clean run short of replies = the first unanswered input; one past = " ++
        "reply n+1 answers no request (U8 C10)",
      fun _ =>
      (match run (obs "{\"ok\":\"\"}\n") with
        | [a, b] => cmp a .matched && fault b "no reply to input [\"00\"]"
        | _ => false) &&
        match run (obs (good ++ "{\"ok\":\"\"}\n")) with
        | [_, _, _, d] => fault d "reply 4 answers no request"
        | _ => false),
    ("differential: a failed process = its end naming the first unanswered input (a cut last " ++
        "line dropped), + its stderr; after every input = its end alone (U8 C10)",
      fun _ =>
      (match run (obs "" (.exited 7) (diag := "boom")) with
        | [a] => fault a "exited with code 7 before replying to input [\"\"] (stderr: boom)"
        | _ => false) &&
        (match run (obs "{\"ok\":\"\"}\n{\"ok\":" .deadline) with
        | [a, b] =>
          cmp a .matched && fault b "passed its deadline of 60 seconds before replying to input"
        | _ => false) &&
        match run (obs good (.signaled 9)) with
        | [_, _, _, d] => fault d "was ended by signal 9 after replying to every input"
        | _ => false),
    ("differential: a failed process with every input answered + one more complete reply = its " ++
        "end after replying to every input (U8 C10)",
      fun _ =>
      match run (obs (good ++ "{\"ok\":\"\"}\n") (.exited 3)) with
      | [_, _, _, d] => fault d "exited with code 3 after replying to every input"
      | _ => false),
    ("differential: a fault of fvdep's own step (the oracle's evaluation, the adapter step) = " ++
        "sandbox_setup for a refused start, io for every other cause, never the effect's own " ++
        "code (U8 C7, C10)",
      fun _ =>
      let c := CheckT.ctxOf .development none
      let e : FvdepCore.Manifest.Entry := ⟨CheckT.declOf .differential, [], [], none⟩
      let stopOf : Check.E → Option FvdepCore.Workflow.Stop
        | .pure (.stop st) => some st
        | _ => none
      let ad (k : Infra) :=
        stopOf (Check.onAdapter c e "m@1" "x" ["ad.py"] encodeSig [] [] (.error ⟨k, "d"⟩))
      let ev (k : Infra) :=
        stopOf
          (Check.onEvaluate c 0 e "m@1" "x" ["ad.py"] encodeSig [] [] ByteArray.empty
            (.error ⟨k, "d"⟩))
      let io := FvdepCore.Workflow.Stop.infra .io "m@1: d"
      let setup := FvdepCore.Workflow.Stop.infra .sandboxSetup "m@1: d"
      [Infra.toolMissing, .adapter, .fetchFailed, .io].all
          (fun k => ad k == some io && ev k == some io) &&
        ad .sandboxSetup == some setup &&
        ev .sandboxSetup == some setup),
    ("differential: changed named files, replies past 8 MiB, a non-JSON line = their faults " ++
        "(U8 C10)",
      fun _ =>
      (match run (obs good (after := some "g")) with
        | [a] => fault a "the adapter's files changed during the check"
        | _ => false) &&
        (match run (obs good (after := none)) with
        | [a] => fault a "the adapter's files changed during the check"
        | _ => false) &&
        (match
          run
            ⟨"f", some "f", .exited 0, ByteArray.mk (Array.replicate (replyBytes + 1) 10), ""⟩ with
        | [a] => fault a "its replies passed 8388608 bytes"
        | _ => false) &&
        (match run (obs "not JSON\n") with
        | [a] => fault a "its reply to input [\"\"] is not JSON"
        | _ => false) &&
        match run (obs "not JSON\n" (diag := "noise")) with
        | [.infra .adapter d] => !has d "stderr"
        | _ => false),
    ("differential: every reply unsupported = the comparisons + the adapter's fault; an err " ++
        "against a value = a mismatch with a rejection; an ok value outside its encoding = a " ++
        "mismatch with its own J text (U8 C10, E7)",
      fun _ =>
      (match run (obs (String.join (List.replicate 3 "{\"unsupported\":true}\n"))) with
        | [a, b, c, d] =>
          cmp a .unsupported && cmp b .unsupported && cmp c .unsupported &&
            fault d "answered no input with a supported reply"
        | _ => false) &&
        (match run (obs "{\"err\":\"e\"}\n{\"ok\":\"AA==\"}\n{\"ok\":\"AQ==\"}\n") with
        | [a, b, c] => cmp a (.mismatch "a rejection" "\"\"") && cmp b .matched && cmp c .matched
        | _ => false) &&
        match run (obs "{\"ok\":5}\n{\"ok\":\"AA==\"}\n{\"ok\":\"AQ==\"}\n") with
        | [a, b, c] => cmp a (.mismatch "5" "\"\"") && cmp b .matched && cmp c .matched
        | _ => false)]

/-- `ln -s target path`. -/
def link (target : String) (path : System.FilePath) : IO Unit := do
  discard <| IO.Process.output { cmd := "ln", args := #["-s", target, path.toString] }

def ioCases : List (String × IO Bool) :=
  [("differential: the named files — normalized, the first capture of each path, absent + " ++
        "directories + escapes named none; a link at any component = a refusal naming it; the " ++
        "frame = H3's over argv + them (U8 C10)",
      do
      let dir ← IO.FS.createTempDir
      try
        IO.FS.createDirAll (dir / "inputs" / "walk")
        IO.FS.writeFile (dir / "a.py") "A"
        IO.FS.writeFile (dir / "inputs" / "x") "X"
        link "inputs" (dir / "lnk")
        link "a.py" (dir / "flink")
        let p := dir.toString
        let argv :=
          ["py", "a.py", "inputs/x", "inputs/./x", "inputs/walk/../x", "", "/abs", "../esc",
            "inputs", "a.py/x"]
        let ok ← FvdepIO.Snapshot.namedFiles p argv
        let viaLink ← FvdepIO.Snapshot.namedFiles p ["lnk/x"]
        let leafLink ← FvdepIO.Snapshot.namedFiles p ["flink"]
        let frame ← FvdepIO.Workflow.frameOf p argv
        let named : List (String × ByteArray) := [("a.py", "A".toUTF8), ("inputs/x", "X".toUTF8)]
        return (match ok with
            | .ok fs => fs.map (fun f => (f.1, f.2.toList)) == named.map fun f => (f.1, f.2.toList)
            | .error _ => false) &&
            (match viaLink with
            | .error d => has d "lnk" && has d "symbolic link"
            | .ok _ => false) &&
            (match leafLink with
            | .error d => has d "flink"
            | .ok _ => false) &&
            match frame with
            | .ok d => d == FvdepIO.Hash.digest .adapter (FvdepCore.Hash.adapterEntries argv named)
            | .error _ => false
      finally
        IO.FS.removeDirAll dir),
    ("differential: the usable PATH directories — each a directory reached through no link, the " ++
        "order kept, the rest left out (U8 C10)",
      do
      let dir ← IO.FS.createTempDir
      try
        IO.FS.createDirAll (dir / "bin")
        IO.FS.createDirAll (dir / "real")
        link "real" (dir / "lbin")
        IO.FS.writeFile (dir / "file") ""
        let d := dir.toString
        let got ←
          FvdepIO.Workflow.pathDirs
              (":".intercalate
                [d ++ "/bin", d ++ "/lbin", d ++ "/absent", d ++ "/file", d ++ "/lbin/x",
                  "/usr/bin", d ++ "/bin"])
        return got == [d ++ "/bin", "/usr/bin"]
      finally
        IO.FS.removeDirAll dir),
    ("differential: a named file over 1 MiB = a refusal naming it; at 1 MiB = captured (U8 C10)", do
      let dir ← IO.FS.createTempDir
      try
        IO.FS.writeBinFile (dir / "cap") (ByteArray.mk (Array.replicate 1048576 120))
        IO.FS.writeBinFile (dir / "over") (ByteArray.mk (Array.replicate 1048577 120))
        let cap ← FvdepIO.Snapshot.namedFiles dir.toString ["cap"]
        let over ← FvdepIO.Snapshot.namedFiles dir.toString ["over"]
        return (match cap with
            | .ok [(n, b)] => n == "cap" && b.size == 1048576
            | _ => false) &&
            match over with
            | .error d => has d "over" && has d "1048577"
            | .ok _ => false
      finally
        IO.FS.removeDirAll dir)]

end DiffT

namespace AdapterT

open FvdepCore FvdepCore.Protocol FvdepCore.Workflow.Adapter

def encodeSig : Sig := ⟨"encode", [.bytes], .plain .text⟩

def decodeSig : Sig := ⟨"decode", [.text], .option .bytes⟩

def compareSig : Sig := ⟨"compare", [.version, .version], .plain .ordering⟩

def parseSig : Sig := ⟨"parse", [.text], .option .version⟩

def line (s : String) : ByteArray := s.toUTF8

def isOk (r : Except ReplyFault AdapterReply) (v : Val) : Bool :=
  match r with
  | .ok (.ok w) => w == v
  | _ => false

def isFault (r : Except ReplyFault AdapterReply) (f : ReplyFault) : Bool :=
  match r with
  | .error g => g == f
  | _ => false

def isReply (r : Except ReplyFault AdapterReply) (a : AdapterReply) : Bool :=
  match r with
  | .ok b => b == a
  | _ => false

/-- Every launch signature. -/
def launchSigs : List Sig :=
  [encodeSig, decodeSig, ⟨"encodeUrl", [.bytes], .plain .text⟩,
    ⟨"decodeUrl", [.text], .option .bytes⟩, parseSig, compareSig]

def cases : List (String × (Unit → Bool)) :=
  [("adapter: the four forms — ok at the result type, err, unsupported, invalid (U8 C10)", fun _ =>
      isOk (decodeReply encodeSig (line "{\"ok\":\"Zm9v\"}")) (.text "Zm9v".toList) &&
        isOk (decodeReply decodeSig (line "{\"ok\":\"666f6f\"}")) (.bytes [0x66, 0x6f, 0x6f]) &&
        isOk (decodeReply compareSig (line " {\"ok\" : \"lt\"} ")) (.ordering .lt) &&
        isReply (decodeReply decodeSig (line "{\"err\":\"bad padding\"}")) .err &&
        isReply (decodeReply encodeSig (line "{\"err\":\"\"}")) .err &&
        isReply (decodeReply encodeSig (line "{\"unsupported\":true}")) .unsupported &&
        isReply (decodeReply encodeSig (line "{\"invalid\":\"unknown op\"}"))
          (.invalid "unknown op")),
    ("adapter: an ok value outside its encoding = foreign (compared); outside §8's forms = " ++
        "notReply (another key, two keys, unsupported false) (U8 C10)",
      fun _ =>
      isReply (decodeReply decodeSig (line "{\"ok\":\"6g\"}")) (.foreign (.str "6g")) &&
        isReply (decodeReply encodeSig (line "{\"ok\":5}")) (.foreign (.int 5)) &&
        isFault (decodeReply encodeSig (line "{\"result\":\"Zm9v\"}")) .notReply &&
        isFault (decodeReply encodeSig (line "{\"err\":\"x\",\"ok\":\"y\"}")) .notReply &&
        isFault (decodeReply encodeSig (line "{\"unsupported\":false}")) .notReply &&
        isFault (decodeReply encodeSig (line "[\"ok\"]")) .notReply),
    ("adapter: not JSON = notJson (a bare word, a repeated key, an empty line, 33 levels) (U8 C10)",
      fun _ =>
      isFault (decodeReply encodeSig (line "not JSON")) .notJson &&
        isFault (decodeReply encodeSig (line "{\"ok\":\"a\",\"ok\":\"b\"}")) .notJson &&
        isFault (decodeReply encodeSig (line "")) .notJson &&
        isFault
          (decodeReply encodeSig
            (line (String.join (List.replicate 33 "[") ++ String.join (List.replicate 33 "]"))))
          .notJson),
    ("adapter: the reply profile — a 98,304-character string read whole; a line at 1 MiB read, " ++
        "one byte more = overCap (U8 C10)",
      fun _ =>
      let long := String.ofList (List.replicate 98304 'X')
      let reply := "{\"ok\":\"Zm9v\"}"
      let pad (n : Nat) := reply ++ String.ofList (List.replicate (n - reply.utf8ByteSize) ' ')
      isOk (decodeReply encodeSig (line ("{\"ok\":\"" ++ long ++ "\"}"))) (.text long.toList) &&
        isOk (decodeReply encodeSig (line (pad 1048576))) (.text "Zm9v".toList) &&
        isFault (decodeReply encodeSig (line (pad 1048577))) .overCap),
    ("adapter: base64.encode's requests — every single byte, lengths 0–4 + 255, distinct, each " ++
        "decoding back (U8 C9)",
      fun _ =>
      let rs := of encodeSig
      let lens :=
        rs.filterMap fun
          | [.bytes b] => some b.length
          | _ => none
      (List.range 256).all (fun b => rs.contains [.bytes [b.toUInt8]]) &&
        [0, 1, 2, 3, 4, 255].all lens.contains &&
        rs.all (fun xs => decodesBack encodeSig xs) &&
        rs.length == rs.eraseDups.length),
    ("adapter: every launch signature — requests decode back, ≥ 1 nonempty value per argument, " ++
        "the same list twice (U8 C9)",
      fun _ =>
      launchSigs.all fun sig =>
        let rs := of sig
        rs.all (fun xs => decodesBack sig xs) && rs == of sig &&
          (List.range sig.args.length).all fun i =>
            rs.any fun xs =>
              match xs.getD i (.nat 0) with
              | .bytes [] | .text [] | .utf16 [] => false
              | _ => true),
    ("adapter: a two-argument signature = per-coordinate edges against a partner + seeded " ++
        "tuples (U8 C9)",
      fun _ =>
      let rs := of compareSig
      let ex := exampleVersions.map Val.version
      ex.all (fun v => rs.contains [v, partner .version] && rs.contains [partner .version, v]) &&
        rs.length > 2 * ex.length)]

end AdapterT

namespace OracleT

open Lean FvdepCore FvdepCore.Ids FvdepCore.Protocol FvdepCore.Oracle FvdepCore.Index

def op (s : String) : Option (ModuleId × EntryVersion) :=
  match Target.parse s with
  | some (.op m v) => some (m, v)
  | _ => none

def trialM : ModuleId × EntryVersion := (op "trial.weight_mix@1.0.0").getD (Core.modId, ⟨0, 0, 0⟩)

def specName : Name := `Fvdep.Trial.WeightMix.V1_0_0.foldPulse

/-- An entry value as Lean elaborates it (`Module.mk id version spec [] none none`). -/
def entryVal (id ver : String) (spec : Name) : Expr :=
  mkAppN (.const ``Fvdep.Registry.Types.V1.Module.mk [])
    #[toExpr id, toExpr ver, toExpr spec, toExpr ([] : List Name), toExpr (none : Option Name),
      toExpr (none : Option String)]

def entryDecl (v : Expr) (kind : Export.Kind := .defn) : Export.Decl :=
  ⟨`Fvdep.Registry.Trial.WeightMix.V1_0_0.entry, kind, [], .sort .zero, some v⟩

def mods : List Name := [`Fvdep.Registry.Trial.WeightMix.V1_0_0, `Fvdep.Trial.WeightMix.V1_0_0]

def entryOk (r : Except Why Name) (n : Name) : Bool :=
  match r with
  | .ok x => x == n
  | .error _ => false

def entryWhy (r : Except Why Name) :
    Option Why := match r with
  | .ok _ => none
  | .error w => some w

def isIncons : Option Why → Bool
  | some (.inconsistent _) => true
  | _ => false

/-- The effect kinds of a plan run whose effects get `answer` (fuel-bounded) + its result. -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let name :=
      match e with
      | .project _ => "project"
      | .file _ _ _ => "file"
      | .parse _ => "parse"
      | .snapshot _ _ => "snapshot"
      | .closure _ _ => "closure"
      | .view _ _ => "view"
      | .leanexport _ _ _ => "export"
      | .stdin _ => "stdin"
      | .evaluate _ _ _ _ => "evaluate"
      | .outBytes _ => "out"
      | .err _ => "err"
      | .out _ => "stdout"
      | _ => "other"
    let (es, r) := trace answer n (k (answer e))
    (name :: es, r)

def tc : ByteArray := (FvdepCore.Index.Command.toolchain ++ "\n").toUTF8

def snap (index : ByteArray) (notice : Option String := none) : Snap :=
  ⟨"0123456789abcdef0123456789abcdef01234567", "/t", notice, tc, index⟩

def emptyIndex : ByteArray :=
  ("{\"notices\":[],\"operations\":[],\"removed\":[],\"schema\":1,\"toolchain\":\"" ++
      FvdepCore.Index.Command.toolchain ++
      "\"}\n").toUTF8

def answering (s : Snap) (seen : FvdepCore.Project.Seen := .ancestors []) : Eff → Response
  | .project _ => .project seen
  | .snapshot _ _ => .snapshot (.ok s)
  | .err _ => .done
  | _ => .done

def runOracle (t : String) (answer : Eff → Response) : List String × Option UInt32 :=
  match Target.parse t with
  | some tgt => trace answer 50 (FvdepCore.Oracle.Command.plan (fun _ => "") {} tgt none)
  | none => ([], none)

def cases : List (String × (Unit → Bool)) :=
  [("oracle: target grammar — an operation needs its version; a profile = U10 C1's id + its " ++
        "entry version",
      fun _ =>
      ["trial.weight_mix@1.0.0", "base64.decode_url@12.0.3"].all (fun t => (op t).isSome) &&
        ["trial.weight_mix", "TRIAL.weight_mix@1.0.0", "trial.weight__mix@1.0.0",
              "trial.0mix@1.0.0", "trial.weight_0mix@1.0.0", "trial.weight_mix@01.0.0",
              "trial.weight_mix@1.0.0-rc.1", "trial.weight_mix@1.0.0@2.0.0", "@1.0.0", "",
              "npm:@1.0", "npm:pkg@", ":pkg@1", "NPM:x@1", "npm:a b@1", "npm:base64-js@1.5.1",
              "npm:@scope/name@2.0.0", "crates:base64@0.22.1#std", "npm:x@1@01.0.0",
              "npm:x@1#Bad@1.0.0"].all
          (fun t => (Target.parse t).isNone) &&
        [("npm:base64-js@1.5.1@1.0.0", "npm:base64-js@1.5.1", "1.0.0"),
              ("npm:@scope/name@2.0.0@1.2.3", "npm:@scope/name@2.0.0", "1.2.3"),
              ("crates:base64@0.22.1#std@1.0.0", "crates:base64@0.22.1#std", "1.0.0")].all
          fun (t, p, v) =>
          match Target.parse t, Ids.EntryVersion.parse v with
          | some x, some ev => x == .profile p ev && x.text == t
          | _, _ => false),
    ("oracle: E5 — the expanded size counts each let value at every use, stops past the budget",
      fun _ =>
      let leaf : Expr := .lit (.natVal 1)
      let app := Expr.app leaf leaf
      let twice : Expr := .letE `x (.sort .zero) app (.app (.bvar 0) (.bvar 0)) false
      FvdepCore.Oracle.within 3 app [] == some 0 && FvdepCore.Oracle.within 2 app [] == none &&
        FvdepCore.Oracle.within 10 twice [] == some 0 &&
        FvdepCore.Oracle.within 9 twice [] == none &&
        FvdepCore.Oracle.within 1 (.bvar 7) [] == some 0),
    ("oracle: E3 — the entry's record names the target + S.<fn> inside M's closure", fun _ =>
      let (m, v) := trialM
      entryOk (entrySpec 1000 m v mods [entryDecl (entryVal "trial.weight_mix" "1.0.0" specName)])
          specName &&
        entryWhy
            (entrySpec 3 m v mods [entryDecl (entryVal "trial.weight_mix" "1.0.0" specName)]) ==
          some .budget &&
        isIncons
          (entryWhy
            (entrySpec 1000 m v mods [entryDecl (entryVal "trial.other" "1.0.0" specName)])) &&
        isIncons
          (entryWhy
            (entrySpec 1000 m v mods [entryDecl (entryVal "trial.weight_mix" "4.0.0" specName)])) &&
        isIncons
          (entryWhy
            (entrySpec 1000 m v mods
              [entryDecl (entryVal "trial.weight_mix" "1.0.0" `Fvdep.Trial.Other.V1_0_0.f)])) &&
        isIncons
          (entryWhy
            (entrySpec 1000 m v mods
              [entryDecl (entryVal "trial.weight_mix" "1.0.0" specName) .«opaque»])) &&
        isIncons
          (entryWhy
            (entrySpec 1000 m v [`Fvdep.Registry.Trial.WeightMix.V1_0_0]
              [entryDecl (entryVal "trial.weight_mix" "1.0.0" specName)])) &&
        isIncons (entryWhy (entrySpec 1000 m v mods []))),
    ("oracle: E4 — the spec's type through sigOf; a non-definition or another type refused",
      fun _ =>
      let int : Expr := .const ``Int []
      let ty : Expr :=
        .forallE `a int (.forallE `b int (.app (.const ``Option [.zero]) int) .default) .implicit
      let d (k : Export.Kind) (t : Expr) : Export.Decl := ⟨specName, k, [], t, none⟩
      (match specSig specName [d .defn ty] with
        | .ok sig => sig == ⟨"foldPulse", [.int, .int], .option .int⟩
        | .error _ => false) &&
        (match specSig specName [d .defn (.const ``Bool [])] with
        | .error .cannotCarry => true
        | _ => false) &&
        (match specSig specName [d .thm ty] with
        | .error (.inconsistent _) => true
        | _ => false)),
    ("oracle: E2 — a closure module without its source is inconsistent, even under a digest " ++
        "of the rest",
      fun _ =>
      let h (b : ByteArray) : String := toString b.size
      let i : IndexFile := ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩
      let M : Name := `Fvdep.Registry.Trial.WeightMix.V1_0_0
      let srcM : Src :=
        ⟨"Fvdep.Registry.Trial.WeightMix.V1_0_0", "x".toUTF8, ["Fvdep.Trial.Missing"]⟩
      let srcN : Src := ⟨"Fvdep.Trial.Missing", "y".toUTF8, []⟩
      let part : String := h (FvdepCore.Index.Assemble.entryFrame (factsOf [srcM]) M)
      let whole : String := h (FvdepCore.Index.Assemble.entryFrame (factsOf [srcM, srcN]) M)
      let o (d : String) : Operation :=
        ⟨(op "trial.weight_mix@1.0.0").map (·.1) |>.getD Core.modId, ⟨1, 0, 0⟩, d, [], none⟩
      (coherence h FvdepCore.Index.Command.toolchain i (o part) M [srcM]).isSome &&
        coherence h FvdepCore.Index.Command.toolchain i (o whole) M [srcM, srcN] == none &&
        (coherence h FvdepCore.Index.Command.toolchain i (o whole) M [srcN]).isSome),
    ("oracle: V2 — lines by offsets (CRLF kept, a final fragment counts), staging + budgets",
      fun _ =>
      let sig : Sig := ⟨"f", [.nat], .plain .nat⟩
      let b := "{\"op\":\"f\",\"args\":[1]}\r\n\nx\n{\"op\":\"f\",\"args\":[2]}".toUTF8
      (match FvdepCore.Oracle.Command.stageFrom {} sig b 0 {} with
        | .ok st =>
          st.reqs.reverse.map (· == .valid) == [true, false, false, true] &&
            st.staged == "n:1\nn:2\n" &&
            st.stagedBytes == 8
        | .error _ => false) &&
        (match FvdepCore.Oracle.Command.stageFrom { stagingBytes := 7 } sig b 0 {} with
        | .error .staging => true
        | _ => false) &&
        (match FvdepCore.Oracle.Command.stageFrom { batchBytes := 20 } sig b 0 {} with
        | .error .batch => true
        | _ => false)),
    ("oracle: the driver = its imports + W's two texts after their import lines + main", fun _ =>
      let d := FvdepCore.Oracle.Driver.driverText `Fvdep.Registry.Trial.WeightMix.V1_0_0 specName
      d.startsWith
          ("import «Fvdep».«Registry».«Trial».«WeightMix».«V1_0_0»\n" ++
            "import Fvdep.Semver.Version.V1_0_0\n") &&
        (d.splitOn "\nimport ").length == 2 &&
        (d.splitOn "namespace FvdepCore.Oracle.Wire").length == 2 &&
        (d.splitOn
              ("(«FvdepCore».«Oracle».«Wire».«answer» " ++
                "(@«Fvdep».«Trial».«WeightMix».«V1_0_0».«foldPulse»)")).length ==
          2),
    ("oracle: an unknown target, a profile, a bad index → one stderr line, exit 2, stdin unread",
      fun _ =>
      let s := snap emptyIndex
      runOracle "trial.weight_mix@1.0.0" (answering s) ==
          (["project", "snapshot", "err"], some 2) &&
        runOracle "npm:x@1@1.0.0" (answering s) == (["project", "snapshot", "err"], some 2) &&
        runOracle "trial.weight_mix@1.0.0" (answering (snap "{bad".toUTF8)) ==
          (["project", "snapshot", "err"], some 2)),
    ("oracle: a served head's notice goes first; another toolchain is refused before index.json",
      fun _ =>
      runOracle "a.b@1.0.0" (answering (snap emptyIndex (some "Fetch failed: x."))) ==
          (["project", "snapshot", "err", "err"], some 2) &&
        runOracle "a.b@1.0.0" (answering { snap emptyIndex with toolchain := "x".toUTF8 }) ==
          (["project", "snapshot", "err"], some 2)),
    ("oracle: a project's manifest is read + parsed before the snapshot; a refusal stops there",
      fun _ =>
      let ans : Eff → Response
        | .project _ => .project (.ancestors [("/p", .file)])
        | .file _ _ _ => .file (.bytes "schema = [\n".toUTF8)
        | .parse _ => .parse (.error (.syntax 1 9 "x"))
        | _ => .done
      runOracle "a.b@1.0.0" ans == (["project", "file", "parse", "err"], some 2))]

/-- Q4: the embedded list = W0's two modules, each text = its file's bytes as built (a stale
embedding fails; the ledger's `StepSource` reads the same list). -/
def ioCases : List (String × IO Bool) :=
  [("oracle: Q4 — the driver embeds Protocol/Types.lean + Oracle/Wire.lean exactly", do
      let es := FvdepCore.Oracle.Driver.embedded
      let same ←
        es.allM fun m => do
            return m.2 == (← IO.FS.readFile ⟨(m.1.toString.replace "." "/") ++ ".lean"⟩)
      return same && es.map (·.1) == [`FvdepCore.Protocol.Types, `FvdepCore.Oracle.Wire])]

end OracleT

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

namespace ProfileCheckT

open Lean FvdepCore FvdepCore.Protocol FvdepCore.Oracle FvdepCore.Workflow

def sigStep : Sig := ⟨"step", [.nat], .plain .nat⟩

def sigComb : Sig := ⟨"combine", [.nat, .nat], .plain .nat⟩

def sigRead : Sig := ⟨"read", [.utf16], .option .bytes⟩

def sigText : Sig := ⟨"t", [.text], .plain .text⟩

def nat (n : Nat) : Val := .nat n

/-- A sample step's output: the count line + each record's two lines. -/
def out (s : Nat) (recs : List (List Val × Reply)) : String :=
  toString s ++ "\n" ++
    String.join (recs.map fun r => Wire.encodeArgs r.1 ++ "\n" ++ Wire.resultLine r.2 ++ "\n")

def readOk (sig : Sig) (w : Nat) (b : String) (rs : List (List Val × Reply)) : Bool :=
  match SampleRead.read sig w b.toUTF8 with
  | .ok xs => xs == rs
  | .error _ => false

def readFault (sig : Sig) (w : Nat) (b : ByteArray) (f : SampleRead.Fault) : Bool :=
  match SampleRead.read sig w b with
  | .error g => g == f
  | .ok _ => false

def stepRecs : List (List Val × Reply) :=
  [([nat 0], .ok (nat 0)), ([nat 2], .ok (nat 22)), ([nat 1], .ok (nat 11))]

/-- A profile operation `name` with `devs` deviations (witness `M.w<j>`). -/
def opOf (name : String) (devs : Nat) : Index.Registry.ProfileOp :=
  { name
    api := ""
    contract := ""
    model := `M.model
    modelSays := ""
    domain := `M.domain
    domainSays := ""
    input := `M.input
    output := `M.output
    adapterSays := ""
    samples := `M.samples
    claim := `M.claim
    deviations :=
      (List.range devs).map fun j =>
        ⟨s!"d{j}", "", `M.guard, `M.behaviour, Name.str `M s!"w{j}", `M.dclaim⟩ }

def scope : String := ProfileCheck.scopeLine ++ "\n"

/-- The loop's effects as texts: each sample step's rank, each adapter step's rank + batch, the
writes. -/
def traceL (answer : FvdepCore.Eff → FvdepCore.Response) :
    Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .workflow (.evaluate i _ _ _ _) => [s!"eval:{i}"]
      | .workflow (.adapter i _ _ b) => [s!"adapter:{i}:" ++ Index.Command.textOfBytes b]
      | .workflow (.closure i _ rs) => [s!"closure:{i}:" ++ ",".intercalate rs]
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | _ => []
    let (ws, r) := traceL answer n (k (answer e))
    (w ++ ws, r)

def obs (replies : String) (ended : AdapterEnd := .exited 0) : AdapterObs :=
  ⟨"f", some "f", ended, replies.toUTF8, "fixture stopped"⟩

/-- Each step answers by its rank: the sample step's output, the adapter's observation. -/
def answerL (samples : Nat → Except Cause String) (adapter : Nat → Except Cause AdapterObs) :
    FvdepCore.Eff → FvdepCore.Response
  | .workflow (.evaluate i _ _ _ _) => .workflow (.evaluate ((samples i).map (·.toUTF8)))
  | .workflow (.adapter i _ _ _) => .workflow (.adapter (adapter i))
  | _ => .done

def ops2 : List (Index.Registry.ProfileOp × Part) :=
  [(opOf "step" 1, ⟨sigStep, `M.model, "evaluate step"⟩),
    (opOf "combine" 0, ⟨sigComb, `M.model, "evaluate combine"⟩)]

def samples2 : Nat → Except Cause String
  | 0 => .ok (out 2 stepRecs)
  | 1 => .ok (out 1 [([nat 1, nat 2], .ok (nat 5))])
  | _ => .error ⟨.io, "no such step"⟩

def loopRun (lim : Check.Limits) (samples : Nat → Except Cause String)
    (adapter : Nat → Except Cause AdapterObs) (ops : List (Index.Registry.ProfileOp × Part)) :
    List String × Option UInt32 :=
  traceL (answerL samples adapter) 40
    (ProfileCheck.loop lim "p@1.0.0" `M "/v" "/d" ["python3", "a.py"] 0 {} ops)

def req (op : String) (args : List Nat) : String :=
  "{\"args\":[" ++ ",".intercalate (args.map toString) ++ "],\"op\":\"" ++ op ++ "\"}\n"

def stepBatch : String := req "step" [0] ++ req "step" [2] ++ req "step" [1]

/-- A plan run over ProfileReportT's snapshot (no project, the head), T1 + K2 answered. -/
def planRun (target : String) (argv : Option (List String)) : List String × Option UInt32 :=
  match ProfileReportT.snap2, Package.ProfileRef.parse target with
  | some s, some r =>
    traceL
      (fun
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .workflow (.closure _ _ _) => .workflow (.closure (.error "gone"))
        | _ => .done)
      20 (ProfileCheck.plan (fun _ => "") {} ⟨r, none, argv⟩)
  | _, _ => ([], none)

def targetOf (s : String) : Option Index.ProfileRow :=
  (Package.ProfileRef.parse s).bind (ProfileCheck.checkTarget ProfileReportT.rows)

def cases : List (String × (Unit → Bool)) :=
  [("profile check C6: the reader accepts the count + s + w records (unary, binary, optional)",
      fun _ =>
      readOk sigStep 1 (out 2 stepRecs) stepRecs &&
        readOk sigComb 0 (out 1 [([nat 1, nat 2], .ok (nat 5))]) [([nat 1, nat 2], .ok (nat 5))] &&
        readOk sigRead 0 (out 2 [([.utf16 [65]], .ok (.bytes [42])), ([.utf16 []], .err)])
          [([.utf16 [65]], .ok (.bytes [42])), ([.utf16 []], .err)]),
    ("profile check C6: the reader's refusals in reading order (count, ends, malformed, after)",
      fun _ =>
      readFault sigStep 0 (out 0 []).toUTF8 .count && readFault sigStep 0 "4097\n".toUTF8 .count &&
        readFault sigStep 0 "02\nn:0\nok n:0\n".toUTF8 .count &&
        readFault sigStep 0 "00001\n".toUTF8 .count &&
        readFault sigStep 0 "1".toUTF8 .count &&
        readFault sigStep 0 ByteArray.empty .count &&
        readFault sigStep 1 (out 2 (stepRecs.take 2)).toUTF8 (.ends 3) &&
        readFault sigStep 0 "1\nn:0".toUTF8 (.ends 1) &&
        readFault sigStep 0 "1\nn:0\nok n:0".toUTF8 (.ends 1) &&
        readFault sigStep 0 "1\nt:00\nok n:0\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "1\nt:00".toUTF8 (.ends 1) &&
        readFault sigStep 0 "1\nn:0\nmalformed\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "1\nn:0\nok n:0\n\n".toUTF8 .after &&
        readFault sigStep 0 (out 1 (stepRecs.take 2)).toUTF8 .after &&
        readFault sigStep 0 ⟨#[0x31, 0x0A, 0xFF, 0x0A, 0x6F, 0x6B, 0x0A]⟩ (.malformed 1) &&
        readFault sigComb 0 "1\nn:1\nok n:5\n".toUTF8 (.malformed 1) &&
        readFault sigRead 0 "1\nu:0041\nok n:1\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "1\nn:01\nok n:1\n".toUTF8 (.malformed 1) &&
        readFault sigStep 0 "4096\n".toUTF8 (.ends 1)),
    ("profile check C6: emit = the count + per input its W1 line + the model's W2 line " ++
        "(samples, " ++
        "then witnesses; one value | a pair; optional results); the reader takes it back",
      fun _ =>
      Sample.emit (fun (x : Nat) => x + 1) [0, 2] [9] ==
          "2\nn:0\nok n:1\nn:2\nok n:3\nn:9\nok n:10\n" &&
        Sample.emit (fun (a b : Nat) => a + 2 * b) [(1, 2), (4, 0)] [(0, 3)] ==
          "2\nn:1 n:2\nok n:5\nn:4 n:0\nok n:4\nn:0 n:3\nok n:6\n" &&
        Sample.emit (fun (x : List UInt16) => if x == [65] then some ([42] : List UInt8) else none)
            ([[65], []] : List (List UInt16)) [] ==
          "2\nu:0041\nok b:2a\nu:\nerr\n" &&
        readOk sigComb 1 (Sample.emit (fun (a b : Nat) => a + 2 * b) [(1, 2), (4, 0)] [(0, 3)])
          [([nat 1, nat 2], .ok (nat 5)), ([nat 4, nat 0], .ok (nat 4)),
            ([nat 0, nat 3], .ok (nat 6))]),
    ("profile check C6: the driver names emit, the model, the samples + each witness in record " ++
        "order, quoted; sampleEmbedded = V3's modules + Sample",
      fun _ =>
      let t := Driver.sampleText `M.N `M.N.model `M.N.samples [`M.N.w1, `M.N.w0]
      (t.splitOn
              ("out.putStr («FvdepCore».«Oracle».«Sample».«emit» (@«M».«N».«model») " ++
                "(@«M».«N».«samples») [(@«M».«N».«w1»), (@«M».«N».«w0»)])")).length ==
          2 &&
        t.startsWith "import «M».«N»\nimport Fvdep.Semver.Version.V1_0_0\n" &&
        ((Driver.sampleText `M.N `M.N.model `M.N.samples []).splitOn
              "(@«M».«N».«samples») [])").length ==
          2 &&
        Driver.sampleEmbedded.map (·.1) ==
          [`FvdepCore.Protocol.Types, `FvdepCore.Oracle.Wire, `FvdepCore.Oracle.Sample]),
    ("profile check C1: one entry — a version = that row (either area), none = the current " ++
        "published, else the current preview (never past an emptied latest version)",
      fun _ =>
      ((targetOf "npm:a@1").map (toString ·.version)) == some "1.2.0" &&
        ((targetOf "npm:a@1").map (·.area)) == some .published &&
        ((targetOf "npm:a@1@1.1.0").map (·.area)) == some .preview &&
        (targetOf "npm:b@1").isNone &&
        ((targetOf "npm:b@1@1.0.0").map (toString ·.version)) == some "1.0.0" &&
        ((targetOf "npm:b@1@1.1.0").map (·.operations.length)) == some 0 &&
        (targetOf "npm:c@1").isNone),
    ("profile check C5: unknown, emptied + no adapter stop before any discovery; a known target " ++
        "with an adapter starts K2's discovery of [M, W's version module]",
      fun _ =>
      planRun "npm:zz@1" (some ["a"]) ==
          (["err:unknown target npm:zz@1: the library snapshot " ++ CheckT.pin ++
                " does not list it\n"],
            some 2) &&
        planRun "npm:b@1@1.1.0" (some ["a"]) ==
          (["err:npm:b@1@1.1.0 lists no operations\n"], some 2) &&
        planRun "npm:a@1" none == (["err:" ++ ProfileCheck.noAdapter ++ "\n"], some 2) &&
        planRun "npm:a@1" (some ["a"]) ==
          (["closure:0:Fvdep.Registry.Profiles.Npm.A.V1_2_0,Fvdep.Semver.Version.V1_0_0",
              "err:infra io: npm:a@1@1.2.0: the library: gone\n"],
            some 2)),
    ("profile check C5: every comparison matches = MODEL MATCHES with the supported count; the " ++
        "scope line once an adapter step was asked",
      fun _ =>
      loopRun {} samples2
          (fun
            | 0 => .ok (obs "{\"ok\":0}\n{\"ok\":22}\n{\"ok\":11}\n")
            | _ => .ok (obs "{\"ok\":5}\n"))
          ops2 ==
        (["eval:0", "adapter:0:" ++ stepBatch, "eval:1", "adapter:1:" ++ req "combine" [1, 2],
            "out:MODEL MATCHES p@1.0.0 (4 inputs)\n", "err:" ++ scope],
          some 0)),
    ("profile check C5: the first mismatch per operation, record order, exit 1; an unsupported " ++
        "reply = no comparison",
      fun _ =>
      loopRun {} samples2
            (fun
              | 0 => .ok (obs "{\"ok\":99}\n{\"ok\":98}\n{\"ok\":11}\n")
              | _ => .ok (obs "{\"ok\":7}\n"))
            ops2 ==
          (["eval:0", "adapter:0:" ++ stepBatch, "eval:1", "adapter:1:" ++ req "combine" [1, 2],
              "out:MODEL DIFFERS p@1.0.0 step: input [0]: package 99, model 0\n" ++
                "MODEL DIFFERS p@1.0.0 combine: input [1,2]: package 7, model 5\n",
              "err:" ++ scope],
            some 1) &&
        (loopRun {} samples2
              (fun
                | 0 => .ok (obs "{\"unsupported\":true}\n{\"ok\":22}\n{\"ok\":11}\n")
                | _ => .ok (obs "{\"ok\":5}\n"))
              ops2).1.contains
          "out:MODEL MATCHES p@1.0.0 (3 inputs)\n"),
    ("profile check C5: an adapter fault stops the run (exit 2), the earlier mismatch lines " ++
        "kept " ++
        "(this operation's too), no later step",
      fun _ =>
      loopRun {} samples2
            (fun
              | 0 => .ok (obs "{\"ok\":99}\n{\"ok\":22}\n{\"ok\":11}\n")
              | _ => .ok (obs "" (.exited 9)))
            (ops2 ++ [(opOf "later" 0, ⟨sigStep, `M.model, "evaluate later"⟩)]) ==
          (["eval:0", "adapter:0:" ++ stepBatch, "eval:1", "adapter:1:" ++ req "combine" [1, 2],
              "out:MODEL DIFFERS p@1.0.0 step: input [0]: package 99, model 0\n",
              "err:" ++ scope ++
                "infra adapter: p@1.0.0 combine: adapter python3: exited with code 9 before " ++
                "replying to input [1,2] (stderr: fixture stopped)\n"],
            some 2) &&
        loopRun {} samples2 (fun _ => .ok (obs "{\"ok\":99}\nnot JSON\n")) ops2 ==
          (["eval:0", "adapter:0:" ++ stepBatch,
              "out:MODEL DIFFERS p@1.0.0 step: input [0]: package 99, model 0\n",
              "err:" ++ scope ++
                "infra adapter: p@1.0.0 step: adapter python3: its reply to input [2] is not " ++
                "JSON\n"],
            some 2)),
    ("profile check C5: fvdep's own faults — the sample step's (no scope line, no adapter), the " ++
        "reader's, a request outside the profile, the batch cap, the adapter step's setup",
      fun _ =>
      loopRun {} (fun _ => .error ⟨.sandboxSetup, "bwrap refused"⟩) (fun _ => .ok (obs "")) ops2 ==
          (["eval:0", "err:infra sandbox_setup: p@1.0.0 step: bwrap refused\n"], some 2) &&
        loopRun {} (fun _ => .ok "0\n") (fun _ => .ok (obs "")) ops2 ==
          (["eval:0",
              "err:infra io: p@1.0.0 step: the sample step's output has no sample count " ++
                "from 1 to 4096\n"],
            some 2) &&
        loopRun {} (fun _ => .ok (out 1 [([.text (List.replicate 65537 'a')], .ok (.text ['b']))]))
            (fun _ => .ok (obs "")) [(opOf "t" 0, ⟨sigText, `M.model, "evaluate t"⟩)] ==
          (["eval:0",
              "err:infra io: p@1.0.0 t: sample input 1 is outside the adapter protocol's " ++
                "request profile\n"],
            some 2) &&
        loopRun { oracle := { requestBytes := 10 } } samples2 (fun _ => .ok (obs "")) ops2 ==
          (["eval:0", "err:infra io: p@1.0.0 step: the requests pass 10 bytes\n"], some 2) &&
        loopRun {} samples2 (fun _ => .error ⟨.sandboxSetup, "no userns"⟩) ops2 ==
          (["eval:0", "adapter:0:" ++ stepBatch,
              "err:" ++ scope ++ "infra sandbox_setup: p@1.0.0 step: no userns\n"],
            some 2)),
    ("profile check C6: the plain-name guard refuses a samples or witness name with a numeric " ++
        "component, an empty one or a non-name component",
      fun _ =>
      ProfileCheck.plainRefs [opOf "step" 2] &&
        !ProfileCheck.plainRefs [{ opOf "step" 0 with samples := .num `M 1 }] &&
        !ProfileCheck.plainRefs
            [{ opOf "step" 1 with deviations := [⟨"d", "", `M.g, `M.b, .anonymous, `M.c⟩] }] &&
        !ProfileCheck.plainRefs [{ opOf "step" 0 with samples := Name.str `M "a b" }]),
    ("profile check C5: the grammar — target, --check + --project in any order before --, argv " ++
        "verbatim after it; --check required, -- needs a token, one --project",
      fun _ =>
      let ok (args : List String) : Bool := (Cli.profileArgs args).isSome
      ok ["profile", "npm:a@1", "--check"] && ok ["profile", "--check", "npm:a@1"] &&
        ok ["profile", "npm:a@1", "--check", "--project", "d", "--", "x"] &&
        ok ["--project", "d", "profile", "npm:a@1", "--check", "--", "--check"] &&
        !ok ["profile", "npm:a@1"] &&
        !ok ["profile", "npm:a@1", "--check", "--"] &&
        !ok ["profile", "npm:a@1", "--check", "--project", "--"] &&
        !ok ["profile", "npm:a@1", "--check", "--project", "--", "--", "x"] &&
        ok ["profile", "npm:a@1", "--check", "--project", "./--", "--", "x"] &&
        !ok ["profile", "npm:a@1", "--check", "--check"] &&
        !ok ["--project", "d", "profile", "npm:a@1", "--check", "--project", "e"] &&
        !ok ["profile", "npm:p@1#A", "--check"] &&
        !ok ["profile", "--check"] &&
        ((Cli.profileArgs ["profile", "npm:a@1", "--check", "--", "x", "--project", "y"]).bind
            (·.argv)) ==
          some ["x", "--project", "y"] &&
        ((Cli.profileArgs ["profile", "npm:a@1", "--check", "--project", "d"]).bind (·.project)) ==
          some "d")]

/-- Q4: the sample driver's embedded list = V3's modules + Sample, each text = its file's bytes as
built. -/
def ioCases : List (String × IO Bool) :=
  [("profile check C6: Q4 — the sample driver embeds Types, Wire + Sample exactly", do
      let es := FvdepCore.Oracle.Driver.sampleEmbedded
      es.allM fun m => do
          return m.2 == (← IO.FS.readFile ⟨(m.1.toString.replace "." "/") ++ ".lean"⟩))]

end ProfileCheckT

/-! ## U5b L2: the library store + git (residues `git`, `library-store`) -/

namespace LibraryR

open FvdepCore.Library FvdepCore.Project

/-- git 2.53.0's lines measured per class (U5b-L2: `tools/vflab-run bash tools/git-probe.sh`). -/
def transportLines : List String :=
  ["fatal: '/w/gone' does not appear to be a git repository",
    "fatal: Could not read from remote repository.",
    "fatal: couldn't find remote ref refs/heads/main",
    "fatal: unable to access 'https://nonexistent.invalid/x.git/': Could not resolve host: " ++
      "nonexistent.invalid",
    "fatal: unable to access 'https://127.0.0.1:1/x.git/': Failed to connect to 127.0.0.1 port " ++
      "1 after 0 ms: Could not connect to server",
    "ssh: Could not resolve hostname nonexistent.invalid: Name or service not known\r",
    "ssh: connect to host 127.0.0.1 port 1: Connection refused\r",
    "fatal: unable to look up nonexistent.invalid (port 9418) (Name or service not known)",
    "fatal: unable to connect to 127.0.0.1:", "fatal: unable to get password from user"]

def receivedLines : List String :=
  ["error: object 10b02062df2d8cd0581e07dfafa73e829b0e98d8: badFilemode: contains bad file modes",
    "fatal: fsck error in packed object", "fatal: index-pack failed",
    "fatal: remote error: upload-pack: not our ref 0123456789abcdef0123456789abcdef01234567",
    "remote: fatal: '/w/gone' does not appear to be a git repository",
    "fatal: the remote end hung up unexpectedly", "fatal: early EOF", ""]

def errIs {α : Type} (r : Except FvdepCore.Library.Refusal α) (msg : String) : Bool :=
  match r with
  | .error e => e.line == msg
  | .ok _ => false

def strErrIs {α : Type} (r : Except String α) (msg : String) : Bool :=
  match r with
  | .error e => e == msg
  | .ok _ => false

def entry (path : String) (dir : Bool := false) : TreeEntry :=
  if dir then ⟨modeTree, .tree, List.replicate 40 98, none, path⟩
  else ⟨modeFile, .blob, List.replicate 40 97, some 1, path⟩

def cases (seed : UInt64) : List (String × (Unit → Bool)) :=
  [("library: transport = a line git prints before any object arrives; the rest + server text " ++
        "never",
      fun _ =>
      transportLines.all transportLine && !receivedLines.any transportLine &&
        transport ("x\n".toUTF8 ++ (transportLines.headD "").toUTF8) &&
        !transport ("\n".intercalate receivedLines).toUTF8),
    ("library: the first nonblank stderr line, CR dropped, scrubbed + escaped (§1)", fun _ =>
      firstLine "/s" "\n  \nfatal: x\r\nsecond\n".toUTF8 == some "fatal: x" &&
        firstLine "/s" "\x1b[2Jboom\tz".toUTF8 == some "\\u001B[2Jboom\\tz" &&
        firstLine "/s" " \n\n".toUTF8 == none),
    ("library: a source's userinfo never reaches a diagnostic (its spelling redacted, each copy " ++
        "masked)",
      fun _ =>
      let src := "file://user:" ++ "pw@h/x"
      scrub src s!"fatal: '{src}' does not appear" == "fatal: 'file://***@h/x' does not appear" &&
        scrub src ("token user:" ++ "pw here") == "token *** here" &&
        scrub "/local/a@b" "at /local/a@b" == "at /local/a@b" &&
        userinfo ("u@h:" ++ "p") == some "u" &&
        userinfo "https://h/p" == none &&
        (LibraryT.tokens seed 200 "ab:x".toList).all fun t =>
          let u := t ++ ":" ++ t
          let s := "https://" ++ u ++ "@h/p"
          ((scrub s s!"fatal: '{s}' with {u} and {s}").splitOn u).length == 1),
    ("library: git's environment — L3's eight names, HOME = the private repository; SSH keeps " ++
        "the caller's HOME + agent",
      fun _ =>
      gitEnv "/src" "/r.git" (some "/bin") (some "/home") (some "/sock") ==
          ["PATH=/bin", "LC_ALL=C", "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null",
            "GIT_TERMINAL_PROMPT=0", "GIT_ASKPASS=", "SSH_ASKPASS=", "HOME=/r.git"] &&
        gitEnv "h:p" "/r.git" none (some "/home") (some "/sock") ==
          ["LC_ALL=C", "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null",
            "GIT_TERMINAL_PROMPT=0", "GIT_ASKPASS=", "SSH_ASKPASS=", "HOME=/home",
            "SSH_AUTH_SOCK=/sock"] &&
        isSsh "ssh://h/p" &&
        isSsh "u@h:p" &&
        isSsh "git+ssh://h/p" &&
        !isSsh "https://h/p" &&
        !isSsh "file:///p" &&
        !isSsh "/p"),
    ("library: L3's fetch argv — each config its own element, the source + refspec last", fun _ =>
      let a := fetchArgs "/r.git" "/src" none
      a.take 28 == fetchConfig.flatMap (fun c => ["-c", c]) &&
        a.drop 28 ==
          ["-C", "/r.git", "fetch", "--depth=1", "--atomic", "--no-tags", "--no-prune",
            "--no-recurse-submodules", "--no-auto-maintenance", "--no-write-commit-graph",
            "--no-write-fetch-head", "--refmap=", "--", "/src",
            "+refs/heads/main:refs/fvdep/head"] &&
        (fetchArgs "/r.git" "/src" (some "ab")).getLast? == some "+ab:refs/fvdep/pin" &&
        initArgs "/r.git" == ["init", "--bare", "-q", "--template=", "/r.git"] &&
        (subArgs "/r" "c" "Fvdep").getLast? == some "Fvdep" &&
        !((topArgs "/r" "c" ++ subArgs "/r" "c" "Fvdep" ++ batchArgs "/r" ++ typeArgs "/r" "x" ++
                revArgs "/r" "x" ++
                chainArgs "/r").any
            fun x => x == "fetch" || x == "init")),
    ("library: L3's history fetch argv — a path whole, a URL as the remote `fvdep` named by -c " ++
        "alone, commits only; the server's line about a filter it ignores is no reason",
      fun _ =>
      let flags :=
        ["--atomic", "--no-tags", "--no-prune", "--no-recurse-submodules", "--no-auto-maintenance",
          "--no-write-commit-graph", "--no-write-fetch-head", "--refmap=", "--"]
      let settings := fetchConfig.flatMap fun c => ["-c", c]
      let refs := "+refs/heads/main:refs/fvdep/main"
      historyArgs "/r.git" "/src" ==
          settings ++ ["--no-lazy-fetch", "-C", "/r.git", "fetch"] ++ flags ++ ["/src", refs] &&
        historyArgs "/r.git" "https://h/p" ==
          settings ++
            ["-c", "remote.fvdep.url=https://h/p", "-c", "remote.fvdep.promisor=true", "-c",
              "remote.fvdep.partialclonefilter=tree:0", "--no-lazy-fetch", "-C", "/r.git", "fetch",
              "--filter=tree:0"] ++
            flags ++
            ["fvdep", refs] &&
        chainArgs "/r.git" ==
          ["--no-replace-objects", "--no-lazy-fetch", "-C", "/r.git", "rev-list", "--first-parent",
            "--max-parents=0", "refs/fvdep/main"] &&
        firstLine "/s" (unfiltered ++ "\nfatal: early EOF\n").toUTF8 == some "fatal: early EOF" &&
        firstLine "/s" (unfiltered ++ "\r\n").toUTF8 == none),
    ("library: the listings combine into one entry list (each root directory once)", fun _ =>
      let top := [entry "Fvdep" true, entry "index.json", entry "FvdepProofs" true]
      let fv := [entry "Fvdep" true, entry "Fvdep/A.lean"]
      combine top [("Fvdep", fv), ("FvdepProofs", [entry "FvdepProofs" true])] ==
          [entry "Fvdep" true, entry "Fvdep/A.lean", entry "index.json",
            entry "FvdepProofs" true] &&
        combine [entry "Fvdep"] [("Fvdep", fv)] == [entry "Fvdep"]),
    ("library: path bytes counted over every printed record — at the cap accepted, one byte " ++
        "over refused at that record",
      fun _ =>
      let caps : Caps := { pathTotal := 12 }
      listedRefusal caps [entry "Fvdep" true, entry "Fvdep" true, entry "ab"] == none &&
        listedRefusal caps [entry "Fvdep" true, entry "Fvdep" true, entry "abc"] ==
          some "exceeds the limit of 12 path bytes at abc"),
    ("library: --limit names (fetchSeconds, lockSeconds, gitBytes, treeEntries, snapshotBytes)",
      fun _ =>
      let l : Limits := {}
      (l.set "fetchSeconds" 2).map (·.fetchSeconds) == some 2 &&
        (l.set "lockSeconds" 1).map (·.lockSeconds) == some 1 &&
        (l.set "gitBytes" 192).map (·.gitBytes) == some 192 &&
        (l.set "treeEntries" 9).map (·.caps.entries) == some 9 &&
        (l.set "snapshotBytes" 7).map (·.caps.totalBytes) == some 7 &&
        l.set "pathBytes" 1 == none),
    ("library: cat-file's requests + the reply length parseBatch accepts", fun _ =>
      let plan : List Blob := [⟨"a", [97, 98], 3⟩, ⟨"b", [99], 0⟩]
      (batchInput plan).toList == [97, 98, 0, 99, 0] &&
        batchBytes plan == (batchHeader [97, 98] 3).length + 4 + (batchHeader [99] 0).length + 1),
    ("library: UTC text of a second count (epoch, leap day, year ends) + Doc.isUtc on " ++
        "generated counts",
      fun _ =>
      utcText 0 == "1970-01-01T00:00:00Z" && utcText 951782400 == "2000-02-29T00:00:00Z" &&
        utcText 1767225599 == "2025-12-31T23:59:59Z" &&
        utcText 4107542400 == "2100-03-01T00:00:00Z" &&
        utcText 253402300799 == "9999-12-31T23:59:59Z" &&
        (List.range 300).all fun i =>
          FvdepCore.Doc.isUtc (utcText ((seed.toNat * (i + 7919)) % 253402300800))),
    ("library: head.json read back — a record of this store's key, else damaged (decoded, " ++
        "another source)",
      fun _ =>
      let k := String.ofList (List.replicate 64 'a')
      let h : Head := ⟨String.ofList (List.replicate 40 'c'), "2026-11-20T08:00:00Z", k⟩
      (match recordOf k (headText h) with
        | .ok h' => h' == h
        | .error _ => false) &&
        strErrIs (recordOf (String.ofList (List.replicate 64 'b')) (headText h))
          "head.json names another source" &&
        strErrIs (recordOf k "{".toUTF8) "head.json is no head record")]

/-- `git` with a neutral configuration (no user or system config, an identity, no hooks). -/
def git (repo : System.FilePath) (args : Array String) : IO String := do
  let o ←
    IO.Process.output
        { cmd := "git"
          args :=
            #["-C", repo.toString, "-c", "user.name=t", "-c", "user.email=t@t.invalid", "-c",
                "core.hooksPath=/dev/null", "-c", "commit.gpgSign=false"] ++
              args
          env := #[("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_CONFIG_NOSYSTEM", some "1")] }
  unless o.exitCode == 0 do
    throw (IO.userError s!"git {args}: {o.stderr}")
  return o.stdout

def commitAll (src : System.FilePath) (msg : String) : IO String := do
  discard <| git src #["add", "-A"]
  discard <| git src #["commit", "-qm", msg]
  return FvdepCore.Index.Assemble.trimText (← git src #["rev-parse", "HEAD"])

/-- A fixture library at `src`: the required files + a file outside the roots (`first`), then one
more module (`second`). -/
def library (src : System.FilePath) : IO (String × String) := do
  IO.FS.createDirAll src
  discard <| git src #["init", "-q", "-b", "main"]
  Snapshot.put src "lakefile.lean" "-- fixture\n".toUTF8
  Snapshot.put src "lean-toolchain" (FvdepCore.Index.Command.toolchain ++ "\n").toUTF8
  Snapshot.put src "index.json" "{}\n".toUTF8
  Snapshot.put src "Fvdep.lean" "import Fvdep.Registry\n".toUTF8
  Snapshot.put src "Fvdep/Registry.lean" "-- registry\n".toUTF8
  Snapshot.put src "outside.txt" "not a root\n".toUTF8
  let first ← commitAll src "one"
  Snapshot.put src "Fvdep/Second.lean" "-- second\n".toUTF8
  return (first, ← commitAll src "two")

def withTmp (f : System.FilePath → IO Bool) : IO Bool := do
  let d ← IO.FS.createTempDir
  try
    f d
  finally
    Snapshot.rmTree d

def store (d src : System.FilePath) (l : Limits := {}) (program := "git") :
    IO FvdepIO.Library.Store := FvdepIO.Library.Store.of (d / "cache") src.toString l program

/-- An executable shell script. -/
def script (path : System.FilePath) (body : String) : IO Unit := do
  IO.FS.writeFile path ("#!/bin/sh\n" ++ body)
  IO.setAccessRights path
      { user := { read := true, write := true, execution := true }
        group := { read := true, execution := true } }

def mode (p : System.FilePath) : IO String := do
  return FvdepCore.Index.Assemble.trimText
      (← IO.Process.output { cmd := "stat", args := #["-c", "%a", p.toString] }).stdout

def bytesOf (p : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile p).toList

def isError (r : Except FvdepCore.Library.Refusal FvdepIO.Library.Served) (needle : String) :
    Bool := match r with
  | .error e => (e.line.splitOn needle).length > 1
  | .ok _ => false

def libraryFiles : List String :=
  ["lakefile.lean", "lean-toolchain", "index.json", "Fvdep.lean", "Fvdep/Registry.lean",
    "Fvdep/Second.lean"]

/-- One read of `/proc/<pid>/stat`: gone or a zombie = stopped (an existence check before it races
the reaping). -/
def procStopped (pid : Nat) : IO Bool := do
  try
    let text ← IO.FS.readFile s!"/proc/{pid}/stat"
    return ((text.splitOn ") ").getLastD "").startsWith "Z"
  catch _ =>
    return true

/-- `p` polled every 100 ms, at most `n` times + once more. -/
def within (n : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:n] do
    if ← p then
      return true
    IO.sleep 100
  p

/-- U5b L3's interrupt forwarding: `fvdep-dev library fetch` (a head fetch of a fixture library)
started through `FvdepIO.Git.spawn` (every signal at its default whatever this process ignores: a
gate's background stage ignores SIGINT + SIGQUIT; its own group), its shell running `pre` first;
git = a stub first on `PATH` whose fetch starts a helper (`sleep`), records `<own pid> <helper pid>`
+ waits. Once recorded: each signal of `quiet` (ignored by `pre`) → after 500 ms the subject + the
stub still run; then `sig` → the subject ends by `sig` + the stub's leader + helper stop. A failed
check prints its name. -/
def interrupt (sig : UInt32) (pre : String := "") (quiet : List UInt32 := []) : IO Bool :=
  withTmp fun d => do
    let src := d / "src"
    let _ ← library src
    let log := d / "pids"
    let real :=
      FvdepCore.Index.Assemble.trimText
        (← IO.Process.output { cmd := "sh", args := #["-c", "command -v git"] }).stdout
    IO.FS.createDirAll (d / "bin")
    script (d / "bin" / "git")
        ("for a in \"$@\"; do if [ \"$a\" = fetch ]; then sleep 300 & echo \"$$ $!\" > '" ++
          log.toString ++
          "'; wait; exit 1; fi; done\nexec '" ++
          real ++
          "' \"$@\"\n")
    let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
    let path := (d / "bin").toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
    let body :=
      pre ++ "exec >\"$1/out\" 2>\"$1/err\" && cd \"$1\" && " ++
        "exec prlimit --core=1:1 \"$2\" library fetch"
    let env := #[s!"FVDEP_CACHE={d / "cache"}", s!"FVDEP_LIBRARY_URL={src}", s!"PATH={path}"]
    let argv := #["sh", "-c", body, "sh", d.toString, dev.toString]
    let .ok #[pid, o, e] ← FvdepIO.Git.spawn "sh" argv env "" |
      do
        IO.eprintln s!"  interrupt {sig}: the subject did not start"
        return false
    discard <| FvdepIO.Sys.Native.close o.toUInt32
    discard <| FvdepIO.Sys.Native.close e.toUInt32
    let readPids : IO (List Nat) := do
      try
        let text ← IO.FS.readFile log
        return ((FvdepCore.Index.Assemble.trimText text).splitOn " ").filterMap String.toNat?
      catch _ =>
        return []
    let started ←
      within 600
          (do
            return (← readPids).length == 2)
    let pids ← readPids
    let leader := pids.getD 0 0
    let helper := pids.getD 1 0
    let mut quietOk := true
    if started && !quiet.isEmpty then
      for q in quiet do
        discard <| FvdepIO.Spawn.kill pid.toUInt32 q
      IO.sleep 500
      quietOk := !(← procStopped pid) && !(← procStopped leader)
    if started then
      discard <| FvdepIO.Spawn.kill pid.toUInt32 sig
    let ended ← within 300 (procStopped pid)
    unless ended do
      discard <| FvdepIO.Spawn.kill pid.toUInt32 9
    let r ← FvdepIO.Git.reap pid.toUInt32
    let bySig :=
      match r with
      | .ok #[1, s] => s == sig.toNat
      | _ => false
    let leaderStopped ← within 100 (procStopped leader)
    let helperStopped ← within 100 (procStopped helper)
    -- A stub that outlived the subject is still unreaped: its pids name it alone.
    if started && !(leaderStopped && helperStopped) then
      discard <| FvdepIO.Git.killGroup leader.toUInt32 9
    let checks :=
      [("started", started), ("quiet", quietOk), ("ended", ended), ("signal", bySig),
        ("leader", started && leaderStopped), ("helper", started && helperStopped)]
    let err ←
      try
        IO.FS.readFile (d / "err")
      catch _ =>
        pure ""
    for (n, ok) in checks do
      unless ok do
        IO.eprintln s!"  interrupt {sig}: {n} failed (reaped {r}; stderr {repr err})"
    return checks.all (·.2)

def ioCases : List (String × IO Bool) :=
  [("spawn: killGroup refuses 0, 1, a value read as negative + the caller's own group (EINVAL; " ++
        "a group leader by setsid: a job's PID namespace shows the caller's group as 0)",
      do
      let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
      let o ←
        IO.Process.output
            { cmd := "setsid", args := #["-w", dev.toString, "library", "killgroup", "self"] }
      return (← FvdepIO.Git.killGroup 0 0) matches .error 22 &&
          (← FvdepIO.Git.killGroup 1 0) matches .error 22 &&
          (← FvdepIO.Git.killGroup 0x80000000 0) matches .error 22 &&
          o.stdout == "refused 22\n"),
    ("library: a head fetch publishes the roots' blobs (0644) + `.complete`, records the head, " ++
        "removes its temps",
      withTmp fun d => do
        let src := d / "src"
        let (_, second) ← library src
        let s ← store d src
        match ← FvdepIO.Library.snapshot s none with
        | .error _ =>
          return false
        | .ok sv =>
          let same ←
            libraryFiles.allM fun (f : String) => do
                let shown ← git src #["show", s!"{second}:{f}"]
                return (← bytesOf (sv.tree / f)) == shown.toUTF8.toList
          let modes ← libraryFiles.allM fun (f : String) => return (← mode (sv.tree / f)) == "644"
          let head := recordOf s.key (← IO.FS.readBinFile (s.dir / "head.json"))
          return sv.commit == second && sv.notice.isNone && same && modes &&
              !(← (sv.tree / "outside.txt").pathExists) &&
              (← FvdepIO.Library.kind (sv.tree / ".complete")) matches some .file &&
              (match head with
              | .ok h => h.commit == second && FvdepCore.Doc.isUtc h.fetched
              | .error _ => false) &&
              (← s.tmp.readDir).isEmpty),
    ("library: a pin's tree served (head.json untouched); a published pin runs no git",
      withTmp fun d => do
        let src := d / "src"
        let (first, _) ← library src
        let r ← FvdepIO.Library.snapshot (← store d src) (some first)
        let gitless ← store d src (program := "/nonexistent/git")
        let warm ← FvdepIO.Library.snapshot gitless (some first)
        let cold ← FvdepIO.Library.snapshot gitless (some (String.ofList (List.replicate 40 'e')))
        let servedFirst (x : Except FvdepCore.Library.Refusal FvdepIO.Library.Served) : Bool :=
          match x with
          | .ok sv => sv.commit == first && sv.notice.isNone
          | .error _ => false
        return servedFirst r && servedFirst warm &&
            isError cold "Fetch failed: git could not start: " &&
            !(← ((← store d src).dir / "head.json").pathExists)),
    ("library: an unreachable source (gone, no main) serves the last head + its notice; never " ++
        "fetched → never",
      withTmp fun d => do
        let src := d / "src"
        let (_, second) ← library src
        let s ← store d src
        let _ ← FvdepIO.Library.snapshot s none
        let raw ← bytesOf (s.dir / "head.json")
        let fetched :=
          match recordOf s.key (← IO.FS.readBinFile (s.dir / "head.json")) with
          | .ok h => h.fetched
          | .error _ => ""
        IO.FS.rename src (d / "away")
        let r ← FvdepIO.Library.snapshot s none
        let never ← FvdepIO.Library.snapshot (← store (d / "other") src) none
        let gone := s!"Fetch failed: fatal: '{src}' does not appear to be a git repository."
        let rawAfter ← bytesOf (s.dir / "head.json")
        IO.FS.rename (d / "away") src
        discard <| git src #["branch", "-m", "main", "side"]
        let noMain ← FvdepIO.Library.snapshot s none
        let lastNotice (x : Except FvdepCore.Library.Refusal FvdepIO.Library.Served)
          (first : String) : Bool :=
          match x with
          | .ok sv =>
            sv.commit == second && sv.notice == some s!"{first} Last successful fetch: {fetched}."
          | .error _ => false
        return lastNotice r gone && errIs never s!"{gone} Last successful fetch: never." &&
            rawAfter == raw &&
            lastNotice noMain "Fetch failed: fatal: couldn't find remote ref refs/heads/main." &&
            (← bytesOf (s.dir / "head.json")) == raw),
    ("library: after a transport failure a damaged store refuses (record bytes, another source, " ++
        "the tree missing or incomplete) + keeps the record",
      withTmp fun d => do
        let src := d / "src"
        let (_, second) ← library src
        let s ← store d src
        let _ ← FvdepIO.Library.snapshot s none
        let good ← IO.FS.readBinFile (s.dir / "head.json")
        IO.FS.rename src (d / "away")
        let pre := s!"infra io: the library store of {src} is damaged: "
        let damagedBy (bytes : ByteArray) (why : String) : IO Bool := do
          IO.FS.writeBinFile (s.dir / "head.json") bytes
          let r ← FvdepIO.Library.snapshot s none
          return errIs r (pre ++ why) && (← bytesOf (s.dir / "head.json")) == bytes.toList
        let other :=
          headText ⟨second, "2026-11-20T08:00:00Z", String.ofList (List.replicate 64 'f')⟩
        let a ← damagedBy "{".toUTF8 "head.json is no head record"
        let b ← damagedBy other "head.json names another source"
        IO.FS.rename (s.trees / second) (d / "aside")
        let gone := s!"the snapshot {second} that head.json names is missing or incomplete"
        let c ← damagedBy good gone
        IO.FS.rename (d / "aside") (s.trees / second)
        IO.FS.removeFile (s.trees / second / ".complete")
        let e ← damagedBy good gone
        return a && b && c && e),
    ("library: a received candidate that fails (link, submodule, missing required file, a path " ++
        "not UTF-8, a tag at the ref) never falls back, publishes nothing + removes its temps",
      withTmp fun d => do
        let src := d / "src"
        let (first, second) ← library src
        let s ← store d src
        let _ ← FvdepIO.Library.snapshot s none
        let raw ← bytesOf (s.dir / "head.json")
        let refusedAs (needle : String) (add := true) : IO Bool := do
          if add then
            discard <| git src #["add", "-A"]
          discard <| git src #["commit", "-qm", "bad"]
          let c := FvdepCore.Index.Assemble.trimText (← git src #["rev-parse", "HEAD"])
          let r ← FvdepIO.Library.snapshot s none
          let ok :=
            isError r needle && !isError r "Last successful fetch" &&
              (← bytesOf (s.dir / "head.json")) == raw &&
              !(← (s.trees / c).pathExists) &&
              (← s.tmp.readDir).isEmpty
          discard <| git src #["reset", "-q", "--hard", second]
          return ok
        let made ← Snapshot.sh "ln" #["-s", "../lakefile.lean", (src / "Fvdep" / "l").toString]
        let a ← refusedAs "holds a link at Fvdep/l"
        discard <| git src #["update-index", "--add", "--cacheinfo", s!"160000,{first},Fvdep/sub"]
        let b ← refusedAs "holds a submodule at Fvdep/sub" (add := false)
        IO.FS.removeFile (src / "Fvdep" / "Registry.lean")
        let c ← refusedAs "is no fvdep library"
        let tag ← git src #["tag", "-a", "-m", "t", "v1"] *> git src #["rev-parse", "v1"]
        IO.FS.writeFile (src / ".git" / "refs" / "heads" / "main")
            (FvdepCore.Index.Assemble.trimText tag ++ "\n")
        let r ← FvdepIO.Library.snapshot s none
        let t :=
          isError r "the fetched ref names a tag, not a commit" && !isError r "Last successful"
        let t := t && (← s.tmp.readDir).isEmpty
        IO.FS.writeFile (src / ".git" / "refs" / "heads" / "main") (second ++ "\n")
        discard <| git src #["reset", "-q", "--hard", second]
        let made2 ←
          Snapshot.sh "sh"
              #["-c", "printf x > \"$1/Fvdep/bad$(printf '\\377').txt\"", "sh", src.toString]
        let e ← refusedAs "holds a path that is not valid UTF-8"
        return made && a && b && c && t && made2 && e),
    ("library: a pin `main` published is served (an earlier commit, a merge, the head); another " ++
        "branch's tip or a merged side's commit is refused, nothing stored (a path, file://, a " ++
        "server that filters)",
      withTmp fun d => do
        let src := d / "src"
        let (first, second) ← library src
        discard <| git src #["checkout", "-q", "-b", "side", first]
        Snapshot.put src "Fvdep/Side.lean" "-- side\n".toUTF8
        let inner ← commitAll src "side, one"
        Snapshot.put src "Fvdep/Side.lean" "-- side, again\n".toUTF8
        let tip ← commitAll src "side, two"
        discard <| git src #["checkout", "-q", "-b", "other", first]
        Snapshot.put src "Fvdep/Other.lean" "-- other\n".toUTF8
        let other ← commitAll src "other"
        discard <| git src #["checkout", "-q", "main"]
        discard <| git src #["merge", "-q", "--no-ff", "-m", "merge side", "side"]
        let merge := FvdepCore.Index.Assemble.trimText (← git src #["rev-parse", "HEAD"])
        Snapshot.put src "Fvdep/Third.lean" "-- third\n".toUTF8
        let head ← commitAll src "three"
        discard <| git d #["clone", "-q", "--bare", src.toString, "bare.git"]
        discard <| git (d / "bare.git") #["config", "uploadpack.allowFilter", "true"]
        let sources := [src.toString, s!"file://{src}", s!"file://{d / "bare.git"}"]
        sources.allM fun source => do
            let s ← FvdepIO.Library.Store.of (d / "cache") source {}
            let served ←
              [first, second, merge, head].allM fun c => do
                  match ← FvdepIO.Library.snapshot s (some c) with
                  | .ok sv =>
                    return sv.commit == c && sv.notice.isNone
                  | .error e =>
                    IO.eprintln s!"  pin on main: {source}: {e.line}"
                    return false
            let refused ←
              [inner, tip, other].allM fun c => do
                  let r ← FvdepIO.Library.snapshot s (some c)
                  return errIs r
                        (s!"Fetch failed: commit {c} is not on the library's main branch: " ++
                          "change the library pin.") &&
                      !(← (s.trees / c).pathExists)
            return served && refused && (← s.tmp.readDir).isEmpty),
    ("library: a pin's history fetch writes nothing into the private repository's config; a " ++
        "source without `main` refuses the pin",
      withTmp fun d => do
        let src := d / "src"
        let (first, _) ← library src
        let log := d / "config"
        script (d / "git")
            ("for a in \"$@\"; do if [ \"$a\" = rev-list ]; then cat \"$HOME/config\" >> '" ++
              log.toString ++
              "'; fi; done\nexec git \"$@\"\n")
        let s ← FvdepIO.Library.Store.of (d / "cache") s!"file://{src}" {} (d / "git").toString
        let r ← FvdepIO.Library.snapshot s (some first)
        let config ← IO.FS.readFile log
        discard <| git src #["branch", "-m", "main", "side"]
        let noMain ← FvdepIO.Library.snapshot (← store d src) (some first)
        return (r matches .ok _) && (config.splitOn "[core]").length == 2 &&
            (config.splitOn "[").length == 2 &&
            errIs noMain "Fetch failed: fatal: couldn't find remote ref refs/heads/main."),
    ("library: an incomplete tree is rebuilt + stale temps removed under the lock",
      withTmp fun d => do
        let src := d / "src"
        let (first, _) ← library src
        let s ← store d src
        Snapshot.put (s.trees / first) "index.json" "not json".toUTF8
        Snapshot.put (s.trees / first) "junk" "must go".toUTF8
        IO.FS.createDirAll (s.tmp / "2147483647.1.git" / "objects")
        let r ← FvdepIO.Library.snapshot s (some first)
        return (r matches .ok _) && !(← (s.trees / first / "junk").pathExists) &&
            (← bytesOf (s.trees / first / "index.json")) == "{}\n".toUTF8.toList &&
            (← FvdepIO.Library.kind (s.trees / first / ".complete")) matches some .file &&
            (← s.tmp.readDir).isEmpty),
    ("library: the store lock's wait ends after lockSeconds (stayed locked), before any git " ++
        "run; a published pin is served without the lock",
      withTmp fun d => do
        let src := d / "src"
        let (first, _) ← library src
        let _ ← FvdepIO.Library.snapshot (← store d src) (some first)
        let s ← store d src { lockSeconds := 1 } "/nonexistent/git"
        let h ← IO.FS.Handle.mk (s.dir / "lock") .append
        h.lock
        let t0 ← IO.monoMsNow
        let r ← FvdepIO.Library.snapshot s none
        let t1 ← IO.monoMsNow
        let warm ← FvdepIO.Library.snapshot s (some first)
        let t2 ← IO.monoMsNow
        h.unlock
        let served :=
          match warm with
          | .ok sv => sv.commit == first
          | .error _ => false
        return errIs r s!"infra io: the library store of {src} stayed locked" && 900 ≤ t1 - t0 &&
            t1 - t0 < 5000 &&
            served &&
            t2 - t1 < 500),
    ("library: the fetch deadline kills git's process group (a helper too) + reaps it",
      withTmp fun d => do
        let src := d / "src"
        let _ ← library src
        let log := d / "pids"
        -- The helper outlives any run (300 s) + the deadline (3 s) leaves a loaded host time to
        -- start the stub: t1 - t0 < 60 s still tells the deadline's kill from a wait on the helper.
        script (d / "git")
            ("for a in \"$@\"; do if [ \"$a\" = fetch ]; then sleep 300 & echo \"$$ $!\" > '" ++
              log.toString ++
              "'; wait; exit 1; fi; done\nexec git \"$@\"\n")
        let s ← store d src { fetchSeconds := 3 } (d / "git").toString
        let t0 ← IO.monoMsNow
        let r ← FvdepIO.Library.snapshot s none
        let t1 ← IO.monoMsNow
        let pids :=
          ((FvdepCore.Index.Assemble.trimText (← IO.FS.readFile log)).splitOn " ").filterMap
            String.toNat?
        let helper ← within 100 (procStopped (pids.getD 1 0))
        let leaderGone := !(← System.FilePath.pathExists s!"/proc/{pids.getD 0 0}")
        let checks :=
          [("message", errIs r "Fetch failed: git fetch passed its deadline of 3 seconds."),
            ("time", t1 - t0 < 60000), ("pids", pids.length == 2), ("helper", helper),
            ("leader", leaderGone), ("tmp", (← s.tmp.readDir).isEmpty)]
        for (n, ok) in checks do
          unless ok do
            IO.eprintln s!"  fetch-deadline case: {n} failed (t1 - t0 = {t1 - t0} ms)"
        return checks.all (·.2)),
    ("library: SIGTERM to fvdep mid-fetch kills git's process group (a helper too), then ends " ++
        "fvdep by SIGTERM (U5b L3)",
      interrupt 15),
    ("library: SIGHUP to fvdep mid-fetch kills git's process group, then ends fvdep by SIGHUP",
      interrupt 1),
    ("library: SIGINT to fvdep mid-fetch kills git's process group, then ends fvdep by SIGINT",
      interrupt 2),
    ("library: SIGQUIT to fvdep mid-fetch kills git's process group, then ends fvdep by SIGQUIT",
      interrupt 3),
    ("library: an ignored SIGINT stays ignored (fvdep + git run on); SIGTERM then forwards",
      interrupt 15 "trap '' INT; " [2]),
    ("library: 20 git runs in one process each start: a group leaves the record at its reap", do
      let mut ok := true
      for _ in [0:20] do
        match
          ← FvdepIO.Git.run "sh" [] ["-c", "exit 0"] "" ((← IO.monoMsNow) + 30000) 1024 1024 with
        | .ok r =>
          ok := ok && r.exit == some 0
        | .error m =>
          IO.eprintln s!"  git record: {m}"
          ok := false
      return ok),
    ("library: git runs with exactly L3's environment + argv (init, fetch) in a private repository",
      withTmp fun d => do
        let src := d / "src"
        let _ ← library src
        let log := d / "calls"
        let record :=
          "{ printf 'ARGS'; for a in \"$@\"; do printf '\\t%s' \"$a\"; done; " ++
            "printf '\\nENV'; tr '\\000' '\\n' < /proc/$$/environ | sed 's/=.*//' | sort | " ++
            "tr '\\n' ' '; printf '\\nHOME %s\\n' \"$HOME\"; }"
        script (d / "git") (record ++ " >> '" ++ log.toString ++ "'\nexec git \"$@\"\n")
        let s ← store d src {} (d / "git").toString
        let r ← FvdepIO.Library.snapshot s none
        let lines := (← IO.FS.readFile log).splitOn "\n"
        let calls :=
          lines.filterMap fun l =>
            if l.startsWith "ARGS" then some ((l.splitOn "\t").drop 1) else none
        let envs := lines.filter (·.startsWith "ENV")
        let homes := lines.filter (·.startsWith "HOME ")
        let init := calls.headD []
        let repo := init.getLastD ""
        let fetch := calls.getD 1 []
        return (r matches .ok _) && init == initArgs repo &&
            repo.startsWith (s.tmp.toString ++ "/") &&
            repo.endsWith ".git" &&
            fetch == fetchArgs repo src.toString none &&
            envs.all
              (· ==
                "ENVGIT_ASKPASS GIT_CONFIG_GLOBAL GIT_CONFIG_NOSYSTEM GIT_TERMINAL_PROMPT HOME " ++
                  "LC_ALL PATH SSH_ASKPASS ") &&
            homes.all (· == s!"HOME {repo}") &&
            !(← System.FilePath.pathExists repo) &&
            calls.length == envs.length &&
            (calls.filter (·.contains "fetch")).length == 1),
    ("library: a failed fetch's line — the source's userinfo masked, §1 escapes, the kept bytes " ++
        "alone",
      withTmp fun d => do
        let err := d / "err"
        script (d / "git")
            ("for a in \"$@\"; do if [ \"$a\" = fetch ]; then cat '" ++ err.toString ++
              "' >&2; exit 128; fi; done\nexec git \"$@\"\n")
        let src := "file://user:" ++ "pw@localhost/nonexistent"
        let run (l : Limits) : IO (Except FvdepCore.Library.Refusal FvdepIO.Library.Served) := do
          let st ← FvdepIO.Library.Store.of (d / "cache") src l (d / "git").toString
          FvdepIO.Library.snapshot st none
        IO.FS.writeFile err
            s!"fatal: '{src}' does not appear to be a git repository\nuser:pw again\n"
        let a ← run {}
        IO.FS.writeFile err "\x1b[2Jboom\tz\nsecond\n"
        let b ← run {}
        IO.FS.writeFile err ("0123456789" ++ String.ofList (List.replicate 300 'X') ++ "PLANT\n")
        let c ← run { gitBytes := 40 }
        return errIs a
              ("Fetch failed: fatal: 'file://***@localhost/nonexistent' does not " ++
                "appear to be a git repository. Last successful fetch: never.") &&
            errIs b "Fetch failed: \\u001B[2Jboom\\tz." &&
            errIs c ("Fetch failed: 0123456789" ++ String.ofList (List.replicate 30 'X') ++ ".")),
    ("library: a listing past its stdout cap is refused before any plan",
      withTmp fun d => do
        let src := d / "src"
        let (_, second) ← library src
        let st ← store d src { caps := { entries := 1, pathTotal := 10 } }
        let r ← FvdepIO.Library.snapshot st none
        return errIs r
            (s!"Fetch failed: the library snapshot {second} lists more than its " ++
              "limits allow (1 tree entries, 10 path bytes).")),
    ("library: path bytes counted over both listings (the root directory's name twice): 93 " ++
        "printed > 90 refused at the crossing record, though the distinct entries hold 88",
      withTmp fun d => do
        let src := d / "src"
        let (_, second) ← library src
        let st ← store d src { caps := { pathTotal := 90 } }
        let r ← FvdepIO.Library.snapshot st none
        let st93 ← store (d / "b") src { caps := { pathTotal := 93 } }
        let ok ← FvdepIO.Library.snapshot st93 none
        return errIs r
              (s!"Fetch failed: the library snapshot {second} exceeds the limit of 90 " ++
                "path bytes at Fvdep/Second.lean.") &&
            ok matches .ok _),
    ("project: fvdep.toml by lstat — a file, a link, a FIFO, a directory, absent",
      withTmp fun d => do
        Snapshot.put (d / "f") "fvdep.toml" "x".toUTF8
        IO.FS.createDirAll (d / "l")
        let target := (d / "f" / "fvdep.toml").toString
        let a ← Snapshot.sh "ln" #["-s", target, (d / "l" / "fvdep.toml").toString]
        IO.FS.createDirAll (d / "p")
        let b ← Snapshot.sh "mkfifo" #[(d / "p" / "fvdep.toml").toString]
        IO.FS.createDirAll (d / "dir" / "fvdep.toml")
        return a && b && (← FvdepIO.Project.found (d / "f")) == .file &&
            (← FvdepIO.Project.found (d / "l")) == .link &&
            (← FvdepIO.Project.found (d / "p")) == .special &&
            (← FvdepIO.Project.found (d / "dir")) == .special &&
            (← FvdepIO.Project.found (d / "none")) == .absent &&
            (FvdepIO.Project.ancestors "/a/b").map (·.toString) == ["/a/b", "/a", "/"]),
    ("project: the pin through U3's reader; its refusals name the file (syntax, schema, size)",
      withTmp fun d => do
        let pin := String.ofList (List.replicate 40 'a')
        let m := s!"schema = 1\n\n[library]\ncommit = \"{pin}\"\n"
        let file := s!"{d}/fvdep.toml"
        Snapshot.put d "fvdep.toml" m.toUTF8
        let ok ← FvdepIO.Project.pin d.toString
        Snapshot.put d "fvdep.toml" "schema = [\n".toUTF8
        let syn ← FvdepIO.Project.pin d.toString
        Snapshot.put d "fvdep.toml" (m.replace "schema = 1" "schema = 2").toUTF8
        let schema ← FvdepIO.Project.pin d.toString
        let body := m.toUTF8 ++ "#".toUTF8
        Snapshot.put d "fvdep.toml" (body ++ ⟨(List.replicate (65537 - body.size) 0x78).toArray⟩)
        let big ← FvdepIO.Project.pin d.toString
        Snapshot.put d "fvdep.toml" (body ++ ⟨(List.replicate (200000 - body.size) 0x78).toArray⟩)
        let huge ← FvdepIO.Project.pin d.toString
        let tooLarge := s!"infra schema: {file}: too_large (more than 65536 bytes)"
        return (match ok with
            | .ok p => p == pin
            | .error _ => false) &&
            (match syn with
            | .error e => e.startsWith s!"infra schema: {file}: syntax at 2:1: "
            | .ok _ => false) &&
            (match schema with
            | .error e => e.startsWith s!"infra schema: {file}: " && (e.splitOn "schema").length > 2
            | .ok _ => false) &&
            strErrIs big tooLarge &&
            strErrIs huge tooLarge &&
            strErrIs (← FvdepIO.Project.pin (d / "none").toString)
              s!"No fvdep.toml found in {d}/none."),
    ("library: fvdep-dev library fetch end to end — a project's pin under umask 077 still " ++
        "writes 0644 files; git through PATH, no inherited descriptor; stdout = served <commit>",
      withTmp fun d => do
        let src := d / "src"
        let (first, _) ← library src
        Snapshot.put (d / "proj") "fvdep.toml"
            s!"schema = 1\n\n[library]\ncommit = \"{first}\"\n".toUTF8
        IO.FS.createDirAll (d / "proj" / "a")
        let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
        let real :=
          FvdepCore.Index.Assemble.trimText
            (← IO.Process.output { cmd := "sh", args := #["-c", "command -v git"] }).stdout
        let fds := (d / "fds").toString
        IO.FS.createDirAll (d / "bin")
        script (d / "bin" / "git")
            ("ls /proc/$$/fd | tr '\\n' ' ' >> '" ++ fds ++ "'; echo >> '" ++ fds ++ "'\nexec '" ++
              real ++
              "' \"$@\"\n")
        let path := (d / "bin").toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
        let o ←
          IO.Process.output
              { cmd := "sh"
                args :=
                  #["-c", "umask 077 && exec 7</dev/null && cd \"$1\" && exec \"$2\" library fetch",
                    "sh", (d / "proj" / "a").toString, dev.toString]
                env :=
                  #[("FVDEP_CACHE", some (d / "cache").toString),
                    ("FVDEP_LIBRARY_URL", some src.toString), ("PATH", some path)] }
        let seen := ((← IO.FS.readFile (d / "fds")).splitOn "\n").filter (· != "")
        let s ← store d src
        return o.exitCode == 0 && o.stdout == s!"served {first}\n" && o.stderr == "" &&
            !seen.isEmpty &&
            seen.all (fun l => !(l.splitOn " ").contains "7") &&
            (← mode (s.trees / first / "Fvdep/Registry.lean")) == "644" &&
            !(← (s.dir / "head.json").pathExists))]

end LibraryR

namespace ProfileR

open FvdepCore.Profile FvdepCore.Json

/-- 64 copies of `c` (a stand-in SHA-256). -/
def hex (c : Char) : String := String.ofList (List.replicate 64 c)

def req : Request :=
  { library := [⟨"Fvdep.Base64.Rfc4648.V1_0_0", []⟩, ⟨"Fvdep.Semver.Version.V1_0_0", []⟩]
    limits := {}
    modules := [⟨"Impl", "Impl.lean", hex 'a'⟩, ⟨"Impl.Util", "Impl/Util.lean", hex 'b'⟩]
    profile := "fvdep/profile/2"
    recipe := "consumer/1"
    role := .consumer
    toolchain := hex 'c' }

def rec (o : FvdepCore.Profile.Outcome) : Record :=
  { modules := [⟨"Impl", hex 'a', ["Init"]⟩, ⟨"Impl.Util", hex 'b', ["Init", "Std.Data.HashMap"]⟩]
    outcome := o
    profile := "fvdep/profile/2"
    recipe := "consumer/1"
    request := hex 'd' }

def refusal (rule : String) (detail : List String) : FvdepCore.Profile.Outcome :=
  .refused ⟨"Impl.Util", 3, 11, rule, detail⟩

def bytesOf (r : Record) : ByteArray := print r.toJson

/-- A `_`-led component of `n` bytes. -/
def long (n : Nat) : String := "_" ++ String.ofList (List.replicate (n - 1) 'x')

def textOf (b : ByteArray) : String := (String.fromUTF8? b).getD ""

/-- `r`'s canonical text with `a` replaced by `b` (a respelling or a planted defect). -/
def edited (r : Record) (a b : String) : ByteArray := ((textOf (bytesOf r)).replace a b).toUTF8

def errOf : Except IntakeError Record → Option IntakeError
  | .error e => some e
  | .ok _ => none

def intakeOf (r : Record) : Option IntakeError :=
  errOf (intake "fvdep/profile/2" req (hex 'd') (bytesOf r))

def cases : List (String × (Unit → Bool)) :=
  [("profile: a record of each outcome reads back exactly", fun _ =>
      [.accepted, refusal "kind" ["Lean.Parser.Command.eval"], .over].all fun o =>
        readRecord (bytesOf (rec o)) == some (rec o)),
    ("profile: a request reads back exactly", fun _ => readRequest (print req.toJson) == some req),
    ("profile: another spelling of a valid record is refused (a space, reordered keys)", fun _ =>
      readRecord (edited (rec .accepted) "{\"modules\"" "{ \"modules\"") == none &&
        readRecord
            (edited (rec .accepted) "\"profile\":\"fvdep/profile/2\",\"recipe\":\"consumer/1\""
              "\"recipe\":\"consumer/1\",\"profile\":\"fvdep/profile/2\"") ==
          none),
    ("profile: a field outside the schema, a missing field, schema 2 are refused", fun _ =>
      readRecord (edited (rec .accepted) "\"schema\":1" "\"schema\":1,\"x\":1") == none &&
        readRecord (edited (rec .accepted) ",\"recipe\":\"consumer/1\"" "") == none &&
        readRecord (edited (rec .accepted) "\"schema\":1" "\"schema\":2") == none),
    ("profile: T's rules + arities: known pairs read, others refused", fun _ =>
      [("parse", ["unexpected end of input"]), ("cap", ["depth", "4096"]), ("header", ["module"]),
              ("header", ["modifier", "meta"]), ("header", ["import", "Lean.Elab.Command"]),
              ("scope", ["open", "Do"]), ("ownership", ["Fvdep.x"]),
              ("shape", ["Lean.Parser.Command.derivingClass"]),
              ("atom", ["Lean.Parser.Command.sectionHeader", "noncomputable"]),
              ("reserved", ["_unsafe_rec"]), ("name", ["deriving", "ToJson"])].all
          (fun (rule, d) => (readRecord (bytesOf (rec (refusal rule d)))).isSome) &&
        [("cap", ["depth", "0"]), ("cap", ["depth", "007"]), ("cap", ["width", "1"]),
              ("header", ["modifier", "private"]), ("header", ["module", "x"]), ("kind", []),
              ("atom", ["k"]), ("name", ["attribute", "x"]), ("rule", ["x"])].all
          fun (rule, d) => (readRecord (bytesOf (rec (refusal rule d)))).isNone),
    ("profile: a detail over 1,024 bytes, line 0, a bad digest or module name are refused", fun _ =>
      (readRecord (bytesOf (rec (refusal "reserved" [long 1025])))).isNone &&
        (readRecord (bytesOf (rec (refusal "reserved" [long 1024])))).isSome &&
        (readRecord (bytesOf (rec (.refused ⟨"Impl", 0, 0, "kind", ["k"]⟩)))).isNone &&
        (readRecord (bytesOf { rec .accepted with request := hex 'D' })).isNone &&
        (readRecord (bytesOf { rec .accepted with modules := [⟨"Impl.", hex 'a', []⟩] })).isNone),
    ("profile: a request whose path, recipe or limits break P5a is refused", fun _ =>
      (readRequest (print { req with modules := [⟨"Impl", "x.lean", hex 'a'⟩] }.toJson)).isNone &&
        (readRequest (print { req with recipe := "library/1" }.toJson)).isNone &&
        (readRequest (print { req with limits := { depth := 0 } }.toJson)).isNone &&
        -- P5a's literal profile id + the library role's empty rows (reviewer-21 R12).
        (readRequest (print { req with profile := "fvdep/profile/0" }.toJson)).isNone &&
        (readRequest
            (print
              { req with
                  role := .library, recipe := "library/1" }.toJson)).isNone &&
        (readRequest
            (print
              { req with
                  role := .library, recipe := "library/1", library := [] }.toJson)).isSome),
    ("profile: every outcome detail leaves the batch within T's cap (a parse event's too)", fun _ =>
      match
        outcomeOf "Impl"
          (.finding ⟨⟨1, 0⟩, "parse", [String.ofList (List.replicate 2000 'x')]⟩) with
      | .refused r => r.detail.all fun d => d.utf8ByteSize ≤ 1024
      | _ => false),
    ("profile: a request whose module lists are out of order or repeat a module is refused",
      fun _ =>
      let dup : ReqModule := ⟨"Impl", "Impl.lean", hex 'a'⟩
      [{ req with modules := req.modules.reverse }, { req with library := req.library.reverse },
            { req with modules := [dup, dup] }].all
        fun r => (readRequest (print r.toJson)).isNone),
    ("profile: intake accepts the bound record + names each failure in P5b's order", fun _ =>
      intakeOf (rec .accepted) == none &&
        errOf (intake "fvdep/profile/2" req (hex 'd') "{}".toUTF8) == some .malformed &&
        intakeOf
            { rec .accepted with
              profile := "fvdep/profile/0", request := hex 'e' } ==
          some (.profile "fvdep/profile/0") &&
        intakeOf
            { rec .accepted with
              request := hex 'e', recipe := "library/1" } ==
          some (.request (hex 'e') (hex 'd')) &&
        intakeOf { rec .accepted with recipe := "library/1" } == some (.recipe "library/1") &&
        intakeOf { rec .accepted with modules := [⟨"Impl", hex 'a', []⟩] } == some (.count 1 2) &&
        intakeOf
            { rec .accepted with modules := [⟨"Impl.Util", hex 'b', []⟩, ⟨"Impl", hex 'a', []⟩] } ==
          some (.name "Impl.Util" 1 "Impl") &&
        intakeOf
            { rec .accepted with modules := [⟨"Impl", hex 'a', []⟩, ⟨"Impl.Util", hex 'f', []⟩] } ==
          some (.digest (hex 'f') "Impl.Util" (hex 'b')) &&
        intakeOf (rec (.refused ⟨"Other", 1, 0, "kind", ["k"]⟩)) == some (.outside "Other")),
    ("profile: intake texts", fun _ =>
      (IntakeError.name "B" 1 "A").text == "lists B at 1, expected A" &&
        IntakeError.malformed.text == "is malformed")]

end ProfileR

namespace ProfileC

open FvdepCore.Profile

def ks (s : String) : List String := s.splitOn "."

def A (s : String) (l c : Nat) : Tree := .atom s (some ⟨l, c⟩)

def I (s : String) (l c : Nat) : Tree := .ident (s.splitOn ".") (some ⟨l, c⟩)

def N (s : String) (kids : List Tree) : Tree := .node (ks s) kids

def nul (kids : List Tree) : Tree := .node ["null"] kids

def con : Subject := ⟨.consumer, "Impl"⟩

def lib : Subject := ⟨.library, "Fvdep"⟩

/-- `def a := <v>` at line 1 (v at column 9). -/
def defA (v : Tree) : Tree :=
  N "Lean.Parser.Command.declaration"
    [N "Lean.Parser.Command.declModifiers" [nul [], nul [], nul [], nul [], nul [], nul [], nul []],
      N "Lean.Parser.Command.definition"
        [A "def" 1 0, N "Lean.Parser.Command.declId" [I "a" 1 4, nul []],
          N "Lean.Parser.Command.optDeclSig" [nul [], nul []],
          N "Lean.Parser.Command.declValSimple"
            [A ":=" 1 6, v, N "Lean.Parser.Termination.suffix" [nul [], nul []], nul []],
          nul []]]

def num (n : String) (l c : Nat) : Tree := N "num" [A n l c]

/-- A stage's event as its finding (`over` = none). -/
def found? : Option Event → Option Finding
  | some (.finding f) => some f
  | _ => none

def run1 (s : Subject) (t : Tree) : Option Finding := found? (body s [.tree t ⟨1, 0⟩])

def is (f : Option Finding) (l c : Nat) (rule : String) (d : List String) : Bool :=
  f == some ⟨⟨l, c⟩, rule, d⟩

def nsCmd (n : String) (l : Nat) : Tree :=
  N "Lean.Parser.Command.namespace" [A "namespace" l 0, I n l 10]

def endCmd (n : Option String) (l : Nat) : Tree :=
  N "Lean.Parser.Command.end"
    [A "end" l 0,
      nul
        (match n with
        | some x => [I x l 4, nul []]
        | none => [])]

def sectCmd (n : Option String) (l : Nat) : Tree :=
  N "Lean.Parser.Command.section"
    [N "Lean.Parser.Command.sectionHeader" [nul [], nul [], nul [], nul []], A "section" l 0,
      nul
        (match n with
        | some x => [I x l 8]
        | none => [])]

/-- A clean empty header (no `module`, `prelude` or import). -/
def hdr0 : Item := .tree (N "Lean.Parser.Module.header" [nul [], nul [], nul []]) ⟨1, 0⟩

def obsOf (m : String) (head : Option Item) (ev : Option Event) (ended : Bool) : Observed :=
  ⟨m, head, ⟨[], ev⟩, ended⟩

def reqAB : Request := requestOf .consumer [] {} [("B", ""), ("A", "")] ""

/-- P5c's result as text (`Except` has no `BEq`). -/
def dispText : Except (FvdepCore.Evidence.Infra × String) ByteArray → String
  | .error (c, d) => s!"{repr c} {d}"
  | .ok b => s!"ok {b.size}"

def outOf (c : FvdepCore.Phase.Child) (files : List (String × ByteArray)) (work : Bool := false) :
    FvdepCore.Step.Output := ⟨⟨c, work, false⟩, files⟩

def cases : List (String × (Unit → Bool)) :=
  [("profile batch: `conclude` — the request's modules in order, every head observed, every body \
      ended clean; the first event in C1's order",
      fun _ =>
      let f : Finding := ⟨⟨2, 0⟩, "kind", ["k"]⟩
      let clean := [obsOf "A" (some hdr0) none true, obsOf "B" (some hdr0) none true]
      (conclude reqAB clean).map (·.1) == some .accepted &&
        (conclude reqAB clean).map (·.2) == some [["Init"], ["Init"]] &&
        conclude reqAB [obsOf "A" (some hdr0) none true, obsOf "B" (some hdr0) none false] ==
          none &&
        conclude reqAB [obsOf "A" (some hdr0) none true] == none &&
        conclude reqAB [obsOf "A" (some hdr0) none true, obsOf "B" none none true] == none &&
        conclude reqAB [obsOf "B" (some hdr0) none true, obsOf "A" (some hdr0) none true] == none &&
        (conclude reqAB
                [obsOf "A" (some hdr0) (some (.finding f)) false,
                  obsOf "B" (some hdr0) (some .over) false]).map
            (·.1) ==
          some (.refused ⟨"A", 2, 0, "kind", ["k"]⟩) &&
        conclude reqAB [obsOf "A" (some (.stop .over)) none false, obsOf "B" none none false] ==
          some (.over, [[], []]) &&
        (conclude reqAB
                [obsOf "A" (some hdr0) (some (.finding f)) false,
                  obsOf "B" (some (.stop (.finding f))) none false]).map
            (·.1) ==
          some (.refused ⟨"B", 2, 0, "kind", ["k"]⟩)),
    ("profile step: P5c's order + texts, exactly `results.json` = the record's bytes", fun _ =>
      let rec_ := "{}".toUTF8
      let d := fun r => dispText (disposition 120 64 r)
      d (.setup "e") == "FvdepCore.Evidence.Infra.sandboxSetup profile, e" &&
        d .timedOut ==
          "FvdepCore.Evidence.Infra.io profile, the parse step timed out after 120 s" &&
        d .overflow ==
          "FvdepCore.Evidence.Infra.io profile, the parse step's frame passed frameBytes 64" &&
        d .invalid == "FvdepCore.Evidence.Infra.io profile, the parse step's frame is invalid" &&
        d (.framed 0 (outOf (.signaled 9) [])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step's frame is invalid" &&
        d (.framed 137 (outOf (.signaled 9) [("results.json", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step died by signal 9" &&
        d (.framed 3 (outOf (.exited 3) [("results.json", rec_)] true)) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step exceeded a size cap" &&
        d (.framed 3 (outOf (.exited 3) [("results.json", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step exited with code 3" &&
        d (.framed 0 (outOf (.exited 0) [("z", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step wrote no result record" &&
        d (.framed 0 (outOf (.exited 0) [("results.json", rec_), ("z", rec_), ("b/a", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step wrote b/a beside the result " ++
            "record" &&
        d (.framed 0 (outOf (.exited 0) [("results.json", rec_)])) == "ok 2"),
    ("profile walk: every `choice` arm is walked in order (a refused kind in the second arm)",
      fun _ =>
      is (run1 con (defA (N "choice" [num "1" 1 9, N "Lean.Parser.Term.sorry" [A "sorry" 1 9]]))) 1
          9 "kind" ["Lean.Parser.Term.sorry"] &&
        run1 con (defA (N "choice" [num "1" 1 9, num "1" 1 9])) == none),
    ("profile walk: doc + literal shapes (opener, payload, exact children)", fun _ =>
      let doc := fun (kids : List Tree) => run1 con (N "Lean.Parser.Command.moduleDoc" kids)
      let body := fun (kids : List Tree) => N "Lean.Parser.Command.commentBody" kids
      let text := body [A "any text" 1 4, A "-/" 1 13]
      doc [A "/-!" 1 0, text] == none &&
        is (doc [A "/--" 1 0, text]) 1 0 "shape" ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0]) 1 0 "shape" ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0, A "any text -/" 1 4]) 1 0 "shape" ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0, N "Lean.Parser.Command.versoCommentBody" [A "-/" 1 4]]) 1 0 "shape"
          ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0, body [A "any text -/" 1 4]]) 1 4 "shape"
          ["Lean.Parser.Command.commentBody"] &&
        is (doc [A "/-!" 1 0, body [A "any text" 1 4, A "x" 1 13]]) 1 4 "shape"
          ["Lean.Parser.Command.commentBody"] &&
        is (run1 con (defA (N "num" []))) 1 6 "shape" ["num"] &&
        is (run1 con (defA (N "num" [A "1" 1 9, A "2" 1 10]))) 1 9 "shape" ["num"] &&
        is (run1 con (defA (N "Lean.Parser.Term.quotedName" []))) 1 6 "shape"
          ["Lean.Parser.Term.quotedName"] &&
        run1 con (defA (N "Lean.Parser.Term.quotedName" [N "name" [A "`x" 1 9]])) == none &&
        run1 con
            (defA (N "Lean.Parser.Term.doubleQuotedName" [A "`" 1 9, A "`" 1 10, I "Nat" 1 11])) ==
          none &&
        is (run1 con (defA (N "Lean.Parser.Term.doubleQuotedName" [A "`" 1 9, I "Nat" 1 10]))) 1 9
          "shape" ["Lean.Parser.Term.doubleQuotedName"]),
    ("profile walk: an atom inside `null` + `group` belongs to the nearest other ancestor", fun _ =>
      is (run1 con (defA (N "Lean.Parser.Term.paren" [nul [N "group" [A "deriving" 1 9]]]))) 1 9
        "atom" ["Lean.Parser.Term.paren", "deriving"]),
    ("profile walk: a leafless occurrence takes the nearest enclosing location, else the start",
      fun _ =>
      is (run1 con (defA (N "Lean.Parser.Term.unknown" []))) 1 6 "kind"
          ["Lean.Parser.Term.unknown"] &&
        is (found? (body con [.tree (N "Lean.Parser.Command.eval" []) ⟨7, 2⟩])) 7 2 "kind"
          ["Lean.Parser.Command.eval"]),
    ("profile walk: the scope stack across commands (namespace, section, end, never below empty)",
      fun _ =>
      body con [.tree (nsCmd "A" 1) ⟨1, 0⟩, .tree (nsCmd "List" 2) ⟨2, 0⟩] == none &&
        is (found? (body con [.tree (nsCmd "String" 1) ⟨1, 0⟩, .tree (nsCmd "Internal" 2) ⟨2, 0⟩]))
          2 0 "scope" ["namespace", "String.Internal"] &&
        body con
            [.tree (nsCmd "String" 1) ⟨1, 0⟩, .tree (endCmd (some "String") 2) ⟨2, 0⟩,
              .tree (nsCmd "Internal" 3) ⟨3, 0⟩] ==
          none &&
        (body con
            [.tree (nsCmd "String" 1) ⟨1, 0⟩, .tree (sectCmd none 2) ⟨2, 0⟩,
              .tree (nsCmd "Internal" 3) ⟨3, 0⟩]).isSome &&
        body con
            [.tree (endCmd none 1) ⟨1, 0⟩, .tree (endCmd (some "A.B") 2) ⟨2, 0⟩,
              .tree (nsCmd "Internal" 3) ⟨3, 0⟩] ==
          none),
    ("profile walk: `next` — `namespace A.B` pushes 2, `section A.B` 2 unnamed, `end A.B` pops 2",
      fun _ =>
      next [] (nsCmd "A.B" 1) == [["A"], ["B"]] &&
        next [["X"]] (sectCmd (some "A.B") 1) == [["X"], [], []] &&
        next [["X"], ["A"], ["B"]] (endCmd (some "A.B") 1) == [["X"]] &&
        next [] (endCmd none 1) == [] &&
        (next [["X"]] (nsCmd "A.B" 1)).flatten == ["X", "A", "B"]),
    ("profile walk: items in order — the first finding wins, a stop ends the body", fun _ =>
      let f : Finding := ⟨⟨3, 1⟩, "parse", ["x"]⟩
      body con [.stop (.finding f), .tree (N "Lean.Parser.Command.eval" []) ⟨1, 0⟩] ==
          some (.finding f) &&
        body con [.tree (defA (num "1" 1 9)) ⟨1, 0⟩, .stop .over] == some .over &&
        is
          (found?
            (body con
              [.tree (N "Lean.Parser.Command.eval" [A "#eval" 1 0]) ⟨1, 0⟩, .stop (.finding f)]))
          1 0 "kind" ["Lean.Parser.Command.eval"]),
    ("profile walk: T's detail cap (1,024 bytes kept, 1,025 → 1,021 + ..., a character boundary)",
      fun _ =>
      let a := String.ofList (List.replicate 1024 'a')
      let b := String.ofList (List.replicate 1025 'a')
      let e := String.ofList (List.replicate 1020 'a') ++ "éé"
      let f := String.ofList (List.replicate 1020 'a') ++ "éé" ++ "a"
      let g := String.ofList (List.replicate 1020 'a') ++ "é" ++ "aaaa"
      cutDetail a == a && cutDetail b == String.ofList (List.replicate 1021 'a') ++ "..." &&
        cutDetail e == e &&
        cutDetail f == String.ofList (List.replicate 1020 'a') ++ "..." &&
        cutDetail g == String.ofList (List.replicate 1020 'a') ++ "..." &&
        (cutDetail f).utf8ByteSize ≤ 1024),
    ("profile walk: reserved components (`_`-led everywhere, generated at slots, `main`)", fun _ =>
      generated "rec" && generated "eq_1" && generated "match_12" && generated "proof_3" &&
        !generated "eq_" &&
        !generated "eq_a" &&
        !generated "foo" &&
        reservedComponent false ["Foo", "_x", "rec"] == some "_x" &&
        reservedComponent true ["Foo", "rec", "_x"] == some "rec" &&
        reservedComponent false ["Foo", "rec"] == none &&
        identFinding [] .declName ["main"] ⟨1, 4⟩ == some ⟨⟨1, 4⟩, "reserved", ["main"]⟩ &&
        identFinding ["Foo"] .declName ["main"] ⟨1, 4⟩ == none &&
        identFinding [] .use ["Nat", "rec"] ⟨1, 4⟩ == none),
    ("profile walk: deriving names, open scope suffixes, namespace prefixes", fun _ =>
      identFinding [] .derivName ["Repr"] ⟨1, 0⟩ == none &&
        identFinding [] .derivName ["Lean", "Repr"] ⟨1, 0⟩ ==
          some ⟨⟨1, 0⟩, "name", ["deriving", "Lean.Repr"]⟩ &&
        identFinding [] .openName ["Do"] ⟨1, 5⟩ == some ⟨⟨1, 5⟩, "scope", ["open", "Do"]⟩ &&
        identFinding [] .openName ["Nat"] ⟨1, 5⟩ == none &&
        identFinding [] .openName ["_root_", "Nat"] ⟨1, 5⟩ ==
          some ⟨⟨1, 5⟩, "scope", ["open", "_root_.Nat"]⟩ &&
        namespaceScope [] ["Lean", "Order"] == some ["Lean"] &&
        namespaceScope ["A"] ["List"] == none &&
        namespaceScope ["String"] ["Internal"] == some ["String", "Internal"] &&
        namespaceScope [] ["_root_", "X"] == some ["_root_", "X"]),
    ("profile walk: ownership by role (consumer roots, library root, an anonymous root instance)",
      fun _ =>
      -- Lean 4.35's `instance` layout (`fvdep-dev profile tree`): attrKind, `instance`, priority,
      -- the optional name, the signature, the value (the exact shape `.instanceCmd`).
      let inst := fun (kids3 : List Tree) =>
        N "Lean.Parser.Command.declaration"
          [N "Lean.Parser.Command.declModifiers"
              [nul [], nul [], nul [], nul [], nul [], nul [], nul []],
            N "Lean.Parser.Command.instance"
              [N "Lean.Parser.Term.attrKind" [nul []], A "instance" 1 0, nul [], nul kids3,
                N "Lean.Parser.Command.declSig"
                  [nul [], N "Lean.Parser.Term.typeSpec" [A ":" 1 9, I "Inhabited" 1 11]],
                N "Lean.Parser.Command.declValSimple"
                  [A ":=" 1 21, I "x" 1 24, N "Lean.Parser.Termination.suffix" [nul [], nul []],
                    nul []]]]
      ownershipBroken con ["Fvdep", "x"] && ownershipBroken con ["FvdepX"] &&
        ownershipBroken con ["Lake"] &&
        !ownershipBroken con ["Impl", "x"] &&
        ownershipBroken lib ["Foo", "bar"] &&
        !ownershipBroken lib ["Fvdep", "x"] &&
        is (run1 lib (inst [])) 1 0 "ownership" ["instance"] &&
        run1 con (inst []) == none &&
        body lib [.tree (nsCmd "Fvdep" 1) ⟨1, 0⟩, .tree (inst []) ⟨2, 0⟩] == none),
    ("profile header: the module's name first, then `module`, `prelude`, each import's modifier " ++
        "+ name",
      fun _ =>
      let hdr := fun (m p : Bool) (imps : List Tree) =>
        N "Lean.Parser.Module.header"
          [nul (if m then [N "Lean.Parser.Module.moduleTk" [A "module" 1 0]] else []),
            nul (if p then [N "Lean.Parser.Module.prelude" [A "prelude" 1 0]] else []), nul imps]
      let md := fun (k : String) (mods : List String) (l : Nat) =>
        nul (if mods.contains k then [N ("Lean.Parser.Module." ++ k) [A k l 0]] else [])
      let imp := fun (mods : List String) (name : String) (l : Nat) =>
        N "Lean.Parser.Module.import"
          [md "public" mods l, md "meta" mods l, A "import" l 0, md "all" mods l, I name l 7,
            nul []]
      is (header .consumer [] [] "Fvdep.X" (hdr false true [])) 1 0 "header" ["name", "Fvdep.X"] &&
        is (header .consumer [] [] "Impl" (hdr true true [])) 1 0 "header" ["module"] &&
        is (header .consumer [] [] "Impl" (hdr false false [imp ["all"] "Std" 1])) 1 0 "header"
          ["modifier", "all"] &&
        is (header .consumer [] [] "Impl" (hdr false false [imp [] "Std" 1, imp [] "Lean" 2])) 2 0
          "header" ["import", "Lean"] &&
        is (header .consumer [] ["Impl", "Impl._y"] "Impl" (hdr false false [imp [] "Impl._y" 1])) 1
          7 "reserved" ["_y"] &&
        header .consumer [] [] "Impl" (hdr false false [imp [] "Init" 1, imp [] "Std.Time" 2]) ==
          none &&
        -- Fail closed: a layout outside Lean 4.35's = `shape` (a bare modifier atom, no tail, a
        -- non-empty tail, a header missing a slot).
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [A "public" 1 0], nul [], A "import" 1 7, nul [], I "Std" 1 14, nul []]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 1 0, nul [], I "Std" 1 7]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 1 0, nul [], I "Std" 1 7, nul [A "." 1 10]]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        is (header .consumer [] [] "Impl" (N "Lean.Parser.Module.header" [nul [], nul []])) 1 0
          "shape" ["Lean.Parser.Module.header"] &&
        -- A header keyword slot holds its own keyword node (reviewer-21 R15, round 2): a foreign
        -- payload in the `module` or `prelude` slot = `shape`.
        is
          (header .consumer [] [] "Impl"
            (N "Lean.Parser.Module.header" [nul [A "label" 1 0], nul [], nul []]))
          1 0 "shape" ["Lean.Parser.Module.header"] &&
        is
          (header .consumer [] [] "Impl"
            (N "Lean.Parser.Module.header" [nul [], nul [N "x" [A "prelude" 1 0]], nul []]))
          1 0 "shape" ["Lean.Parser.Module.header"] &&
        -- A modifier slot holds its own modifier kind + keyword (reviewer-21 R15).
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [N "x" [A "public" 1 0]], nul [], A "import" 1 7, nul [], I "Std" 1 14,
                    nul []]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        -- I1 by name components + another batch module alone (reviewer-21 R9): a one-component
        -- `«Fvdep.X»` names no library module; `Impl` importing itself is refused.
        is
          (header .consumer ["Fvdep.X"] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 1 0, nul [], .ident ["Fvdep.X"] (some ⟨1, 7⟩),
                    nul []]]))
          1 0 "header" ["import", "Fvdep.X"] &&
        is (header .consumer [] ["Impl"] "Impl" (hdr false false [imp [] "Impl" 1])) 1 0 "header"
          ["import", "Impl"] &&
        -- A leafless import = its nearest positioned ancestor's location (C1; reviewer-21 R9).
        is
          (header .consumer [] [] "Impl"
            (hdr false false [imp [] "Std" 7, N "Lean.Parser.Module.import" []]))
          7 0 "shape" ["Lean.Parser.Module.import"] &&
        importsOf (hdr false false [imp [] "Init" 1, imp [] "Std.Time" 2]) ==
          ["Init", "Std.Time"] &&
        -- A library header's rows fail closed: a header or an import outside the layout = `none`.
        importsExact (hdr false false [imp [] "Init" 1, imp [] "Std.Time" 2]) ==
          some ["Init", "Std.Time"] &&
        importsExact (N "Lean.Parser.Module.header" [nul [], nul []]) == none &&
        importsExact
            (hdr false false
              [imp [] "Init" 1,
                N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 2 0, nul [], I "Std" 2 7]]) ==
          none),
    ("profile walk: fail closed — `namespace`, `section` + `end` layouts, anchor slots", fun _ =>
      is (run1 con (N "Lean.Parser.Command.namespace" [A "namespace" 1 0])) 1 0 "shape"
          ["Lean.Parser.Command.namespace"] &&
        is (run1 con (N "Lean.Parser.Command.end" [A "end" 1 0, nul [I "A" 1 4]])) 1 0 "shape"
          ["Lean.Parser.Command.end"] &&
        is
          (run1 con
            (N "Lean.Parser.Command.section"
              [N "Lean.Parser.Command.sectionHeader" [nul [], nul [], nul [], nul []],
                A "section" 1 0, nul [I "A" 1 8, I "B" 1 10]]))
          1 0 "shape" ["Lean.Parser.Command.section"] &&
        is
          (run1 con
            (N "Lean.Parser.Command.definition"
              [A "def" 1 0, N "Lean.Parser.Command.declId" [A "x" 1 4, nul []],
                N "Lean.Parser.Command.optDeclSig" [nul [], nul []],
                N "Lean.Parser.Command.declValSimple"
                  [A ":=" 1 6, num "1" 1 9, N "Lean.Parser.Termination.suffix" [nul [], nul []],
                    nul []],
                nul []]))
          1 4 "shape" ["Lean.Parser.Command.declId"] &&
        -- An `extends` parent's layout is exact (K0'): a missing or foreign `toFoo :` container
        -- = `shape`, the empty `null` + a named slot pass.
        is (run1 con (N "Lean.Parser.Command.structParent" [])) 1 0 "shape"
          ["Lean.Parser.Command.structParent"] &&
        -- An anonymous instance's name slot is exact (reviewer-21 R3): a missing one = `shape`.
        is (run1 lib (N "Lean.Parser.Command.instance" [])) 1 0 "shape"
          ["Lean.Parser.Command.instance"] &&
        -- An anchor kind on another anchor's path = `shape` (reviewer-21 R5).
        is
          (run1 con
            (N "Lean.Parser.Command.structExplicitBinder"
              [nul [], nul [],
                N "Lean.Parser.Command.structSimpleBinder" [I "rec" 1 0, I "field" 1 4]]))
          1 0 "shape" ["Lean.Parser.Command.structExplicitBinder"] &&
        is (run1 con (N "Lean.Parser.Command.structParent" [N "x" [], I "Base" 1 0])) 1 0 "shape"
          ["Lean.Parser.Command.structParent"] &&
        run1 con (N "Lean.Parser.Command.structParent" [nul [], I "Base" 1 0]) == none &&
        run1 con
            (N "Lean.Parser.Command.structParent"
              [nul [I "toBase" 1 0, A ":" 1 7], I "Base" 1 9]) ==
          none &&
        anchorOk (ks "Lean.Parser.Command.structParent") [nul [], N "x" []] &&
        !anchorOk (ks "Lean.Parser.Command.structParent") [nul [A "toP" 1 0], N "x" []] &&
        anchorOk (ks "Lean.Parser.Command.structParent") [nul [I "toP" 1 0, A ":" 1 4], N "x" []] &&
        !anchorOk (ks "Lean.Parser.Command.openSimple") [nul []] &&
        !anchorOk (ks "Lean.Parser.Command.openSimple") [nul [I "A" 1 5, A "x" 1 7]] &&
        anchorOk (ks "Lean.Parser.Command.openSimple") [nul [I "A" 1 5, I "B" 1 7]] &&
        -- A `where` helper's name is required (Lean 4.35 elaborates each helper as a named
        -- `let rec`; witness corpus): an empty name slot = `shape`, a named helper passes.
        !anchorOk (ks "Lean.Parser.Term.letRecDecl") [nul [], nul [], N "x" [N "y" [N "z" []]]] &&
        anchorOk (ks "Lean.Parser.Term.letRecDecl")
          [nul [], nul [], N "x" [N "y" [N "z" [I "tweak" 3 2]]]]),
    ("profile header: I1's import sets + I2's names, per role", fun _ =>
      importOk .consumer [] [] "Impl" ["Init"] &&
        !importOk .consumer [] [] "Impl" ["Init", "Core"] &&
        importOk .consumer [] [] "Impl" ["Std"] &&
        importOk .consumer [] [] "Impl" ["Std", "Time"] &&
        !importOk .consumer [] [] "Impl" ["Lean"] &&
        importOk .consumer ["Fvdep.X"] [] "Impl" ["Fvdep", "X"] &&
        !importOk .consumer ["FvdepPreview"] [] "Impl" ["FvdepPreview"] &&
        !importOk .consumer [] [] "Impl" ["Fvdep", "X"] &&
        importOk .consumer [] ["Impl.B"] "Impl" ["Impl", "B"] &&
        importOk .library [] ["Fvdep.Y"] "Fvdep.X" ["Fvdep", "Y"] &&
        !importOk .library [] [] "Fvdep.X" ["Fvdep", "Y"] &&
        !importOk .library [] ["FvdepPreview.Y"] "Fvdep.X" ["FvdepPreview", "Y"] &&
        importOk .library [] ["FvdepPreview.Y"] "FvdepPreview.X" ["FvdepPreview", "Y"] &&
        -- Component identity, never the printed name; another batch module, never itself
        -- (reviewer-21 R9).
        !importOk .consumer ["Fvdep.X"] [] "Impl" ["Fvdep.X"] &&
        !importOk .consumer [] ["Impl", "Impl.B"] "Impl" ["Impl"] &&
        !importOk .library [] ["Fvdep.X"] "Fvdep.X" ["Fvdep", "X"] &&
        nameOk .consumer "Impl" &&
        !nameOk .consumer "Std.X" &&
        !nameOk .consumer "FvdepX" &&
        !nameOk .consumer "Impl._x" &&
        nameOk .library "Fvdep.X" &&
        nameOk .library "FvdepPreview" &&
        !nameOk .library "Other.X"),
    ("profile grammar: Init first, toolchain roots in depth-first order, each once", fun _ =>
      let g := fun (pairs : List (String × List String)) (m : String) =>
        grammar (fun x => (pairs.lookup x).getD []) 64 m
      g [("M", ["L", "Std.Time"]), ("L", ["Std.Data.HashMap"])] "M" ==
          ["Init", "Std.Data.HashMap", "Std.Time"] &&
        g [("M", ["Std.Time", "L"]), ("L", ["Std.Data.HashMap"])] "M" ==
          ["Init", "Std.Time", "Std.Data.HashMap"] &&
        g [("M", ["Init", "Std", "Std"])] "M" == ["Init", "Std"] &&
        g [("M", ["A"]), ("A", ["M", "Std"])] "M" == ["Init", "Std"] &&
        g [] "M" == ["Init"])]

/-- `fvdep-dev profile walk` over the modules `files` (module = the file's stem): its last output
line, else `<rc n>`. -/
def walkFiles (files : List (String × String)) (extra : List String := []) : IO String := do
  let d ← IO.FS.createTempDir
  try
    for (m, text) in files do
      IO.FS.writeFile (d / (m ++ ".lean")) text
    let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
    let o ←
      IO.Process.output
          { cmd := dev.toString,
            args :=
              #["profile", "walk"] ++ extra.toArray ++
                (files.map fun x => (d / (x.1 ++ ".lean")).toString).toArray }
    return ((o.stdout.splitOn "\n").filter (!·.isEmpty)).getLast?.getD s!"<rc {o.exitCode}>"
  finally
    IO.FS.removeDirAll d

/-- `walkFiles` over one module `Impl` holding `text`. -/
def walkLine (text : String) (extra : List String := []) : IO String :=
  walkFiles [("Impl", text)] extra

/-- R's expected findings on Lean's own trees (contract U6 R; tester-8's suite = the blind
grader). -/
def rCases : List (String × String) :=
  [("def a := 1\n#eval a\n", "refused Impl 2:0 kind Lean.Parser.Command.eval"),
    ("@[inline] def f := 1\n", "refused Impl 1:0 kind Lean.Parser.Term.attributes"),
    ("instance (priority := low) : Inhabited Nat := ⟨0⟩\n",
      "refused Impl 1:9 kind Lean.Parser.Command.namedPrio"),
    ("def T := Nat\nderiving Repr\n",
      "refused Impl 2:0 atom Lean.Parser.Command.definition deriving"),
    ("def x := let +nondep n := 1; n\n", "refused Impl 1:13 kind Lean.Parser.Term.letPosOpt"),
    ("def f (n : Nat) : Nat := f n\ndecreasing_by decide +native\n",
      "refused Impl 2:21 kind Lean.Parser.Tactic.configItem"),
    ("noncomputable section\nend\n",
      "refused Impl 1:0 atom Lean.Parser.Command.sectionHeader noncomputable"),
    ("structure S where\n  a : Nat\n  deriving @[expose] Repr\n",
      "refused Impl 3:11 atom Lean.Parser.Command.derivingClass @["),
    ("structure S where\n  a : Nat\n  deriving Repr, ToJson\n",
      "refused Impl 3:17 name deriving ToJson"),
    ("structure S where\n  a : Nat\n  deriving Repr (x := 1)\n",
      "refused Impl 3:11 shape Lean.Parser.Command.derivingClass"),
    ("namespace String\nnamespace Internal\nend Internal\nend String\n",
      "refused Impl 2:0 scope namespace String.Internal"),
    ("open Nat Array List\n", "refused Impl 1:9 scope open Array"),
    ("public import Std\n", "refused Impl 1:0 parse cannot use `public import` without `module`"),
    ("import Lean.Elab.Command\n", "refused Impl 1:0 header import Lean.Elab.Command"),
    ("def Std.foo := 1\n", "refused Impl 1:4 ownership Std.foo"),
    ("def f (_x : Nat) := 1\n", "refused Impl 1:7 reserved _x"),
    ("inductive T where\n  | rec\n", "refused Impl 2:4 reserved rec"),
    ("structure Parent where\n  a : Nat\nstructure Child extends rec : Parent\n",
      "refused Impl 3:24 reserved rec"),
    ("def main := 1\n", "refused Impl 1:4 reserved main"),
    ("def a := (1\n", "refused Impl 2:0 parse unexpected end of input; expected ')', ',' or ':'"),
    ("def a := 1\n#exit\ndef b := 2\n", "refused Impl 2:0 kind Lean.Parser.Command.exit"),
    ("def «é» := sorry\n", "refused Impl 1:11 kind Lean.Parser.Term.sorry"),
    ("def a := 1\r\ndef b := sorry\r\n", "refused Impl 2:9 kind Lean.Parser.Term.sorry"),
    ("namespace Foo\ndef main := 1\nend Foo\n", "accepted"),
    ("structure Parent where\n  a : Nat\nstructure Child extends toParent : Parent\n", "accepted"),
    ("def a : IO Nat := do\n  let mut s := 0\n  for x in [1, 2] do\n    s := s + x\n  return s\n",
      "accepted"),
    ("def f (n : Nat) : Nat := if h : n = 0 then 0 else f (n - 1)\ndecreasing_by omega\n",
      "accepted"),
    ("open Array (push)\n", "accepted")]

/-- U6-C's regressions on Lean's own trees: K's own tokens the probe corpus missed (each admitted
form accepted), `end A.B` popping one scope per component. -/
def cCases : List (String × String) :=
  [("def p : Prop := ∃ n : Nat, n = n\n", "accepted"),
    ("def p : Prop := ∃ (n : Nat), n = n\n", "accepted"),
    ("def a : IO Unit := do\n  if h : 1 = 1 then pure () else pure ()\n", "accepted"),
    ("def a : IO Unit := do\n  for h : x in [1, 2] do\n    pure ()\n", "accepted"),
    ("def a : IO Unit := do\n  for x in [1, 2], y in [3, 4] do\n    pure ()\n", "accepted"),
    ("def a (x y : Nat) : IO Unit := do\n  match x, y with\n  | _, _ => pure ()\n", "accepted"),
    ("structure Q where\n  p : Nat × Nat\ndef q (x : Q) : Q := { x with p.1 := 1 }\n", "accepted"),
    ("def f := g where\n  g := 1; h := 2\n", "accepted"),
    ("structure P where\n  a : Nat\n  b : Nat\ndef p : P where\n  a := 1; b := 2\n", "accepted"),
    ("def f.{u, v} (α : Sort u) (β : Sort v) := 1\n", "accepted"),
    ("structure P where\n  a : Nat\n  b : Nat\ndef p : P := { a := 1, b := 2 : P }\n", "accepted"),
    ("structure P where\n  a : Nat\ndef p (x y : P) : P := { x, y with a := 1 }\n", "accepted"),
    ("def f : Nat → Nat := (. + 1)\n", "accepted"), ("structure S :=\n  a : Nat\n", "accepted"),
    ("inductive T :=\n  | a\n", "accepted"),
    ("namespace Trial.Nested\nend Trial.Nested\nnamespace List\n",
      "refused Impl 3:0 scope namespace List"),
    ("namespace A.B\nend A.B\ndef Fvdep.foo := 1\n", "refused Impl 3:4 ownership Fvdep.foo")]

def ioCases : List (String × IO Bool) :=
  [(s!"profile walk: {rCases.length} of R's expected findings + twins on Lean's own trees",
      rCases.allM fun (text, want) => return (← walkLine text) == want),
    (s!"profile walk: {cCases.length} of U6-C's table + scope regressions", do
      let mut ok := true
      for (text, want) in cCases do
        let got ← walkLine text
        unless got == want do
          IO.eprintln s!"  {String.ofList (text.toList.take 60)}: got {got}, want {want}"
          ok := false
      return ok),
    ("profile walk: a 20,000-term left-nested chain stops at `cap depth 4096` on a 256 KiB stack",
      do
      -- The chain is as deep as its length; the converter's loop bounds the work at the cap. Lean
      -- runs `main` on its own thread (`lean_run_main`, 1 GiB by default): `LEAN_STACK_SIZE_KB`
      -- sizes it, `ulimit -s` binds only the initial thread. A recursive traversal of the chain
      -- crashes at 256 KiB (mutants M24, M25).
      let d ← IO.FS.createTempDir
      try
        IO.FS.writeFile (d / "Impl.lean")
            ("def a : List Nat := " ++ " ++ ".intercalate (List.replicate 20000 "[1]") ++ "\n")
        let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
        let o ←
          IO.Process.output
              { cmd := dev.toString
                args := #["profile", "walk", (d / "Impl.lean").toString]
                env := #[("LEAN_STACK_SIZE_KB", some "256")] }
        return o.stdout == "grammar Impl Init\nrefused Impl 1:20 cap depth 4096\n" &&
            o.exitCode == 1
      finally
        IO.FS.removeDirAll d),
    ("profile walk: a cap at a leafless occurrence = its nearest enclosing occurrence's location",
      do
      -- `def a := 1`: occurrence 29 = `declValSimple`'s empty last child ⇒ `:=` @ 1:6 (not `def`).
      return (← walkLine "def a := 1\n" ["--limit=nodes=28"]) == "refused Impl 1:6 cap nodes 28" &&
          (← walkLine "def a := 1\n" ["--limit=nodes=29"]) == "refused Impl 1:0 cap nodes 29" &&
          (← walkLine "def a := 1\n" ["--limit=nodes=30"]) == "accepted" &&
          (← walkLine "def a := 1\n" ["--limit=batchNodes=29"]) == "over"),
    ("profile walk: the named instance binder + ASCII strict-implicit spellings (reviewer-22 T4)",
      do
      return (← walkLine "def named [h : Inhabited Nat] : Nat := h.default\n") == "accepted" &&
          (← walkLine "def strict {{α : Type}} (x : α) : α := x\n") == "accepted"),
    ("profile walk: bytes that are not UTF-8 refuse at the module's header", do
      let d ← IO.FS.createTempDir
      try
        IO.FS.writeBinFile (d / "Impl.lean") ⟨#[100, 101, 102, 32, 255, 10]⟩
        let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
        let o ←
          IO.Process.output
              { cmd := dev.toString, args := #["profile", "walk", (d / "Impl.lean").toString] }
        return o.stdout == "refused Impl 1:0 parse the source is not UTF-8\n" && o.exitCode == 1
      finally
        IO.FS.removeDirAll d),
    ("profile walk: a toolchain import the toolchain lacks = I1's refusal at it, no load", do
      -- Before any grammar loads (P5): a failed `importModules` would end the child as
      -- infrastructure, while U5 K2 makes an absent import the consumer's own refusal. Order: a
      -- module's pure header rules over every import, then presence; module by module.
      return (← walkLine "import Std.NoSuch\ndef a := 1\n") ==
            "refused Impl 1:0 header import Std.NoSuch" &&
          (← walkLine "import Std.Time\nimport Std.NoSuch\ndef a := 1\n") ==
            "refused Impl 2:0 header import Std.NoSuch" &&
          (← walkLine "import Std.NoSuch\nimport Lean.Elab.Command\ndef a := 1\n") ==
            "refused Impl 2:0 header import Lean.Elab.Command" &&
          (←
              walkFiles
                  [("A", "import Std.NoSuch\ndef a := 1\n"),
                    ("B", "import Lean.Elab.Command\ndef b := 1\n")]) ==
            "refused A 1:0 header import Std.NoSuch" &&
          (← walkLine "import Std.Data.HashMap\ndef a := 1\n") == "accepted"),
    ("profile step: a source name that is no module writes nothing (`.tmp.x` = `/tmp/x.lean`)", do
      -- Lean's `/` returns an absolute right side whole: an unguarded write of `.tmp.<n>`'s
      -- `modulePath` lands at `/tmp/<n>.lean`, outside the run directory.
      let d ← IO.FS.createTempDir
      let stray : System.FilePath := "/tmp/fvdepRunStepProbe.lean"
      try
        let r ←
          tryCatch
              (FvdepIO.Profile.runStep "/nonexistent/bwrap" (d / "sys") (d / "run") "{}".toUTF8
                [(".tmp.fvdepRunStepProbe", "x".toUTF8)] {})
              fun _ => pure (.setup "threw")
        let named :=
          match r with
          | .setup why => why == "the batch names .tmp.fvdepRunStepProbe, not a module name"
          | _ => false
        return named && !(← stray.pathExists)
      finally
        try
          IO.FS.removeFile stray
        catch _ =>
          pure ()
        IO.FS.removeDirAll d),
    ("profile walk: a `--limit` value that is no whole number = a usage error", do
      return (← walkLine "def a := 1\n" ["--limit=nodes=x"]) == "<rc 2>"),
    ("profile walk: the library role refuses a declaration outside the module's root", do
      let d ← IO.FS.createTempDir
      try
        IO.FS.writeFile (d / "Fvdep.X.lean") "def Foo.bar := 1\n"
        let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
        let o ←
          IO.Process.output
              { cmd := dev.toString,
                args := #["profile", "walk", "--library", (d / "Fvdep.X.lean").toString] }
        return o.stdout == "grammar Fvdep.X Init\nrefused Fvdep.X 1:4 ownership Foo.bar\n" &&
            o.exitCode == 1
      finally
        IO.FS.removeDirAll d)]

end ProfileC

namespace CLibT

open FvdepCore FvdepCore.CLib

def cfile (ls : List String) : ByteArray := (String.join (ls.map (· ++ "\n"))).toUTF8

def modN : Lean.Name := `Launch.Base64Abi

def initL : String := "LEAN_EXPORT lean_object* initialize_Launch_Base64Abi(uint8_t builtin) {"

def decL : String := "LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(lean_object* x_1){"

def encL : String := "LEAN_EXPORT lean_object* l_Launch_Base64Abi_encode(lean_object* x_1){"

def boxL : String := "LEAN_EXPORT lean_object* l_Launch_Base64Abi_encode___boxed(lean_object* x_1){"

/-- A phase-1 C file of `Launch.Base64Abi` around `body` (prototypes + braces as Lean emits
them). -/
def unit (body : List String) : ByteArray :=
  cfile
    (["// Lean compiler output", "// Module: Launch.Base64Abi", "#include <lean/lean.h>",
        "LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(lean_object*);",
        "LEAN_EXPORT lean_object* l_Launch_Base64Abi_encode___boxed(lean_object*);"] ++
      body)

def ok? (r : Except String Binding) (b : Binding) : Bool :=
  match r with
  | .ok x => x == b
  | .error _ => false

def refused (r : Except String Binding) :
    Bool := match r with
  | .ok _ => false
  | .error _ => true

def q (impl : Lean.Name) (fs : List (Lean.Name × ByteArray)) : Except String Binding :=
  qualify impl fs

def rec0 : Record :=
  { built := "2026-12-04T00:00:00Z"
    header := "aa"
    library := "bb"
    module := "base64.encode"
    receipt := "cc"
    shape := "encoder"
    verificationProfile := "fvdep/verification/1"
    version := "1.0.0" }

def pins : List NativeFile := [⟨"bin/leanc", "11", 493⟩, ⟨"bin/clang", "22", 493⟩]

def cases : List (String × (Unit → Bool)) :=
  [("clib: S7 names — stem, role names, files (U9 S7)", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.encode_url" with
      | some m =>
        stem m == "base64_encode_url" && callName m == "fvdep_call_base64_encode_url" &&
          initName m == "fvdep_init_base64_encode_url" &&
          freeName m == "fvdep_free_base64_encode_url" &&
          headerFile m == "fvdep_base64_encode_url.h" &&
          libraryFile m == "libfvdep_base64_encode_url.so" &&
          helperFile == "libfvdep_shim.so.1" &&
          recordFile == "fvdep-build.json" &&
          lockFile == ".fvdep-build.lock"
      | none => false),
    ("clib: S7 the stem tells two ids apart where `.` + `_` trade places (U9 S7)", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "demo.call",
        FvdepCore.Ids.ModuleId.parse "demo.call_init" with
      | some a, some b => stem a != stem b && callName a != initName b && callName b != initName a
      | _, _ => false),
    ("clib: Q1 the toolchain's names — direct, boxed (`___boxed` + after `__`), initializer",
      fun _ =>
      directName `Launch.Base64Abi.encode == "l_Launch_Base64Abi_encode" &&
        boxedName `Launch.Base64Abi.encode == "l_Launch_Base64Abi_encode___boxed" &&
        boxedName `Launch.Base64Abi.enc_ == "l_Launch_Base64Abi_enc___00__boxed" &&
        initializer modN == "initialize_Launch_Base64Abi"),
    ("clib: Q3 a direct definition alone = the direct function (owned)", fun _ =>
      ok? (q `Launch.Base64Abi.decode [(modN, unit [decL, "_start:", "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q3 a boxed wrapper beside it = the boxed wrapper", fun _ =>
      ok? (q `Launch.Base64Abi.encode [(modN, unit [encL, "}", boxL, "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_encode___boxed", .boxed, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q3 the boxed name after a stem ending in `__` (`_00__boxed`)", fun _ =>
      ok?
        (q `Launch.Base64Abi.enc_
          [(modN,
              unit
                ["LEAN_EXPORT lean_object* l_Launch_Base64Abi_enc__(lean_object* x_1){", "}",
                  "LEAN_EXPORT lean_object* l_Launch_Base64Abi_enc___00__boxed(lean_object* x_1){",
                  "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_enc___00__boxed", .boxed, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q3 the declaring module among others; another module's initializer ignored", fun _ =>
      ok?
        (q `Launch.Base64Abi.decode
          [(`Launch.Other,
              cfile
                ["LEAN_EXPORT lean_object* l_Launch_Other_f(lean_object* x_1){", "}",
                  "LEAN_EXPORT lean_object* initialize_Launch_Other(uint8_t builtin) {", "}"]),
            (modN, unit [decL, "}", initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q2 a line naming the symbol as a suffix, or without LEAN_EXPORT, defines nothing",
      fun _ =>
      ok?
        (q `Launch.Base64Abi.decode
          [(modN,
              unit
                ["LEAN_EXPORT lean_object* xl_Launch_Base64Abi_decode(lean_object* x_1){", "}",
                  "lean_object* l_Launch_Base64Abi_decode(lean_object* x_9){", "}", decL, "}",
                  initL, "}"])])
        ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩),
    ("clib: Q5 no definition, a prototype alone, two files, a repeat → refused", fun _ =>
      refused (q `Launch.Base64Abi.decode [(modN, unit [initL, "}"])]) &&
        refused (q `Launch.Base64Abi.decode []) &&
        refused
          (q `Launch.Base64Abi.decode
            [(modN, unit [decL, "}", initL, "}"]), (`Launch.B, cfile [decL, "}"])]) &&
        refused (q `Launch.Base64Abi.decode [(modN, unit [decL, "}", decL, "}", initL, "}"])])),
    ("clib: Q5 another arity, a parameter that is no C identifier → refused", fun _ =>
      refused
          (q `Launch.Base64Abi.decode
            [(modN,
                unit
                  ["LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(lean_object* x_1, " ++
                      "lean_object* x_2){",
                    "}", initL, "}"])]) &&
        refused
          (q `Launch.Base64Abi.decode
            [(modN,
                unit
                  ["LEAN_EXPORT lean_object* l_Launch_Base64Abi_decode(uint8_t x_1){", "}", initL,
                    "}"])])),
    ("clib: Q5 a boxed name in another form or twice → refused (no fallback to the direct)",
      fun _ =>
      refused
          (q `Launch.Base64Abi.encode
            [(modN,
                unit
                  [encL, "}",
                    "LEAN_EXPORT uint8_t l_Launch_Base64Abi_encode___boxed(lean_object* x_1){", "}",
                    initL, "}"])]) &&
        refused
          (q `Launch.Base64Abi.encode
            [(modN, unit [encL, "}", boxL, "}", boxL, "}", initL, "}"])])),
    ("clib: Q5 the initializer absent, in another form or twice → refused", fun _ =>
      refused (q `Launch.Base64Abi.decode [(modN, unit [decL, "}"])]) &&
        refused
          (q `Launch.Base64Abi.decode
            [(modN,
                unit
                  [decL, "}",
                    "LEAN_EXPORT lean_object* initialize_Launch_Base64Abi(uint8_t builtin){",
                    "}"])]) &&
        refused (q `Launch.Base64Abi.decode [(modN, unit [decL, "}", initL, "}", initL, "}"])])),
    ("clib: Q4 the result class table", fun _ =>
      resultClass `Fvdep.Abi.V1_0_0.encoder == some .bytes &&
        resultClass `Fvdep.Abi.V1_0_0.decoder == some .optBytes &&
        resultClass `Fvdep.Abi.V1_0_0.text == none),
    ("clib: H2 the record's bytes = §6's canonical object + LF", fun _ =>
      encodeRecord rec0 ==
        ("{\"built\":\"2026-12-04T00:00:00Z\",\"header\":\"aa\",\"library\":\"bb\"," ++
            "\"module\":\"base64.encode\",\"receipt\":\"cc\",\"schema\":1,\"shape\":\"encoder\"," ++
            "\"shim\":\"fvdep/c-shim/2\",\"verification_profile\":\"fvdep/verification/1\"," ++
            "\"version\":\"1.0.0\"}\n").toUTF8),
    ("clib: H1 the header — guard, prototypes, the shared status macros", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.encode",
        FvdepCore.Ids.ModuleId.parse "base64.decode" with
      | some e, some d =>
        let he := headerText e "1.0.0" "encoder"
        let hd := headerText d "1.0.0" "decoder"
        let macros (h : String) :=
          (h.splitOn "\n").filter fun l =>
            l.startsWith "#define FVDEP_E" || l.startsWith "#define FVDEP_OK" ||
              l.startsWith "#define FVDEP_R"
        (he.splitOn "#ifndef FVDEP_BASE64_ENCODE_H\n#define FVDEP_BASE64_ENCODE_H\n").length == 2 &&
          (he.splitOn
                ("int fvdep_call_base64_encode(const uint8_t *in, size_t in_len, " ++
                  "uint8_t **out, size_t *out_len);\n")).length ==
            2 &&
          (he.splitOn "void fvdep_free_base64_encode(uint8_t *p);\n").length == 2 &&
          macros he == macros hd &&
          (macros he).length == 6
      | _, _ => false),
    ("clib: P1 the fingerprint refusal exactly on another fingerprint", fun _ =>
      fingerprintStop FvdepCore.Judge.verification FvdepCore.Judge.verification.fingerprint ==
          none &&
        (fingerprintStop FvdepCore.Judge.verification "00").isSome),
    ("clib: P2 the first differing pin (absent, another digest, a missing or surplus " ++
        "observation)",
      fun _ =>
      nativeStop pins [some "11", some "22"] == none &&
        nativeStop pins [none, some "22"] == some "bin/leanc" &&
        nativeStop pins [some "11", some "23"] == some "bin/clang" &&
        nativeStop pins [some "11"] == some "bin/clang" &&
        nativeStop pins [some "11", some "22", some "33"] ==
          some "an observation beyond the native manifest"),
    ("clib: P2 the native manifest — distinct paths ascending, 64-hex digests, executables " ++
        "under bin/ read-only (0555), the rest 0444",
      fun _ =>
      let m := FvdepCore.CLib.Native.manifest
      let ps := m.map (·.path)
      m.length == 58 && FvdepCore.CLib.Recipe.order ps == ps && ps.eraseDups.length == ps.length &&
        m.all fun w =>
          w.sha256.length == 64 && w.sha256.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
            w.mode == (if w.path.startsWith "bin/" then 365 else 292)),
    ("clib: C2 the recipe — closure modules by name, then the stub, the helper + the two links; " ++
        "the helper's arguments run every command but the last via --run (U5 R8)",
      fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.decode" with
      | none => false
      | some mid =>
        let b : Binding :=
          ⟨modN, "l_Launch_Base64Abi_decode", .direct, "initialize_Launch_Base64Abi"⟩
        let cmds :=
          FvdepCore.CLib.Recipe.commands ["Launch.Base64", "Fvdep.Abi.V1_0_0"] mid b .optBytes
            shimId
        let sources := cmds.filterMap fun c => c.find? (·.startsWith "/fvdep/src/")
        sources ==
            ["/fvdep/src/c/Fvdep/Abi/V1_0_0.c", "/fvdep/src/c/Launch/Base64.c",
              "/fvdep/src/shim/fvdep_stub.c", "/fvdep/src/shim/fvdep_shim.c"] &&
          (cmds[2]?.map fun c =>
              ["-DFVDEP_M=base64_decode", "-DFVDEP_FN=l_Launch_Base64Abi_decode",
                    "-DFVDEP_INIT=initialize_Launch_Base64Abi", "-DFVDEP_OPTION=1",
                    "-DFVDEP_SHIM_ID=\"fvdep/c-shim/2\"", "-Werror"].all
                c.contains) ==
            some true &&
          cmds.getLast? ==
            some
              ["/fvdep/sysroot/bin/leanc", "-shared", "-o",
                "/fvdep/work/out/libfvdep_base64_decode.so", "/fvdep/work/obj/0.o",
                "/fvdep/work/obj/1.o", "/fvdep/work/obj/stub.o", "-L/fvdep/work/out",
                "-l:libfvdep_shim.so.1", "-lleanshared", "-Wl,-soname,libfvdep_base64_decode.so",
                "-Wl,-z,defs", "-Wl,-z,nodelete", "-Wl,-rpath,$ORIGIN"] &&
          (match FvdepIO.Step.plan (FvdepCore.CLib.Recipe.helperArgs 4096 cmds) with
          | .ok r =>
            r.runs == cmds.dropLast && some r.argv == cmds.getLast? && r.mkdirs == ["obj", "out"] &&
              r.fileBytes == some 4096
          | .error _ => false) &&
          !(FvdepCore.CLib.Recipe.helperCommands shimId false).flatten.contains
              "-DFVDEP_SHIM_TEST" &&
          (FvdepCore.CLib.Recipe.helperCommands "x" true).flatten.contains "-DFVDEP_SHIM_TEST"),
    ("clib: C3 the step's verdict — exactly the wanted files = built; a nonzero exit = the C " ++
        "build step's failure + its first diagnostic; another frame = internal; a refused " ++
        "start, the deadline = U5's class",
      fun _ =>
      let res (o : FvdepCore.Sandbox.Outcome) (c : FvdepCore.Phase.Child) :
        FvdepCore.Phase.StepResult :=
        { outcome := o, frame := .ok c true, exhausted := false, diagnostic := "x.c:1:1: error: e" }
      let want := ["libfvdep_shim.so.1", "libfvdep_a_b.so"]
      let v := FvdepCore.CLib.Recipe.verdict
      v want want.reverse (res (.exited 0) (.exited 0)) == none &&
        v want want (res (.exited 1) (.exited 1)) == some (.failed "x.c:1:1: error: e") &&
        (v want (want ++ ["x"]) (res (.exited 0) (.exited 0)) matches some (.internal _)) &&
        (v want want (res (.setupFailed "s") (.exited 0)) matches some (.infra .sandboxSetup _)) &&
        (v want want (res .timedOut (.exited 0)) matches some (.infra .io _)))]

/-- A fresh directory under `/tmp` for `f`, removed after it. -/
def withTemp (f : System.FilePath → IO Bool) : IO Bool := do
  let dir : System.FilePath := s!"/tmp/fvdep-clib-test.{← IO.Process.getPID}.{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    f dir
  finally
    IO.FS.removeDirAll dir

def ioCases : List (String × IO Bool) :=
  [("clib: S the embedded shim sources = c/clib/ byte for byte", do
      FvdepCore.CLib.Shim.sources.allM fun s => do
          return s.2 == (← IO.FS.readFile (System.FilePath.mk ".." / "c" / "clib" / s.1))),
    ("clib: P2 the closed view — regular copies (a link's target), exactly the pins; an extra " ++
        "file or a link in it = invalid, restaged; a changed original = toolchain, named",
      withTemp fun dir => do
        let sys := dir / "sys"
        IO.FS.createDirAll (sys / "bin")
        IO.FS.createDirAll (sys / "lib")
        IO.FS.writeFile (sys / "bin" / "x") "a"
        IO.FS.writeFile (sys / "lib" / "y") "b"
        let _ ← IO.Process.run { cmd := "ln", args := #["-s", "y", (sys / "lib" / "z").toString] }
        let h (s : String) := FvdepIO.Hash.sha256Hex s.toUTF8
        let pins : List NativeFile :=
          [⟨"bin/x", h "a", 365⟩, ⟨"lib/y", h "b", 292⟩, ⟨"lib/z", h "b", 292⟩]
        let seen ← FvdepIO.CLib.observe sys pins
        let e ← FvdepIO.Tools.env (dir / "cache") (dir / "run") {}
        let regular (v : System.FilePath) : IO Bool :=
          (["bin/x", "lib/y", "lib/z"] : List String).allM fun (p : String) => do
            return (← (v / p).symlinkMetadata).type == .file
        let .ok v ← FvdepIO.CLib.resolve e sys pins | return false
        let first := (← regular v) && (← FvdepIO.CLib.valid v pins)
        IO.FS.writeFile (v / "extra") "x"
        let extra := !(← FvdepIO.CLib.valid v pins)
        let .ok v2 ← FvdepIO.CLib.resolve e sys pins | return false
        let restaged := v2 == v && (← FvdepIO.CLib.valid v2 pins) && !(← (v2 / "extra").pathExists)
        IO.FS.removeFile (v2 / "lib" / "y")
        let _ ← IO.Process.run { cmd := "ln", args := #["-s", "z", (v2 / "lib" / "y").toString] }
        let link := !(← FvdepIO.CLib.valid v2 pins)
        IO.FS.writeFile (sys / "lib" / "y") "c"
        let changed := nativeStop pins (← FvdepIO.CLib.observe sys pins) == some "lib/y"
        let refused ←
          match ← FvdepIO.CLib.resolve e sys pins with
          | .error (.toolchain d) =>
            pure (d == "lib/y differs from the pinned toolchain file")
          | _ =>
            pure false
        FvdepIO.Cache.unpinAll e
        return seen == [some (h "a"), some (h "b"), some (h "b")] && first && extra && restaged &&
            link &&
            changed &&
            refused)]

end CLibT

namespace BuildLibT

open FvdepCore FvdepCore.Workflow

/-- A run's observable effects: the writes, the build-side + output effects named in order. -/
def trace (answer : FvdepCore.Eff → FvdepCore.Response) :
    Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .file _ name _ => ["read:" ++ name]
      | .workflow (.capture ..) => ["capture"]
      | .workflow (.tools _) => ["tools"]
      | .workflow .natives => ["natives"]
      | .workflow .sysview => ["sysview"]
      | .workflow (.barrier ..) => ["barrier"]
      | .workflow (.phase1 ..) => ["phase1"]
      | .workflow (.cbuild ..) => ["cbuild"]
      | .workflow .clock => ["clock"]
      | .workflow (.outDir ..) => ["outdir"]
      | .workflow (.outMake o) => ["mkdir:" ++ o]
      | .workflow (.outGuard o) => ["guard:" ++ o]
      | .workflow (.outRemove o) => ["remove:" ++ o]
      | .workflow (.outPut o n _) => [s!"put:{o}/{n}"]
      | .snapshot .. => ["snapshot"]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

def h : ByteArray → String := FvdepIO.Hash.sha256Hex

/-- The `base64.encode` proof entry of shape `abi` (implementation `Impl.encode`). -/
def entry : FvdepCore.Manifest.Entry :=
  ⟨{ CheckT.declOf
        .proof with
      module := (FvdepCore.Ids.ModuleId.parse "base64.encode").getD Core.modId
      shape := some .abi },
    ["Impl"], ["Proof"], none⟩

/-- A delivered job: its receipt's phase-1 export = `hexOf 'd'`; `--out` = `/o`. -/
def job : FvdepCore.Workflow.BuildLib.Job :=
  let c := CheckT.ctxOf .required none
  { c :=
      { c with
        mf := { c.mf with modules := [entry] }
        entries := [entry] }
    out := "/o"
    e := entry
    receipt :=
      .proof
        ⟨{ CheckT.vkey.request with decl := entry.decl }, Core.commit,
          FvdepCore.Judge.verification.id, .required, "2026-12-04T00:00:00Z"⟩
        (CheckT.hexOf 'd') (CheckT.hexOf 'e')
    d1 := CheckT.hexOf 'd'
    srcs := []
    impl := [("Impl", "def x := 1\n".toUTF8)] }

/-- `Impl`'s phase-1 C: the direct form + the initializer (Q2), or `lines`. -/
def implC (lines : List String := ["LEAN_EXPORT lean_object* l_Impl_encode(lean_object* x_1){", "}",
    "LEAN_EXPORT lean_object* initialize_Impl(uint8_t builtin) {", "}"]) : ByteArray :=
  (String.join (lines.map (· ++ "\n"))).toUTF8

def cfile (path : String) (b : ByteArray) : CFile := ⟨⟨path, b.size, h b⟩, b⟩

def libC : CFile := cfile "Fvdep/Abi/V1_0_0.c" "// library\n".toUTF8

def p1 (d1 : String) (impl : List CFile := [cfile "Impl.c" implC]) :
    Except Oracle.Cause Phase1Out :=
  .ok ⟨.phase1 (.ok d1), impl, [libC]⟩

/-- Phase 1 with the receipt's export. -/
def good : Except Oracle.Cause Phase1Out := p1 (CheckT.hexOf 'd')

/-- The C step's observation: exit `code` with `framed` (the frame complete) + its diagnostic. -/
def built (code : Nat) (framed : List String) (diag : String := "") : FvdepCore.Response :=
  .workflow
    (.cbuild
      (.ok
        ⟨{ outcome := .exited code
           frame := .ok (.exited code) true
           exhausted := false
           diagnostic := diag }, framed.map fun p => (p, p.toUTF8)⟩))

def lib : String := "libfvdep_base64_encode.so"

/-- Every effect after phase 1 answered: the C step `cb`, the clock `t`, the guard `g`, the
removal `rm`, each replace by `put` (by file name). -/
def answer (cb : FvdepCore.Response) (t : String := "2026-12-04T00:00:00Z") (g : GuardObs := .held)
    (rm : Except String Unit := .ok ()) (put : String → Except String Unit := fun _ => .ok ()) :
    FvdepCore.Eff → FvdepCore.Response
  | .workflow (.cbuild ..) => cb
  | .workflow .clock => .workflow (.clock t)
  | .workflow (.outMake _) => .workflow (.written (.ok ()))
  | .workflow (.outGuard _) => .workflow (.guard g)
  | .workflow (.outRemove _) => .workflow (.written rm)
  | .workflow (.outPut _ n _) => .workflow (.written (put n))
  | _ => .done

/-- `afterPhase1` over phase 1's answer `r` (ABI shape `abi`), every later effect by `ans`. -/
def after (r : Except Oracle.Cause Phase1Out) (ans : FvdepCore.Eff → FvdepCore.Response)
    (abi : Lean.Name := `Fvdep.Abi.V1_0_0.encoder) : List String × Option UInt32 :=
  trace ans 40 (FvdepCore.Workflow.BuildLib.afterPhase1 h job "Impl.encode" abi "/sys" "/view" r)

def nb (reason : String) : String := s!"out:NOT BUILT base64.encode@1.0.0: {reason}\n"

def okC : FvdepCore.Response := built 0 ["libfvdep_shim.so.1", lib]

/-- The C step's observation at the deadline. -/
def timedOut : FvdepCore.Phase.StepResult :=
  { outcome := .timedOut, frame := .missing, exhausted := false, diagnostic := "" }

def cases : List (String × (Unit → Bool)) :=
  [("build-lib: e1 ≠ the receipt's phase1_export → NOT BUILT … the implementation changed, " ++
        "exit 1, no C step, no write (U9 R2, B2)",
      fun _ =>
      after (p1 (CheckT.hexOf 'x')) (answer okC) == ([nb "the implementation changed"], some 1)),
    ("build-lib: an ABI shape without a C result class → NOT BUILT … no C binding, exit 1, " ++
        "before R3, Q + C (U9 Q4; the deferred unsupported-shape control)",
      fun _ =>
      after good (answer okC) `Fvdep.Abi.Trial.other ==
        ([nb "build-lib has no C binding for the shape Fvdep.Abi.Trial.other"], some 1)),
    ("build-lib: a frozen .c whose bytes differ from its record → internal naming it, exit 2, " ++
        "no C step (U9 R3)",
      fun _ =>
      let bad : CFile := ⟨⟨"Impl.c", implC.size, CheckT.hexOf '0'⟩, implC⟩
      after (p1 (CheckT.hexOf 'd') [bad]) (answer okC) ==
        (["err:infra internal: the C file Impl.c differs from its record\n"], some 2)),
    ("build-lib: a frozen C without the initializer → Q5's internal line, exit 2, no C step " ++
        "(U9 Q5)",
      fun _ =>
      let c := implC ["LEAN_EXPORT lean_object* l_Impl_encode(lean_object* x_1){", "}"]
      after (p1 (CheckT.hexOf 'd') [cfile "Impl.c" c]) (answer okC) ==
        (["err:infra internal: the compiled implementation Impl.encode has no form fvdep " ++
              "can bind: Impl defines no initializer initialize_Impl\n"], some 2)),
    ("build-lib: a compile failure → internal + its first diagnostic as a detail line, exit 2, " ++
        "no clock, no write (U9 C3)",
      fun _ =>
      after good (answer (built 1 [] "clang refused")) ==
        (["cbuild", "err:infra internal: the C build step failed\n" ++ "  detail: clang refused\n"],
          some 2)),
    ("build-lib: a frame other than the helper + the library → internal, exit 2 (U9 C1, C3)",
      fun _ =>
      match after good (answer (built 0 ["libfvdep_shim.so.1"])) with
      | (["cbuild", e], some 2) => e.startsWith "err:infra internal: the C build step framed "
      | _ => false),
    ("build-lib: the step's deadline → io, a refused start → sandbox_setup (U9 C3: U5's " ++
        "classes)",
      fun _ =>
      let dl : FvdepCore.Response := .workflow (.cbuild (.ok ⟨timedOut, []⟩))
      let ns : FvdepCore.Response := .workflow (.cbuild (.error ⟨.sandboxSetup, "bwrap refused"⟩))
      after good (answer dl) ==
          (["cbuild", "err:infra io: the C build step: the phase deadline was exceeded\n"],
            some 2) &&
        after good (answer ns) ==
          (["cbuild", "err:infra sandbox_setup: the C build step: bwrap refused\n"], some 2)),
    ("build-lib: a clock outside UTC → clockStop, exit 2, no O2 effect (U9 O2, U8 O2)",
      fun _ =>
      after good (answer okC (t := "")) ==
        (["cbuild", "clock", "err:infra io: the clock gave no UTC time\n"], some 2)),
    ("build-lib: built → mkdir, the lock, the old record removed, header, library, helper, " ++
        "record in order, then O5's six lines (S1's host line fifth), exit 0 (U9 O2, O5, S1)",
      fun _ =>
      match after good (answer okC) with
      | (["cbuild", "clock", "mkdir:/o", "guard:/o", "remove:/o", "put:/o/fvdep_base64_encode.h",
            "put:/o/libfvdep_base64_encode.so", "put:/o/libfvdep_shim.so.1",
            "put:/o/fvdep-build.json", o], some 0) =>
        let ls := o.splitOn "\n"
        let runtime :=
          "Loading needs the Lean runtime /sys/lib/lean/libleanshared.so beside the library " ++
            "or on the loader path"
        let host :=
          "Supported hosts: the normal loader only (no dlmopen, no replaced helper or runtime), " ++
            "exactly that runtime file, and no Lean code in the process except fvdep C libraries"
        ls.length == 7 &&
          ls[0]! == "out:Built /o/" ++ lib ++ " for base64.encode@1.0.0 (encoder)" &&
          ls[1]!.startsWith "Trusted base: " &&
          ls[2]! ==
            "C-ABI delivery also trusts: c-shim (fvdep/c-shim/2), c-build, your binding glue" &&
          ls[3]! == runtime &&
          ls[4]! == host &&
          ls[5]!.startsWith "Status as of library commit " &&
          ls[6]! == ""
      | _ => false),
    ("build-lib: another build-lib holds --out's lock → O2's busy line, exit 2, no removal or " ++
        "write; a link at the lock → io naming it (U9 O2)",
      fun _ =>
      after good (answer okC (g := .busy)) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o",
              "err:Another fvdep build-lib is writing /o. Wait for it to finish, then run the " ++
                "command again.\n"], some 2) &&
        after good (answer okC (g := .nonregular .link)) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o",
              "err:infra io: /o/.fvdep-build.lock is a link (never followed)\n"], some 2)),
    ("build-lib: a failed removal stops before every replace; a failed replace stops the rest, " ++
        "the record last (U9 O2's cuts)",
      fun _ =>
      after good (answer okC (rm := .error "EIO")) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o", "remove:/o",
              "err:infra io: /o/fvdep-build.json could not be removed: EIO\n"], some 2) &&
        after good (answer okC (put := fun n => if n == lib then .error "EIO" else .ok ())) ==
          (["cbuild", "clock", "mkdir:/o", "guard:/o", "remove:/o", "put:/o/fvdep_base64_encode.h",
              "put:/o/libfvdep_base64_encode.so",
              "err:infra io: /o/libfvdep_base64_encode.so could not be written: EIO\n"], some 2)),
    ("build-lib: the C step's own fault in another code → U5's class io, never that code " ++
        "(U9 C3; U8 stepCode)",
      fun _ =>
      let ad : FvdepCore.Response := .workflow (.cbuild (.error ⟨.adapter, "x"⟩))
      after good (answer ad) == (["cbuild", "err:infra io: the C build step: x\n"], some 2)),
    ("build-lib: a frozen .c whose path names no module (a component outside U3 T3: 9.c) → " ++
        "internal naming it, exit 2, no C step (U9 R3)",
      fun _ =>
      let odd := cfile "9.c" "// x\n".toUTF8
      after (p1 (CheckT.hexOf 'd') [cfile "Impl.c" implC, odd]) (answer okC) ==
        (["err:infra internal: the C file 9.c is no module's\n"], some 2)),
    ("build-lib: phase 1's failure → NOT BUILT with its reason + detail; its infrastructure → " ++
        "the module's line, exit 2 (U9 R2)",
      fun _ =>
      after (.ok ⟨.phase1 (.failed "implementation build failed (x)"), [], []⟩) (answer okC) ==
          ([nb "implementation build failed (x)" ++ "  detail: implementation build failed (x)\n"],
            some 1) &&
        after (.ok ⟨.infra .io "phase 1: boom", [], []⟩) (answer okC) ==
          (["err:infra io: base64.encode@1.0.0: phase 1: boom\n"], some 2)),
    ("build-lib: the grammar — the id once, --out <dir> once (nonempty, not starting with -), " ++
        "one --project (leading or command-local), any order; anything else = usage (U9 B1, " ++
        "U11 P1)",
      fun _ =>
      let e? := Ids.ModuleId.parse "base64.encode"
      let a (o p : Option String) : Option BuildLib.Args := e?.map fun e => ⟨e, o, p⟩
      let lines : List (List String × Option BuildLib.Args) :=
        [(["build-lib", "base64.encode"], a none none),
          (["build-lib", "--out", "o", "base64.encode"], a (some "o") none),
          (["build-lib", "base64.encode", "--out", "o"], a (some "o") none),
          (["build-lib", "base64.encode", "--project", "d", "--out", "o"], a (some "o") (some "d")),
          (["build-lib", "--project", "d", "base64.encode"], a none (some "d")),
          (["--project", "d", "build-lib", "--out", "o", "base64.encode"],
            a (some "o") (some "d")),
          (["--project", "d", "build-lib", "base64.encode"], a none (some "d")),
          (["--project", "d", "build-lib", "base64.encode", "--project", "e"], none),
          (["build-lib", "base64.encode", "--project", "d", "--project", "e"], none),
          (["build-lib"], none), (["build-lib", "base64.encode", "base64.decode"], none),
          (["build-lib", "base64.encode", "--out"], none),
          (["build-lib", "base64.encode", "--out", "-x"], none),
          (["build-lib", "base64.encode", "--out", ""], none),
          (["build-lib", "--out", "a", "--out", "b", "base64.encode"], none),
          (["build-lib", "base64.encode", "--project"], none),
          (["build-lib", "base64.encode@1.0.0"], none), (["build-lib", "--bogus"], none),
          (["build-lib", "base64.encode", "--json"], none)]
      e?.isSome && lines.all fun (args, want) => Cli.buildLibArgs args == want)]

end BuildLibT

/-! ## U10 A1: the profile algebra's adapters at their boundaries -/

namespace ProfileAlgT

open Fvdep.Profile.V1_0_0

def ch (n : Nat) : Char := Char.ofNat n

/-- Scalar values across UTF-16's boundaries: ASCII, the last before the surrogates, the first
after, the BMP's last, the first astral + the last. -/
def boundary : List Char :=
  [ch 0, ch 65, ch 0x7F, ch 0xD7FF, ch 0xE000, ch 0xFFFF, ch 0x10000, ch 0x1F600, ch 0x10FFFF]

def cases : List (String × (Unit → Bool)) :=
  [("profile algebra: scalars ∘ utf16 = id on scalar lists across the boundaries", fun _ =>
      scalars (utf16 boundary) == boundary && scalars (utf16 []) == [] &&
        utf16 [ch 0x1F600] == [0xD83D, 0xDE00] && utf16 [ch 0x10FFFF] == [0xDBFF, 0xDFFF]),
    ("profile algebra: an unpaired surrogate → U+FFFD (lone high, lone low, high + non-low, last)",
      fun _ =>
      scalars [0xD800] == [ch 0xFFFD] && scalars [0xDC00, 0x41] == [ch 0xFFFD, 'A'] &&
        scalars [0xD800, 0x41] == [ch 0xFFFD, 'A'] &&
        scalars [0xD800, 0xD800, 0xDC00] == [ch 0xFFFD, ch 0x10000] &&
        scalars [0x41, 0xDBFF] == ['A', ch 0xFFFD] &&
        scalars [0xDBFF, 0xDFFF] == [ch 0x10FFFF]),
    ("profile algebra: latin1 + ascii at the ASCII + byte edges", fun _ =>
      latin1 [0, 0x7F, 0x80, 0xFF] == [ch 0, ch 0x7F, ch 0x80, ch 0xFF] &&
        ascii [ch 0, ch 0x7F, ch 0xFF, ch 0x100, ch 0x141] == [0, 0x7F, 0xFF, 0, 0x41] &&
        ascii (latin1 [0, 0x41, 0xFF]) == [0, 0x41, 0xFF])]

end ProfileAlgT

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
        { rich with
          notices := rich.notices ++ [⟨.profile "npm:x@1", ver "9.9.9", "r", none⟩] }
      refusal f == "/notices/3 bad_value object" && decoded f == refusal f),
    ("lifecycle: a notice id in neither id grammar is the walk's refusal (A1)", fun _ =>
      let f :=
        { rich with
          notices := rich.notices ++ [⟨.profile "Not An Id", ver "1.0.0", "r", none⟩] }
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
              "out:lifecycle-v1.json differs from the library\n"], some 1) &&
        finish true (reads (.ok (some ib)) (.ok (some ib))) ==
          (["read:index.json", "read:lifecycle-v1.json",
              "out:lifecycle-v1.json differs from the library\n"], some 1)),
    ("index: --check stops at a differing index.json; the feed is never read (A3)", fun _ =>
      finish true (reads (.ok (some fb)) (.ok (some fb))) ==
          (["read:index.json", "out:index.json differs from the library\n"], some 1) &&
        finish true (reads (.ok none) (.ok (some fb))) ==
          (["read:index.json", "out:index.json differs from the library\n"], some 1)),
    ("index: an unreadable feed → exit 2 naming it (A3)", fun _ =>
      finish true (reads (.ok (some ib)) (.error "Is a directory")) ==
        (["read:index.json", "read:lifecycle-v1.json",
            "err:Could not read lifecycle-v1.json: Is a directory.\n"], some 2)),
    ("index: index.json is replaced, then the feed; a failed second replace → exit 2 (A3)", fun _ =>
      let both := ["replace:index.json", "replace:lifecycle-v1.json"]
      finish false (replaces (.ok ())) ==
          (both ++ ["out:Wrote index.json (3 entries)\n"], some 0) &&
        finish false (replaces (.error "EISDIR")) ==
          (both ++ ["err:Could not finish writing lifecycle-v1.json: EISDIR.\n"], some 2))]

end LifecycleT

/-! ## U11 L2–L4: the lifecycle record (contract `docs/contracts/U11-updates.md` L)

The codec + its relations, L3's read + L4's transition are claimed (`RecordClaims`); these cases
pin the reasons' texts + the canonical bytes through the compiled code. -/

namespace RecordT

open FvdepCore FvdepCore.Ids FvdepCore.Lifecycle LifecycleT

def key : String := String.ofList (List.replicate 64 'b')

def other : String := String.ofList (List.replicate 64 'c')

def c1 : Commit :=
  (Commit.parse (String.ofList (List.replicate 40 'c'))).getD FvdepCore.Doc.defaultCommit

def t0 : String := "2026-12-11T10:00:00Z"

/-- `rich`'s first notice. -/
def n1 : Notice := ⟨.operation (mod "base64.encode"), ver "1.0.0", "superseded", some (ver "1.1.0")⟩

/-- A retraction a later head no longer lists. -/
def gone : Notice := ⟨.operation (mod "base64.decode"), ver "0.8.0", "withdrawn", none⟩

/-- The record after a first fetch of `rich`. -/
def first : Record := afterFetch key none rich c1 t0

/-- A record's canonical bytes (empty when refused). -/
def bytesOf (r : Record) : ByteArray :=
  match encodeRecord r with
  | .ok b => b
  | .error _ => .empty

/-- The encoder's refusal, rendered (`ok` = accepted). -/
def refusal (r : Record) : String :=
  match encodeRecord r with
  | .ok _ => "ok"
  | .error e => e.render

/-- `first`'s text with its `source` member moved first: J reads it, fvdep never writes it. -/
def reordered : ByteArray :=
  let cs := (FvdepCore.Index.Command.textOfBytes (bytesOf first)).toList
  let tail := (",\"source\":\"" ++ key ++ "\"}\n").toList
  let mid := (cs.drop 1).take (cs.length - 1 - tail.length)
  let head := "{\"source\":\"".toList ++ key.toList ++ "\",".toList
  (String.ofList (head ++ mid ++ "}\n".toList)).toUTF8

def cases : List (String × (Unit → Bool)) :=
  [("record: a first fetch observes the feed's notices in order; its bytes read back (L2, L4)",
      fun _ =>
      first.observed == rich.notices &&
        readRecord key (.bytes (bytesOf first)) == .valid first),
    ("record: the canonical text — members in key order, schema 1, final LF (L2)", fun _ =>
      let r := afterFetch key none ⟨"t", [], [], [], []⟩ c1 t0
      FvdepCore.Index.Command.textOfBytes (bytesOf r) ==
        "{\"commit\":\"" ++ toString c1 ++ "\",\"document\":{\"notices\":[],\"operations\":[]," ++
          "\"profiles\":[],\"removed\":[],\"schema\":1,\"toolchain\":\"t\"},\"fetched\":\"" ++ t0 ++
          "\",\"observed\":[],\"schema\":1,\"source\":\"" ++ key ++ "\"}\n"),
    ("record: later fetches keep every observed notice + add new ones once, in order (L4)",
      fun _ =>
      let prev := { first with observed := gone :: first.observed }
      let n4 : Notice :=
        ⟨.operation (mod "base64.encode"), ver "1.1.0", "superseded", some (ver "1.2.0")⟩
      let rich2 := { rich with notices := rich.notices ++ [n4] }
      let next := afterFetch key (some prev) rich c1 t0
      let next2 := afterFetch key (some next) rich2 c1 t0
      next.observed == gone :: rich.notices &&
        next2.observed == gone :: (rich.notices ++ [n4]) &&
        (afterFetch key (some next2) rich2 c1 t0).observed == next2.observed &&
        readRecord key (.bytes (bytesOf next2)) == .valid next2),
    ("record: relational refusals — an observed notice repeated, invalid alone or in the wrong " ++
        "class; a document notice not observed (L2)",
      fun _ =>
      let add (n : Notice) : String := refusal { first with observed := first.observed ++ [n] }
      add n1 == "/observed/3 bad_value object" &&
        add { n1 with replacement := some (ver "1.0.0") } == "/observed/3 bad_value object" &&
        add { n1 with id := .profile "base64.encode" } == "/observed/3 bad_value object" &&
        refusal { first with observed := first.observed.drop 1 } ==
          "/document/notices/0 bad_value object"),
    ("record: L3's read — absent = never fetched; a link, a special file, over the cap, a " ++
        "fault, another store's record, bytes outside schema 1, noncanonical bytes = damaged",
      fun _ =>
      let dam (o : Project.FileObs) (why : String) : Bool := readRecord key o == .damaged why
      let outside (o : Project.FileObs) : Bool :=
        match readRecord key o with
        | .damaged why => why.startsWith "lifecycle.json is outside schema 1: "
        | _ => false
      readRecord key .absent == .absent && dam (.nonregular .link) "lifecycle.json is a link" &&
        dam (.nonregular .fifo) "lifecycle.json is not a regular file" &&
        dam .tooLarge "lifecycle.json is over 4 MiB" &&
        dam (.fault "EIO") "lifecycle.json could not be read: EIO" &&
        readRecord other (.bytes (bytesOf first)) ==
          .damaged "lifecycle.json is outside schema 1: /source bad_value string" &&
        outside (.bytes "{".toUTF8) && outside (.bytes .empty) &&
        dam (.bytes reordered) "lifecycle.json is not in canonical form"),
    ("record: L4's transition writes the record's canonical bytes (L4)", fun _ =>
      match transition key none rich c1 t0 with
      | .write r b => r == first && b.data == (bytesOf first).data
      | _ => false)]

end RecordT

/-! ## U11 F: `fvdep fetch` as a plan (scripted answers; the claims = `FetchPlanClaims`) -/

namespace FetchT

open FvdepCore FvdepCore.Lifecycle LifecycleT RecordT

def src : String := "https://example.org/lib.git"

def sid : Workflow.StoreId := ⟨src, key, "/c/library/v2/" ++ key⟩

def pin : String := toString c1

def feedBytes : ByteArray :=
  match encodeLifecycle rich with
  | .ok b => b
  | .error _ => .empty

/-- A run's effects (`store`, `lock`, `read:` + the file, `feed`, `clock`, `put:` + the bytes' text,
`unlock`, `out:` / `err:` + the text) + its exit, each effect answered by `answer`
(fuel-bounded). -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .file _ name _ => ["read:" ++ name]
      | .workflow .store => ["store"]
      | .workflow (.storeLock _ _) => ["lock"]
      | .workflow (.storeUnlock _) => ["unlock"]
      | .workflow (.feed _ _) => ["feed"]
      | .workflow .clock => ["clock"]
      | .workflow (.recordPut _ b) => ["put:" ++ FvdepCore.Index.Command.textOfBytes b]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep fetch` over scripted answers (defaults: the store `sid`, the lock held, no record, the
head `c1` holding `rich`, the clock `t0`, the replace done). -/
def fetchRun (store : Except String Workflow.StoreId := .ok sid)
    (lock : Workflow.LockObs := .held) (rec : Project.FileObs := .absent)
    (feed : Except String (String × ByteArray) := .ok (pin, feedBytes)) (time : String := t0)
    (put : Except String Unit := .ok ()) : List String × Option UInt32 :=
  trace
    (fun
      | .workflow .store => .workflow (.store store)
      | .workflow (.storeLock _ _) => .workflow (.storeLock lock)
      | .file _ _ _ => .file rec
      | .workflow (.feed _ _) => .workflow (.feed feed)
      | .workflow .clock => .workflow (.clock time)
      | .workflow (.recordPut _ _) => .workflow (.written put)
      | .workflow (.storeUnlock _) => .workflow (.written (.ok ()))
      | _ => .done)
    20 (Workflow.Fetch.plan {})

def putText (r : Record) : String := "put:" ++ FvdepCore.Index.Command.textOfBytes (bytesOf r)

def front : List String := ["store", "lock", "read:lifecycle.json"]

def fetched (t : String) : String := "out:Fetched library status at " ++ pin ++ " (" ++ t ++ ")\n"

def cases : List (String × (Unit → Bool)) :=
  [("fetch: never fetched — the store, its lock, the record, the feed, the clock, the replace, " ++
        "the unlock, then the fetched line (F2, L4)",
      fun _ =>
      fetchRun == (front ++ ["feed", "clock", putText first, "unlock", fetched t0], some 0)),
    ("fetch: a prior record's observed notices kept, the head's added (L4)", fun _ =>
      let t1 := "2026-12-12T10:00:00Z"
      let prev := { first with observed := gone :: first.observed }
      fetchRun (rec := .bytes (bytesOf prev)) (time := t1) ==
        (front ++ ["feed", "clock", putText (afterFetch key (some prev) rich c1 t1), "unlock",
            fetched t1], some 0)),
    ("fetch: a damaged record = io before any network, the lock released (L3, F2)", fun _ =>
      let dam (why : String) : List String × Option UInt32 :=
        (front ++ ["unlock",
            "err:infra io: the library store of " ++ src ++ " is damaged: " ++ why ++ "\n"], some 2)
      fetchRun (rec := .nonregular .link) == dam "lifecycle.json is a link" &&
        fetchRun (rec := .bytes reordered) == dam "lifecycle.json is not in canonical form"),
    ("fetch: F1's failure + a feed outside schema 1 = Fetch failed + the last successful fetch, " ++
        "nothing written (F3)",
      fun _ =>
      fetchRun (feed := .error "x") ==
          (front ++ ["feed", "unlock", "err:Fetch failed: x. Last successful fetch: never.\n"],
            some 2) &&
        fetchRun (rec := .bytes (bytesOf first)) (feed := .error "x") ==
          (front ++ ["feed", "unlock",
              "err:Fetch failed: x. Last successful fetch: " ++ t0 ++ ".\n"], some 2) &&
        match fetchRun (feed := .ok (pin, "{".toUTF8)) with
        | (ws, some 2) =>
          ws.take 5 == front ++ ["feed", "unlock"] && ws.length == 6 &&
            ws.any fun w =>
              w.startsWith
                ("err:Fetch failed: library commit " ++ pin ++
                  " holds a lifecycle-v1.json outside schema 1: ")
        | _ => false),
    ("fetch: a clock outside UTC = io, nothing written (F2)", fun _ =>
      fetchRun (time := "") ==
        (front ++ ["feed", "clock", "unlock", "err:infra io: the clock gave no UTC time\n"],
          some 2)),
    ("fetch: the store's faults = io — no store, its lock held elsewhere or faulted (no " ++
        "unlock), a failed replace (F3, L5)",
      fun _ =>
      fetchRun (store := .error "no cache") == (["store", "err:infra io: no cache\n"], some 2) &&
        fetchRun (lock := .stayedLocked) ==
          (["store", "lock", "err:infra io: the library store of " ++ src ++ " stayed locked\n"],
            some 2) &&
        fetchRun (lock := .fault "EACCES") ==
          (["store", "lock", "err:infra io: the library store of " ++ src ++ ": EACCES\n"],
            some 2) &&
        fetchRun (put := .error "EIO") ==
          (front ++ ["feed", "clock", putText first, "unlock",
              "err:infra io: the library store of " ++ src ++ " could not be written: EIO\n"],
            some 2)),
    ("fetch: a fetched commit outside 40 hex digits = internal, nothing written", fun _ =>
      fetchRun (feed := .ok ("xyz", feedBytes)) ==
        (front ++ ["feed", "unlock", "err:internal: the library fetch gave no commit id\n"],
          some 2))]

end FetchT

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
        f.state.commit == some c1 && f.state.fetched == some t0 && f.state.fetchError.isNone &&
        p.state.commit == some c1 && p.state.fetched.isNone &&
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
  [("check + status: a valid record = its head on the status line + in the envelope (U11 S2)",
      do
      let rd : Project.FileObs := .bytes (bytesOf first)
      let line := "out:Status as of " ++ t0 ++ " (" ++ toString c1 ++ ")\n"
      let state :=
        "\"status\":{\"commit\":\"" ++ toString c1 ++ "\",\"fetch_error\":null,\"fetched\":\"" ++
          t0 ++ "\"}"
      let c ← run (FvdepCore.Workflow.Check.plan (fun _ => "") {} {}) rd
      let s ← run (FvdepCore.Workflow.Status.plan (fun _ => "") {} {}) rd
      let j ← run (FvdepCore.Workflow.Check.plan (fun _ => "") {} { json := true }) rd
      let sj ← run (FvdepCore.Workflow.Status.plan (fun _ => "") {} { json := true }) rd
      let has (r : List String × Option UInt32) : Bool :=
        r.2 == some 0 &&
          r.1.any fun w => w.startsWith "bytes:" && (w.splitOn state).length == 2
      return c == (front ++ ["read:lake-manifest.json", "clock", line], some 0) &&
          s == (front ++ ["read:lake-manifest.json", line], some 0) && has j && has sj),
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
                      "\"fetched\":null}")).length == 2 &&
              (w.splitOn "\"code\":\"io\"").length == 2)]

end SnapshotT

/-! ## U11 O + T2: `fvdep outdated` — the classification, the rows, the lines + the plan over
scripted answers (the claims = `ClassifyClaims` + `OutdatedPlanClaims`) + the interpreter's
store-lock guards (L5) -/

namespace OutdatedT

open FvdepCore FvdepCore.Ids FvdepCore.Lifecycle LifecycleT RecordT
open FvdepCore.Workflow.Outdated (outdatedRow snapshotOf pinFeed)

/-- One id's versions: `1.1.0` + `1.4.0` proven on `1.0.0`, `1.2.0` proven on `1.1.0`, `1.3.0` open
on `1.0.0`, `2.0.0` proven on `1.2.0`, `2.1.0` alone, `1.5.0` proven on the unlisted `0.9.0`,
`1.6.0` proven on the higher `1.7.0`. -/
def forest : List FvdepCore.Lifecycle.Node :=
  [⟨ver "1.0.0", none⟩, ⟨ver "1.1.0", some (ver "1.0.0", .proven)⟩,
    ⟨ver "1.2.0", some (ver "1.1.0", .proven)⟩, ⟨ver "1.3.0", some (ver "1.0.0", .«open»)⟩,
    ⟨ver "1.4.0", some (ver "1.0.0", .proven)⟩, ⟨ver "2.0.0", some (ver "1.2.0", .proven)⟩,
    ⟨ver "2.1.0", none⟩, ⟨ver "1.5.0", some (ver "0.9.0", .proven)⟩,
    ⟨ver "1.6.0", some (ver "1.7.0", .proven)⟩, ⟨ver "1.7.0", none⟩]

/-- T2 over `forest`. -/
def rel (u v : String) : FvdepCore.Lifecycle.Relation :=
  FvdepCore.Lifecycle.classify forest (ver u) (ver v)

/-- The pinned snapshot's feed: `rich` without its retraction of `base64.encode@1.0.0`, with one of
its own (`base64.encode@1.2.0`; the removed records keep their notices: A1). -/
def pinDoc : Feed :=
  { rich with
    notices :=
      rich.notices.drop 1 ++ [⟨.operation (mod "base64.encode"), ver "1.2.0", "pin only", none⟩] }

def pinBytes : ByteArray :=
  match encodeLifecycle pinDoc with
  | .ok b => b
  | .error _ => .empty

/-- An empty library's `index.json`. -/
def idx0 : ByteArray :=
  match FvdepCore.Index.encodeIndex ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩ with
  | .ok b => b
  | .error _ => .empty

def snap : FvdepCore.Oracle.Snap := CheckT.snapOf idx0

/-- `pinFeed`'s stop line (`ok` = a feed). -/
def stopLine : Except FvdepCore.Workflow.Stop Feed → String
  | .ok _ => "ok"
  | .error st => st.line

/-- A row as `<latest> <compat> <retraction reason>` (`-` = none). -/
def summary (r : FvdepCore.Workflow.Outdated.Row) : String :=
  (r.latest.map fun x => toString x.1).getD "-" ++ " " ++
      FvdepCore.Workflow.Outdated.compatWord r.latest ++
    " " ++
    (r.retracted.map (·.reason)).getD "-"

/-- A row of `base64.encode@1.0.0`. -/
def mk (l : Option (EntryVersion × FvdepCore.Workflow.Outdated.Kind))
    (x : Option FvdepCore.Status.Retraction) : FvdepCore.Workflow.Outdated.Row :=
  ⟨mod "base64.encode", ver "1.0.0", l, x⟩

/-- Two modules: `base64.decode` (differential) + `base64.encode` (a proof), each at `1.0.0`. -/
def toml : String :=
  CheckT.emptyToml ++
          "\n[modules.\"base64.decode\"]\nversion = \"1.0.0\"\nevidence = \"differential\"\n" ++
        "adapter = [\"python3\", \"a.py\"]\n" ++
      "\n[modules.\"base64.encode\"]\nversion = \"1.0.0\"\nshape = \"fn\"\n" ++
    "impl_modules = [\"Impl\"]\nproof_modules = [\"Proof\"]\nimpl = \"Impl.encode\"\n" ++
      "proof = \"Proof.encode_eq\"\n"

/-- A run's effects (`read:` + the file, `store`, `lock`, `feed`, `clock`, `put`, `unlock`,
`snapshot`, `out:` / `err:` / `bytes:` + the text) + its exit (fuel-bounded). -/
def otrace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .outBytes b => ["bytes:" ++ FvdepCore.Index.Command.textOfBytes b]
      | .file _ name _ => ["read:" ++ name]
      | .snapshot _ _ => ["snapshot"]
      | .workflow .store => ["store"]
      | .workflow (.storeLock _ _) => ["lock"]
      | .workflow (.storeUnlock _) => ["unlock"]
      | .workflow (.feed _ _) => ["feed"]
      | .workflow .clock => ["clock"]
      | .workflow (.recordPut _ _) => ["put"]
      | .workflow (.guard d) => ["guard:" ++ d]
      | .replace _ _ => ["replace"]
      | _ => []
    let (ws, r) := otrace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep outdated` over scripted answers (defaults: the project `/p` with `toml`, the cache
`/c`, the store `sid` + its lock, no record, the head `c1` holding `rich`, the clock `t0`, the
pin served with `pinDoc`). -/
def run (a : FvdepCore.Workflow.Outdated.Args) (seen : Project.Seen := .explicit "/p" .file)
    (dest : FvdepCore.Admit.Dest := ⟨"/p", ["/c"]⟩) (rec : Project.FileObs := .absent)
    (feed : Except String (String × ByteArray) := .ok (FetchT.pin, FetchT.feedBytes))
    (pin : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap := .ok snap)
    (pinObs : Project.FileObs := .bytes pinBytes) : IO (List String × Option UInt32) := do
  let tree ← FvdepIO.Toml.parseTree toml
  return otrace
      (fun
        | .project _ => .project seen
        | .file _ "fvdep.toml" _ => .file (.bytes toml.toUTF8)
        | .parse _ => .parse tree
        | .file _ "lifecycle.json" _ => .file rec
        | .file _ "lifecycle-v1.json" _ => .file pinObs
        | .file _ _ _ => .file .absent
        | .workflow (.dest _) => .workflow (.dest (.ok dest))
        | .workflow .store => .workflow (.store (.ok FetchT.sid))
        | .workflow (.storeLock _ _) => .workflow (.storeLock .held)
        | .workflow (.feed _ _) => .workflow (.feed feed)
        | .workflow .clock => .workflow (.clock t0)
        | .workflow (.recordPut _ _) => .workflow (.written (.ok ()))
        | .workflow (.storeUnlock _) => .workflow (.written (.ok ()))
        | .snapshot _ _ => .snapshot pin
        | _ => .done)
      40 (FvdepCore.Workflow.Outdated.plan {} a)

/-- The effects up to the feed's answer. -/
def lead : List String := ["read:fvdep.toml", "store", "lock", "read:lifecycle.json", "feed"]

/-- A successful refresh, then the pin's metadata. -/
def stored : List String :=
  lead ++ ["clock", "put", "unlock", "snapshot", "read:lifecycle-v1.json"]

def headLine : String := "Status as of " ++ t0 ++ " (" ++ toString c1 ++ ")"

def pinLine : String := "Status as of library commit " ++ CheckT.pin ++ " (never fetched)"

def never : String := "Fetch failed: x. Last successful fetch: never."

def since : String := "Fetch failed: x. Last successful fetch: " ++ t0 ++ "."

def outOf (ls : List String) : String := "out:" ++ String.join (ls.map (· ++ "\n"))

def lineUp : String := "base64.decode  1.0.0  up to date"

def lineCached : String :=
  "base64.decode  1.0.0  no newer version in the last recorded status " ++ "(fetch failed)"

def lineSame : String := "base64.encode  1.0.0 → 1.1.0  same behaviour (proven)"

def lineSuperseded : String := "  not delivered: retracted (superseded); replacement 1.1.0"

def quoted (s : String) : String := "\"" ++ s ++ "\""

/-- J1's envelope under `outdated` (the trace's `bytes:` line). -/
def envJ (error exit rows status : String) : String :=
  "bytes:{\"command\":\"outdated\",\"error\":" ++ error ++ ",\"exit\":" ++ exit ++
          ",\"result\":{\"modules\":[" ++
        rows ++
      "]},\"schema\":1,\"status\":" ++
    status ++
    ",\"trusted\":[]}\n"

def stateJ (commit fetched err : String) : String :=
  "{\"commit\":" ++ commit ++ ",\"fetch_error\":" ++ err ++ ",\"fetched\":" ++ fetched ++ "}"

def failJ (code detail : String) : String :=
  "{\"code\":" ++ quoted code ++ ",\"detail\":" ++ quoted detail ++ "}"

def rowDec (c : String) : String :=
  "{\"compat\":" ++ quoted c ++ ",\"latest\":\"1.0.0\",\"module\":\"base64.decode\"," ++
    "\"pinned\":\"1.0.0\",\"retracted\":null}"

def rowEnc (r : String) : String :=
  "{\"compat\":\"same_behaviour\",\"latest\":\"1.1.0\",\"module\":\"base64.encode\"," ++
      "\"pinned\":\"1.0.0\",\"retracted\":" ++
    r ++
    "}"

def supersededJ : String := "{\"reason\":\"superseded\",\"replacement\":\"1.1.0\"}"

def cases : List (String × (Unit → Bool)) :=
  [("outdated: T2's classification — a proven path joins two versions (a chain, symmetric, " ++
        "siblings through their common version, across majors) = same; an open step, an edge " ++
        "to an unlisted or a higher version = no step; then one major = not stated, two = major",
      fun _ =>
      rel "1.0.0" "1.2.0" == .same && rel "1.2.0" "1.0.0" == .same &&
                          rel "1.2.0" "1.4.0" == .same &&
                        rel "1.0.0" "2.0.0" == .same &&
                      rel "1.1.0" "1.1.0" == .same &&
                    rel "1.0.0" "1.3.0" == .notStated &&
                  rel "1.0.0" "2.1.0" == .major &&
                rel "1.5.0" "1.0.0" == .notStated &&
              rel "1.6.0" "1.7.0" == .notStated &&
            FvdepCore.Lifecycle.classify [] (ver "1.0.0") (ver "1.9.0") == .notStated &&
          FvdepCore.Lifecycle.classify [] (ver "1.0.0") (ver "2.0.0") == .major),
    ("outdated: O2's rows — P8 over the record's observed notices, then the pin's + V's: a " ++
        "retracted version is no candidate, the latest = the highest candidate + its relation; " ++
        "equal = up to date after a fresh refresh, cached after a failed one; no candidate = " ++
        "none; a rollback below the pin reported as is",
      fun _ =>
      let row := outdatedRow rich (snapshotOf (some first) pinDoc rich)
      let pinned := outdatedRow pinDoc (snapshotOf none pinDoc pinDoc) false
      summary (row true (mod "base64.encode") (ver "1.0.0")) == "1.1.0 same_behaviour superseded" &&
                summary (row true (mod "base64.decode") (ver "1.0.0")) == "1.0.0 up_to_date -" &&
              summary (row false (mod "base64.decode") (ver "1.0.0")) == "1.0.0 cached_equal -" &&
            summary (row true (mod "semver.parse") (ver "1.0.0")) == "- none -" &&
          summary (row true (mod "base64.encode") (ver "1.3.0")) == "1.1.0 not_stated -" &&
        summary (pinned (mod "base64.encode") (ver "1.0.0")) == "1.1.0 same_behaviour -"),
    ("outdated: O3's lines — the relation's words, P8's not-delivered line after its row, a " ++
        "failed refresh's equal never up to date (tester-14's texts)",
      fun _ =>
      (mk (some (ver "1.1.0", .related .same)) none).lines == [
                    "base64.encode  1.0.0 → 1.1.0  same behaviour (proven)"] &&
                  (mk (some (ver "1.1.0", .related .notStated)) none).lines ==
                [
                  "base64.encode  1.0.0 → 1.1.0  compatibility not stated"] &&
              (mk (some (ver "2.0.0", .related .major)) none).lines ==
            [
              "base64.encode  1.0.0 → 2.0.0  major version: prove again"] &&
          (mk (some (ver "1.0.0", .upToDate)) none).lines == ["base64.encode  1.0.0  up to date"] &&
        (mk (some (ver "1.0.0", .cachedEqual)) none).lines ==
          [
            "base64.encode  1.0.0  no newer version in the last recorded status " ++
              "(fetch failed)"] &&
        (mk none (some ⟨"withdrawn", none⟩)).lines ==
          ["base64.encode  1.0.0  no unretracted version",
            "  not delivered: retracted (withdrawn); no replacement"]),
    ("outdated: O1's pin metadata — its lifecycle-v1.json decoded; absent = the index's " ++
        "projection; a feed outside schema 1, an index outside schemas 1 and 2 or a feed over " ++
        "1 MiB = schema; a link or a fault = io, each naming it",
      fun _ =>
      let bad : FvdepCore.Oracle.Snap := CheckT.snapOf "{}\n".toUTF8
      let pre := "infra schema: the library snapshot " ++ CheckT.pin
      (match pinFeed snap (.bytes pinBytes) with
                | .ok f => f == pinDoc
                | .error _ => false) &&
              (match pinFeed snap .absent with
                | .ok f =>
                  f.operations.isEmpty && f.notices.isEmpty &&
                    f.toolchain == FvdepCore.Index.Command.toolchain
                | .error _ => false) &&
            (stopLine (pinFeed snap (.bytes "{".toUTF8))).startsWith
              (pre ++ " holds a lifecycle-v1.json outside schema 1: ") &&
          (stopLine (pinFeed bad .absent)).startsWith
            (pre ++ " holds an index.json outside schemas 1 and 2: ") &&
        stopLine (pinFeed snap .tooLarge) == pre ++ " holds a lifecycle-v1.json over 1 MiB" &&
        stopLine (pinFeed snap (.nonregular .link)) ==
          "infra io: /t/lifecycle-v1.json is a link (never followed)" &&
        stopLine (pinFeed snap (.fault "EIO")) ==
          "infra io: /t/lifecycle-v1.json could not be read: EIO")]

/-- A hand plan over the real interpreter: the store lock of `dir` (1 s), then `next`; any other
answer = exit 9. -/
def locked (dir : String) (next : Plan UInt32) : Plan UInt32 :=
  .step (.workflow (.storeLock dir 1)) fun
    | .workflow (.storeLock .held) => next
    | _ => .pure 9

/-- `e`'s answer = the refusal `m`, then `next`; another answer = exit 1. -/
def refusedThen (e : FvdepCore.Workflow.Eff) (m : String) (next : Plan UInt32) : Plan UInt32 :=
  .step (.workflow e) fun
    | .workflow (.written (.error m')) => if m' == m then next else .pure 1
    | _ => .pure 1

def ioCases : List (String × IO Bool) :=
  [("outdated: text — the refresh, the pin's metadata, one row per module (P8 over the " ++
        "record's notices + the pin's: the pin-only retraction skipped), the head's status " ++
        "line, " ++
        "exit 0 (U11 O1–O3, O5)",
      do
      let r ← run {}
      return r == (stored ++ [outOf [lineUp, lineSame, lineSuperseded, headLine]], some 0)),
    ("outdated: a failed refresh — F3's line first, then the rows over the pin (the prior " ++
        "record's view + head when one exists): an equal version cached, never up to date; " ++
        "exit 2 (U11 O2, O5)",
      do
      let n ← run {} (feed := .error "x")
      let p ← run {} (feed := .error "x") (rec := .bytes (bytesOf first))
      let tail := ["snapshot", "read:lifecycle-v1.json"]
      return n ==
            (lead ++ ["unlock", "err:" ++ never ++ "\n"] ++ tail ++
                [outOf [lineCached, lineSame, pinLine]],
              some 2) &&
          p ==
            (lead ++ ["unlock", "err:" ++ since ++ "\n"] ++ tail ++
                [outOf [lineCached, lineSame, lineSuperseded, headLine]],
              some 2)),
    ("outdated: --json — the rows' envelope (exit 0, the head's status); after a failed " ++
        "refresh F3's line, then the envelope: fetch_failed, exit 2, the pin's commit + the " ++
        "fetch error (U11 O4, O5)",
      do
      let ok ← run { json := true }
      let failed ← run { json := true } (feed := .error "x")
      return ok ==
            (stored ++
                [envJ "null" "0" (rowDec "up_to_date" ++ "," ++ rowEnc supersededJ)
                    (stateJ (quoted (toString c1)) (quoted t0) "null")],
              some 0) &&
          failed ==
            (lead ++ ["unlock", "err:" ++ never ++ "\n", "snapshot", "read:lifecycle-v1.json",
                  envJ (failJ "fetch_failed" never) "2"
                    (rowDec "cached_equal" ++ "," ++ rowEnc "null")
                    (stateJ (quoted CheckT.pin) "null" (quoted "x"))],
              some 2)),
    ("outdated: a stop after the refresh — the pin refused: its line, exit 2, no rows; --json: " ++
        "the record's head + the stop's error; after a failed refresh F3's line first + its " ++
        "error, the prior record's head, else null (U11 O5)",
      do
      let st : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap := .error (.store "EIO")
      let io := "err:infra io: EIO\n"
      let t ← run {} (pin := st)
      let j ← run { json := true } (pin := st)
      let d ← run { json := true } (pin := st) (feed := .error "x")
      let dr ← run { json := true } (pin := st) (feed := .error "x") (rec := .bytes (bytesOf first))
      return t == (lead ++ ["clock", "put", "unlock", "snapshot", io], some 2) &&
              j ==
                (lead ++
                    ["clock", "put", "unlock", "snapshot", io,
                      envJ (failJ "io" "EIO") "2" ""
                        (stateJ (quoted (toString c1)) (quoted t0) "null")],
                  some 2) &&
            d ==
              (lead ++
                  ["unlock", "err:" ++ never ++ "\n", "snapshot", io,
                    envJ (failJ "fetch_failed" never) "2" "" (stateJ "null" "null" (quoted "x"))],
                some 2) &&
          dr ==
            (lead ++
                ["unlock", "err:" ++ since ++ "\n", "snapshot", io,
                  envJ (failJ "fetch_failed" since) "2" ""
                    (stateJ (quoted (toString c1)) (quoted t0) (quoted "x"))],
              some 2)),
    ("outdated: the pin's lifecycle-v1.json outside schema 1 = schema, no rows (U11 O1, O5)", do
      let r ← run {} (pinObs := .bytes "{".toUTF8)
      return r.2 == some 2 && r.1.take 10 == stored && r.1.length == 11 &&
          (r.1.getLast?.getD "").startsWith
            ("err:infra schema: the library snapshot " ++ CheckT.pin ++
              " holds a lifecycle-v1.json outside schema 1: ")),
    ("outdated: stops before the refresh — no project, a cache at the manifest's path, a " ++
        "damaged record (its lock released): their line, exit 2, nothing fetched; --json: no " ++
        "status (U11 O1, O5, P1)",
      do
      let np ← run {} (seen := .ancestors [])
      let cache ← run {} (dest := ⟨"/p", ["/p/fvdep.toml/c"]⟩)
      let dam ← run {} (rec := .nonregular .link)
      let damJ ← run { json := true } (rec := .nonregular .link)
      let why := "the library store of " ++ FetchT.src ++ " is damaged: lifecycle.json is a link"
      let front := ["read:fvdep.toml", "store", "lock", "read:lifecycle.json", "unlock"]
      return np ==
                (["err:No fvdep.toml found. Run \"fvdep init\" in your project directory.\n"],
                  some 2) &&
              cache ==
                ([
                    "read:fvdep.toml",
                    "err:infra io: the cache directory /p/fvdep.toml/c lies at the path of " ++
                      "/p/fvdep.toml\n"],
                  some 2) &&
            dam == (front ++ ["err:infra io: " ++ why ++ "\n"], some 2) &&
          damJ ==
            (front ++
                ["err:infra io: " ++ why ++ "\n",
                  envJ (failJ "io" why) "2" "" (stateJ "null" "null" "null")],
              some 2)),
    ("outdated: the interpreter's store lock — a snapshot while it is held = refused before any " ++
        "fetch; a second lock in one run refused; a run ending with it held leaves it free for " ++
        "the next; an unlock frees it within the run; storeUnlock + recordPut name the store " ++
        "they hold (U11 L5)",
      do
      let d ← IO.FS.createTempDir
      try
        let a := (d / "a").toString
        let b := (d / "b").toString
        let lim := ({} : FvdepCore.Workflow.Check.Limits).library
        let refused ←
          FvdepIO.executeWith none
              (locked a
                (.step (.snapshot none lim) fun
                  | .snapshot (.error (.store m)) =>
                    .pure (if m == "internal: the store lock is still held" then 0 else 1)
                  | _ => .pure 2))
        let again ← FvdepIO.executeWith none (locked a (.pure 0))
        let twice ←
          FvdepIO.executeWith none
              (locked a
                (.step (.workflow (.storeLock a 1)) fun
                  | .workflow (.storeLock (.fault m)) =>
                    .pure (if m == "the store lock is held already" then 0 else 1)
                  | _ => .pure 2))
        let relock ←
          FvdepIO.executeWith none
              (locked a
                (.step (.workflow (.storeUnlock a)) fun
                  | .workflow (.written (.ok ())) => locked a (.pure 0)
                  | _ => .pure 1))
        let noLock ←
          FvdepIO.executeWith none
              (refusedThen (.storeUnlock a) "no store lock is held"
                (refusedThen (.recordPut a "x".toUTF8) "no store lock is held" (.pure 0)))
        let other ←
          FvdepIO.executeWith none
              (locked a
                (refusedThen (.storeUnlock b) "the lock of that store is not held"
                  (refusedThen (.recordPut b "x".toUTF8) "the lock of that store is not held"
                    (.pure 0))))
        let put ←
          FvdepIO.executeWith none
              (locked a
                (.step (.workflow (.recordPut a "x".toUTF8)) fun
                  | .workflow (.written (.ok ())) => .pure 0
                  | _ => .pure 1))
        return refused == 0 && again == 0 && twice == 0 && relock == 0 && noLock == 0 &&
              other == 0 && put == 0 &&
            (← IO.FS.readFile (d / "a" / "lifecycle.json")) == "x" &&
          !(← (d / "b" / "lifecycle.json").pathExists)
      finally
        IO.FS.removeDirAll d),
    ("outdated: the interpreter's store lock — a stale temp its cleanup cannot remove = a " ++
        "fault that holds nothing: the next unlock = no store lock is held (U11 L5: the unlock " ++
        "follows a held answer alone; the plant fires where permissions bind)",
      do
      let d ← IO.FS.createTempDir
      let stuck := d / "a" / "tmp" / "x"
      try
        IO.FS.createDirAll stuck
        IO.FS.writeFile (stuck / "y") "y"
        IO.setAccessRights stuck { user := { read := true, execution := true } }
        let planted ←
          tryCatch
              (do
                IO.FS.writeFile (stuck / "z") "z"
                pure false)
            fun _ => pure true
        let a := (d / "a").toString
        let r ←
          FvdepIO.executeWith none
              (.step (.workflow (.storeLock a 1)) fun
                | .workflow (.storeLock (.fault _)) =>
                  refusedThen (.storeUnlock a) "no store lock is held" (.pure 0)
                | _ => .pure 2)
        return planted && r == 0
      finally
        IO.setAccessRights stuck { user := { read := true, write := true, execution := true } }
        IO.FS.removeDirAll d)]

end OutdatedT

/-! ## U11 U1–U4 + T9: `fvdep upgrade` -/

namespace UpgradeT

open FvdepCore FvdepCore.Ids FvdepCore.Lifecycle LifecycleT RecordT
open FvdepCore.Workflow.Upgrade (targetOf transportChoice upgraded doneLine)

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

def base0 : FvdepCore.Workflow.Upgrade.Base := ⟨"/p", mf0, none, enc "1.0.0"⟩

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
        tgt "semver.parse" none == "semver.parse has no unretracted version at library commit " ++
            toString c1 &&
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
    ("upgrade: U1's M′ — the id's version + proof_for set, the pin moved, every other entry " ++
        "+ the policy kept; the last line: already at, or the move with both pins' 12 hex digits",
      fun _ =>
      let mf1 := upgraded mf0 (mod "base64.encode") (ver "1.1.0") (some (ver "1.0.0")) c1
      decide (mf1 = ⟨c1, .required, [dec "1.0.0", enc "1.1.0" (some (ver "1.0.0"))]⟩) &&
          doneLine base0 mf0 (ver "1.0.0") none == "base64.encode is already at 1.0.0" &&
        doneLine base0 mf1 (ver "1.1.0") (some (cm, c1)) ==
          "Upgraded base64.encode from 1.0.0 to 1.1.0 (library commit aaaaaaaaaaaa → " ++
            "cccccccccccc)"),
    ("upgrade: the grammar — the id once, --to <version> once, --json once, one --project " ++
        "(leading or command-local); anything else = usage",
      fun _ =>
      let e := mod "base64.encode"
      parse ["upgrade", "base64.encode"] == some ⟨e, none, false, none⟩ &&
                      parse ["upgrade", "--to", "1.1.0", "base64.encode", "--json"] ==
                        some ⟨e, some (ver "1.1.0"), true, none⟩ &&
                    parse ["upgrade", "base64.encode", "--project", "d"] ==
                      some ⟨e, none, false, some "d"⟩ &&
                  parse ["--project", "d", "upgrade", "base64.encode"] ==
                    some ⟨e, none, false, some "d"⟩ &&
                parse ["--project", "d", "upgrade", "base64.encode", "--project", "e"] == none &&
              parse ["upgrade"] == none &&
            parse ["upgrade", "base64.encode", "base64.decode"] == none &&
          (parse ["upgrade", "base64.encode", "--to"] == none &&
                parse ["upgrade", "base64.encode", "--to", "1.1"] == none &&
              parse ["upgrade", "--json", "--json", "base64.encode"] == none &&
            parse ["upgrade", "base64.encode", "--to", "1.1.0", "--to", "1.2.0"] == none &&
              parse ["upgrade", "--bogus"] == none))]

/-- `fvdep upgrade` over scripted answers (the project `/p` with `OutdatedT.toml`, the guard held,
no lock, the cache `/c`, the store `FetchT.sid` + its lock, no record, the head `c1` holding `rich`,
the clock `t0`, every snapshot = `OutdatedT.snap` (an index listing no operation)). -/
def run (a : FvdepCore.Workflow.Upgrade.Args)
    (feed : Except String (String × ByteArray) := .ok (FetchT.pin, FetchT.feedBytes)) :
    IO (List String × Option UInt32) := do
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
        | .snapshot _ _ => .snapshot (.ok OutdatedT.snap)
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
      let t ← run ⟨mod "semver.parse", none, false, none⟩
      let j ← run ⟨mod "semver.parse", none, true, none⟩
      let line := "semver.parse is not a module of fvdep.toml\n"
      return t == (["guard:/p", "read:fvdep.toml", "err:" ++ line], some 2) &&
          match j with
          | (["guard:/p", "read:fvdep.toml", e, b], some 2) =>
            e == "err:" ++ line &&
                (b.splitOn "\"command\":\"upgrade\"").length == 2 &&
              (b.splitOn "\"code\":\"usage\"").length == 2
          | _ => false),
    ("upgrade: --to a version the pinned snapshot lacks — the refresh, then the head's " ++
        "document: unlisted = usage naming the head commit, no further effect (U11 U1)",
      do
      let t ← run ⟨mod "base64.encode", some (ver "1.3.0"), false, none⟩
      return t ==
          (refreshed ++
              ["err:base64.encode@1.3.0 is no operation of library commit " ++ toString c1 ++
                  "\n"],
            some 2)),
    ("upgrade: a failed refresh = F3's line, exit 2, no pin move or write (U11 U1, F3)", do
      let t ← run ⟨mod "base64.encode", none, false, none⟩ (feed := .error "x")
      return t ==
          (pre ++ ["store", "lock", "read:lifecycle.json", "feed", "unlock",
              "err:" ++ OutdatedT.never ++ "\n"],
            some 2)),
    ("upgrade: the pin moves to exactly the head's commit — its snapshot, then a target that " ++
        "commit's index.json does not list = schema, before any build or write (U11 U1)",
      do
      let t ← run ⟨mod "base64.encode", none, false, none⟩
      return t ==
          (refreshed ++
              ["snapshot",
                "err:infra schema: library commit " ++ toString c1 ++
                    "'s lifecycle-v1.json disagrees with its index.json\n"],
            some 2))]

end UpgradeT

namespace ScanTomlT

open FvdepCore.Scan

/-- A text's refusal by M's reader as (line, column, cause); none when it is accepted. -/
def refusalOf (s : String) : Option (Nat × Nat × String) :=
  match Toml.read s.toUTF8 with
  | .error r => some (r.line, r.col, r.cause)
  | .ok _ => none

/-- A tree's nested collections (the spec's `vdepth`, written apart: tests import no audit code). -/
partial def depth : Toml.Value → Nat
  | .arr xs => 1 + xs.foldl (fun m x => max m (depth x)) 0
  | .tbl kvs => 1 + kvs.foldl (fun m kv => max m (depth kv.2)) 0
  | _ => 0

/-- Trees equal, member order included. -/
partial def same : Toml.Value → Toml.Value → Bool
  | .str a, .str b => a == b
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun p => same p.1 p.2
  | .tbl xs, .tbl ys =>
    xs.length == ys.length && (xs.zip ys).all fun p => p.1.1 == p.2.1 && same p.1.2 p.2.2
  | _, _ => false

/-- `[[a]]`, `[[a.a]]`, … through `n` components: every component an array of tables. -/
def aotChain (n : Nat) : String :=
  String.join
    ((List.range n).map fun i => "[[" ++ ".".intercalate (List.replicate (i + 1) "a") ++ "]]\n")

def cargo : String :=
  "# This file is automatically @generated by Cargo.\nversion = 4\n\n[[package]]\nname = \"a\"\n" ++
    "version = \"0.1.0\"\ndependencies = [\n \"b\",\n]\n\n[[package]]\nname = \"b\"\n" ++
    "version = \"1.0.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n" ++
    "checksum = \"00ff\"\n"

def cargoTree : Toml.Value :=
  .tbl
    [("version", .int 4),
      ("package",
        .arr
          [.tbl [("name", .str "a"), ("version", .str "0.1.0"), ("dependencies", .arr [.str "b"])],
            .tbl
              [("name", .str "b"), ("version", .str "1.0.0"),
                ("source", .str "registry+https://github.com/rust-lang/crates.io-index"),
                ("checksum", .str "00ff")]])]

def accepts (s : String) (t : Toml.Value) : Bool :=
  match Toml.read s.toUTF8 with
  | .ok u => same u t
  | .error _ => false

def cases : List (String × (Unit → Bool)) :=
  [("scan toml: an empty file = the empty root table (1 node from 0 bytes: B2's + 1)", fun _ =>
      accepts "" (.tbl [])),
    ("scan toml: a Cargo lock = its tree (comments, arrays of tables, a multi-line array)", fun _ =>
      accepts cargo cargoTree),
    ("scan toml: CR LF line ends = LF ones", fun _ =>
      accepts "a = 1\r\nb = [\r\n 2,\r\n]\r\n" (.tbl [("a", .int 1), ("b", .arr [.int 2])])),
    ("scan toml: 2^63 − 1 read, −2^63 refused at the value (M3)", fun _ =>
      accepts "a = 9223372036854775807" (.tbl [("a", .int 9223372036854775807)]) &&
        refusalOf "a = -9223372036854775808" ==
          some (1, 5, "an integer outside the supported range")),
    ("scan toml: 63 nested arrays of tables = 127 nested collections (tomlBound's witness)",
      fun _ =>
      match Toml.read (aotChain 63).toUTF8 with
      | .ok t => depth t == 127
      | .error _ => false),
    ("scan toml: a 64-component header = more than 64 nested collections, at its [", fun _ =>
      refusalOf (aotChain 64) == some (64, 1, "more than 64 nested collections")),
    ("scan toml: a dotted key = refused at the key (M2)", fun _ =>
      refusalOf "  a.b = 1" == some (1, 3, "a dotted key") &&
        refusalOf "a = { b.c = 1 }" == some (1, 7, "a dotted key")),
    ("scan toml: a key defined twice = refused at its second key (M4)", fun _ =>
      refusalOf "a = 1\na = 2" == some (2, 1, "the key a is defined twice")),
    ("scan toml: a table defined twice = refused at its second header", fun _ =>
      refusalOf "[a]\n[a]" == some (2, 1, "the table a is defined twice") &&
        refusalOf "a = 1\n[a]" == some (2, 1, "the table a is defined twice")),
    ("scan toml: a header through a value = refused at the header", fun _ =>
      refusalOf "a = 1\n[a.b]" == some (2, 1, "the header passes through the value a")),
    ("scan toml: [[p]] at a table = refused at the header", fun _ =>
      refusalOf "[a]\n[[a]]" == some (2, 1, "the array of tables a names another value")),
    ("scan toml: a CR alone = refused at the CR (M1)", fun _ =>
      refusalOf "a = 1\r" == some (1, 6, "a carriage return without a line feed") &&
        refusalOf "\rb = 1" == some (1, 1, "a carriage return without a line feed")),
    ("scan toml: a byte order mark = refused at 1:1 (M1)", fun _ =>
      refusalOf "﻿a = 1" == some (1, 1, "a byte order mark")),
    ("scan toml: malformed UTF-8 = refused at its first bad byte (M1)", fun _ =>
      match Toml.read ("a = \"".toUTF8.push 0xFF) with
      | .error r => r.line == 1 && r.col == 6 && r.cause == "the bytes are not UTF-8"
      | .ok _ => false),
    ("scan toml: a line break inside an inline table = refused at the break (M3)", fun _ =>
      refusalOf "a = { b = 1,\n c = 2 }" ==
        some (1, 13, "a line break or comment inside an inline table")),
    ("scan toml: a trailing comma in an inline table = refused at its }", fun _ =>
      refusalOf "a = { b = 1, }" == some (1, 14, "a trailing comma in an inline table")),
    ("scan toml: a float or a multi-line string = refused at the value (M3)", fun _ =>
      refusalOf "a = 1.5" ==
          some (1, 5,
            "an unsupported value (a float, date, time, multi-line string or " ++
              "non-decimal integer)") &&
        refusalOf "a = \"\"\"x\"\"\"" == some (1, 5, "a multi-line string")),
    ("scan toml: the first refusal in byte order wins (M6)", fun _ =>
      refusalOf "a = 1\nb.c = 2\nd = 1.5\n" == some (2, 1, "a dotted key"))]

end ScanTomlT

namespace ScanYamlT

open FvdepCore.Scan

/-- A text's refusal by Y's reader as (line, column, cause); none when it is accepted. Line 0 = the
end of the file. -/
def refusalOf (s : String) : Option (Nat × Nat × String) :=
  match Yaml.read s.toUTF8 with
  | .error r => some (r.line, r.col, r.cause)
  | .ok _ => none

/-- A tree's nested collections (the spec's `vdepth`, written apart: tests import no audit code). -/
partial def depth : Yaml.Node → Nat
  | .seq xs => 1 + xs.foldl (fun m x => max m (depth x)) 0
  | .map kvs => 1 + kvs.foldl (fun m kv => max m (depth kv.2)) 0
  | .scalar _ _ => 0

/-- A tree's nodes (the spec's `nodes`, written apart). -/
partial def nodes : Yaml.Node → Nat
  | .seq xs => 1 + xs.foldl (fun n x => n + nodes x) 0
  | .map kvs => 1 + kvs.foldl (fun n kv => n + nodes kv.2) 0
  | .scalar _ _ => 1

/-- Trees equal: styles, texts + member order. -/
partial def same : Yaml.Node → Yaml.Node → Bool
  | .scalar s a, .scalar t b => s == t && a == b
  | .seq xs, .seq ys => xs.length == ys.length && (xs.zip ys).all fun p => same p.1 p.2
  | .map xs, .map ys =>
    xs.length == ys.length && (xs.zip ys).all fun p => p.1.1 == p.2.1 && same p.1.2 p.2.2
  | _, _ => false

/-- A plain scalar. -/
def pl (s : String) : Yaml.Node := .scalar .plain s

/-- A quoted scalar. -/
def qu (s : String) : Yaml.Node := .scalar .quoted s

/-- A block scalar. -/
def bl (s : String) : Yaml.Node := .scalar .block s

/-- The text's documents = `ds` (each a root mapping). -/
def accepts (s : String) (ds : List Yaml.Node) : Bool :=
  match Yaml.read s.toUTF8 with
  | .ok out => out.length == ds.length && (out.zip ds).all fun p => same (.map p.1) p.2
  | .error _ => false

/-- `n` copies of `c`. -/
def rep (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

/-- `a:`, then `- k<j>:` at column 3 + 4j for each j < n, then `- x`: n compact mappings, each in a
sequence (2n + 2 nested collections, 2n + 3 nodes). Five reader calls per line: `doc`'s fuel
4·|lines| + 4 ran out on such chains from n = 10 (fixed: 5·|lines| + 5). -/
def chain (n : Nat) : String :=
  "a:\n" ++
      String.join
        ((List.range n).map fun j => rep (2 + 4 * j) ' ' ++ "- k" ++ toString j ++ ":\n") ++
    rep (2 + 4 * n) ' ' ++ "- x"

def pnpm : String :=
  "lockfileVersion: '9.0'\n\nsettings:\n  autoInstallPeers: true\n" ++
        "  excludeLinksFromLockfile: false\n\nimporters:\n\n  .:\n    dependencies:\n      a:\n" ++
      "        specifier: ^1.0.0\n        version: 1.0.0\n\npackages:\n\n  a@1.0.0:\n" ++
    "    resolution: {integrity: i}\n\nsnapshots:\n\n  a@1.0.0: {}\n"

def pnpmTree : Yaml.Node :=
  .map
    [("lockfileVersion", qu "9.0"),
      ("settings",
        .map [("autoInstallPeers", pl "true"), ("excludeLinksFromLockfile", pl "false")]),
      ("importers",
        .map
          [(".",
              .map
                [("dependencies",
                    .map [("a", .map [("specifier", pl "^1.0.0"), ("version", pl "1.0.0")])])])]),
      ("packages", .map [("a@1.0.0", .map [("resolution", .map [("integrity", pl "i")])])]),
      ("snapshots", .map [("a@1.0.0", .map [])])]

/-- The first malformed byte's refusal (line, column, cause). -/
def badBytes (b : ByteArray) : Option (Nat × Nat × String) :=
  match Yaml.read b with
  | .error r => some (r.line, r.col, r.cause)
  | .ok _ => none

def emoji : Char := Char.ofNat 0x1F600

def cases : List (String × (Unit → Bool)) :=
  [("scan yaml: a pnpm lock = its tree (blank lines, quoted + plain scalars, flow mappings)",
      fun _ => accepts pnpm [pnpmTree]),
    ("scan yaml: two documents = two trees (pnpm's boot + project documents: Y2)", fun _ =>
      accepts "---\nlockfileVersion: '9.0'\n---\nlockfileVersion: '9.0'\nimporters: {}\n"
        [.map [("lockfileVersion", qu "9.0")],
          .map [("lockfileVersion", qu "9.0"), ("importers", .map [])]]),
    ("scan yaml: CR LF line ends = LF ones", fun _ =>
      accepts "a: 1\r\nb:\r\n  - x\r\n  - y: z\r\n"
        [.map [("a", pl "1"), ("b", .seq [pl "x", .map [("y", pl "z")]])]]),
    ("scan yaml: block scalars chomp as YAML 1.2 §8.1.1.2 (keep at the end: no line break)",
      fun _ =>
      accepts "a: |\n  x\n\n" [.map [("a", bl "x\n")]] &&
        accepts "a: |-\n  x\n" [.map [("a", bl "x")]] &&
        accepts "a: |+\n  x" [.map [("a", bl "x")]] &&
        accepts "a: |+\n  x\n\nb: c\n" [.map [("a", bl "x\n\n"), ("b", pl "c")]]),
    ("scan yaml: flow collections; a space after [ or {, two after , or : = refused (Y4)", fun _ =>
      accepts "a: [b, {c: d}, 'e', []]\n"
          [.map [("a", .seq [pl "b", .map [("c", pl "d")], qu "e", .seq []])]] &&
        refusalOf "a: [ b]\n" == some (1, 5, "a space after \"[\"") &&
        refusalOf "a: { b: c}\n" == some (1, 5, "a space after \"{\"") &&
        refusalOf "a: [b,  c]\n" == some (1, 8, "more than one space after \",\"") &&
        refusalOf "a: {b:  c}\n" == some (1, 8, "more than one space after \":\"")),
    ("scan yaml: 31 compact mappings in sequences = depth 64, 65 nodes (the fuel regression)",
      fun _ =>
      match Yaml.read (chain 31).toUTF8 with
      | .ok [d] => depth (.map d) == 64 && nodes (.map d) == 65
      | _ => false),
    ("scan yaml: 32 = more than 64 nested collections, at the last entry's text (B2)", fun _ =>
      refusalOf (chain 32) == some (33, 129, "more than 64 nested collections")),
    ("scan yaml: an empty file or blank lines alone = an empty document at line 0 (the end)",
      fun _ =>
      refusalOf "" == some (0, 0, "an empty document") &&
        refusalOf "\n  \n" == some (0, 0, "an empty document")),
    ("scan yaml: a document that is no block mapping = refused at its first line (Y3)", fun _ =>
      refusalOf "- a\n" == some (1, 1, "a document that is no block mapping") &&
        refusalOf "a\n" == some (1, 1, "a document that is no block mapping")),
    ("scan yaml: a third document, a document end marker, content after a marker (Y2)", fun _ =>
      refusalOf "---\na: 1\n---\nb: 2\n---\nc: 3\n" == some (5, 1, "a third document") &&
        refusalOf "a: 1\n...\n" == some (2, 1, "a document end marker") &&
        refusalOf "--- a\nb: 1\n" == some (1, 4, "content after a document marker")),
    ("scan yaml: a tab in indentation, trailing whitespace + comments = refused at them (Y1)",
      fun _ =>
      refusalOf "a:\n\tb: c\n" == some (2, 1, "a tab in indentation") &&
        refusalOf "a: b \n" == some (1, 5, "trailing whitespace") &&
        refusalOf "# c\na: b\n" == some (1, 1, "a comment") &&
        refusalOf "a: b # c\n" == some (1, 5, "a comment")),
    ("scan yaml: anchors, aliases + tags = refused at the scalar's start (Y4)", fun _ =>
      refusalOf "a: &x b\n" == some (1, 4, "an anchor at the start of a plain scalar") &&
        refusalOf "a: *x\n" == some (1, 4, "an alias at the start of a plain scalar") &&
        refusalOf "a: !t b\n" == some (1, 4, "a tag at the start of a plain scalar")),
    ("scan yaml: a key repeated after decoding = refused at its second key (Y5)", fun _ =>
      refusalOf "a: 1\nb: 2\na: 3\n" == some (3, 1, "the key a repeats in its mapping") &&
        refusalOf "a: 1\n'a': 2\n" == some (2, 1, "the key a repeats in its mapping")),
    ("scan yaml: a plain key the core schema types (1, true, null) = refused (Y5)", fun _ =>
      refusalOf "1: a\n" == some (1, 1, "the plain key 1 is no string") &&
        refusalOf "true: a\n" == some (1, 1, "the plain key true is no string") &&
        refusalOf "null: a\n" == some (1, 1, "the plain key null is no string")),
    ("scan yaml: implicit keys up to 1024 UTF-16 code units, longer ones explicit alone (Y3)",
      fun _ =>
      accepts (rep 1024 'k' ++ ": v\n") [.map [(rep 1024 'k', pl "v")]] &&
        refusalOf (rep 1025 'k' ++ ": v\n") ==
          some (1, 1, "an implicit key over 1024 UTF-16 code units") &&
        accepts (rep 512 emoji ++ ": v\n") [.map [(rep 512 emoji, pl "v")]] &&
        refusalOf (rep 513 emoji ++ ": v\n") ==
          some (1, 1, "an implicit key over 1024 UTF-16 code units") &&
        accepts ("? " ++ rep 1025 'k' ++ "\n: v\n") [.map [(rep 1025 'k', pl "v")]] &&
        refusalOf "? k\n: v\n" ==
          some (1, 1, "an explicit key of at most 1024 UTF-16 code units")),
    ("scan yaml: a scalar of 65,536 UTF-8 bytes read, one byte more refused (B2)", fun _ =>
      accepts ("a: " ++ rep 65536 'x' ++ "\n") [.map [("a", pl (rep 65536 'x'))]] &&
        refusalOf ("a: " ++ rep 65537 'x' ++ "\n") ==
          some (1, 4, "a key or scalar over 65536 bytes")),
    ("scan yaml: escapes + '' decoded, an unknown escape or an open quote refused (Y4)", fun _ =>
      accepts "a: \"x\\x41\\u00e9\\t\"\n" [.map [("a", qu "xA\u00e9\t")]] &&
        accepts "a: 'it''s'\n" [.map [("a", qu "it's")]] &&
        refusalOf "a: \"\\q\"\n" == some (1, 5, "an unsupported escape") &&
        refusalOf "a: 'b\n" == some (1, 5, "an unterminated quoted scalar")),
    ("scan yaml: a \": \" inside or a final \":\" refused, a:b = one key (Y4)", fun _ =>
      refusalOf "a: b: c\n" == some (1, 5, "a \": \" inside a plain scalar") &&
        refusalOf "a: b:\n" == some (1, 5, "a plain scalar ending with \":\"") &&
        accepts "a:b: c\n" [.map [("a:b", pl "c")]] &&
        refusalOf "a: b\nc:d\n" == some (2, 1, "a scalar where a mapping entry belongs")),
    ("scan yaml: indentation, empty values + entries, a mapping in a sequence (Y3)", fun _ =>
      refusalOf "a:\n  b: 1\n   c: 2\n" ==
          some (3, 4, "an indentation that matches no open collection") &&
        refusalOf "a:\nb: 1\n" == some (1, 1, "an empty value") &&
        refusalOf "a:\n  -\n" == some (2, 3, "an empty sequence entry") &&
        refusalOf "a:\n  - x\n  y: z\n" ==
          some (3, 3, "a mapping entry where a sequence entry belongs") &&
        refusalOf "a:\n  -  x\n" == some (2, 5, "more than one space after \"-\"")),
    ("scan yaml: a byte order mark at 1:1, a CR alone + a control character at them (Y1)",
      fun _ =>
      refusalOf "\uFEFFa: 1\n" == some (1, 1, "a byte order mark") &&
        refusalOf "a: 1\rb: 2\n" == some (1, 5, "a carriage return without a line feed") &&
        refusalOf "a: b\x01\n" == some (1, 5, "the character U+0001")),
    ("scan yaml: malformed UTF-8 = refused at its first bad byte (Y1)", fun _ =>
      badBytes ("a: \"".toUTF8.push 0xFF) == some (1, 5, "the bytes are not UTF-8") &&
        badBytes ("a: b\nc: \u00e9".toUTF8.push 0xC3) == some (2, 5, "the bytes are not UTF-8")),
    ("scan yaml: stages in order: lines, then the stream, then each document's entries (Y6)",
      fun _ =>
      refusalOf "a: &x b\nc: d\re\n" == some (2, 5, "a carriage return without a line feed") &&
        refusalOf "a: &x b\n...\n" == some (2, 1, "a document end marker") &&
        refusalOf "a: 1\nb: &x c\nd: 'e\n" ==
          some (2, 4, "an anchor at the start of a plain scalar"))]

end ScanYamlT

namespace ScanModelT

open FvdepCore.Scan FvdepCore.Index

/-- `n` copies of the lowercase hex digit `c`. -/
def hexN (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

def sha512A : String := hexN 'a' 128

def artA : String := "sha512:" ++ sha512A

def rt : String := "runtime node 26.14.0"

/-- A profile row (contract `base64.encode`@1.0.0): `nops` operations, each with its exact claim's
status + one deviation witness per status in `wit`. -/
def prof (id : String) (area : Area := .published) (v : FvdepCore.Ids.EntryVersion := ⟨1, 0, 0⟩)
    (art : String := artA) (opts : List String := []) (exact : Status := .proven)
    (wit : List Status := []) (nops : Nat := 1) : Option ProfileRow := do
  let m ← FvdepCore.Ids.ModuleId.parse "base64.encode"
  let op : OpRow :=
    ⟨"apply", "apply(x)", (m, ⟨1, 0, 0⟩), "M.model", "a port", "M.domain", "every byte list",
      "M.input", "M.output", "bytes as is", ⟨"M.exact", exact, []⟩,
      wit.map fun s => ⟨"variant", "alternate", ⟨"M.witness", s, []⟩⟩⟩
  return ⟨area, id, v, "Fvdep.Registry.Profiles.Npm.X.V1_0_0", "d", art, "node 26.14.0", opts, [],
      List.replicate nops op, ["other", "spare"]⟩

/-- K over the current rows of `ps` (index order) + the notices `ns`. -/
def cls (ps : List (Option ProfileRow)) (o : Occurrence) (ns : List Notice := []) : Verdict :=
  classify (cands (FvdepCore.Workflow.Report.currentRows true (ps.filterMap id)) ns) o

def occ (eco : Eco) (pkg ver : String) (f : Facts) (c : Class := .registry)
    (runtime : Option String := none) (options : Option (List String) := none)
    (alt : Bool := false) : Occurrence :=
  .resolved eco pkg (some ver) c ⟨f, runtime, options, alt⟩ true

def js : Option ProfileRow := prof "npm:base64-js@1.5.1"

def held : Facts := .sri true [("sha512", sha512A)]

def jsOcc (f : Facts := held) (runtime : Option String := none)
    (options : Option (List String) := none) (alt : Bool := false) : Occurrence :=
  occ .npm "base64-js" "1.5.1" f (runtime := runtime) (options := options) (alt := alt)

def cond (assumes : List String) (ops : Nat × Nat := (1, 3)) : Verdict :=
  { coverage := .conditional, operations := some ops, assumes }

/-- `"A" × k` + the base64 padding of a zero-filled digest. -/
def zeros (k : Nat) (pad : String) : String := String.ofList (List.replicate k 'A') ++ pad

/-- A row of `o` in `pnpm-lock.yaml`, no candidate. -/
def rowOf0 (o : Occurrence) : Row := rowOf (classify []) "pnpm-lock.yaml" o

def res (pkg : String) (ver : Option String) (direct : Bool) (c : Class := .registry) :
    Occurrence :=
  .resolved .npm pkg ver c {} direct

def key (r : Row) : String × String × Bool := (r.package, r.subject.text, r.direct)

/-- Interface §6's object of a url row + an unresolved row of `c` (keys ascending). -/
def urlText : String :=
  "{\"assumes\":[],\"coverage\":\"not_covered\",\"ecosystem\":\"npm\",\"lockfile\":" ++
    "\"pnpm-lock.yaml\",\"operations\":null,\"package\":\"c\",\"range\":null," ++
    "\"resolved\":\"1.0\",\"scope\":\"direct\",\"suggestions\":[]}"

def unresolvedText : String :=
  "{\"assumes\":[],\"coverage\":\"unresolved\",\"ecosystem\":\"npm\",\"lockfile\":" ++
    "\"pnpm-lock.yaml\",\"operations\":null,\"package\":\"c\",\"range\":\"^1\"," ++
    "\"resolved\":null,\"scope\":\"direct\",\"suggestions\":[]}"

def cases : List (String × (Unit → Bool)) :=
  [("scan model: an artifact held, no runtime recorded = conditional 1/3, runtime assumed",
      fun _ => cls [js] (jsOcc) == cond [rt]),
    ("scan model: no artifact fact = the artifact, then the runtime assumed (K3)", fun _ =>
      cls [js] (jsOcc (.sri true [])) == cond ["artifact " ++ artA, rt] &&
        cls [js] (jsOcc .unrecorded) == cond ["artifact " ++ artA, rt]),
    ("scan model: SRI sha512 digests — all, some, none equal; no sha512; not comparable (K4)",
      fun _ =>
      let other := ("sha512", hexN 'b' 128)
      let s256 := ("sha256", hexN 'c' 64)
      cls [js] (jsOcc (.sri true [("sha512", sha512A), s256, ("sha512", sha512A)])) == cond [rt] &&
        cls [js] (jsOcc (.sri true [other, ("sha512", sha512A)])) ==
          cond ["artifact " ++ artA, rt] &&
        cls [js] (jsOcc (.sri true [other])) == { coverage := .notCovered } &&
        cls [js] (jsOcc (.sri true [s256])) == cond ["artifact " ++ artA, rt] &&
        cls [js] (jsOcc (.sri false [("sha512", sha512A)])) == cond ["artifact " ++ artA, rt]),
    ("scan model: every fact held = covered, no assumption (K5 through K8's seam)", fun _ =>
      cls [js] (jsOcc (runtime := some "node 26.14.0")) ==
          { coverage := .covered, operations := some (1, 3) } &&
        cls [js] (jsOcc (runtime := some "node 26.14.0") (alt := true)) ==
          { coverage := .covered, operations := some (1, 3) }),
    ("scan model: a recorded runtime or option set that differs = not covered (K3's seam)", fun _ =>
      let o := prof "npm:base64-js@1.5.1" (opts := ["mode=x"])
      cls [js] (jsOcc (runtime := some "node 22.0.0")) == { coverage := .notCovered } &&
        cls [o] (jsOcc (options := some ["mode=y"])) == { coverage := .notCovered } &&
        cls [o] (jsOcc (options := some ["mode=x"])) == cond [rt] &&
        cls [o] (jsOcc) == cond [rt, "option mode=x"]),
    ("scan model: a better class beats a lesser id; within a class the least id (K5)", fun _ =>
      let a := prof "npm:base64-js@1.5.1" (opts := ["mode=x"])
      let b := prof "npm:base64-js@1.5.1#alt" (nops := 2)
      cls [a, b] (jsOcc (runtime := some "node 26.14.0")) ==
          { coverage := .covered, operations := some (2, 4) } &&
        cls [js, b] (jsOcc) == cond [rt]),
    ("scan model: a published conditional beats a preview; a preview alone = preview (K5)", fun _ =>
      let p := prof "npm:base64-js@1.5.1#p" .preview
      cls [js, p] (jsOcc) == cond [rt] &&
        cls [p] (jsOcc) == { coverage := .preview, assumes := [rt] }),
    ("scan model: a published row with an unproven claim or witness is no candidate (K1)",
      fun _ =>
      let pv := prof "npm:base64-js@1.5.1" .preview ⟨1, 1, 0⟩
      cls [prof "npm:base64-js@1.5.1" (exact := .open)] (jsOcc) == { coverage := .notCovered } &&
        cls [prof "npm:base64-js@1.5.1" (wit := [.proven, .trusts])] (jsOcc) ==
          { coverage := .notCovered } &&
        cls [prof "npm:base64-js@1.5.1" (exact := .open), pv] (jsOcc) ==
          { coverage := .preview, assumes := [rt] }),
    ("scan model: a retracted row (its own id or a listed contract) is no candidate (K1)", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.encode" with
      | some m =>
        cls [js] (jsOcc) [⟨.profile "npm:base64-js@1.5.1", ⟨1, 0, 0⟩, "r", none⟩] ==
            { coverage := .notCovered } &&
          cls [js] (jsOcc) [⟨.operation m, ⟨1, 0, 0⟩, "r", none⟩] == { coverage := .notCovered } &&
          cls [js] (jsOcc) [⟨.profile "npm:base64-js@1.5.1", ⟨2, 0, 0⟩, "r", none⟩] == cond [rt]
      | none => false),
    ("scan model: suggestions = other versions' published rows, ascending, once (K6)",
      fun _ =>
      let ps :=
        [prof "npm:base64-js@1.4.0", prof "npm:base64-js@1.5.0" (art := "sha512:" ++ hexN 'b' 128),
          js, prof "npm:base64-js@1.6.0" .preview]
      cls ps (occ .npm "base64-js" "1.5.0" held) ==
        { coverage := .notCovered
          suggestions := ["npm:base64-js@1.4.0@1.0.0", "npm:base64-js@1.5.1@1.0.0"] }),
    ("scan model: another class, lake, no locked version, unresolved (K2, K7)", fun _ =>
      cls [js] (occ .npm "base64-js" "1.5.1" held .url) == { coverage := .notCovered } &&
        cls [prof "lake:base64-js@1.5.1"] (occ .lake "base64-js" "1.5.1" held) ==
          { coverage := .notCovered } &&
        cls [js] (.resolved .npm "base64-js" none .registry {} true) ==
          { coverage := .notCovered } &&
        cls [js] (.unresolved .npm "base64-js" "^1.5.0") == { coverage := .unresolved }),
    ("scan model: uv archives — one digest, two, another, an unhashed archive, none (K4 F4)",
      fun _ =>
      let a := hexN 'a' 64
      let p := prof "pypi:pkg@1.0.0" (art := "sha256:" ++ a)
      let t := "artifact sha256:" ++ a ++ " (one of the locked archives)"
      let v := fun hs => cls [p] (occ .pypi "pkg" "1.0.0" (.archives hs))
      v [some a, some a] == cond [rt] && v [some a, some (hexN 'b' 64)] == cond [t, rt] &&
        v [some (hexN 'b' 64)] == { coverage := .notCovered } && v [some a, none] == cond [t, rt] &&
        v [] == cond [t, rt]),
    ("scan model: a crate checksum — equal, different, absent (K4 F3)", fun _ =>
      let b := hexN 'b' 64
      let p := prof "crates:base64@0.22.1" (art := "sha256:" ++ b)
      let v := fun f => cls [p] (occ .crates "base64" "0.22.1" f)
      v (.checksum (some b)) == cond [rt] &&
        v (.checksum (some (hexN 'c' 64))) == { coverage := .notCovered } &&
        v (.checksum none) == cond ["artifact sha256:" ++ b, rt]),
    ("scan model: an identity with alternatives assumes the environment's selection (K3)",
      fun _ =>
      cls [js] (jsOcc (alt := true)) == cond [rt, "environment selects base64-js 1.5.1"]),
    ("scan model: SRI syntax — algorithms, padding, canonical tails, separators (K4)", fun _ =>
      let t512 := "sha512-" ++ zeros 86 "=="
      Sri.parse t512 == some [("sha512", hexN '0' 128)] &&
        Sri.parse ("sha256-" ++ zeros 43 "=" ++ " " ++ t512) ==
          some [("sha256", hexN '0' 64), ("sha512", hexN '0' 128)] &&
        Sri.parse ("sha1-" ++ zeros 27 "=") == some [("sha1", hexN '0' 40)] &&
        Sri.parse ("sha512-" ++ zeros 85 "B==") == none &&
        Sri.parse ("sha512-" ++ zeros 86 "") == none &&
        Sri.parse ("sha1024-" ++ zeros 86 "==") == none &&
        Sri.parse (t512 ++ "\t" ++ t512) == none &&
        Sri.parse "" == none),
    ("scan model: a root's targets direct, the rest reached indirect, unreached none (L5)",
      fun _ =>
      let g : Lock :=
        ⟨.npm,
          #[⟨"root", none, .localTree, {}, [1]⟩, ⟨"a", some "1", .registry, {}, [2]⟩,
            ⟨"b", some "1", .registry, {}, []⟩, ⟨"c", some "1", .registry, {}, [2]⟩,
            ⟨"ws", none, .localTree, {}, []⟩]⟩
      g.occurrences == [res "a" (some "1") true, res "b" (some "1") false]),
    ("scan model: a row direct + the same row indirect = one direct row (L8)", fun _ =>
      (rows (classify []) "f" [res "a" (some "1") false, res "a" (some "1") true]).map key ==
          [("a", "1", true)] &&
        (rows (classify []) "f" [res "a" (some "1") false, res "a" (some "1") false]).map key ==
          [("a", "1", false)]),
    ("scan model: L8's order — scope, package, kind, version or range, class", fun _ =>
      (rows (classify []) "f"
            [res "b" (some "1.0.0") false, res "a" (some "2.0.0") false,
              res "a" (some "1.0.0") true,
              .unresolved .npm "a" "^1.0.0", res "a" none true, res "c" (some "1.0.0") true .url,
              res "a" (some "0.9.0") true .git]).map key ==
        [("a", "0.9.0", true), ("a", "1.0.0", true), ("a", "", true), ("a", "^1.0.0", true),
          ("c", "1.0.0", true), ("a", "2.0.0", false), ("b", "1.0.0", false)]),
    ("scan model: two classes with equal JSON objects stay two rows, by class name (L8)",
      fun _ =>
      (rows (classify []) "f" [res "c" (some "1") true .url, res "c" (some "1") true .file]).map
          (·.subject.clsText) ==
        ["file", "url"]),
    ("scan model: a row's J text = interface §6's object, keys ascending (O2)", fun _ =>
      (FvdepCore.Json.print (rowOf0 (res "c" (some "1.0") true .url)).json).data.toList ==
          urlText.toUTF8.data.toList &&
        (FvdepCore.Json.print (rowOf0 (.unresolved .npm "c" "^1")).json).data.toList ==
          unresolvedText.toUTF8.data.toList),
    ("scan model: B4 — a string past 64 KiB, then an integer outside J, then 64 MiB",
      fun _ =>
      let big := String.ofList (List.replicate 65537 'x')
      let fits := String.ofList (List.replicate 65536 'x')
      let wide : Row :=
        ⟨.npm, "a", .resolved (some "1") .registry, true,
          { coverage := .covered, operations := some (2 ^ 53, 1) }, "f"⟩
      let r := rowOf0 (res "a" (some "1") true)
      budget [] == none && budget [r] == none &&
        budget [rowOf0 (res fits (some "1") true)] == none &&
        budget [rowOf0 (res big (some "1") true)] == some .string &&
        budget [r, wide] == some .int &&
        budget [wide, rowOf0 (res big (some "1") true)] == some .string &&
        !passesCap (reportCap - 1 - (FvdepCore.Json.print r.json).size) [r] &&
        passesCap (reportCap - (FvdepCore.Json.print r.json).size) [r])]

end ScanModelT

namespace ScanCargoT

open FvdepCore.Scan

def reg : String := "registry+https://github.com/rust-lang/crates.io-index"

/-- 64 copies of the digit `c` (a checksum's form). -/
def sum (c : Char) : String := String.ofList (List.replicate 64 c)

/-- A `[[package]]` record: name, version, an optional source + checksum, its edge texts. -/
def pkg (name ver : String) (src ck : Option String := none) (deps : List String := []) :
    String :=
  "[[package]]\nname = \"" ++ name ++ "\"\nversion = \"" ++ ver ++ "\"\n" ++
    (src.map fun s => "source = \"" ++ s ++ "\"\n").getD "" ++
    (ck.map fun c => "checksum = \"" ++ c ++ "\"\n").getD "" ++
    (if deps.isEmpty then ""
    else "dependencies = [\n" ++ String.join (deps.map fun d => " \"" ++ d ++ "\",\n") ++ "]\n") ++
    "\n"

/-- A lock of `pkgs` after its first lines. -/
def lock (pkgs : List String) (head : String := "version = 4\n\n") : String :=
  head ++ String.join pkgs

def occ (n v : String) (c : Class) (ck : Option String) (direct : Bool) : Occurrence :=
  .resolved .crates n (some v) c { artifact := .checksum ck } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match Cargo.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match Cargo.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

def git : String := "git+https://example.org/c?rev=1#0123abc"

def unused (ck : String) : String :=
  "[[patch.unused]]\nname = \"p\"\nversion = \"1.0.0\"\nchecksum = \"" ++ ck ++ "\"\n"

def cases : List (String × (Unit → Bool)) :=
  [("scan cargo: a root's registry + git crates = direct, their edges' indirect, unreached none",
      fun _ =>
      accepts
        (lock
          [pkg "app" "0.1.0" (deps := ["b", "c"]), pkg "b" "1.0.0" reg (sum 'a') ["d"],
            pkg "c" "0.2.0" git, pkg "d" "2.0.0" reg (sum 'b'), pkg "e" "3.0.0" reg (sum 'c')])
        [occ "b" "1.0.0" .registry (sum 'a') true, occ "c" "0.2.0" .git none true,
          occ "d" "2.0.0" .registry (sum 'b') false]),
    ("scan cargo: versioned + sourced edges resolve, a git source compared without #commit (C5)",
      fun _ =>
      accepts
        (lock
          [pkg "app" "0.1.0" (deps := ["t 1.0.0", "t 2.0.0 (git+https://example.org/t)"]),
            pkg "t" "1.0.0" reg (sum 'a'), pkg "t" "2.0.0" "git+https://example.org/t#abc"])
        [occ "t" "1.0.0" .registry (sum 'a') true, occ "t" "2.0.0" .git none true]),
    ("scan cargo: a bare name over two versions = ambiguous (C5)", fun _ =>
      refuses (lock [pkg "app" "0.1.0" (deps := ["t"]), pkg "t" "1.0.0" reg, pkg "t" "2.0.0" reg])
        "/package/0/dependencies/0: ambiguous dependency t of app"),
    ("scan cargo: a bare name takes its path twin (C5)", fun _ =>
      accepts (lock [pkg "app" "0.1.0" (deps := ["t"]), pkg "t" "1.0.0" reg, pkg "t" "1.0.0"]) []),
    ("scan cargo: an edge to no package = dangling (C5)", fun _ =>
      refuses (lock [pkg "app" "0.1.0" (deps := ["x"])])
        "/package/0/dependencies/0: dangling dependency x of app"),
    ("scan cargo: an edge text outside C5's forms = refused", fun _ =>
      refuses (lock [pkg "app" "0.1.0" (deps := ["b  1.0.0"]), pkg "b" "1.0.0" reg])
        "/package/0/dependencies/0: a malformed dependency b  1.0.0 of app"),
    ("scan cargo: no version member = v1/v2, before any other member (C1, A6)", fun _ =>
      refuses (lock [pkg "app" "0.1.0"] "root = 1\n\n") "unsupported Cargo.lock version: v1/v2"),
    ("scan cargo: version 2 = unsupported (C1)", fun _ =>
      refuses (lock [pkg "app" "0.1.0"] "version = 2\n\n") "unsupported version 2"),
    ("scan cargo: a version string = unsupported, quoted (C1)", fun _ =>
      refuses (lock [] "version = \"4\"\n") "unsupported version \"4\""),
    ("scan cargo: an unknown top member = refused (C1)", fun _ =>
      refuses (lock [pkg "app" "0.1.0"] "version = 4\nroot = 1\n\n") "/root: an unknown member"),
    ("scan cargo: a package without a name = refused at it (C2)", fun _ =>
      refuses "version = 4\n\n[[package]]\nversion = \"1.0.0\"\n" "/package/0/name: missing"),
    ("scan cargo: an unsupported source = refused (C3)", fun _ =>
      refuses (lock [pkg "app" "0.1.0", pkg "b" "1.0.0" "foo+https://example.org"])
        "/package/1/source: an unsupported source foo+https://example.org"),
    ("scan cargo: a checksum other than 64 lowercase hex digits = refused (C2)", fun _ =>
      refuses (lock [pkg "app" "0.1.0", pkg "b" "1.0.0" reg (sum 'A')])
        "/package/1/checksum: not a SHA-256 (64 lowercase hex digits)"),
    ("scan cargo: a repeated identity = refused at its second record (C4)", fun _ =>
      refuses (lock [pkg "app" "0.1.0", pkg "b" "1.0.0" reg, pkg "b" "1.0.0" reg])
        "/package/2: a repeated package b 1.0.0"),
    ("scan cargo: [[patch.unused]] = validated, never an occurrence (C1)", fun _ =>
      accepts (lock [pkg "app" "0.1.0"] ++ unused (sum 'a')) [] &&
        refuses (lock [pkg "app" "0.1.0"] ++ unused "x")
          "/patch/unused/0/checksum: not a SHA-256 (64 lowercase hex digits)"),
    ("scan cargo: M's refusal = its line + column (O4)", fun _ =>
      refuses "version = 4\n[[package]\n" "line 2 column 10: expected \"]]\"")]

end ScanCargoT

namespace ScanUvT

open FvdepCore.Scan

def head : String := "version = 1\nrevision = 3\nrequires-python = \">=3.12\"\n\n"

def regSrc : String := "{ registry = \"https://pypi.org/simple\" }"

/-- A source table with one member `k` = the string `v`. -/
def src (k v : String) : String := "{ " ++ k ++ " = \"" ++ v ++ "\" }"

def py : String := "requires-python = \">=3.12\"\n\n"

/-- An sdist archive with the hash text `h`. -/
def sdist (h : String) : String := "sdist = { url = \"x\", hash = \"" ++ h ++ "\" }\n"

def manifestX : String := "[manifest]\nmembers = [\"x\"]\n\n"

/-- `n` copies of the digit `c`. -/
def hx (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

/-- A `[[package]]` record: name, an optional version, its source table + the rest verbatim. -/
def pkg (name : String) (ver : Option String) (src : String := regSrc) (rest : String := "") :
    String :=
  "[[package]]\nname = \"" ++ name ++ "\"\n" ++
      (ver.map fun v => "version = \"" ++ v ++ "\"\n").getD "" ++
    "source = " ++ src ++ "\n" ++ rest ++ "\n"

def deps (names : List String) : String :=
  "dependencies = [" ++ ", ".intercalate (names.map fun n => "{ name = \"" ++ n ++ "\" }") ++ "]\n"

def root : String := pkg "app" (some "0.1.0") "{ virtual = \".\" }"

/-- The virtual root with the rest `r` (its dependencies). -/
def rootWith (r : String) : String := pkg "app" (some "0.1.0") "{ virtual = \".\" }" r

def occ (n v : String) (direct : Bool) (c : Class := .registry) (as : List (Option String) := [])
    (alt : Bool := false) : Occurrence :=
  .resolved .pypi n (some v) c { artifact := .archives as, alternative := alt } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match Uv.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match Uv.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

def archives : String :=
  "sdist = { url = \"https://example.org/a.tar.gz\", hash = \"sha256:" ++ hx 'b' 64 ++
      "\", size = 10 }\n" ++
    "wheels = [{ url = \"https://example.org/a.whl\", hash = \"md5:" ++ hx 'c' 32 ++
      "\", size = 10 }]\n"

def extraX (target : String) : String :=
  "\n[package.optional-dependencies]\nx = [{ name = \"" ++ target ++ "\" }]\n"

def twoA : String :=
  "dependencies = [{ name = \"a\", version = \"1.0\", source = " ++ regSrc ++ " }, " ++
    "{ name = \"a\", version = \"2.0\", source = " ++ regSrc ++ " }]\n"

def cases : List (String × (Unit → Bool)) :=
  [("scan uv: a root's chain + an extra's group = its occurrences, archive facts (U7, K4)", fun _ =>
      accepts
        (head ++ pkg "app" (some "0.1.0") "{ virtual = \".\" }" (deps ["a"]) ++
          pkg "a" (some "1.0") regSrc
            ("dependencies = [{ name = \"b\", extra = [\"x\"] }]\n" ++ archives) ++
          pkg "b" (some "2.0") regSrc (extraX "c") ++ pkg "c" (some "3.0") ++ pkg "d" (some "4.0"))
        [occ "a" "1.0" true .registry [some (hx 'b' 64), none], occ "b" "2.0" false,
          occ "c" "3.0" false]),
    ("scan uv: two reached identities of one name = alternatives (U8)", fun _ =>
      accepts
        (head ++ pkg "app" (some "0.1.0") "{ virtual = \".\" }" twoA ++ pkg "a" (some "1.0") ++
          pkg "a" (some "2.0"))
        [occ "a" "1.0" true (alt := true), occ "a" "2.0" true (alt := true)]),
    ("scan uv: git, url + path sources = their classes; a directory = a root (L2, L3)", fun _ =>
      accepts
        (head ++ pkg "app" none "{ editable = \".\" }" (deps ["g", "u", "p", "w"]) ++
          pkg "g" (some "1.0") "{ git = \"https://example.org/g?rev=1#abc\" }" ++
          pkg "u" (some "1.0") "{ url = \"https://example.org/u.tar.gz\" }" ++
          pkg "p" (some "1.0") (src "path" "dist/p.whl") ++ pkg "w" none (src "directory" "lib/w"))
        [occ "g" "1.0" true .git, occ "u" "1.0" true .url, occ "p" "1.0" true .file]),
    ("scan uv: members name the roots; an unreached package = none (U6)", fun _ =>
      accepts
        (head ++ "[manifest]\nmembers = [\"app\", \"lib\"]\n\n" ++
          pkg "app" (some "0.1.0") "{ editable = \".\" }" (deps ["a"]) ++
          pkg "lib" (some "0.1.0") "{ editable = \"lib\" }" (deps ["b"]) ++ pkg "a" (some "1.0") ++
          pkg "b" (some "1.0") ++ pkg "c" (some "1.0"))
        [occ "a" "1.0" true, occ "b" "1.0" true]),
    ("scan uv: no revision = refused, after the version (U1, A6)", fun _ =>
      refuses ("version = 1\n" ++ py ++ root) "unsupported revision (absent)"),
    ("scan uv: version 2 = refused before any other member (U1, A6)", fun _ =>
      refuses ("version = 2\nrevision = 4\nextra = 1\n\n" ++ root) "unsupported version 2"),
    ("scan uv: revision 4 = refused (U1)", fun _ =>
      refuses ("version = 1\nrevision = 4\nrequires-python = \">=3.12\"\n\n" ++ root)
        "unsupported revision 4"),
    ("scan uv: requires-preview-features = refused (U1)", fun _ =>
      refuses (head ++ "requires-preview-features = 1\n\n" ++ root)
        "/requires-preview-features: uv preview features"),
    ("scan uv: no requires-python = refused (U1)", fun _ =>
      refuses ("version = 1\nrevision = 3\n\n" ++ root) "/requires-python: missing"),
    ("scan uv: a name outside PEP 503's normal form = refused (U3)", fun _ =>
      refuses (head ++ pkg "App" (some "0.1.0") "{ virtual = \".\" }")
        "/package/0/name: not a normalized name"),
    ("scan uv: two source kinds = refused (U4)", fun _ =>
      refuses (head ++ root ++ pkg "a" (some "1.0") "{ registry = \"x\", url = \"y\" }")
        "/package/1/source: more than one source kind"),
    ("scan uv: a hash outside its algorithm's form = refused (U4)", fun _ =>
      refuses (head ++ root ++ pkg "a" (some "1.0") regSrc (sdist "sha256:abc"))
        "/package/1/sdist/hash: outside the hash form"),
    ("scan uv: a registry package without a version = refused (U3)", fun _ =>
      refuses (head ++ root ++ pkg "a" none) "/package/1/version: missing"),
    ("scan uv: an edge to no package = dangling (U5)", fun _ =>
      refuses (head ++ pkg "app" (some "0.1.0") "{ virtual = \".\" }" (deps ["z"]))
        "/package/0/dependencies/0: dangling dependency z of app"),
    ("scan uv: an edge over two identities without a source = ambiguous (U5)", fun _ =>
      refuses
        (head ++ rootWith (deps ["a"]) ++ pkg "a" (some "1.0") ++ pkg "a" (some "2.0"))
        "/package/0/dependencies/0: ambiguous dependency a of app"),
    ("scan uv: a dangling edge in an optional group = refused under the group's name (U5)", fun _ =>
      refuses (head ++ root ++ pkg "b" (some "2.0") regSrc (extraX "z"))
        "/package/1/optional-dependencies/x/0: dangling dependency z of b"),
    ("scan uv: a repeated identity = refused at its second record (U5)", fun _ =>
      refuses (head ++ root ++ pkg "a" (some "1.0") ++ pkg "a" (some "1.0"))
        "/package/2: a repeated package a"),
    ("scan uv: no root + declared requirements = projectless (U6)", fun _ =>
      refuses (head ++ "[manifest]\nrequirements = [{ name = \"a\" }]\n\n" ++ pkg "a" (some "1.0"))
        "projectless uv.lock"),
    ("scan uv: no root, nothing declared = no project root (U6)", fun _ =>
      refuses (head ++ pkg "a" (some "1.0")) "no project root"),
    ("scan uv: two . roots = refused (U6)", fun _ =>
      refuses (head ++ root ++ pkg "app2" (some "0.1.0") "{ editable = \".\" }")
        "several project roots"),
    ("scan uv: a member without its local package = refused (U6)", fun _ =>
      refuses (head ++ manifestX ++ root) "member x: no single local package"),
    ("scan uv: M's refusal = its line + column (O4)", fun _ =>
      refuses "version = 1\n[[package]\n" "line 2 column 10: expected \"]]\"")]

end ScanUvT

namespace GrowCodecT

open FvdepCore.Grow FvdepCore.Grow.Text

def parses (s pkg : String) (ver variant : Option String) : Bool :=
  match Target.parse s with
  | some t => t.pkg == pkg && t.ver == ver && t.variant == variant && t.text == s
  | none => false

def refusesTarget (s : String) : Bool := (Target.parse s).isNone

def stateText (s : String) : ByteArray := (s ++ "\n").toUTF8

def emptyText : String :=
  "{\"attempts\":[],\"next\":1,\"qnext\":1,\"queue\":[]," ++ "\"ranking\":null,\"schema\":1}"

def oid (c : Char) : String := String.ofList (List.replicate 40 c)

def attemptText (n : Nat) (ended : String) : String :=
  "{\"base\":\"" ++ oid 'a' ++ "\",\"end\":" ++ ended ++
    ",\"files\":[],\"inputs\":[],\"lease\":4600,\"n\":" ++ toString n ++
    ",\"queued\":null,\"ranking\":\"" ++ String.ofList (List.replicate 64 'b') ++
    "\",\"reserved\":60,\"source\":\"ranking\",\"started\":1000," ++
    "\"stops\":[],\"target\":\"npm:ms@2.1.3\"}"

def stateWith (atts : List String) (next : Nat) : String :=
  "{\"attempts\":[" ++ ",".intercalate atts ++ "],\"next\":" ++ toString next ++
    ",\"qnext\":1,\"queue\":[],\"ranking\":null,\"schema\":1}"

def decodes (s : String) : Bool :=
  match decodeState (stateText s) with
  | .ok st =>
    match encodeState st with
    | .ok b => b.data == (stateText s).data
    | .error _ => false
  | .error _ => false

def refusedAt (s path : String) : Bool :=
  match decodeState (stateText s) with
  | .error (.doc e) => FvdepCore.Doc.pointer e.path == path
  | _ => false

def snapText (entries : List (Nat × String)) (start stop : String) : String :=
  "{\"entries\":[" ++
      ",".intercalate
          (entries.map fun x =>
            "{\"downloads\":" ++ toString x.1 ++ ",\"pkg\":\"" ++ x.2 ++ "\"}") ++
    "],\"fetched\":1000,\"period\":{\"end\":\"" ++ stop ++ "\",\"start\":\"" ++ start ++
    "\"},\"schema\":1,\"source\":\"file x\"}"

def snapOk (s : String) : Bool :=
  match decodeSnapshot (stateText s) with
  | .ok _ => true
  | .error _ => false

def snapAt (s path : String) : Bool :=
  match decodeSnapshot (stateText s) with
  | .error (.doc e) => FvdepCore.Doc.pointer e.path == path
  | _ => false

def cfg (s : String) : Except String Config :=
  match FvdepCore.Scan.Toml.read s.toUTF8 with
  | .ok t => configOf t
  | .error _ => .error "toml"

def cfgOk (s : String) (f : Config → Bool) : Bool :=
  match cfg s with
  | .ok c => f c
  | .error _ => false

def cfgErr (s cause : String) : Bool :=
  match cfg s with
  | .error e => e == cause
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("grow text: Q1 targets parse to their parts + print back", fun _ =>
      parses "npm:semver@7.8.6" "semver" (some "7.8.6") none &&
        parses "npm:@types/node" "@types/node" none none &&
          parses "npm:a-b.c@1.0.0-rc.1#ssr-mode" "a-b.c" (some "1.0.0-rc.1") (some "ssr-mode") &&
            isPid "npm:ms@2.1.3" && !isPid "npm:ms" && isTarget "npm:ms"),
    ("grow text: Q1 refusals (another ecosystem, empty parts, I1's classes, the cap)", fun _ =>
      refusesTarget "pypi:x@1" && refusesTarget "npm:" && refusesTarget "npm:a@" &&
        refusesTarget "npm:a#" && refusesTarget "npm:a#Bad" && refusesTarget "npm:a..b" &&
          refusesTarget "npm:.a" && refusesTarget "npm:@scope" && refusesTarget "npm:a@.1" &&
            refusesTarget ("npm:" ++ String.ofList (List.replicate 253 'a'))),
    ("grow text: S4 names + URLs", fun _ =>
      isName "transcript.jsonl" && !isName ".hidden" && !isName "a/b" &&
        isUrl "https://registry.npmjs.org/ms/-/ms-2.1.3.tgz" && !isUrl "http://x.org/" &&
          !isUrl "https://user@x.org/" && !isUrl "https://" && !isUrl "https://x.org/a b" &&
            !isUrl "https://x\\y/"),
    ("grow text: S6 Gregorian dates + the six-day window", fun _ =>
      isDate "2024-02-29" && !isDate "2023-02-29" && !isDate "2100-02-29" && isDate "2000-02-29" &&
        !isDate "2026-13-01" && !isDate "2026-1-01" && sixDays "2026-12-10" "2026-12-16" &&
          sixDays "2026-12-28" "2027-01-03" && sixDays "2024-02-26" "2024-03-03" &&
            sixDays "2023-02-26" "2023-03-04" && !sixDays "2026-12-10" "2026-12-17"),
    ("grow state: the empty state's canonical bytes round trip (S4)", fun _ =>
      match encodeState State.empty with
      | .ok b => b.data == (stateText emptyText).data && decodes emptyText
      | .error _ => false),
    ("grow state: an attempt round trips; two open attempts refused at the second's end (S4 (2))",
      fun _ =>
      decodes (stateWith [attemptText 1 "null"] 2) &&
        refusedAt (stateWith [attemptText 1 "null", attemptText 2 "null"] 3) "/attempts/1/end"),
    ("grow state: attempt numbers ascending + below next (S4 (1))", fun _ =>
      refusedAt (stateWith [attemptText 2 "null"] 2) "/attempts/0/n" &&
        refusedAt
          (stateWith
              [attemptText 2 ("{\"admission\":null,\"at\":1500,\"charged\":9,\"reason\":\"r\"," ++
                  "\"result\":\"abandoned\",\"tip\":null}"),
                attemptText 1 "null"] 5)
          "/attempts/1/n"),
    ("grow state: an end's relations (S4 (3))", fun _ =>
      decodes
          (stateWith
            [attemptText 1 ("{\"admission\":null,\"at\":1500,\"charged\":9,\"reason\":\"r\"," ++
                "\"result\":\"abandoned\",\"tip\":null}")] 2) &&
        refusedAt
          (stateWith
            [attemptText 1 ("{\"admission\":null,\"at\":4600,\"charged\":9,\"reason\":\"r\"," ++
                "\"result\":\"abandoned\",\"tip\":null}")] 2)
          "/attempts/0/end/at" &&
          refusedAt
            (stateWith
              [attemptText 1 ("{\"admission\":null,\"at\":1500,\"charged\":9,\"reason\":null," ++
                  "\"result\":\"abandoned\",\"tip\":null}")] 2)
            "/attempts/0/end/reason"),
    ("grow state: D5's order — missing before a member's value; an end judged whole (S4)", fun _ =>
      refusedAt "{\"attempts\":[],\"next\":\"x\",\"queue\":[],\"ranking\":null,\"schema\":1}"
          "/qnext" &&
        refusedAt (stateWith [attemptText 1 "{\"at\":1}"] 2) "/attempts/0/end"),
    ("grow ranking: a snapshot decodes; order, repeats + the window refused at their element (S6)",
      fun _ =>
      snapOk (snapText [(9, "b"), (9, "c"), (3, "a")] "2026-12-10" "2026-12-16") &&
        snapAt (snapText [(9, "c"), (9, "b")] "2026-12-10" "2026-12-16") "/entries/1" &&
          snapAt (snapText [(9, "b"), (3, "b")] "2026-12-10" "2026-12-16") "/entries/1/pkg" &&
            snapAt (snapText [(9, "b")] "2026-12-10" "2026-12-17") "/period/end" &&
              snapAt (snapText [] "2026-12-10" "2026-12-16") "/entries"),
    ("grow ranking: the read checks the name = the bytes' SHA-256 (S6)", fun _ =>
      let b := stateText (snapText [(9, "b")] "2026-12-10" "2026-12-16")
      (match readSnapshot (fun _ => "x") "x" (.bytes b) with
        | .valid _ => true
        | _ => false) &&
        match readSnapshot (fun _ => "y") "x" (.bytes b) with
        | .damaged _ => true
        | _ => false),
    ("grow config: defaults, a set key, the cross-key bound (S5)", fun _ =>
      readConfig "c" .absent == .ok Config.defaults && Config.defaults.daily == 480 &&
        cfgOk "schema = 1\ndaily_minutes = 60\nattempt_minutes = 30\n" (fun c =>
          c.daily == 60 && c.attempt == 30 && c.resolveLimit == 50) &&
          cfgErr "schema = 1\nattempt_minutes = 600\ndaily_minutes = 300\n"
            "attempt_minutes: 600 exceeds daily_minutes 300"),
    ("grow config: the first bad member in document order, schema first (S5)", fun _ =>
      cfgErr "daily_minutes = 1\n" "schema: missing" && cfgErr "schema = 2\n" "schema: must be 1" &&
        cfgErr "schema = 1\nzzz = 1\ndaily_minutes = 0\n" "zzz: unknown key" &&
          cfgErr "schema = 1\ndaily_minutes = \"x\"\n" "daily_minutes: not an integer" &&
            cfgErr "schema = 1\nresolve_limit = 1001\n" "resolve_limit: 1001 is outside 1–1000")]

end GrowCodecT

namespace GrowSchedT

open FvdepCore.Grow FvdepCore.Index

/-- A clock reading on day 11: 613 minutes before the UTC day's end. -/
def now0 : Nat := 1000000

def cfg : Config := Config.defaults

def endOf (r : FvdepCore.Grow.Result) (time : Nat) (charged : Nat := 5)
    (reason : Option String := none) : End :=
  ⟨none, time, charged, reason, r, none⟩

/-- Attempt `n` for `target`, reserved 60 minutes. -/
def att (n : Nat) (target : String) (e : Option End) (lease : Nat := now0 + 3600)
    (started : Nat := now0 - 7201) (queued : Option Nat := none) : Attempt :=
  ⟨Doc.cm, e, [], [], lease, n, queued, none, 60, if queued.isSome then .queue else .ranking,
    started, [], target⟩

/-- A state over the attempts + a queue of these targets (ids 1, 2, …). -/
def stOf (as : List Attempt) (queue : List String := []) (ranking : Option String := none)
    (next : Nat := as.length + 1) : State :=
  ⟨as, next, queue.length + 1,
    (List.range queue.length).zipWith (fun k t => ⟨1, k + 1, t⟩) queue, ranking⟩

def snapOf (pkgs : List String) : Snapshot :=
  ⟨pkgs.map fun p => ⟨1, p⟩, 0, "2026-12-16", "2026-12-10", "file x"⟩

/-- A base index with these profile rows + removed profile records. -/
def idx (rows : List (Area × String)) (removed : List String := []) : IndexFile :=
  ⟨"t", [], [], removed.map (fun p => ⟨.profile p, ⟨1, 0, 0⟩, "d", Doc.cm, "t"⟩),
    some (rows.map fun r => ⟨r.1, r.2, ⟨1, 0, 0⟩, "M", "d", "a", "r", [], [], [], []⟩)⟩

abbrev Tbl : Type := List ((String × Option String) × Answer Unit)

/-- The registry's answers by request; an unlisted request = a fault. -/
def answers (tbl : Tbl) (r : Req) : Answer Unit :=
  match tbl.lookup (r.pkg, r.ver) with
  | some a => a
  | none => .fault "unasked"

def skipText : Skip → String
  | .unavailable => "unavailable"
  | .unsupported e => "unsupported: " ++ e
  | .admitted m => s!"admitted at attempt {m}"
  | .declined m => s!"declined at attempt {m}"
  | .backoff e => s!"in backoff until {e}"
  | .listed k => "listed: the library lists " ++ k

def resText : Res Unit → String
  | .live a => s!"live {a.n}"
  | .budget .dayEnds => "budget: the day ends"
  | .budget (.budget u d) => s!"budget {u} of {d}"
  | .empty => "empty"
  | .limit k w => s!"limit {k} ({w} walked)"
  | .fault r e => s!"fault {r.pkg}: {e}"
  | .none q r => s!"none ({q} queued, {r} ranked)"
  | .pick c key r _ => s!"pick {c.target.text} as {key} ({r} minutes)"

/-- The requests asked, then the skips in walk order, then the result. -/
def run (st : State) (snap : Option Snapshot := none) (b : IndexFile := idx []) (tbl : Tbl := [])
    (c : Config := cfg) (now : Nat := now0) (memo : List (Req × Answer Unit) := []) :
    List String :=
  let t := (select c st snap now memo : Sel Unit).trace b (answers tbl)
  t.1.map (fun r => "ask " ++ r.pkg ++ (r.ver.map ("@" ++ ·)).getD "") ++
    t.2.skips.map (fun s => s!"skip {s.1.target.text}: {skipText s.2}") ++ [resText t.2.res]

def isDone : Sel Unit → Bool
  | .done _ => true
  | _ => false

def isBase : Sel Unit → Bool
  | .base _ => true
  | _ => false

def bOk (r : Except BudgetStop Nat) (n : Nat) : Bool :=
  match r with
  | .ok m => m == n
  | .error _ => false

def bErr (r : Except BudgetStop Nat) (s : BudgetStop) : Bool :=
  match r with
  | .error t => t == s
  | .ok _ => false

def sOk (r : Except Refusal State) (f : State → Bool) : Bool :=
  match r with
  | .ok s => f s
  | .error _ => false

def sErr (r : Except Refusal State) (x : Refusal) : Bool :=
  match r with
  | .error y => y == x
  | .ok _ => false

def fOk (r : Except FenceStop Attempt) (a : Attempt) : Bool :=
  match r with
  | .ok b => b == a
  | .error _ => false

def fErr (r : Except FenceStop Attempt) (s : FenceStop) : Bool :=
  match r with
  | .error t => t == s
  | .ok _ => false

def digest : String := String.ofList (List.replicate 64 'a')

def inputOf (k : Nat) : Input := .stored now0 1 s!"{k}-x" digest "https://x.org/a"

def recOf (name : String) : Rec := ⟨1, name, digest⟩

/-- An end carrying an admission record + its tip (`admitted`, `drafted`, `refused`). -/
def endAdm (r : FvdepCore.Grow.Result) (why : Option String) : End :=
  { endOf r now0 121 (reason := why) with admission := some (recOf "t"), tip := some Doc.cm }

/-- Stop `k` of an `admit` at `t`. -/
def stopOf (k : Nat) (t : Nat := now0) : Stop := ⟨t, s!"s{k}", .growth, Doc.cm⟩

def cases : List (String × (Unit → Bool)) :=
  [("grow select: no queue + no snapshot = empty, before the base read (E2, E5)", fun _ =>
      isDone (select cfg State.empty none now0 [] : Sel Unit) && run State.empty == ["empty"]),
    ("grow select: a live attempt, then B2, then the empty check, each before the base read (E5)",
      fun _ =>
      let e470 := some (endOf .abandoned (now0 - 100) 470)
      run (stOf [att 1 "npm:ms@2.1.3" none] ["npm:aa"]) == ["live 1"] &&
        run (stOf [] ["npm:aa"]) (now := 1036741) == ["budget: the day ends"] &&
          run (stOf [att 1 "npm:x@1.0.0" e470]) == ["budget 470 of 480"] &&
            run (stOf [att 1 "npm:ms@2.1.3" none (lease := now0)]) == ["empty"] &&
              run State.empty (now := 1036741) == ["budget: the day ends"] &&
                isBase (select cfg (stOf [] ["npm:aa"]) none now0 [] : Sel Unit)),
    ("grow select: the queue, then the snapshot; the skips in order; the pick's key + " ++
        "reservation (E2, E4, E5)",
      fun _ =>
      run (stOf [] ["npm:aa"] (some "r")) (some (snapOf ["bb", "cc"]))
          (tbl :=
            [(("aa", none), .unavailable), (("bb", none), .unsupported "no sha512 token"),
              (("cc", none), .found "1.2.3" ())]) ==
        ["ask aa", "ask bb", "ask cc", "skip npm:aa: unavailable",
          "skip npm:bb: unsupported: no sha512 token",
          "pick npm:cc as npm:cc@1.2.3 (240 minutes)"]),
    ("grow select: a registry version holding `#` = unsupported, so a key never names another " ++
        "variant (E2, E4)",
      fun _ =>
      run (stOf [] [] (some "r")) (some (snapOf ["foo", "bar", "baz"]))
          (tbl :=
            [(("foo", none), .found "1.0.0#bar" ()), (("bar", none), .found "1.0.0 x" ()),
              (("baz", none), .found "2.0.0" ())]) ==
        ["ask foo", "ask bar", "ask baz",
          "skip npm:foo: unsupported: npm:foo@1.0.0#bar is not a valid profile id",
          "skip npm:bar: unsupported: npm:bar@1.0.0 x is not a valid profile id",
          "pick npm:baz as npm:baz@2.0.0 (240 minutes)"]),
    ("grow select: a pinned queue entry asks its version; another version = unsupported (I5, E2)",
      fun _ =>
      run (stOf [] ["npm:ms@2.1.3"]) (tbl := [(("ms", some "2.1.3"), .found "2.1.4" ())]) ==
        ["ask ms@2.1.3", "skip npm:ms@2.1.3: unsupported: the registry names version 2.1.4",
          "none (1 queued, 0 ranked)"]),
    ("grow select: resolve_limit counts new requests; a memoized candidate is still judged (E2)",
      fun _ =>
      let c1 : Config := { cfg with resolveLimit := 1 }
      let b := idx [(.published, "npm:ms@2.1.3")]
      let ms : Tbl := [(("ms", none), .found "2.1.3" ())]
      run (stOf [] ["npm:ms", "npm:ms#x"]) (b := b) (tbl := ms) (c := c1) ==
          ["ask ms", "skip npm:ms: listed: the library lists npm:ms@2.1.3",
            "pick npm:ms#x as npm:ms@2.1.3#x (240 minutes)"] &&
        run (stOf [] ["npm:ms", "npm:zz"]) (b := b) (tbl := ms) (c := c1) ==
          ["ask ms", "skip npm:ms: listed: the library lists npm:ms@2.1.3", "limit 1 (1 walked)"]),
    ("grow select: a seed memo (A3's redo): its answers reused without a request + counted by " ++
        "resolve_limit (E2)",
      fun _ =>
      let c1 : Config := { cfg with resolveLimit := 1 }
      let seed : List (Req × Answer Unit) := [(⟨"aa", none⟩, .unavailable)]
      run (stOf [] ["npm:aa", "npm:bb"]) (memo := seed)
            (tbl := [(("bb", none), .found "1.0.0" ())]) ==
          ["ask bb", "skip npm:aa: unavailable", "pick npm:bb as npm:bb@1.0.0 (240 minutes)"] &&
        run (stOf [] ["npm:aa", "npm:bb"]) (memo := seed) (c := c1)
            (tbl := [(("bb", none), .found "1.0.0" ())]) ==
          ["skip npm:aa: unavailable", "limit 1 (1 walked)"]),
    ("grow select: a transport fault ends the walk, nothing more asked (E2)", fun _ =>
      run (stOf [] ["npm:aa", "npm:bb", "npm:cc"])
          (tbl := [(("aa", none), .unavailable), (("bb", none), .fault "timeout")]) ==
        ["ask aa", "ask bb", "skip npm:aa: unavailable", "fault bb: timeout"]),
    ("grow select: an admitted key skips (its own attempts alone); declined skips on the " ++
        "snapshot path alone (E1, E4)",
      fun _ =>
      let k := "npm:cc@1.2.3"
      let tbl : Tbl :=
        [(("cc", none), .found "1.2.3" ()), (("cc", some "1.2.3"), .found "1.2.3" ())]
      let adm := [att 3 k (some (endOf .admitted (now0 - 10)))]
      let dec := [att 4 k (some (endOf .declined (now0 - 10) (reason := some "out of scope")))]
      run (stOf adm [k] (some "r")) (some (snapOf ["cc"])) (tbl := tbl) ==
          ["ask cc@1.2.3", "ask cc", "skip npm:cc@1.2.3: admitted at attempt 3",
            "skip npm:cc: admitted at attempt 3", "none (1 queued, 1 ranked)"] &&
        run (stOf dec [k] (some "r")) (some (snapOf ["cc"])) (tbl := tbl) ==
          ["ask cc@1.2.3", "pick npm:cc@1.2.3 as npm:cc@1.2.3 (240 minutes)"] &&
          run (stOf dec [] (some "r")) (some (snapOf ["cc"])) (tbl := tbl) ==
              ["ask cc", "skip npm:cc: declined at attempt 4", "none (0 queued, 1 ranked)"] &&
            run (stOf [att 3 "npm:dd@1.0.0" (some (endOf .admitted (now0 - 10)))] [] (some "r"))
                (some (snapOf ["cc"])) (tbl := tbl) ==
              ["ask cc", "pick npm:cc as npm:cc@1.2.3 (240 minutes)"]),
    ("grow select: refused + drafted ends set the backoff from their latest end, doubling; it " ++
        "ends at its time, then the listing counts; an abandoned end sets none (E1, E3)",
      fun _ =>
      let k := "npm:cc@1.2.3"
      let tbl : Tbl := [(("cc", none), .found "1.2.3" ())]
      let snap := some (snapOf ["cc"])
      let one := [att 1 k (some (endOf .refused (now0 - 3600) (reason := some "kernel")))]
      let two :=
        [att 1 k (some (endOf .refused (now0 - 7000) (reason := some "kernel"))),
          att 2 k (some (endOf .drafted (now0 - 3600)))]
      let late :=
        [att 1 k (some (endOf .refused (now0 - 3600) (reason := some "kernel"))),
          att 2 k (some (endOf .drafted (now0 - 7000)))]
      run (stOf one [] (some "r")) snap (tbl := tbl) ==
          ["ask cc", s!"skip npm:cc: in backoff until {now0 + 82800}",
            "none (0 queued, 1 ranked)"] &&
        run (stOf two [] (some "r")) snap (tbl := tbl) ==
          ["ask cc", s!"skip npm:cc: in backoff until {now0 + 169200}",
            "none (0 queued, 1 ranked)"] &&
          run (stOf one [] (some "r")) snap (tbl := tbl) (now := now0 + 82800) ==
            ["ask cc", "pick npm:cc as npm:cc@1.2.3 (240 minutes)"] &&
            run (stOf [att 1 k (some (endOf .abandoned (now0 - 3600) (reason := some "paused")))] []
                  (some "r"))
                snap (tbl := tbl) ==
              ["ask cc", "pick npm:cc as npm:cc@1.2.3 (240 minutes)"] &&
              run (stOf late [] (some "r")) snap (tbl := tbl) ==
                ["ask cc", s!"skip npm:cc: in backoff until {now0 + 169200}",
                  "none (0 queued, 1 ranked)"] &&
                run (stOf one [] (some "r")) snap (b := idx [(.published, k)]) (tbl := tbl)
                    (now := now0 + 82800) ==
                  ["ask cc", "skip npm:cc: listed: the library lists npm:cc@1.2.3",
                    "none (0 queued, 1 ranked)"]),
    ("grow select: a published row or a removed record lists a key; a preview row does not (E3)",
      fun _ =>
      let k := "npm:ms@2.1.3"
      listed (idx [(.published, k)]) k && !listed (idx [(.preview, k)]) k &&
        listed (idx [] [k]) k && !listed (idx [] [k]) "npm:ms@2.1.4" &&
          !listed ⟨"t", [], [], [], none⟩ k),
    ("grow select: no eligible candidate counts the queue + the snapshot `ranking` names (E5)",
      fun _ =>
      let tbl : Tbl := [(("aa", none), .unavailable), (("bb", none), .unavailable)]
      run (stOf [] ["npm:aa"] (some "r")) (some (snapOf ["bb"])) (tbl := tbl) ==
          ["ask aa", "ask bb", "skip npm:aa: unavailable", "skip npm:bb: unavailable",
            "none (1 queued, 1 ranked)"] &&
        run (stOf [] ["npm:aa"]) (some (snapOf ["bb"])) (tbl := tbl) ==
          ["ask aa", "skip npm:aa: unavailable", "none (1 queued, 0 ranked)"]),
    ("grow budget: attempt_minutes cut at the window's end; under a minute left = the " ++
        "day's stop (B2)",
      fun _ =>
      bOk (budgetCheck cfg [] now0) 240 && bOk (budgetCheck cfg [] (1036800 - 600)) 10 &&
        bErr (budgetCheck cfg [] (1036800 - 59)) .dayEnds &&
          bOk (budgetCheck cfg [] (FvdepCore.Grow.Text.maxTime - 120)) 2 &&
            bErr (budgetCheck cfg [] (FvdepCore.Grow.Text.maxTime - 59)) .dayEnds),
    ("grow budget: used(today) = today's charges + open reservations; past daily_minutes = the " ++
        "budget stop (B1, B2)",
      fun _ =>
      let e470 := some (endOf .abandoned (now0 - 100) 470)
      let open1 := [att 1 "npm:x@1.0.0" none (lease := now0)]
      bErr (budgetCheck cfg [att 1 "npm:x@1.0.0" e470] now0) (.budget 470 480) &&
        bOk (budgetCheck cfg [att 1 "npm:x@1.0.0" e470 (started := 900000)] now0) 240 &&
          bErr (budgetCheck { cfg with daily := 250 } open1 now0) (.budget 60 250) &&
            bOk (budgetCheck { cfg with daily := 300 } open1 now0) 240),
    ("grow budget: the backoff doubles from backoff_hours up to backoff_max_hours (E1)", fun _ =>
      backoffHours cfg 1 == 24 && backoffHours cfg 2 == 48 && backoffHours cfg 3 == 96 &&
        backoffHours cfg 6 == 768 && backoffHours cfg 7 == 768 && backoffHours cfg 1000 == 768 &&
          backoffHours { cfg with backoff := 5, backoffMax := 7 } 2 == 7),
    ("grow step: queue add appends the next id; a repeat, then exhausted ids, refused (Q2)",
      fun _ =>
      sOk (step cfg State.empty now0 (.enqueue "npm:ms")) (fun s =>
          s.queue == [(⟨now0, 1, "npm:ms"⟩ : QEntry)] && s.qnext == 2) &&
        sErr (step cfg (stOf [] ["npm:ms"]) now0 (.enqueue "npm:ms")) .queued &&
          sErr (step cfg { State.empty with qnext := maxNext } now0 (.enqueue "npm:ms"))
              .queueIds &&
            sErr (step cfg { stOf [] ["npm:ms"] with qnext := maxNext } now0 (.enqueue "npm:ms"))
              .queued),
    ("grow step: queue remove drops the target's entries; an absent target refused (Q3)", fun _ =>
      sOk (step cfg (stOf [] ["npm:ms", "npm:zz"]) now0 (.dequeue "npm:ms")) (fun s =>
          s.queue.map (·.target) == ["npm:zz"]) &&
        sErr (step cfg State.empty now0 (.dequeue "npm:ms")) .notQueued),
    ("grow step: rank names the current snapshot (K3)", fun _ =>
      sOk (step cfg (stOf [] ["npm:ms"]) now0 (.rank "abc")) (fun s =>
        s == { stOf [] ["npm:ms"] with ranking := some "abc" })),
    ("grow step: start checks the numbers, a live attempt, B2, then the pick, in that order (A3)",
      fun _ =>
      let p : Pick := ⟨"npm:ms@2.1.3", .ranked⟩
      let live := att 1 "npm:x@1.0.0" none
      let late := att 1 "npm:x@1.0.0" none (lease := 1036800)
      let go (st : State) (t : Nat) (q : Pick) : Except Refusal State :=
        step cfg st t (.start q Doc.cm [])
      sErr (go (stOf [live] (ranking := some "r") (next := maxNext)) now0 p) .attemptIds &&
        sErr (go (stOf [live] (ranking := some "r")) now0 p) (.live live) &&
          sErr (go (stOf [late] (ranking := some "r")) 1036741 p) (.live late) &&
            sErr (go (stOf [] (ranking := some "r")) 1036741 p) (.budget .dayEnds) &&
              sErr (go (stOf []) 1036741 p) (.budget .dayEnds) &&
                sErr (go (stOf []) now0 p) .pick &&
                  sErr (go (stOf [] (ranking := some "r")) now0 ⟨"npm:ms", .ranked⟩) .pick &&
                    sErr (go (stOf [] ["npm:ms#x"]) now0 ⟨"npm:ms@2.1.3", .queued 1⟩) .pick),
    ("grow step: start ends an expired attempt as superseded at its lease, then opens " ++
        "attempt next (A1, A3, B3)",
      fun _ =>
      let old := att 1 "npm:x@1.0.0" none (lease := now0)
      sOk
          (step cfg (stOf [old] (ranking := some "r")) now0
            (.start ⟨"npm:ms@2.1.3", .ranked⟩ Doc.cm []))
          (fun s =>
          s.next == 3 &&
            s.attempts.map (fun a => (a.n, a.ended)) ==
              [(1, some (endOf .superseded now0 60)), (2, none)] &&
              s.attempts.getLast?.map
                  (fun a => (a.lease, a.reserved, a.started, a.ranking, a.target)) ==
                some (now0 + 14400, 240, now0, some "r", "npm:ms@2.1.3")) &&
        sOk
          (step cfg (stOf [] ["npm:ms"] (some "r")) now0
            (.start ⟨"npm:ms@2.1.3", .queued 1⟩ Doc.cm []))
          (fun s =>
          s.attempts.map (fun a => (a.queued, a.ranking, a.source == .queue)) ==
            [(some 1, none, true)])),
    ("grow fence: unknown, expired, superseded, ended; attach takes an ended attempt, " ++
        "a superseded one apart (A4, A8)",
      fun _ =>
      let ok := att 1 "npm:x@1.0.0" none
      let exp := att 1 "npm:x@1.0.0" none (lease := now0)
      let sup := att 1 "npm:x@1.0.0" (some (endOf .superseded now0 60))
      let adm := att 1 "npm:x@1.0.0" (some (endOf .admitted now0))
      fOk (fence false [ok] 1 now0) ok && fErr (fence false [ok] 2 now0) .unknown &&
        fErr (fence false [exp] 1 now0) (.expired now0) &&
          fErr (fence true [exp] 1 now0) (.expired now0) &&
            fErr (fence true [sup] 1 now0) .superseded &&
              fErr (fence false [adm] 1 now0) (.ended .admitted) &&
                fOk (fence true [adm] 1 now0) adm),
    ("grow step: an end charges the minutes since the start rounded up; an admitted or declined " ++
        "queue attempt leaves the queue (A5, A6, B4, Q5)",
      fun _ =>
      let st := stOf [att 1 "npm:ms@2.1.3" none (queued := some 1)] ["npm:ms", "npm:zz"]
      sOk (step cfg st now0 (.close 1 (.declined "out of scope") [])) (fun s =>
          s.attempts.map (·.ended) ==
              [some (endOf .declined now0 121 (reason := some "out of scope"))] &&
            s.queue.map (·.id) == [2]) &&
        sOk (step cfg st now0 (.close 1 (.abandoned "paused") [])) (fun s =>
            s.queue.map (·.id) == [1, 2]) &&
          sOk (step cfg st now0 (.close 1 (.admitted Doc.cm (recOf "t")) [])) (fun s =>
              s.attempts.map (·.ended) == [some (endAdm .admitted none)] &&
                s.queue.map (·.id) == [2]) &&
          sOk (step cfg st now0 (.close 1 (.drafted Doc.cm (recOf "t")) [])) (fun s =>
              s.attempts.map (·.ended) == [some (endAdm .drafted none)] &&
                s.queue.map (·.id) == [1, 2]) &&
          sOk (step cfg st now0 (.close 1 (.refused Doc.cm (recOf "t") "kernel") [])) (fun s =>
              s.attempts.map (·.ended) == [some (endAdm .refused (some "kernel"))] &&
                s.queue.map (·.id) == [1, 2]) &&
          sErr (step cfg st (now0 + 3600) (.close 1 (.abandoned "late") []))
            (.fenced 1 (.expired (now0 + 3600)))),
    ("grow step: input, stop + file slots, new names alone; attach adds files to an " ++
        "ended attempt (A5, A7, A8, S7)",
      fun _ =>
      let a := att 1 "npm:ms@2.1.3" none
      let adm := att 1 "npm:ms@2.1.3" (some (endOf .admitted now0))
      let full : Attempt := { a with inputs := (List.range 16).map inputOf }
      sErr (step cfg (stOf [full]) now0 (.input 1 (inputOf 16))) (.inputs 1) &&
        sErr (step cfg (stOf [{ a with inputs := [inputOf 0] }]) now0 (.input 1 (inputOf 0)))
            (.names 1) &&
          sOk (step cfg (stOf [a]) now0 (.input 1 (inputOf 0))) (fun s =>
              s.attempts.map (·.inputs) == [[inputOf 0]]) &&
            sOk (step cfg (stOf [a]) now0 (.stop 1 .growth "a path outside the draft" Doc.cm))
                (fun s =>
                s.attempts.map (·.stops) ==
                  [[(⟨now0, "a path outside the draft", .growth, Doc.cm⟩ : Stop)]]) &&
              sErr
                  (step cfg (stOf [a]) now0
                    (.close 1 (.abandoned "x") ((List.range 65).map fun k => recOf s!"f{k}")))
                  (.files 1) &&
                sErr (step cfg (stOf [adm]) now0 (.attach 1 [recOf "a", recOf "a"])) (.names 1) &&
                sErr (step cfg (stOf [a]) now0 (.close 1 (.abandoned "x") [recOf "a", recOf "a"]))
                  (.names 1) &&
                sErr
                  (step cfg (stOf [{ a with stops := (List.range 64).map fun k => stopOf k }]) now0
                    (.stop 1 .growth "x" Doc.cm))
                  (.stops 1) &&
                sOk (step cfg (stOf [adm, { a with n := 2 }]) now0 (.input 2 (inputOf 0))) (fun s =>
                    s.attempts.map (·.inputs) == [[], [inputOf 0]]) &&
                  sOk (step cfg (stOf [adm]) (now0 + 999999) (.attach 1 [recOf "a"])) (fun s =>
                      s.attempts == [{ adm with files := [recOf "a"] }])),
    ("grow clock: the state's latest time = the largest added, started, end, stop + input " ++
        "time (B6)",
      fun _ =>
      let a := att 1 "npm:ms@2.1.3" none
      FvdepCore.Grow.latest State.empty == 0 && FvdepCore.Grow.latest (stOf [] ["npm:aa"]) == 1 &&
        FvdepCore.Grow.latest (stOf [a] ["npm:aa"]) == now0 - 7201 &&
          FvdepCore.Grow.latest (stOf [att 1 "npm:ms@2.1.3" (some (endOf .admitted (now0 + 5)))]) ==
              now0 + 5 &&
            FvdepCore.Grow.latest (stOf [{ a with stops := [stopOf 0 (now0 + 9)] }]) == now0 + 9 &&
              FvdepCore.Grow.latest
                    (stOf [{ a with inputs := [.stored (now0 + 7) 1 "1-x" digest "u"] }]) ==
                  now0 + 7 &&
                FvdepCore.Grow.latest
                    (stOf [{ a with inputs := [.absent "gone" (now0 + 8) "2-x" none] }]) ==
                  now0 + 8)]

end GrowSchedT

namespace GrowAdmitT

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Index FvdepCore.Index.Registry
open FvdepCore.Grow.Admission FvdepCore.Grow.Classify

/-- The bridge's result over the answers (fuel-bounded). -/
def traceJ (answer : Admit.Eff → Admit.Response) : Nat → Plan Judged → Option Judged
  | 0, _ => none
  | _ + 1, .pure j => some j
  | n + 1, .step e k =>
    traceJ answer n
      (k
        (match e with
        | .admit a => .admit (answer a)
        | _ => .done))

def key : String := "npm:x@1"

def hex : String := String.ofList (List.replicate 128 'a')

def art : String := "sha512:" ++ hex

/-- Profile `key` at version `v` (a preview when `pre`) with artifact `a` + id `id`. -/
def prof (v : String) (ops : List ProfileOp) (pre : Bool) (a : String := art)
    (id : String := key) : ProfileEntry :=
  { AdmitT.prof v ops pre with artifact := a, id := id }

def lists (es : List Registry.Entry) (pubs pres : List ProfileEntry) : Lists :=
  ⟨es, pubs, pres, [], []⟩

def ctxOf (l : Lists) : Ctx := { AdmitT.ctx [] with lists := l }

def judged (l : Lists) (a : Admit.Eff → Admit.Response) : Option Judged :=
  traceJ a 100 (judgeEntries AdmitT.sha {} FvdepCore.Judge.verification (ctxOf l))

/-- `Judged.text` = `fvdep admit`'s own stdout, stderr + exit on the same lists + answers. -/
def sameText (l : Lists) (a : Admit.Eff → Admit.Response) : Bool :=
  match judged l a with
  | none => false
  | some j =>
    let (_, o, e, x) := AdmitT.runL l a
    o == FvdepCore.Index.Command.lines j.text.1 &&
      e == FvdepCore.Index.Command.lines j.text.2.1 && x == some j.text.2.2

/-- An empty base index (schema 2). -/
def base0 : IndexFile := ⟨"t", [], [], [], some []⟩

/-- C2: an infrastructure stop ⇔ exit 2, a refusal ⇔ exit 1, the rest ⇔ exit 0. -/
def exitOk (base : IndexFile) (j : Judged) : Bool :=
  match classify key base hex j with
  | .infra _ => j.text.2.2 == 2
  | .refused _ => j.text.2.2 == 1
  | _ => j.text.2.2 == 0

def cls (l : Lists) (a : Admit.Eff → Admit.Response) : Option Class :=
  (judged l a).map (classify key base0 hex)

/-- A results value over these lists' targets with these outcomes (no warnings). -/
def res (l : Lists) (os : List Admit.Outcome) : Judged :=
  .results (ctxOf l) FvdepCore.Judge.verification.id (os.map (·, []))

def clsR (l : Lists) (os : List Admit.Outcome) (base : IndexFile := base0) (sha : String := hex) :
    Class :=
  classify key base sha (res l os)

def noEntryC : Class := .growth ("the draft adds no entry of " ++ key)

def unexpected : Admit.Eff → Admit.Response := fun _ => .tools (.error ⟨.io, "unexpected"⟩)

def bad : String := "sha512:" ++ String.ofList (List.replicate 128 'b')

def pub1 : ProfileEntry := prof "1.0.0" [AdmitT.pop "op" `C.a] false

def pre1 : ProfileEntry := prof "1.1.0" [AdmitT.pop "op2" `C.b] true

def cases : List (String × (Unit → Bool)) :=
  [("grow admit: no target = the no-entry stop; the bridge's text = fvdep admit's (A10, R2 (4))",
      fun _ =>
      let l := lists [] [] []
      cls l unexpected == some noEntryC && sameText l unexpected &&
        (judged l unexpected).map (·.text) == some ([], ["no entry to admit"], 0)),
    ("grow admit: every target idle = no build, the first refusal; an emptied preview alone = " ++
        "the no-entry stop (R2 (2) + (4))",
      fun _ =>
      let l := lists [AdmitT.ent "a" []] [] [prof "2.0.0" [] true]
      let l2 := lists [] [] [prof "2.0.0" [] true]
      cls l unexpected == some (.refused "REFUSED a@1.0.0: no statement to prove") &&
        sameText l unexpected && cls l2 unexpected == some noEntryC && sameText l2 unexpected),
    ("grow admit: the proof build's failure + an answer of another kind = an infrastructure " ++
        "stop naming fvdep admit's line (R2 (1))",
      fun _ =>
      let l := lists [AdmitT.ent "a" [`S.p]] [] []
      let a1 : Admit.Eff → Admit.Response := fun
        | .compile .. => .compile (.error ⟨.io, "disk full"⟩)
        | _ => .tools (.error ⟨.io, "unexpected"⟩)
      let a2 : Admit.Eff → Admit.Response := fun
        | .compile .. => .tools (.ok "fp")
        | _ => .tools (.error ⟨.io, "unexpected"⟩)
      cls l a1 == some (.infra "infra io: disk full") && sameText l a1 &&
        cls l a2 == some (.infra "internal: the proof build got another effect's response") &&
          sameText l a2),
    ("grow admit: a partial infrastructure stop outranks an earlier refusal; the targets after " ++
        "it not run (R2 (1), A10)",
      fun _ =>
      let l := lists [AdmitT.ent "a" [`S.p], AdmitT.ent "b" [`S.p], AdmitT.ent "c" [`S.p]] [] []
      let a : Admit.Eff → Admit.Response := fun
        | .compile .. => AdmitT.compiled [(AdmitT.regMod "b", .ok), (AdmitT.regMod "c", .ok)]
        | .roots .. => .roots (.error ⟨.io, "disk"⟩)
        | _ => .tools (.error ⟨.io, "unexpected"⟩)
      cls l a == some (.infra "infra io: b@1.0.0: disk") && sameText l a &&
        (judged l a).map
            (fun
              | .results _ _ rs => rs.length
              | _ => 0) ==
          some 2),
    ("grow admit: mixed refusals = the first refused line (R2 (2))", fun _ =>
      let l := lists [AdmitT.ent "a" [`S.p], AdmitT.ent "b" [`S.p]] [] []
      let a : Admit.Eff → Admit.Response := fun
        | .compile .. => AdmitT.compiled [(AdmitT.regMod "b", .failed "B.lean:1: bad")]
        | _ => .tools (.error ⟨.io, "unexpected"⟩)
      cls l a == some (.refused "REFUSED a@1.0.0: no proof registry") && sameText l a),
    ("grow admit: a global stop through the bridge = fvdep admit's own lines; a refusal = its " ++
        "first REFUSED line, a failure = an infrastructure stop (A10, R2 (1) + (2))",
      fun _ =>
      let same (rev : Option String) : Bool :=
        match traceJ AdmitT.early 100
            (judge AdmitT.sha {} FvdepCore.Judge.verification "/lib" rev) with
        | none => false
        | some j =>
          let (_, o, e, x) := AdmitT.run AdmitT.early rev
          o == FvdepCore.Index.Command.lines j.text.1 &&
            e == FvdepCore.Index.Command.lines j.text.2.1 && x == some j.text.2.2
      let cl (rev : Option String) : Option Class :=
        (traceJ AdmitT.early 100 (judge AdmitT.sha {} FvdepCore.Judge.verification "/lib" rev)).map
          (classify key base0 hex)
      same none && same (some "main") &&
        cl none ==
            some (.refused "REFUSED library: Fvdep.X failed to build: Fvdep/X.lean:1:4: oops") &&
          cl (some "main") == some (.infra "--base main names no commit of /lib") &&
            classify key base0 hex (.global (.refused ["REFUSED a: x", "REFUSED b: y"])) ==
              .refused "REFUSED a: x"),
    ("grow admit: the precedence over typed results — infrastructure, then a refusal (any " ++
        "target), then the key's entries (R2 (1)–(4))",
      fun _ =>
      let l := lists [] [pub1] [pre1]
      clsR l [.refused "s" "r" [], .infra "t" ⟨.io, "x"⟩ []] == .infra "infra io: t: x" &&
        clsR l [.admitted "s", .refused "t" "r" ["d"]] == .refused "REFUSED t: r" &&
          clsR l [.admitted "s", .preview "t" 1 [("C.b", "has no proof")]] == .admitted &&
            clsR (lists [] [] [pre1]) [.preview "t" 1 []] == .drafted &&
              clsR (lists [] [] [pre1]) [.previewEmpty "t"] == noEntryC &&
                clsR (lists [AdmitT.ent "a" [`S.p]] [] []) [.admitted "a@1.0.0"] == noEntryC &&
                  clsR (lists [] [{ pub1 with id := "npm:y@1" }] []) [.admitted "s"] == noEntryC &&
                    clsR (lists [] [pub1] []) [.preview "s" 1 []] == noEntryC),
    ("grow admit: new = no profile row of either area + no removed record lists (id, version); " ++
        "the versions compared as texts (R2 (3))",
      fun _ =>
      let l := lists [] [prof "1.0.0" [AdmitT.pop "op" `C.a] false] [pre1]
      let os : List Admit.Outcome := [.admitted "s", .preview "t" 1 []]
      clsR l os (base := GrowSchedT.idx [(.published, key)]) == .drafted &&
        clsR l os (base := GrowSchedT.idx [(.preview, key)]) == .drafted &&
          clsR l os (base := GrowSchedT.idx [] [key]) == .drafted &&
            clsR l os (base := GrowSchedT.idx [(.published, "npm:y@1")]) == .admitted &&
              clsR (lists [] [prof "2.0.0" [AdmitT.pop "op" `C.a] false] []) [.admitted "s"]
                  (base := GrowSchedT.idx [(.published, key)]) ==
                .admitted &&
                clsR (lists [] [] [prof "1.0.0" [AdmitT.pop "op" `C.a] true]) [.preview "t" 1 []]
                      (base := GrowSchedT.idx [(.preview, key)]) ==
                    noEntryC &&
                  clsR (lists [] [prof "2.0.0" [AdmitT.pop "op" `C.a] false] []) [.admitted "s"]
                      (base := GrowSchedT.idx [] [key]) ==
                    .admitted),
    ("grow admit: admitted needs every new published entry of the key admitted; outcomes by " ++
        "position, none past the results (R2 (4), A10)",
      fun _ =>
      let p2 := prof "2.0.0" [AdmitT.pop "op" `C.a] false
      clsR (lists [] [pub1, p2] []) [.admitted "s", .admitted "t"] == .admitted &&
        clsR (lists [] [pub1, p2] []) [.admitted "s"] == noEntryC &&
          clsR (lists [] [pub1, p2] [pre1]) [.admitted "s", .previewEmpty "t", .preview "u" 1 []] ==
            .drafted),
    ("grow admit: the first new entry of the key (target order) whose artifact is not the " ++
        "staged archive's names the growth stop; another id's never (R2 (5))",
      fun _ =>
      let l := lists [] [prof "1.0.0" [AdmitT.pop "op" `C.a] false (a := bad)] [pre1]
      let l2 := lists [] [pub1] [prof "1.1.0" [AdmitT.pop "op2" `C.b] true (a := "sha256:c")]
      clsR l [.admitted "s", .preview "t" 1 []] ==
          .growth ("the profile measures " ++ bad ++ ", the staged package is sha512:" ++ hex) &&
        clsR l2 [.admitted "s", .previewEmpty "t"] ==
          .growth ("the profile measures sha256:c, the staged package is sha512:" ++ hex) &&
          clsR (lists [] [pub1, prof "1.0.0" [AdmitT.pop "op" `C.a] false bad "npm:y@1"] [])
              [.admitted "s", .admitted "t"] ==
            .admitted &&
            clsR (lists [] [pub1] []) [.admitted "s"] (sha := "bb") ==
                .growth ("the profile measures " ++ art ++ ", the staged package is sha512:bb") &&
              clsR (lists [] [] [prof "1.1.0" [AdmitT.pop "op2" `C.b] true (a := bad)])
                  [.preview "t" 1 []] ==
                .growth
                  ("the profile measures " ++ bad ++ ", the staged package is sha512:" ++ hex) &&
                clsR
                    (lists [] [prof "1.0.0" [AdmitT.pop "op" `C.a] false (a := bad)]
                      [prof "1.1.0" [AdmitT.pop "op2" `C.b] true (a := "sha256:c")])
                    [.admitted "s", .preview "t" 1 []] ==
                  .growth
                    ("the profile measures " ++ bad ++ ", the staged package is sha512:" ++ hex)),
    ("grow admit: every text = A5's stop line — §1-escaped, cut to 1,024 bytes, an empty line " ++
        "= the fallback; each class's exit = the admission's (R2, A5, C2)",
      fun _ =>
      let long := "REFUSED x: a\x07" ++ String.ofList (List.replicate 2000 'b')
      let t := FvdepCore.Profile.cutDetail (FvdepCore.Doc.escapeControls long)
      let l := lists [] [pub1] [pre1]
      let js : List Judged :=
        [.global (.refused [long]), .global (.refused []), .global (.fail "infra io: x"), .empty,
          .build "infra io: y", res l [.admitted "s", .preview "t" 1 []],
          res l [.refused "s" "r" []], res l [.infra "s" ⟨.io, "z"⟩ []], res l []]
      classify key base0 hex (.global (.refused [long])) == .refused t && t.utf8ByteSize ≤ 1024 &&
        (t.splitOn "\\u0007").length == 2 &&
          classify key base0 hex (.global (.refused [])) ==
              .refused "the admission printed no message" &&
            classify key base0 hex (.build "") == .infra "the admission printed no message" &&
              classify key base0 hex (.global (.fail "infra io: x")) == .infra "infra io: x" &&
                js.all (exitOk base0))]

end GrowAdmitT

namespace GrowDeltaT

open FvdepCore.Grow

/-- Text as bytes (UTF-8). -/
def u (s : String) : List UInt8 := s.toUTF8.data.toList

def zeros : String := String.ofList (List.replicate 40 '0')

def oidA : String := "a15902a6b8008130567fd3ea3f994db65c7a0f86"

def oidB : String := "78981922613b2afb6025042ff6bd878ac1994e85"

/-- One record as git prints it under `-z`: the header, NUL, the path, NUL. -/
def recB (m1 m2 o1 o2 st : String) (path : List UInt8) : List UInt8 :=
  u (":" ++ m1 ++ " " ++ m2 ++ " " ++ o1 ++ " " ++ o2 ++ " " ++ st) ++ [0] ++ path ++ [0]

def addR (p : String) (mode : String := "100644") : List UInt8 :=
  recB "000000" mode zeros oidA "A" (u p)

def delR (p : String) : List UInt8 := recB "100644" "000000" oidA zeros "D" (u p)

def modR (p : String) (m1 : String := "100644") (m2 : String := m1) : List UInt8 :=
  recB m1 m2 oidA oidB "M" (u p)

def bs (xs : List (List UInt8)) : ByteArray := ⟨xs.flatten.toArray⟩

/-- The rule over a whole output: `some none` = every record allowed, `some (some t)` = the stop
text, `none` = unreadable. -/
def verdict (xs : List (List UInt8)) : Option (Option String) :=
  (Delta.read (bs xs)).map fun rs => (Delta.first rs).map Delta.text

def stop (p : String) : Option (Option String) :=
  some (some ("the draft changes " ++ p ++ " outside the growth file set"))

/-- git 2.53.0's bytes as measured on vflab (eight of its records, in its order). -/
def measured : String :=
  ":000000 100644 0000000000000000000000000000000000000000 " ++
      "a15902a6b8008130567fd3ea3f994db65c7a0f86 A\x00.gitmodules\x00" ++
    ":100644 100644 78981922613b2afb6025042ff6bd878ac1994e85 " ++
      "422c2b7ab3b3c668038da977e4e93a5fc623169c M\x00Fvdep/A.lean\x00" ++
    ":100755 100644 d905d9da82c97264ab6f4920e20242e088850ce9 " ++
      "d905d9da82c97264ab6f4920e20242e088850ce9 M\x00Fvdep/Exec.lean\x00" ++
    ":100644 120000 6a69f92020f5df77af6e8813ff1232493383b708 " ++
      "8a4496fe7eefad517eaae6a72a45d90198c1f089 T\x00Fvdep/T.lean\x00" ++
    ":100644 160000 01058d844a98d293a3b03a8615a34700e4ed2be3 " ++
      "2926b5fe7205844c51683d69fff5463b3f029120 T\x00Fvdep/gl\x00" ++
    ":000000 100644 0000000000000000000000000000000000000000 " ++
      "bec81d2b1ca4cdf376a684e3483bcfd13965916e A\x00Fvdep/new\nline.lean\x00" ++
    ":000000 100644 0000000000000000000000000000000000000000 " ++
      "4ae8ef021bf6fcfff43a13be5abfa52bb6fb5dbc A\x00Fvdep/ü.lean\x00" ++
    ":100644 000000 587be6b4c3f93f93c489c0111bba5596147a26cb " ++
      "0000000000000000000000000000000000000000 D\x00tests/a-first.py\x00"

def cases : List (String × (Unit → Bool)) :=
  [("grow delta: git 2.53.0's measured diff-tree -z --raw bytes = 8 records in its order; the " ++
        "first refused = .gitmodules (G3)",
      fun _ =>
      let paths :=
        [".gitmodules", "Fvdep/A.lean", "Fvdep/Exec.lean", "Fvdep/T.lean", "Fvdep/gl",
          "Fvdep/new\nline.lean", "Fvdep/ü.lean", "tests/a-first.py"]
      let dsts := ["100644", "100644", "100644", "120000", "160000", "100644", "100644", "000000"]
      let last := u "587be6b4c3f93f93c489c0111bba5596147a26cb"
      match Delta.read ⟨(u measured).toArray⟩ with
      | some rs =>
        rs.map (·.status) == [65, 77, 77, 84, 84, 65, 65, 68] && rs.map (·.path) == paths.map u &&
          rs.map (·.dst) == dsts.map u && (rs.map (·.srcOid)).getLast? == some last &&
            Delta.first rs == some (u ".gitmodules") &&
              Delta.first (rs.drop 1) == some (u "Fvdep/Exec.lean")
      | none => false),
    ("grow delta: an empty diff = no record, nothing refused (G3)",
      fun _ => Delta.read ByteArray.empty == some [] && verdict [] == some none),
    ("grow delta: additions of regular files at every M1 file + below every M1 directory, " ++
        "modifications keeping 100644 or 100755 = allowed (G3, M1)",
      fun _ =>
      let adds : List String :=
        ["Fvdep.lean", "FvdepPreview.lean", "FvdepProofs.lean", "tools/trees.lock", "index.json",
          "lifecycle-v1.json", "docs/library.md", "docs/dependencies.md", "Fvdep/A/B.lean",
          "FvdepPreview/X.lean", "FvdepProofs/Y.lean", "profiles/npm/pkg/1.0.0/adapter.mjs",
          "profiles/npm/@s/p/1.0.0/a.js"]
      let mods := [modR "Fvdep/C.lean", modR "profiles/npm/pkg/1.0.0/run.sh" "100755"]
      verdict (adds.map addR ++ mods) == some none),
    ("grow delta: a deletion, a link, a gitlink, a new executable, a mode change either way, a " ++
        "type change, a link or gitlink edit, an addition from a nonempty side, a status letter " ++
        "its modes do not fit = the growth stop naming it (G3)",
      fun _ =>
      [([delR "Fvdep/A.lean"], "Fvdep/A.lean"), ([addR "Fvdep/L.lean" "120000"], "Fvdep/L.lean"),
          ([addR "Fvdep/G" "160000"], "Fvdep/G"),
          ([addR "profiles/npm/p/bin.js" "100755"], "profiles/npm/p/bin.js"),
          ([modR "Fvdep/A.lean" "100644" "100755"], "Fvdep/A.lean"),
          ([modR "Fvdep/A.lean" "100755" "100644"], "Fvdep/A.lean"),
          ([recB "100644" "120000" oidA oidB "T" (u "Fvdep/T.lean")], "Fvdep/T.lean"),
          ([modR "Fvdep/L.lean" "120000"], "Fvdep/L.lean"), ([modR "Fvdep/G" "160000"], "Fvdep/G"),
          ([recB "100644" "100644" oidA oidB "A" (u "Fvdep/A.lean")], "Fvdep/A.lean"),
          ([recB "000000" "100644" zeros oidA "T" (u "Fvdep/A.lean")], "Fvdep/A.lean"),
          ([recB "000000" "100644" zeros oidA "M" (u "Fvdep/A.lean")], "Fvdep/A.lean"),
          ([recB "100644" "100644" oidA oidB "T" (u "Fvdep/A.lean")], "Fvdep/A.lean")].all
        fun (xs, p) => verdict xs == stop p),
    ("grow delta: paths outside M1 — a sibling name, a file named like a directory, a longer " ++
        "name, another ecosystem, the gate's files — = the growth stop (M1)",
      fun _ =>
      ["FvdepX/A.lean", "Fvdep", "Fvdep.lean.bak", "profiles/npmx/a.js", "profiles/pypi/a.py",
          "profiles/npm", "tools/trees.lockx", "tools/gate.sh", "docs/other.md", "docs",
          "index.json/x", "lean-toolchain", "lakefile.lean", ".github/workflows/gate.yml",
          "tests/new-check.py"].all
        fun p => verdict [addR p] == stop p),
    ("grow delta: U5b L4's plain shape — a dot-led, '..' or empty component, a path past 4,096 " ++
        "bytes or 32 components, bytes that are no UTF-8 text = the growth stop; at the caps = " ++
        "allowed (M1)",
      fun _ =>
      let long := "Fvdep/" ++ String.ofList (List.replicate 4090 'a')
      let deep := "/".intercalate ("Fvdep" :: List.replicate 31 "a")
      let bad := recB "000000" "100644" zeros oidA "A" (u "Fvdep/" ++ [255] ++ u ".lean")
      let refused := ["Fvdep/.hidden.lean", "Fvdep/a/../b.lean", "Fvdep//b.lean", long ++ "b",
        deep ++ "/b"]
      long.utf8ByteSize == 4096 && refused.all (fun p => verdict [addR p] == stop p) &&
        verdict [addR long] == some none && verdict [addR deep] == some none &&
          verdict [bad] == stop "Fvdep/�.lean"),
    ("grow delta: the first refused record in git's order is named; allowed records before it " ++
        "pass (G3)",
      fun _ =>
      let first := [addR "Fvdep/A.lean", addR "tests/a-first.py", addR "tests/z-last.py"]
      verdict first == stop "tests/a-first.py" &&
        verdict [addR "Fvdep/A.lean", delR "Fvdep/B.lean", addR "tests/a.py"] ==
          stop "Fvdep/B.lean"),
    ("grow delta: bytes outside git's layout = unreadable — no final NUL, a lone header, an " ++
        "uppercase or SHA-256 object name, a 7-digit or non-octal mode, a status R, R100, X or " ++
        "U, an empty path, a byte after the last NUL, a leading space, another lead byte or " ++
        "separator (G3)",
      fun _ =>
      let ok := addR "Fvdep/A.lean"
      let p := u "Fvdep/A.lean"
      let sha256 := oidA ++ String.ofList (List.replicate 24 'a')
      let zeros64 := zeros ++ String.ofList (List.replicate 24 '0')
      [ok.dropLast, u (":000000 100644 " ++ zeros ++ " " ++ oidA ++ " A") ++ [0],
          recB "000000" "100644" zeros oidA.toUpper "A" p,
          recB "000000" "100644" zeros64 sha256 "A" p, recB "0000000" "100644" zeros oidA "A" p,
          recB "000000" "100648" zeros oidA "A" p, recB "100644" "100644" oidA oidB "R" p,
          recB "100644" "100644" oidA oidB "R100" p ++ u "Fvdep/B.lean" ++ [0],
          recB "100644" "100644" oidA oidB "X" p, recB "100644" "100644" oidA oidB "U" p,
          recB "000000" "100644" zeros oidA "A" [], ok ++ [10], [0], u " " ++ ok,
          u ";" ++ ok.drop 1,
          u (":000000\t100644 " ++ zeros ++ " " ++ oidA ++ " A") ++ [0] ++ p ++ [0],
          u (":000000 100644 " ++ zeros ++ " " ++ oidA ++ "\tA") ++ [0] ++ p ++ [0],
          recB "100649" "100644" oidA oidB "M" p,
          recB "100644" "100644" oidA.toUpper oidB "M" p].all
        fun x => (Delta.read (bs [x])).isNone),
    ("grow delta: the stop texts of tester-16's delta matrix + a line feed in a path through " ++
        "A5's stop line, §1-escaped (G3, R2 (0))",
      fun _ =>
      let matrix :=
        ["Fvdep/Version.lean", "Fvdep/AuxLink.lean", "tests/new-check.py",
          "profiles/npm/fixture/bin.js", "Fvdep/Foreign", "tests/a-first.py"]
      matrix.all (fun p =>
          Delta.text (u p) == "the draft changes " ++ p ++ " outside the growth file set") &&
        Classify.stopText (Delta.text (u "Fvdep/new\nline.lean")) ==
          "the draft changes Fvdep/new\\nline.lean outside the growth file set")]

end GrowDeltaT

namespace ScanLakeT

open FvdepCore.Scan

/-- 40 copies of `c` (a revision's form). -/
def rev (c : Char) : String := String.ofList (List.replicate 40 c)

/-- A git entry's object: name, revision, `inherited`, extra members (each led by `,`). -/
def git (name : String) (r : String := rev 'a') (inh : Bool := false) (extra : String := "") :
    String :=
  "{\"type\":\"git\",\"url\":\"https://example.org/x\",\"rev\":\"" ++ r ++ "\",\"name\":\"" ++
    name ++ "\",\"inherited\":" ++ toString inh ++ extra ++ "}"

/-- A path entry's object. -/
def path (name : String) (extra : String := "") : String :=
  "{\"type\":\"path\",\"dir\":\"./lib\",\"name\":\"" ++ name ++ "\",\"inherited\":false" ++
    extra ++ "}"

/-- A manifest of version `ver` holding the entries `ps` + extra top members. -/
def doc (ps : List String) (ver : String := "1.1.0") (extra : String := "") : String :=
  "{\"version\":\"" ++ ver ++ "\",\"packagesDir\":null,\"packages\":[" ++ ",".intercalate ps ++
    "],\"name\":\"Main\",\"lakeDir\":\".lake\"" ++ extra ++ "}"

def occ (n r : String) (direct : Bool) : Occurrence := .resolved .lake n (some r) .git {} direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match FvdepCore.Scan.Lake.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match FvdepCore.Scan.Lake.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("scan lake: git entries in file order, direct iff not inherited, a path entry none (V4)",
      fun _ =>
      accepts (doc [git "AIndirect" (inh := true), path "Local", git "ZDirect" (rev 'b')])
        [occ "AIndirect" (rev 'a') false, occ "ZDirect" (rev 'b') true]),
    ("scan lake: identities = component lists, the package = them joined by . (V3)", fun _ =>
      accepts
        (doc
          [git "A.B", git "«A.B»" (rev 'b'), git "«package-name».X!" (rev 'c'),
            git "«C»" (rev 'd')])
        [occ "A.B" (rev 'a') true, occ "A.B" (rev 'b') true, occ "package-name.X!" (rev 'c') true,
          occ "C" (rev 'd') true]),
    ("scan lake: «A» = A, a repeated name refused at the later entry (V3)", fun _ =>
      refuses (doc [git "A", path "«A»"]) "/packages/1: a repeated package name A"),
    ("scan lake: 1.2.0's fixedToolchain + nullable git members, 1.3.0's copy (V1, V2)", fun _ =>
      accepts (doc [git "M" (extra := ",\"inputRev\":null,\"subDir\":null,\"manifestFile\":null")]
          "1.2.0" ",\"fixedToolchain\":true") [occ "M" (rev 'a') true] &&
        accepts (doc [path "L" ",\"copy\":true"] "1.3.0") []),
    ("scan lake: the version member first, quoted (V1, A6)", fun _ =>
      refuses (doc [] "1.0.0" ",\"zzz\":1") "unsupported version \"1.0.0\"" &&
        refuses "{\"version\":7,\"packages\":[]}" "unsupported version 7" &&
          refuses "{\"packages\":[]}" "/version: missing"),
    ("scan lake: J's refusals = its causes (J1)", fun _ =>
      refuses "{\"version\":" "malformed JSON" &&
        refuses "{\"version\":\"1.1.0\",\"version\":\"1.1.0\"}" "a duplicate key /version" &&
          refuses "[1]" "the document is no object"),
    ("scan lake: top members in J's order, then the required ones (V1, A6)", fun _ =>
      refuses (doc [] "1.1.0" ",\"fixedToolchain\":false") "/fixedToolchain: an unknown member" &&
        refuses (doc [] "1.2.0" ",\"fixedToolchain\":0,\"zzz\":1")
            "/fixedToolchain: not a boolean" &&
          refuses "{\"version\":\"1.1.0\",\"packages\":[],\"lakeDir\":\".lake\"}"
              "/name: missing" &&
            refuses "{\"version\":\"1.1.0\",\"packages\":[],\"name\":\"M\",\"lakeDir\":null}"
              "/lakeDir: not a string"),
    ("scan lake: an entry's type first, then its members, then the required ones (V2)", fun _ =>
      refuses (doc [path "L" ",\"type\":1"]) "a duplicate key /packages/0/type" &&
        refuses (doc ["{\"name\":\"A\",\"type\":\"archive\"}"])
          "/packages/0/type: an unsupported type \"archive\"" &&
          refuses (doc ["{\"name\":\"A\"}"]) "/packages/0/type: missing" &&
            refuses (doc ["1"]) "/packages/0: not an object" &&
              refuses (doc ["{\"type\":\"git\",\"name\":\"A\",\"rev\":\"x\"}"])
                "/packages/0/rev: not a commit (40 lowercase hex digits)" &&
                refuses (doc ["{\"type\":\"git\",\"name\":\"A\",\"rev\":\"" ++ rev 'a' ++ "\"}"])
                  "/packages/0/url: missing"),
    ("scan lake: a member outside the entry's type = unknown (V2)", fun _ =>
      refuses (doc [path "L" ",\"inputRev\":null"]) "/packages/0/inputRev: an unknown member" &&
        refuses (doc [path "L" ",\"copy\":true"] "1.2.0") "/packages/0/copy: an unknown member"),
    ("scan lake: typed members (V2)", fun _ =>
      refuses (doc [git "A" (rev 'A')]) "/packages/0/rev: not a commit (40 lowercase hex digits)" &&
        refuses (doc [git "A" (extra := ",\"manifestFile\":0")])
          "/packages/0/manifestFile: neither a string nor null" &&
          refuses (doc [path "L" ",\"copy\":\"true\""] "1.3.0") "/packages/0/copy: not a boolean"),
    ("scan lake: names outside V3's subset", fun _ =>
      refuses (doc [git "invalid-name"]) "/packages/0/name: \"invalid-name\" is no Lean name" &&
        refuses (doc [git "A.0"]) "/packages/0/name: \"A.0\" is no Lean name" &&
          refuses (doc [git "A.«»"]) "/packages/0/name: \"A.«»\" is no Lean name" &&
            refuses (doc [git "É"]) "/packages/0/name: \"É\" is no Lean name" &&
              refuses (doc [git "A.«x\\u0085y»"])
                  "/packages/0/name: \"A.«x\u0085y»\" is no Lean name" &&
                refuses (doc [git "A."]) "/packages/0/name: \"A.\" is no Lean name" &&
                  refuses (doc [git "«A»B"]) "/packages/0/name: \"«A»B\" is no Lean name" &&
                    refuses (doc [git "«a\\u009fb»"])
                        "/packages/0/name: \"«a\u009fb»\" is no Lean name" &&
                      refuses (doc [git "«a»xb"]) "/packages/0/name: \"«a»xb\" is no Lean name")]

end ScanLakeT

namespace ScanNpmT

open FvdepCore.Scan

/-- A lock of `lockfileVersion` `v` over the `packages` members `ps` + extra top members
(each led by `,`). -/
def doc (ps : List String) (v : String := "3") (extra : String := "") : String :=
  "{\"lockfileVersion\":" ++ v ++ extra ++ ",\"packages\":{" ++ ",".intercalate ps ++ "}}"

/-- A `packages` member: the key + its object. -/
def m (key obj : String) : String := "\"" ++ key ++ "\":" ++ obj

/-- An occurrence of class `c` (no integrity recorded: no SRI token). -/
def occ (n v : String) (direct : Bool) (c : Class := .registry) : Occurrence :=
  .resolved .npm n (some v) c { artifact := .sri true [] } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match FvdepCore.Scan.Npm.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match FvdepCore.Scan.Npm.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

/-- A canonical sha1 SRI (20 zero bytes), built from parts (stage `secrets`). -/
def sha1 : String := "sha" ++ "1-" ++ String.ofList (List.replicate 27 'A') ++ "="

/-- A version-1 install entry with extra members (each led by `,`). -/
def v1 (extra : String := "") : String := "{\"version\":\"1\"" ++ extra ++ "}"

def cases : List (String × (Unit → Bool)) :=
  [("scan npm: an empty packages = no rows, a nonempty one needs \"\" (P1)", fun _ =>
      accepts (doc []) [] &&
        refuses (doc [m "node_modules/a" (v1)]) "/packages: no root entry \"\""),
    ("scan npm: lockfileVersion first, 2 or 3 (P1, A6)", fun _ =>
      refuses "{\"packages\":{},\"lockfileVersion\":1}" "unsupported lockfileVersion 1" &&
        refuses "{\"packages\":{}}" "/lockfileVersion: missing" &&
          refuses (doc [] "\"3\"") "unsupported lockfileVersion \"3\"" &&
            refuses "{\"lockfileVersion\":4,\"x\":1}" "unsupported lockfileVersion 4"),
    ("scan npm: v2's legacy dependencies ignored, v3's refused (P1)", fun _ =>
      accepts (doc [] "2" ",\"dependencies\":{}") [] &&
        refuses (doc [] "3" ",\"dependencies\":{}") "/dependencies: an unknown member"),
    ("scan npm: direct + indirect through the walk, a nested copy first (P5, L5)", fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"a\":\"^1\",\"b\":\"^1\"}}",
            m "node_modules/a" "{\"version\":\"1.0.0\",\"dependencies\":{\"b\":\"^2\"}}",
            m "node_modules/a/node_modules/b" "{\"version\":\"2.0.0\"}",
            m "node_modules/b" "{\"version\":\"1.0.0\"}"])
        [occ "a" "1.0.0" true, occ "b" "2.0.0" false, occ "b" "1.0.0" true]),
    ("scan npm: the walk climbs past a missing ancestor key, an unreached entry no row (P5)",
      fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"c\":\"^1\"}}",
            m "node_modules/a/node_modules/b"
              "{\"version\":\"1.0.0\",\"dependencies\":{\"c\":\"^1\"}}",
            m "node_modules/c" "{\"version\":\"1.0.0\"}"])
        [occ "c" "1.0.0" true]),
    ("scan npm: a link resolves to its workspace, the workspace a root (P4, P5, L3)", fun _ =>
      accepts
          (doc
            [m "" "{\"dependencies\":{\"w\":\"*\"}}", m "node_modules/c" "{\"version\":\"3.0.0\"}",
              m "node_modules/w" "{\"resolved\":\"packages/w\",\"link\":true}",
              m "packages/w"
                "{\"name\":\"w\",\"version\":\"0.0.1\",\"dependencies\":{\"c\":\"^3\"}}"])
          [occ "c" "3.0.0" true] &&
        refuses
          (doc
            [m "" "{}", m "node_modules/c" "{\"version\":\"3.0.0\"}",
              m "node_modules/w" "{\"resolved\":\"node_modules/c\",\"link\":true}"])
          "/packages/node_modules/w/resolved: a link to node_modules/c, which is no local entry"),
    ("scan npm: walk parents — a hop's trie parent though no key, a local one's nearest key (P5)",
      fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"q\":\"1\"}}",
            m "a/b/c" "{\"optionalDependencies\":{\"y\":\"1\"}}",
            m "a/b/node_modules/y" "{\"version\":\"5\"}",
            m "node_modules/p/node_modules/q" "{\"version\":\"2\",\"dependencies\":{\"r\":\"1\"}}",
            m "node_modules/p/node_modules/r" "{\"version\":\"3\"}", m "node_modules/q" (v1),
            m "node_modules/y" "{\"version\":\"6\"}"])
        [occ "q" "1" true, occ "y" "6" true]),
    ("scan npm: a non-root's devDependencies make no edge (P5)", fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"p\":\"1\"}}",
            m "node_modules/p" (v1 ",\"devDependencies\":{\"q\":\"1\"}"), m "node_modules/q" (v1)])
        [occ "p" "1" true]),
    ("scan npm: a root's registry-spec misses = unresolved, in decoded order (L6)", fun _ =>
      accepts
          (doc
            [m ""
                "{\"dependencies\":{\"x\":\"^2.0.0\"},\"devDependencies\":{\"y\":\"latest\"}}"])
          [.unresolved .npm "x" "^2.0.0", .unresolved .npm "y" "latest"] &&
        accepts (doc [m "" "{\"dependencies\":{\"x\":\"^1\"},\"devDependencies\":{\"x\":\"^1\"}}"])
          [.unresolved .npm "x" "^1"]),
    ("scan npm: a root's other misses refused (P5)", fun _ =>
      refuses (doc [m "" "{\"dependencies\":{\"x\":\"user/repo\"}}"])
          "unresolved dependency x of \"\": a non-registry spec user/repo" &&
        refuses (doc [m "" "{\"dependencies\":{\"x\":\"^1\"},\"devDependencies\":{\"x\":\"^2\"}}"])
          "x: two root groups with different specs and no install"),
    ("scan npm: a non-root's prod miss refused, its optional + peer misses permitted (P5)", fun _ =>
      refuses
          (doc
            [m "" "{\"dependencies\":{\"a\":\"^1\"}}",
              m "node_modules/a" "{\"version\":\"1.0.0\",\"dependencies\":{\"x\":\"^1\"}}"])
          "unresolved dependency x of node_modules/a" &&
        accepts
          (doc
            [m "" "{\"dependencies\":{\"a\":\"^1\"}}",
              m "node_modules/a"
                ("{\"version\":\"1.0.0\",\"dependencies\":{\"x\":\"^1\"}," ++
                  "\"optionalDependencies\":{\"x\":\"^1\"},\"peerDependencies\":{\"y\":\"^1\"}}")])
          [occ "a" "1.0.0" true]),
    ("scan npm: classes by resolved + inBundle, an alias's real name (P4)", fun _ =>
      accepts
          (doc
            [m ""
                ("{\"dependencies\":{\"b\":\"1\",\"f\":\"1\",\"g\":\"1\",\"r\":\"1\"," ++
                  "\"s\":\"1\",\"u\":\"1\",\"x\":\"1\"}}"),
              m "node_modules/b" (v1 ",\"inBundle\":true,\"resolved\":\"ftp://x\""),
              m "node_modules/f" (v1 ",\"resolved\":\"file:f.tgz\""),
              m "node_modules/g" (v1 ",\"resolved\":\"git+https://example.org/g.git\""),
              m "node_modules/r" (v1),
              m "node_modules/s" (v1 ",\"resolved\":\"https://registry.npmjs.org/s/-/s-1.tgz\""),
              m "node_modules/u" (v1 ",\"resolved\":\"https://example.org/u.tgz\""),
              m "node_modules/x" (v1 ",\"name\":\"real\"")])
          [occ "b" "1" true .bundled, occ "f" "1" true .file, occ "g" "1" true .git,
            occ "r" "1" true, occ "s" "1" true, occ "u" "1" true .url, occ "real" "1" true] &&
        refuses (doc [m "" "{}", m "node_modules/a" (v1 ",\"resolved\":\"ftp://x\"")])
          "/packages/node_modules/a/resolved: an unsupported resolved ftp://x"),
    ("scan npm: keys + names outside P2 + P5, a version required + nonempty (P2–P4)", fun _ =>
      refuses (doc [m "" "{}", m "node_modules/@s" (v1)])
          "/packages/node_modules/@s: a key outside the form" &&
        refuses (doc [m "" "{}", m "a/../b" "{}"]) "/packages/a/../b: a key outside the form" &&
          refuses (doc [m "" "{\"dependencies\":{\"a/b\":\"1\"}}"])
            "/packages//dependencies/a/b: not a package name" &&
            refuses (doc [m "" "{}", m "node_modules/a" "{}"])
              "/packages/node_modules/a/version: missing" &&
              refuses (doc [m "" "{}", m "node_modules/a" "{\"version\":\"\"}"])
                "/packages/node_modules/a/version: empty"),
    ("scan npm: an integrity's SRI checked on every entry (K4)", fun _ =>
      accepts (doc [m "" ("{\"integrity\":\"" ++ sha1 ++ "\"}")]) [] &&
        refuses (doc [m "" "{\"integrity\":\"md5-AAAA\"}"])
          "/packages//integrity: not an SRI integrity" &&
          refuses
            (doc
              [m "" "{}",
                m "node_modules/w" "{\"resolved\":\"w\",\"link\":true,\"integrity\":\"x\"}",
                m "w" "{}"])
            "/packages/node_modules/w/integrity: not an SRI integrity")]

end ScanNpmT

namespace ScanPnpmT

open FvdepCore.Scan
open FvdepCore.Scan.Layout (maxIds maxEdges)

/-- A YAML text from its lines (each ended by a line break). -/
def doc (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- The project document's first line. -/
def v9 : String := "lockfileVersion: '9.0'"

/-- A canonical sha1 SRI (20 zero bytes), built from parts (stage `secrets`). -/
def sha1 : String := "sha" ++ "1-" ++ String.ofList (List.replicate 27 'A') ++ "="

/-- The sha1 SRI's tokens. -/
def toks : List (String × String) := (Sri.parse sha1).getD []

/-- Package `n`'s tarball resolution line. -/
def tar (n : String) : String := "    resolution: {tarball: https://example.org/" ++ n ++ ".tgz}"

/-- An occurrence of class `c` (no integrity recorded: no SRI token, comparable). -/
def occ (n v : String) (direct : Bool) (c : Class := .registry) (f : Facts := .sri true []) :
    Occurrence :=
  .resolved .npm n (some v) c { artifact := f } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match FvdepCore.Scan.Pnpm.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match FvdepCore.Scan.Pnpm.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

/-- One importer depending on `a@1.0.0` (integrity `sha1`), `settings` lines after the version. -/
def base (settings : List String := []) : String :=
  doc
    ([v9] ++ settings ++
      ["importers:", "  .:", "    dependencies:", "      a: {specifier: ^1.0.0, version: 1.0.0}",
        "packages:", "  a@1.0.0:", "    resolution: {integrity: " ++ sha1 ++ "}", "snapshots:",
        "  a@1.0.0: {}"])

/-- A boot document: one config dependency `cfg@1.0.0`. -/
def boot : List String :=
  [v9, "importers:", "  .:", "    configDependencies:",
    "      cfg: {specifier: 1.0.0, version: 1.0.0}", "packages:", "  cfg@1.0.0:", tar "cfg",
    "snapshots:", "  cfg@1.0.0: {}"]

/-- B3: one document's counts after `n0` identities + `e0` references, or its refusal. -/
def counts (s : String) (isBoot : Bool) (n0 e0 : Nat) : Except String (Nat × Nat) :=
  match Yaml.read s.toUTF8 with
  | .ok [d] => (Pnpm.docOf isBoot n0 e0 d).map fun r => (r.1, r.2.1)
  | _ => .error "not one document"

def countsAre (s : String) (isBoot : Bool) (n0 e0 n e : Nat) : Bool :=
  match counts s isBoot n0 e0 with
  | .ok r => r == (n, e)
  | .error _ => false

def countsRefuse (s : String) (isBoot : Bool) (n0 e0 : Nat) (cause : String) : Bool :=
  match counts s isBoot n0 e0 with
  | .error c => c == cause
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("scan pnpm: lockfileVersion first, the string 9.0 alone (N1, A6)", fun _ =>
      refuses (doc ["importers: {}", "packages: {}", "snapshots: {}"])
          "/lockfileVersion: missing" &&
        refuses (doc ["lockfileVersion: 9.0", "importers: {}"]) "unsupported lockfileVersion 9.0" &&
          refuses (doc ["lockfileVersion: '6.0'", "x: 1"]) "unsupported lockfileVersion 6.0" &&
            refuses (doc ["x: 1", v9]) "/x: an unknown member"),
    ("scan pnpm: a boot document validated + reported nowhere (N1)", fun _ =>
      accepts
          (doc
            (["---"] ++ boot ++
              ["---", v9, "importers:", "  .: {}", "packages: {}", "snapshots: {}"]))
          [] &&
        refuses (doc ["---", v9, "importers:", "  x: {}", "---", v9, "importers:", "  .: {}"])
          "boot document: /importers: the boot document holds importer . alone" &&
          refuses (doc ["---", v9, "---", v9, "importers:", "  .: {}"])
            "boot document: /importers: missing"),
    ("scan pnpm: an importer's target direct, a peer group's dependency indirect (N5, L5)",
      fun _ =>
      accepts
        (doc
          [v9, "importers:", "  .:", "    dependencies:",
            "      a: {specifier: ^1.0.0, version: 1.0.0(b@2.0.0)}", "packages:", "  a@1.0.0:",
            tar "a", "  b@2.0.0:", tar "b", "snapshots:", "  a@1.0.0(b@2.0.0):",
            "    dependencies:", "      b: 2.0.0", "  b@2.0.0: {}"])
        [occ "a" "1.0.0" true, occ "b" "2.0.0" false]),
    ("scan pnpm: link references accepted, none a row; every importer a root (N6, L3)",
      fun _ =>
      accepts
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      w: {specifier: workspace:*, version: link:packages/w}",
              "      t: {specifier: link:../t, version: link:../t}", "  packages/w:",
              "    dependencies:", "      c: {specifier: ^3.0.0, version: 3.0.0}", "packages:",
              "  c@3.0.0:", tar "c", "snapshots:", "  c@3.0.0: {}"])
          [occ "c" "3.0.0" true] &&
        accepts
            (doc
              [v9, "importers:", "  packages/a:", "    dependencies:",
                "      b: {specifier: workspace:*, version: link:../b}", "  packages/b:",
                "    dependencies:", "      c: {specifier: ^3.0.0, version: 3.0.0}", "packages:",
                "  c@3.0.0:", tar "c", "snapshots:", "  c@3.0.0: {}"])
            [occ "c" "3.0.0" true] &&
          accepts
            (doc
              [v9, "importers:", "  .:", "    dependencies:",
                "      abs: {specifier: link:/abs, version: link:/abs}", "packages: {}",
                "snapshots: {}"])
            []),
    ("scan pnpm: classes by resolution + key version, a local tree no row (N4, L2)", fun _ =>
      accepts
        (doc
          [v9, "importers:", "  .:", "    dependencies:",
            "      d: {specifier: file:d, version: file:d}",
            "      g: {specifier: github:o/g, version: git+https://github.com/o/g.git#abc}",
            "      node: {specifier: runtime:20.0.0, version: runtime:20.0.0}",
            "      f: {specifier: file:f.tgz, version: file:f.tgz}",
            "      u: {specifier: https://example.org/u.tgz, version: https://example.org/u.tgz}",
            "      h: {specifier: github:o/h, version: https://codeload.github.com/o/h/tar.gz/abc}",
            "      r: {specifier: 1.0.0, version: 1.0.0}",
            "      z: {specifier: 2.0.0, version: 2.0.0}",
            "packages:", "  d@file:d:", "    resolution: {type: directory, directory: d}",
            "    version: 0.0.0", "  g@git+https://github.com/o/g.git#abc:",
            "    resolution: {type: git, repo: https://github.com/o/g.git, commit: abc}",
            "    version: 1.0.0", "  node@runtime:20.0.0:",
            "    resolution: {type: variations, variants: []}", "    version: 20.0.0",
            "  f@file:f.tgz:", "    resolution: {tarball: file:f.tgz}", "    version: 1.0.0",
            "  u@https://example.org/u.tgz:", tar "u", "    version: 1.0.0",
            "  h@https://codeload.github.com/o/h/tar.gz/abc:",
            "    resolution: {tarball: https://codeload.github.com/o/h/tar.gz/abc," ++
              " gitHosted: true}",
            "    version: 1.0.0", "  r@1.0.0:",
            "    resolution: {tarball: https://example.org/r.tgz, revision: 2}", "  z@2.0.0:",
            "    resolution: {tarball: https://example.org/z.tgz, revision: 0}", "snapshots:",
            "  d@file:d: {}", "  g@git+https://github.com/o/g.git#abc: {}",
            "  node@runtime:20.0.0: {}", "  f@file:f.tgz: {}", "  u@https://example.org/u.tgz: {}",
            "  h@https://codeload.github.com/o/h/tar.gz/abc: {}", "  r@1.0.0: {}", "  z@2.0.0: {}"])
        [occ "g" "1.0.0" true .git, occ "node" "20.0.0" true .runtime, occ "f" "1.0.0" true .file,
          occ "u" "1.0.0" true .url, occ "h" "1.0.0" true .git, occ "r" "1.0.0" true .patched,
          occ "z" "2.0.0" true]),
    ("scan pnpm: a patch group = patched over an archive, a local tree stays a root (N5, L2, L3)",
      fun _ =>
      accepts
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      p: {specifier: 1.0.0, version: 1.0.0(patch_hash=abc)}",
              "      q: {specifier: file:q, version: file:q(patch_hash=def)}", "packages:",
              "  p@1.0.0:", tar "p", "  q@file:q:",
              "    resolution: {type: directory, directory: q}",
              "    version: 0.0.0", "snapshots:", "  p@1.0.0(patch_hash=abc): {}",
              "  q@file:q(patch_hash=def):", "    dependencies:", "      p: 1.0.0(patch_hash=abc)"])
          [occ "p" "1.0.0" true .patched] &&
        accepts
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      q: {specifier: file:q, version: file:q(patch_hash=def)}", "packages:",
              "  p@1.0.0:", tar "p", "  q@file:q:",
              "    resolution: {type: directory, directory: q}",
              "    version: 0.0.0", "snapshots:", "  p@1.0.0: {}", "  q@file:q(patch_hash=def):",
              "    dependencies:", "      p: 1.0.0"])
          [occ "p" "1.0.0" true]),
    ("scan pnpm: an integrity's tokens, an integrityTarget makes none comparable (K4)", fun _ =>
      accepts (base) [occ "a" "1.0.0" true .registry (.sri true toks)] &&
        accepts (base ["settings:", "  integrityTarget: tarball"])
            [occ "a" "1.0.0" true .registry (.sri false toks)] &&
          refuses
            (doc [v9, "packages:", "  a@1.0.0:", "    resolution: {integrity: md5-AAAA}"])
            "/packages/a@1.0.0/resolution/integrity: not an SRI integrity"),
    ("scan pnpm: references name snapshots, packages + snapshots pair up (N5, N6)", fun _ =>
      refuses
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      x: {specifier: '1', version: 1.0.0}", "packages: {}", "snapshots: {}"])
          "dangling reference 1.0.0 at /importers/./dependencies/x" &&
        refuses (doc [v9, "importers: {}", "packages: {}", "snapshots:", "  z@1.0.0: {}"])
            "/snapshots/z@1.0.0: no packages entry z@1.0.0" &&
          refuses (doc [v9, "importers: {}", "packages:", "  y@1.0.0:", tar "y", "snapshots: {}"])
              "/packages/y@1.0.0: no snapshot" &&
            refuses
              (doc
                [v9, "importers: {}", "packages:", "  a@1.0.0:", tar "a", "snapshots:",
                  "  a@1.0.0b@2.0.0): {}"])
              "/snapshots/a@1.0.0b@2.0.0): unbalanced groups"),
    ("scan pnpm: keys, names, versions, resolutions + importer ids (N2–N4)", fun _ =>
      refuses (doc [v9, "packages:", "  '@s@1.0.0':", tar "s"])
          "/packages/@s@1.0.0: a key outside the form <name>@<version>" &&
        refuses (doc [v9, "packages:", "  a@1.0.0:", tar "a", "    name: b"])
            "/packages/a@1.0.0/name: differs from the key" &&
          refuses (doc [v9, "packages:", "  u@https://example.org/u.tgz:", tar "u"])
              "/packages/u@https://example.org/u.tgz/version: missing" &&
            refuses (doc [v9, "packages:", "  a@npm:1.0.0:", tar "a", "    version: 1.0.0"])
                "/packages/a@npm:1.0.0/resolution: a package from a named registry" &&
              refuses
                  (doc
                    [v9, "packages:", "  a@1.0.0:", "    resolution: {type: crate, id: a}"])
                  "/packages/a@1.0.0/resolution: unsupported resolution type crate" &&
                refuses (doc [v9, "importers:", "  packages/./w: {}"])
                  "/importers/packages/./w: an importer id outside the form"),
    ("scan pnpm: B3 counts each document's snapshots + references, at the caps (B3)", fun _ =>
      countsAre (base) false 0 0 1 1 && countsAre (doc boot) true 0 0 1 1 &&
        countsAre (base) false (maxIds - 1) (maxEdges - 1) maxIds maxEdges &&
          countsRefuse (base) false maxIds 0 "more than 262144 identities" &&
            countsRefuse (base) false 0 maxEdges "more than 1048576 edges")]

end ScanPnpmT

namespace ScanCmdT

open FvdepCore

/-- E1's places of a run that passes them: the directory `/w`, the cache `/c`. -/
def place0 : Workflow.Place := ⟨"/w", "/c"⟩

/-- The store E2 reads. -/
def store0 : Workflow.StoreId := ⟨"/src", "k", "/c/library/v2/k"⟩

/-- `fvdep scan` over scripted answers: E1's `place`, no project (the head = ListT's snapshot),
the store, the lifecycle record `record`, each lock file's answer from `files` (absent unless
listed). -/
def scanRun (a : Workflow.Scan.Args) (place : Except Workflow.PlaceFault Workflow.Place)
    (files : List (String × Project.FileObs)) (record : Project.FileObs := .absent) :
    List String × Option UInt32 :=
  match ListT.snapWith ListT.ops with
  | none => ([], none)
  | some s =>
    StatusT.trace
      (fun
        | .workflow (.place _) => .workflow (.place place)
        | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
        | .snapshot none _ => .snapshot (.ok s)
        | .snapshot (some _) _ => .snapshot (.error (.never "pinned"))
        | .workflow .store => .workflow (.store (.ok store0))
        | .file _ "lifecycle.json" _ => .file record
        | .file _ n _ => .file ((files.lookup n).getD .absent)
        | _ => .done)
      40 (Workflow.Scan.plan {} a)

/-- A3's reads in their order, after E2's record read. -/
def reads : List String :=
  ["read:lifecycle.json", "read:pnpm-lock.yaml", "read:package-lock.json", "read:Cargo.lock",
    "read:uv.lock", "read:lake-manifest.json"]

def statusLine : String := s!"err:Status as of library commit {CheckT.pin} (never fetched)\n"

def noLock (shown : String) : String :=
  s!"err:No lock file in {shown}: scan reads pnpm-lock.yaml, package-lock.json, Cargo.lock, " ++
    "uv.lock or lake-manifest.json.\n"

/-- An npm lock: the root depends on `a` (installed, version 1, no `resolved` = registry). -/
def npmLock : ByteArray :=
  ("{\"lockfileVersion\":3,\"packages\":{\"\":{\"dependencies\":{\"a\":\"1\"}}," ++
      "\"node_modules/a\":{\"version\":\"1\"}}}").toUTF8

/-- O2's result of `npmLock` (no profile: `a` not covered). -/
def npmResult : String :=
  "\"result\":{\"dependencies\":[{\"assumes\":[],\"coverage\":\"not_covered\"," ++
    "\"ecosystem\":\"npm\",\"lockfile\":\"package-lock.json\",\"operations\":null," ++
    "\"package\":\"a\",\"range\":null,\"resolved\":\"1\",\"scope\":\"direct\"," ++
    "\"suggestions\":[]}]}"

/-- A resolved registry row of `npm:p@v` with the verdict `w`. -/
def row (p v : String) (cls : Scan.Class) (w : Scan.Verdict) (direct := true) : Scan.Row :=
  ⟨.npm, p, .resolved (some v) cls, direct, w, "package-lock.json"⟩

def cases : List (String × (Unit → Bool)) :=
  [("scan: O1's text of each verdict form", fun _ =>
      Workflow.Scan.lineOf (row "a" "1" .registry ⟨.covered, some (2, 3), [], []⟩) ==
          "npm:a@1  direct  covered 2/3 operations" &&
        Workflow.Scan.lineOf
            (row "a" "1" .registry ⟨.conditional, some (1, 3), ["artifact x", "runtime y"], []⟩
              (direct := false)) ==
          "npm:a@1  indirect  conditional 1/3 operations  assumes: artifact x; runtime y" &&
        Workflow.Scan.lineOf (row "a" "1" .registry ⟨.preview, none, ["runtime y"], []⟩) ==
          "npm:a@1  direct  preview  assumes: runtime y" &&
        Workflow.Scan.lineOf (row "a" "1" .registry ⟨.preview, none, [], []⟩) ==
          "npm:a@1  direct  preview" &&
        Workflow.Scan.lineOf
            (row "a" "1" .registry ⟨.notCovered, none, [], ["npm:a@2", "npm:a@3"]⟩) ==
          "npm:a@1  direct  not covered  suggestion: npm:a@2" &&
        Workflow.Scan.lineOf (row "a" "1" .registry ⟨.notCovered, none, [], []⟩) ==
          "npm:a@1  direct  not covered" &&
        Workflow.Scan.lineOf (row "a" "1" .git ⟨.notCovered, none, [], []⟩) ==
          "npm:a@1  direct  not covered (git)" &&
        Workflow.Scan.lineOf
            ⟨.crates, "c", .resolved none .registry, true, ⟨.notCovered, none, [], []⟩,
              "Cargo.lock"⟩ ==
          "crates:c  direct  not covered (no locked version)" &&
        Workflow.Scan.lineOf
            ⟨.npm, "m", .unresolved "^1", true, ⟨.unresolved, none, [], []⟩, "package-lock.json"⟩ ==
          "npm:m ^1  unresolved"),
    ("scan: no lock file = no_lockfile naming the resolved directory, after E2's record read, " ++
        "exit 2 (A3, O4)",
      fun _ => scanRun {} (.ok place0) [] == (reads ++ [noLock "/w"], some 2)),
    ("scan: no lock file names the operand as written (O4)", fun _ =>
      scanRun { dir := some "d" } (.ok place0) [] == (reads ++ [noLock "d"], some 2)),
    ("scan: E1 (a) = io naming the operand as written, before any fetch (E1)", fun _ =>
      scanRun { dir := some "x" } (.error .absent) [] ==
          (["err:Could not read the directory x: it does not exist.\n"], some 2) &&
        scanRun {} (.error .notDirectory) [] ==
          (["err:Could not read the directory .: it is not a directory.\n"], some 2) &&
        scanRun {} (.error .denied) [] ==
          (["err:Could not read the directory .: permission denied.\n"], some 2) &&
        scanRun {} (.error (.fault "boom")) [] ==
          (["err:Could not read the directory .: boom.\n"], some 2) &&
        scanRun {} (.error (.noCache "no cache directory")) [] ==
          (["err:infra io: no cache directory\n"], some 2)),
    ("scan: E1 (b) — the cache at or below <dir>/<name> (the first of A3's names) = io (E1)",
      fun _ =>
      scanRun {} (.ok ⟨"/w", "/w/uv.lock/c"⟩) [] ==
          (["err:The fvdep cache /w/uv.lock/c lies at or below /w/uv.lock.\n"], some 2) &&
        scanRun {} (.ok ⟨"/w", "/w/Cargo.lock"⟩) [] ==
          (["err:The fvdep cache /w/Cargo.lock lies at or below /w/Cargo.lock.\n"], some 2) &&
        scanRun {} (.ok ⟨"/", "/pnpm-lock.yaml"⟩) [] ==
          (["err:The fvdep cache /pnpm-lock.yaml lies at or below /pnpm-lock.yaml.\n"], some 2)),
    ("scan: E1 (c) — the directory at or below the cache = io; a cache beside the lock files " ++
        "inside the directory passes (E1)",
      fun _ =>
      scanRun {} (.ok ⟨"/c/d", "/c"⟩) [] ==
          (["err:/c/d lies inside the fvdep cache /c.\n"], some 2) &&
        scanRun {} (.ok ⟨"/c", "/c"⟩) [] ==
          (["err:/c lies inside the fvdep cache /c.\n"], some 2) &&
        scanRun {} (.ok ⟨"/w", "/w/store"⟩) [] == (reads ++ [noLock "/w"], some 2) &&
        scanRun {} (.ok ⟨"/w", "/w/uv.lockx"⟩) [] == (reads ++ [noLock "/w"], some 2)),
    ("scan: an npm lock = the status line on stderr, its row on stdout, exit 0 (A3, O1, O3)",
      fun _ =>
      scanRun {} (.ok place0) [("package-lock.json", .bytes npmLock)] ==
        (reads ++ [statusLine, "out:npm:a@1  direct  not covered\n"], some 0)),
    ("scan: a reader's refusal = lockfile naming the label (the operand as written); later " ++
        "files unread (A3, O4)",
      fun _ =>
      match scanRun { dir := some "d" } (.ok place0) [("pnpm-lock.yaml", .bytes "x".toUTF8)] with
      | ([r0, r1, e], some 2) =>
        r0 == "read:lifecycle.json" && r1 == "read:pnpm-lock.yaml" &&
          e.startsWith "err:d/pnpm-lock.yaml is outside the supported format: "
      | _ => false),
    ("scan: a link, special file, past B1 or fault = io naming the label (A3, B1, O4)", fun _ =>
      scanRun {} (.ok place0) [("package-lock.json", .nonregular .link)] ==
          (reads.take 3 ++
              ["err:Could not read package-lock.json: it is a link (never followed).\n"],
            some 2) &&
        scanRun {} (.ok place0) [("Cargo.lock", .nonregular .directory)] ==
          (reads.take 4 ++ ["err:Could not read Cargo.lock: it is not a regular file.\n"],
            some 2) &&
        scanRun {} (.ok place0) [("uv.lock", .tooLarge)] ==
          (reads.take 5 ++ ["err:Could not read uv.lock: it is larger than 16 MiB.\n"], some 2) &&
        scanRun {} (.ok place0) [("lake-manifest.json", .fault "EIO")] ==
          (reads ++ ["err:Could not read lake-manifest.json: EIO.\n"], some 2)),
    ("scan: a damaged record = io before any lock read (E2)", fun _ =>
      match scanRun {} (.ok place0) [("package-lock.json", .bytes npmLock)] (.bytes "x".toUTF8) with
      | ([r0, e], some 2) =>
        r0 == "read:lifecycle.json" && e.startsWith "err:infra io: the library store of " &&
          (e.splitOn "is damaged").length == 2
      | _ => false),
    ("scan: --json stop = its line, then an envelope with no rows + a null status (O2)", fun _ =>
      match scanRun { json := true } (.error .absent) [] with
      | ([e, w], some 2) =>
        e == "err:Could not read the directory .: it does not exist.\n" &&
          (w.splitOn "\"result\":{\"dependencies\":[]}").length == 2 &&
          (w.splitOn "\"status\":{\"commit\":null,\"fetch_error\":null,\"fetched\":null}").length ==
            2 &&
          (w.splitOn "\"code\":\"io\"").length == 2
      | _ => false),
    ("scan: --json report = the status line, then the envelope: the rows + the served head (O2)",
      fun _ =>
      match scanRun { json := true } (.ok place0) [("package-lock.json", .bytes npmLock)] with
      | (ws, some 0) =>
        ws.take 7 == reads ++ [statusLine] &&
          match ws.drop 7 with
          | [w] =>
            (w.splitOn npmResult).length == 2 &&
              (w.splitOn ("\"commit\":\"" ++ CheckT.pin ++ "\"")).length == 2
          | _ => false
      | _ => false),
    ("scan: B4 — a string past 64 KiB = report_too_large before any row is written (B4)",
      fun _ =>
      match Ids.Commit.parse CheckT.pin with
      | none => false
      | some c =>
        let idx : Index.IndexFile := ⟨Index.Command.toolchain, [], [], [], none⟩
        let big := String.ofList (List.replicate 65537 'a')
        let files := [("x", [Scan.Occurrence.resolved .npm big (some "1") .registry {} true])]
        StatusT.trace (fun _ => .done) 10 (Workflow.Scan.report false (.pinned c) [] idx files) ==
          (["err:The scan report would hold a string over 64 KiB.\n"], some 2))]

end ScanCmdT

/-! ## U13 C1 + S1 + Q2–Q4 + A2: `fvdep-grow`'s command line, root, queue + commit step -/

namespace GrowCliT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Cli

def cases : List (String × (Unit → Bool)) :=
  [("grow cli: C1 — each command's exact form parses to its command",
      fun _ =>
      parse ["queue", "add", "npm:a"] == some (.queueAdd "npm:a") &&
        parse ["queue", "remove", "npm:@s/n@1.2#v"] == some (.queueRemove "npm:@s/n@1.2#v") &&
        parse ["queue", "list"] == some .queueList && parse ["rank"] == some (.rank none) &&
        parse ["rank", "--candidates", "c.txt"] == some (.rank (some "c.txt")) &&
        parse ["next"] == some .next && parse ["start"] == some .start &&
        parse ["input", "3", "https://example.org/x"] == some (.input 3 "https://example.org/x") &&
        parse ["admit", "2147483648"] == some (.admit 2147483648) &&
        parse ["finish", "1", "--decline", "out of scope"] ==
          some (.finish 1 .decline "out of scope") &&
        parse ["finish", "1", "--abandon", "more time"] == some (.finish 1 .abandon "more time") &&
        parse ["attach", "7"] == some (.attach 7) && parse ["status"] == some .status),
    ("grow cli: C1 — anything else is no command (tester-16's malformed lines + targets)",
      fun _ =>
      [[], ["not-a-command"], ["status", "--json"],
            ["finish", "1", "--abandon", "x", "--decline", "y"], ["queue", "list", "extra"],
            ["rank", "--candidates"], ["rank", "--candidates", "a", "--candidates", "b"],
            ["rank", "--candidates", ""], ["rank", "--candidates", "-x"],
            ["rank", "--candidates", "--help"], ["admit", "0"], ["attach", "01"],
            ["input", "+1", "https://example.invalid/x"], ["input", "1", "http://x/y"],
            ["admit", "2147483649"], ["finish", "1", "--decline", ""],
            ["finish", "1", "--decline", String.ofList (List.replicate 513 'é')],
            ["finish", "1", "--decline", "test" ++ String.singleton (Char.ofNat 0x85)],
            ["queue", "add", "crates:a@1"], ["queue", "add", "npm:@s"], ["queue", "add", "npm:a b"],
            ["queue", "add", "npm:a@"], ["queue", "add", "npm:a#v@1"], ["--version", "x"],
            ["help", "queue"]].all
        fun a => parse a == none),
    ("grow cli: C1 — <n> = a canonical decimal from 1 to 2^31",
      fun _ =>
      attemptArg "1" == some 1 && attemptArg "2147483648" == some 2147483648 &&
        ["0", "01", "+1", "-1", "", "2147483649", "1 ", "1e3", "٣"].all (attemptArg · == none)),
    ("grow cli: C1 — --version names fvdep's version; the help on stdout, exit 0",
      fun _ =>
      fixed ["--version"] == ⟨[s!"fvdep-grow {Fvdep.version}"], [], 0⟩ &&
        fixed ["--help"] == ⟨help, [], 0⟩ && fixed ["help"] == ⟨help, [], 0⟩ &&
        ["queue", "rank", "next", "start", "input", "admit", "finish", "attach", "status"].all
          fun c =>
          match fixed [c, "--help"] with
          | ⟨out, [], 0⟩ => !out.isEmpty && out.head?.any (·.startsWith "Usage: fvdep-grow")
          | _ => false),
    ("grow cli: C1 — a usage refusal = one stderr line, stdout empty, exit 2; a queue line's " ++
        "names npm",
      fun _ =>
      [[], ["bogus"], ["queue", "add", "crates:a@1"], ["admit", "0"], ["bogus", "--help"],
            ["help", "--help"]].all
          (fun a =>
            match fixed a with
            | ⟨[], [l], 2⟩ => l.startsWith "Usage: " && !l.contains '\n'
            | _ => false) &&
        ((fixed ["queue", "add", "crates:a@1"]).err.head?.any fun l =>
          (l.splitOn "npm:").length > 1))]

end GrowCliT

namespace GrowQueueT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Queue

/-- A run's effects + its value, each effect answered by `answer` (fuel-bounded). -/
def trace {α : Type} (answer : FvdepCore.Eff → FvdepCore.Response) :
    Nat → Plan α → List FvdepCore.Eff × Option α
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let (es, r) := trace answer n (k (answer e))
    (e :: es, r)

/-- An effect's kind (the trace's shape). -/
def name : FvdepCore.Eff → String
  | .grow .setting => "setting"
  | .grow (.examine _) => "examine"
  | .grow (.mkroot _) => "mkroot"
  | .grow .now => "now"
  | .grow (.lock p) => "lock " ++ p
  | .grow (.unlock p) => "unlock " ++ p
  | .grow (.putState _ _) => "put"
  | .file d n _ => "file " ++ d ++ "/" ++ n
  | .out s => "out " ++ s
  | .err s => "err " ++ s
  | _ => "other"

/-- The answers: the root's setting, its kind, the lock, the state read, the clock, the writes. -/
structure Ans where
  setting : Option String := some "/g"
  kind : RootKind := .dir
  made : Except String Unit := .ok ()
  lock : LockObs := .held
  read : FvdepCore.Project.FileObs := .absent
  now : Nat := 100
  put : Except String Unit := .ok ()

def answer (a : Ans) : FvdepCore.Eff → FvdepCore.Response
  | .grow .setting => .grow (.setting a.setting)
  | .grow (.examine _) => .grow (.examine a.kind)
  | .grow (.mkroot _) => .grow (.written a.made)
  | .grow .now => .grow (.now a.now)
  | .grow (.lock _) => .grow (.lock a.lock)
  | .grow (.putState _ _) => .grow (.written a.put)
  | .grow (.unlock _) => .grow (.written (.ok ()))
  | .file _ _ _ => .file a.read
  | _ => .done

def run (a : Ans) (p : Plan UInt32) : List String × Option UInt32 :=
  let (es, r) := trace (answer a) 64 p
  (es.map name, r)

/-- The bytes of a valid state (canonical J + LF). -/
def bytesOf (st : State) : ByteArray :=
  match encodeState st with
  | .ok b => b
  | .error _ => .empty

def st1 : State := { State.empty with queue := [⟨50, 1, "npm:a"⟩], qnext := 2 }

/-- The replaced bytes of a run. -/
def putOf (a : Ans) (p : Plan UInt32) : Option ByteArray :=
  (trace (answer a) 64 p).1.findSome? fun
    | .grow (.putState _ b) => some b
    | _ => none

def lk : String := "/g/.fvdep-grow.lock"

def cases : List (String × (Unit → Bool)) :=
  [("grow queue: F2 — a failed replace = `io: the growth state <path> could not be written: " ++
        "<why>`, exit 2, stdout empty, the lock released",
      fun _ =>
      run { put := .error "disk full" } (addPlan "npm:a") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "put", "unlock " ++ lk,
            "err io: the growth state /g/state.json could not be written: disk full\n"], some 2)),
    ("grow queue: Q2 — an absent root is created, locked, read absent, the clock read, the " ++
        "entry written, unlocked, then the line",
      fun _ =>
      run { kind := .absent } (addPlan "npm:a") ==
          (["setting", "examine", "mkroot", "lock " ++ lk, "file /g/state.json", "now", "put",
              "unlock " ++ lk, "out Queued npm:a\n"], some 0) &&
        (putOf { kind := .absent } (addPlan "npm:a")).map (·.data) ==
          some (bytesOf { State.empty with queue := [⟨100, 1, "npm:a"⟩], qnext := 2 }).data),
    ("grow queue: Q2 — an equal target = Already queued, nothing written, the lock released",
      fun _ =>
      run { read := .bytes (bytesOf st1) } (addPlan "npm:a") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
            "out Already queued npm:a\n"], some 0)),
    ("grow queue: S3 — the lock held elsewhere = busy naming it, no read; a lock fault = io",
      fun _ =>
      run { lock := .busy } (addPlan "npm:a") ==
          (["setting", "examine", "lock " ++ lk, "err busy: " ++ lk ++ "\n"], some 2) &&
        (run { lock := .fault "EACCES" } (addPlan "npm:a")).2 == some 2),
    ("grow queue: Q3 — removed / not queued (exit 2, nothing written)",
      fun _ =>
      run { read := .bytes (bytesOf st1) } (removePlan "npm:a") ==
          (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "put",
              "unlock " ++ lk, "out Removed npm:a\n"], some 0) &&
        run { read := .bytes (bytesOf st1) } (removePlan "npm:b") ==
          (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
              "err npm:b is not queued\n"], some 2)),
    ("grow queue: B6 — a reading before the state's latest time refuses, nothing written",
      fun _ =>
      run { read := .bytes (bytesOf st1), now := 49 } (addPlan "npm:b") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
            "err io: the clock reads 49, before the state's latest time 50\n"], some 2)),
    ("grow queue: S4 — a damaged state = io naming it, the lock released, nothing written",
      fun _ =>
      run { read := .bytes "{bad".toUTF8 } (addPlan "npm:b") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "unlock " ++ lk,
            "err io: the growth state /g/state.json is damaged: state.json is outside schema 1: " ++
              "malformed\n"], some 2)),
    ("grow queue: Q4 — list reads without a lock or a clock; an absent root = no output, " ++
        "nothing created",
      fun _ =>
      run { read := .bytes (bytesOf st1) } listPlan ==
          (["setting", "examine", "file /g/state.json",
              "out npm:a  queued 1970-01-01T00:00:50Z\n"], some 0) &&
        run { kind := .absent } listPlan == (["setting", "examine"], some 0)),
    ("grow queue: Q4 + S4 — list over a damaged state = io naming it, exit 2, stdout empty",
      fun _ =>
      match run { read := .bytes "{".toUTF8 } listPlan with
      | (["setting", "examine", "file /g/state.json", e], some 2) =>
        e.startsWith "err io: the growth state /g/state.json is damaged: "
      | _ => false),
    ("grow queue: Q4 — the lines follow the queue's order (ids ascending), not the targets'",
      fun _ =>
      run
          { read :=
              .bytes
                (bytesOf
                  { State.empty with
                    queue := [⟨60, 1, "npm:b"⟩, ⟨50, 2, "npm:a"⟩]
                    qnext := 3 }) }
          listPlan ==
        (["setting", "examine", "file /g/state.json",
            "out npm:b  queued 1970-01-01T00:01:00Z\nnpm:a  queued 1970-01-01T00:00:50Z\n"],
          some 0)),
    ("grow cli: C1 — plan runs each parsed command's own plan",
      fun _ =>
      let a : Ans := { read := .bytes (bytesOf st1) }
      run a (Grow.Cli.plan ["queue", "remove", "npm:a"]) == run a (removePlan "npm:a") &&
          run a (Grow.Cli.plan ["queue", "add", "npm:b"]) == run a (addPlan "npm:b") &&
          run a (Grow.Cli.plan ["queue", "list"]) == run a listPlan &&
        run a (Grow.Cli.plan ["status"]) == run a (Overview.plan Grow.Cli.sha) &&
        run a (Grow.Cli.plan ["start"]) == run a (Start.plan Grow.Cli.sha Grow.Cli.sha512) &&
        run a (Grow.Cli.plan ["input", "1", "https://example.org/x"]) ==
          run a (Download.plan Grow.Cli.sha 1 "https://example.org/x") &&
        run a (Grow.Cli.plan ["admit", "1"]) ==
          run a (Judging.plan Grow.Cli.sha Grow.Cli.sha512 1)),
    ("grow queue: Q2 — the queue ids exhausted (qnext = 2^31) = `queue ids are exhausted`, " ++
        "exit 2, nothing written, the lock released",
      fun _ =>
      run { read := .bytes (bytesOf { State.empty with qnext := 2147483648 }) } (addPlan "npm:a") ==
        (["setting", "examine", "lock " ++ lk, "file /g/state.json", "now", "unlock " ++ lk,
            "err queue ids are exhausted\n"], some 2)),
    ("grow queue: S1 — a root outside its form = usage before any examination; a link or a " ++
        "file = io; a missing parent = io",
      fun _ =>
      ["", "rel", "/a/./b", "/a/../b", "/a//b", "/a/", "/"].all
          (fun r =>
            run { setting := some r } listPlan ==
              (["setting", "err " ++ rootUsage ++ "\n"], some 2)) &&
        run { kind := .other } (addPlan "npm:a") ==
          (["setting", "examine", "err io: /g is not a directory\n"], some 2) &&
        (run { kind := .absent, made := .error "ENOENT" } (addPlan "npm:a")).2 == some 2),
    ("grow root: S1 — rootOk: absolute, plain components, at most 1,024 bytes",
      fun _ =>
      ["/a", "/a/b", "/.x/y..", "/srv/data/fvdep/growth",
            "/" ++ String.ofList (List.replicate 1023 'p')].all rootOk &&
        !(["", "a", "/", "//", "/a//b", "/a/", "/./a", "/a/..",
              "/" ++ String.ofList (List.replicate 1024 'p')].any
            rootOk)),
    ("grow commit: S7 — the cap, then 1 MiB of headroom while an attempt stays open",
      fun _ =>
      match Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
      | none => false
      | some c =>
        let a : Attempt := ⟨c, none, [], [], 600, 1, some 1, none, 10, .queue, 0, [], "npm:a@1.0.0"⟩
        let open1 : State := { State.empty with attempts := [a], next := 2 }
        capacityStop State.empty 16777216 == none &&
          capacityStop State.empty 16777217 == some overCapText &&
          capacityStop open1 15728640 == none &&
          capacityStop open1 15728641 == some (headroomText 1)),
    ("grow commit: B6 — clockStop: before the latest time, past 9999-12-31T23:59:59Z",
      fun _ =>
      clockStop st1 50 == none && clockStop st1 49 == some (beforeText 49 50) &&
        clockStop State.empty 253402300799 == none &&
        clockStop State.empty 253402300800 == some (pastText 253402300800))]

end GrowQueueT

namespace GrowRankT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Rank

/-- One URL's scripted answer: curl's exit (`none` = a signal), the backstop, the written status,
stderr, the body (`none` = curl wrote none) + whether its read passes the cap. -/
structure Rt where
  exit : Option Nat := some 0
  killed : Bool := false
  status : String := "200"
  err : String := ""
  body : Option ByteArray := some .empty
  over : Bool := false

/-- A rank run's scripted world. -/
structure Net where
  config : FvdepCore.Project.FileObs := .absent
  cand : FvdepCore.Project.FileObs := .absent
  state : FvdepCore.Project.FileObs := .absent
  frees : List (Except String Nat) := [.ok 4294967296]
  staged : Except String String := .ok "7-0"
  monos : List Nat := [0]
  routes : List (String × Rt) := []
  pub : PubObs := .created
  put : Except String Unit := .ok ()
  now : Nat := 1800000000

/-- The moving parts of a run: the last request's URL, the clocks + free figures left. -/
structure Sc where
  url : String := ""
  monos : List Nat
  frees : List (Except String Nat)

/-- A list's next answer (the last repeating). -/
def pop {β : Type} (d : β) : List β → β × List β
  | [x] => (x, [x])
  | x :: xs => (x, xs)
  | [] => (d, [])

def answer (n : Net) (s : Sc) : FvdepCore.Eff → FvdepCore.Response × Sc
  | .grow .setting => (.grow (.setting (some "/g")), s)
  | .grow (.examine _) => (.grow (.examine .dir), s)
  | .grow (.mkroot _) => (.grow (.written (.ok ())), s)
  | .grow .now => (.grow (.now n.now), s)
  | .grow (.lock _) => (.grow (.lock .held), s)
  | .grow (.unlock _) => (.grow (.written (.ok ())), s)
  | .grow (.putState _ _) => (.grow (.written n.put), s)
  | .grow (.free _) =>
    let (f, fs) := pop (.ok 0) s.frees
    (.grow (.free f), { s with frees := fs })
  | .grow (.stage _) => (.grow (.staged n.staged), s)
  | .grow (.unstage _) => (.grow (.written (.ok ())), s)
  | .grow (.sweep _) => (.grow (.written (.ok ())), s)
  | .grow .mono =>
    let (t, ts) := pop 0 s.monos
    (.grow (.mono t), { s with monos := ts })
  | .grow (.publish _ _ _) => (.grow (.published n.pub), s)
  | .grow (.http url _ _ _) =>
    match n.routes.lookup url with
    | some r =>
      (.grow (.http (.ran r.exit r.killed r.status.toUTF8 r.err.toUTF8)), { s with url })
    | none => (.grow (.http (.ran (some 97) false "000".toUTF8 "no route".toUTF8)), { s with url })
  | .file _ "config.toml" _ => (.file n.config, s)
  | .file _ "state.json" _ => (.file n.state, s)
  | .file _ "answer" _ =>
    match n.routes.lookup s.url with
    | some r =>
      (.file
          (if r.over then .tooLarge
          else
            match r.body with
            | some b => .bytes b
            | none => .absent),
        s)
    | none => (.file .absent, s)
  | .file _ _ _ => (.file n.cand, s)
  | _ => (.done, s)

def traceS {α : Type} (n : Net) : Nat → Sc → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, s, .step e c =>
    let (r, s') := answer n s e
    let (es, v) := traceS n k s' (c r)
    (e :: es, v)

def name : FvdepCore.Eff → String
  | .grow (.free p) => "free " ++ p
  | .grow (.stage _) => "stage"
  | .grow (.unstage d) => "unstage " ++ d
  | .grow (.http u c s d) => s!"http {u} {c} {s} {d}"
  | .grow .mono => "mono"
  | .grow (.publish d f _) => "publish " ++ d ++ "/" ++ f
  | .grow (.sweep _) => "sweep"
  | e => GrowQueueT.name e

def sha (b : ByteArray) : String := FvdepIO.Hash.sha256Hex b

def effects (n : Net) (file : Option String := none) : List FvdepCore.Eff × Option UInt32 :=
  traceS n 4000 { monos := n.monos, frees := n.frees } (Rank.plan sha file)

def run (n : Net) (file : Option String := none) : List String × Option UInt32 :=
  let (es, r) := effects n file
  (es.map name, r)

/-- The run's stderr lines + exit. -/
def errOf (n : Net) (file : Option String := none) : List String × Option UInt32 :=
  let (es, r) := run n file
  (es.filter (·.startsWith "err "), r)

/-- The run touched no request (`http`) and wrote no state, no snapshot. -/
def quiet (n : Net) (file : Option String := none) : Bool :=
  (run n file).1.all fun e => !e.startsWith "http" && !e.startsWith "publish" && e != "put"

/-- The run's published + replaced bytes. -/
def pubOf (n : Net) (file : Option String := none) : Option (String × String × ByteArray) :=
  (effects n file).1.findSome? fun
    | .grow (.publish d f b) => some (d, f, b)
    | _ => none

def putOf (n : Net) (file : Option String := none) : Option ByteArray :=
  (effects n file).1.findSome? fun
    | .grow (.putState _ b) => some b
    | _ => none

def W0 : String := "2026-07-07"

def W1 : String := "2026-07-13"

def window : String := "{\"downloads\":123,\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}"

def count (p : String) (d : Int) (stop : String := W1) : String :=
  "{\"downloads\":" ++ toString d ++ ",\"end\":\"" ++ stop ++ "\",\"package\":\"" ++ p ++
    "\",\"start\":\"2026-07-07\"}"

/-- A count request's URL for the transport names `names`. -/
def cu (names : String) : String := pointPrefix ++ W0 ++ ":" ++ W1 ++ "/" ++ names

def ok (body : String) : Rt := { body := some body.toUTF8 }

/-- A world whose page (`ranking_size` 200) is `page`, the window answered, + `counts`. -/
def world (page : String) (counts : List (String × Rt)) : Net :=
  { routes := [(pageUrl 200, ok page), (windowUrl, ok window)] ++ counts }

/-- A world from the candidate file `c`, the window answered, + `counts`. -/
def fileWorld (c : String) (counts : List (String × Rt)) : Net :=
  { cand := .bytes c.toUTF8
    routes := [(windowUrl, ok window)] ++ counts }

def lk : String := "/g/.fvdep-grow.lock"

def dir : String := "/g/stage/7-0"

def ans : String := "file /g/stage/7-0/answer"

def req (u : String) (cap : Nat := 1048576) : String := s!"http {u} {cap} 60 {dir}"

/-- The one-good-candidate world, its count request answered by `r`. -/
def good (r : Rt) : Net := world "[\"good\"]" [(cu "good", r)]

/-- `good r`'s stderr = exactly the line `fetch: <cu good>: <cause>`, exit 2, no write. -/
def goodFails (r : Rt) (cause : String) : Bool :=
  errOf (good r) == (["err fetch: " ++ cu "good" ++ ": " ++ cause ++ "\n"], some 2) &&
    (run (good r)).1.all (fun e => !e.startsWith "publish" && e != "put")

/-- The page `page`'s refusal = `fetch: <page URL>: <cause>`, the staging removed first, no
other request. -/
def pageFails (page cause : String) : Bool :=
  let (es, r) := run (world page [])
  r == some 2 && es.getLast? == some ("err fetch: " ++ pageUrl 200 ++ ": " ++ cause ++ "\n") &&
    es.contains ("unstage " ++ dir) && (es.filter (·.startsWith "http")).length == 1

/-- The window `w`'s refusal = `fetch: <window URL>: <cause>`, before any count request. -/
def windowFails (w cause : String) : Bool :=
  let n : Net := { routes := [(pageUrl 200, ok "[\"good\"]"), (windowUrl, ok w)] }
  let (es, r) := run n
  r == some 2 && es.getLast? == some ("err fetch: " ++ windowUrl ++ ": " ++ cause ++ "\n") &&
    (es.filter (·.startsWith "http")).length == 2

/-- The candidate file `c`'s refusal line, no request, nothing written. -/
def fileFails (c line : String) : Bool :=
  errOf { cand := .bytes c.toUTF8 } (some "/w/c") == (["err " ++ line ++ "\n"], some 2) &&
    quiet { cand := .bytes c.toUTF8 } (some "/w/c")

def obsFails (o : FvdepCore.Project.FileObs) (line : String) : Bool :=
  errOf { cand := o } (some "/w/c") == (["err " ++ line ++ "\n"], some 2) &&
    quiet { cand := o } (some "/w/c")

/-- The expected snapshot's bytes + digest. -/
def snapOf (entries : List Entry) (source : String) : ByteArray :=
  match encodeSnapshot ⟨entries, 1800000000, W1, W0, source⟩ with
  | .ok b => b
  | .error _ => .empty

def stOf (d : String) : ByteArray := GrowQueueT.bytesOf { State.empty with ranking := some d }

def defaultWorld : Net :=
  { config := .bytes "schema = 1\nranking_size = 2\n".toUTF8
    routes :=
      [(pageUrl 2, ok "[\"u\",\"bad/name\",\"z\",\"@sc/pkg\"]"), (windowUrl, ok window),
        (cu "u,z", ok ("{\"u\":" ++ count "u" 30 ++ ",\"z\":" ++ count "z" 30 ++ "}")),
        (cu "@sc%2fpkg", ok (count "@sc/pkg" 30))] }

/-- 129 shuffled names: z000..z128 in a fixed scramble; two unknown. -/
def manyNames : List String :=
  (List.range 129).map fun i =>
    let k := (i * 37) % 129
    "z" ++ (if k < 10 then "00" else if k < 100 then "0" else "") ++ toString k

def manyCount (s : String) : Option Nat :=
  let k := (String.ofList (s.toList.drop 1)).toNat?.getD 0
  if k == 2 || k == 8 then none else some ((k * 7) % 4)

def manyWorld : Net :=
  let first := manyNames.take 128
  let last := manyNames.drop 128
  let body :=
    "{" ++
        ",".intercalate
          (first.mergeSort (fun a b => decide (a ≤ b)) |>.map fun s =>
            "\"" ++ s ++ "\":" ++
              match manyCount s with
              | some d => count s d
              | none => "null") ++
      "}"
  { config := .bytes "schema = 1\nranking_size = 5\n".toUTF8
    cand := .bytes (String.join (manyNames.map (· ++ "\n"))).toUTF8
    routes :=
      [(windowUrl, ok window), (cu (",".intercalate first), ok body)] ++
        last.map fun s =>
          (cu s,
            match manyCount s with
            | some d => ok (count s d)
            | none => { status := "404", body := some "{\"error\":\"not found\"}".toUTF8 }) }

/-- The cap of the run's first file read of `dir`/`name` (`none` = no such read). -/
def readCap (n : Net) (file dir name : String) : Option Nat :=
  (effects n (some file)).1.findSome? fun
    | .file d m c => if d == dir && m == name then some c else none
    | _ => none

/-- S7's headroom at a commit: an open attempt + `n` queue entries of 200-character names (66,000 =
an encoding between 15 MiB and 16 MiB less 1 KiB); `none` = refused or outside that window. -/
def nearCap (n : Nat) : Option ByteArray :=
  match FvdepCore.Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
  | none => none
  | some c =>
    let a : Attempt := ⟨c, none, [], [], 600, 1, some 1, none, 10, .queue, 0, [], "npm:a@1.0.0"⟩
    let pad := String.ofList (List.replicate 200 'x')
    let q : List QEntry :=
      ⟨0, 1, "npm:a@1.0.0"⟩ :: (List.range n).map fun i => ⟨0, i + 2, s!"npm:q{i}{pad}"⟩
    match encodeState ⟨[a], 2, n + 2, q, none⟩ with
    | .ok b => if 15728640 < b.size && b.size + 1024 < 16777216 then some b else none
    | .error _ => none

/-- A rank whose commit meets S7's headroom (`nearCap n`): io, exit 2, no publish, no replace. The
unit argument keeps the 16 MiB state out of the program's closed terms (built per call). -/
@[noinline]
def capRefuses (_ : Unit) (n : Nat) : Bool :=
  match nearCap n with
  | none => false
  | some b =>
    let res := run { good (ok (count "good" 1)) with state := .bytes b }
    res.2 == some 2 &&
      res.1.getLast? == some "err io: the growth state keeps 1 MiB for attempt 1's end\n" &&
        !res.1.any fun e => e.startsWith "publish" || e == "put"

def cases : List (String × (Unit → Bool)) :=
  [("grow rank: K1–K3 + A2 — the page, the window, a batch + a scoped name alone; the staging " ++
        "removed; the commit's lock, read, clock, floor, publish, replace, sweep, unlock in order",
      fun _ =>
      let b := snapOf [⟨30, "@sc/pkg"⟩, ⟨30, "u"⟩] "ecosyste.ms npmjs.org package_names downloads 2"
      let d := sha b
      run defaultWorld ==
          (["setting", "examine", "file /g/config.toml", "free /g", "stage", "mono", "mono",
              req (pageUrl 2) 16777216, ans, "mono", req windowUrl, ans, "mono", req (cu "u,z"),
              ans, "mono", req (cu "@sc%2fpkg"), ans, "unstage " ++ dir, "lock " ++ lk,
              "file /g/state.json", "now", "free /g", "publish /g/rankings/" ++ d ++ ".json", "put",
              "sweep", "unlock " ++ lk,
              "out Ranked 2 npm packages by downloads 2026-07-07..2026-07-13 (snapshot " ++
                  String.ofList (d.toList.take 12) ++
                ")\n"],
            some 0) &&
        (pubOf defaultWorld).map (fun p => p.2.2.data) == some b.data &&
        (putOf defaultWorld).map (·.data) == some (stOf d).data),
    ("grow rank: K1 — a candidate file: its digest names the source; one count object of zero",
      fun _ =>
      let n := fileWorld "single\n" [(cu "single", ok (count "single" 0))]
      let b := snapOf [⟨0, "single"⟩] ("file " ++ sha "single\n".toUTF8)
      (run n (some "/w/c")).2 == some 0 &&
        (run n (some "/w/c")).1.contains "file /w/c" &&
        (pubOf n (some "/w/c")).map (fun p => p.2.2.data) == some b.data),
    ("grow rank: K2 + K3 — 129 scrambled names: one batch of 128 in candidate order + one " ++
        "alone; " ++
        "unknown names left out; downloads descending, names ascending, the first 5",
      fun _ =>
      let kept := manyNames.filterMap fun s => (manyCount s).map fun d => (⟨d, s⟩ : Entry)
      let expect :=
        (kept.mergeSort fun a b => b.downloads < a.downloads ||
            (a.downloads == b.downloads && decide (a.pkg < b.pkg))).take 5
      let b := snapOf expect ("file " ++ sha (String.join (manyNames.map (· ++ "\n"))).toUTF8)
      (run manyWorld (some "/w/c")).2 == some 0 &&
        (pubOf manyWorld (some "/w/c")).map (fun p => p.2.2.data) == some b.data),
    ("grow rank: K2 — the batches first, then each scoped name alone in candidate order; a lone " ++
        "name's 404 without a body = unknown",
      fun _ =>
      let gone : Rt := { status := "404", body := none }
      let n :=
        fileWorld "@b/two\na\n@a/one\nb\n"
          [(cu "a,b", ok ("{\"a\":" ++ count "a" 1 ++ ",\"b\":" ++ count "b" 2 ++ "}")),
            (cu "@b%2ftwo", ok (count "@b/two" 3)), (cu "@a%2fone", gone)]
      (run n (some "/w/c")).1.filter (·.startsWith "http") ==
          [req windowUrl, req (cu "a,b"), req (cu "@b%2ftwo"), req (cu "@a%2fone")] &&
        (run n (some "/w/c")).2 == some 0),
    ("grow rank: K3 — every count null = no candidate has a download count, nothing written",
      fun _ =>
      errOf (fileWorld "a\nb\n" [(cu "a,b", ok "{\"a\":null,\"b\":null}")]) (some "/w/c") ==
        (["err no candidate has a download count\n"], some 2)),
    ("grow rank: K2 — a lone scoped name answered 404 = unknown; none kept = the refusal",
      fun _ =>
      errOf (fileWorld "@s/only\n" [(cu "@s%2fonly", { status := "404" })]) (some "/w/c") ==
        (["err no candidate has a download count\n"], some 2)),
    ("grow rank: K1 — a candidate file without its final line break = line 1",
      fun _ => fileFails "one" "candidates: /w/c: line 1: no final line break"),
    ("grow rank: K1 — a repeated name = its line + the first",
      fun _ => fileFails "one\none\n" "candidates: /w/c: line 2: repeats line 1"),
    ("grow rank: K1 — an empty line",
      fun _ => fileFails "one\n\n" "candidates: /w/c: line 2: an empty line"),
    ("grow rank: K1 — a name outside I1 (@g/x/y; a CR before the LF)",
      fun _ =>
      fileFails "@g/x/y\n" "candidates: /w/c: line 1: not an npm package name" &&
        fileFails "one\r\n" "candidates: /w/c: line 1: not an npm package name"),
    ("grow rank: K1 — an empty file = no package names",
      fun _ => fileFails "" "candidates: /w/c: no package names"),
    ("grow rank: K1 — 10,001 names = line 10001; 10,000 pass the count",
      fun _ =>
      let names (k : Nat) := String.join ((List.range k).map fun i => s!"a{i}\n")
      fileFails (names 10001) "candidates: /w/c: line 10001: more than 10000 names" &&
        (fileNames (names 10000).toUTF8).toBool),
    ("grow rank: K1 + U5 S1 — the candidate file over 1 MiB, a link, a special file, absent",
      fun _ =>
      obsFails .tooLarge "io: the candidate file /w/c is larger than 1 MiB" &&
        obsFails (.nonregular .link) "io: the candidate file /w/c is a link" &&
        obsFails (.nonregular .fifo) "io: the candidate file /w/c is not a regular file" &&
        obsFails .absent "io: the candidate file /w/c does not exist" &&
        obsFails (.fault "EIO") "io: the candidate file /w/c could not be read: EIO"),
    ("grow rank: K1 — the page not an array",
      fun _ => pageFails "{}" "the answer is not a JSON array"),
    ("grow rank: K1 — a page element not a string",
      fun _ => pageFails "[1,\"good\"]" "element 0 is not a string"),
    ("grow rank: K1 — a page element repeated",
      fun _ => pageFails "[\"good\",\"good\"]" "element 1 repeats an earlier element"),
    ("grow rank: K1 — no page element is an npm name (non-I1 strings left out)",
      fun _ => pageFails "[\"-bad\",\"@bad\"]" "no element is an npm package name"),
    ("grow rank: K1 — a fraction = outside J's profile",
      fun _ => pageFails "[\"good\",1.2]" jsonCause),
    ("grow rank: K2 — the window's dates: an invalid date, not six days apart",
      fun _ =>
      windowFails "{\"downloads\":123,\"end\":\"2026-02-29\",\"start\":\"2026-07-07\"}"
          "the window 2026-07-07..2026-02-29 is not seven days of the calendar" &&
        windowFails "{\"downloads\":123,\"end\":\"2026-07-15\",\"start\":\"2026-07-07\"}"
          "the window 2026-07-07..2026-07-15 is not seven days of the calendar"),
    ("grow rank: K2 — the window's downloads negative or a string",
      fun _ =>
      windowFails "{\"downloads\":-1,\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}"
          "the window's downloads is negative" &&
        windowFails "{\"downloads\":\"5\",\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}"
          "the answer is not a downloads window (downloads, end, start)"),
    ("grow rank: K2 — a count naming another package, another window, a negative count",
      fun _ =>
      goodFails (ok (count "other" 3)) "good: the count names other" &&
        goodFails (ok (count "good" 3 "2026-07-15"))
          "good: the count covers 2026-07-07..2026-07-15, not 2026-07-07..2026-07-13" &&
        goodFails (ok (count "good" (-1))) "good: a negative count"),
    ("grow rank: K2 — 2^53 = outside J; the map form for a lone name = not a count",
      fun _ =>
      goodFails (ok (count "good" 9007199254740992)) jsonCause &&
        goodFails (ok ("{\"good\":" ++ count "good" 1 ++ "}")) "good: not a download count"),
    ("grow rank: K2 — a batch answer naming other packages; a batch answer not an object",
      fun _ =>
      errOf (fileWorld "a\nb\n" [(cu "a,b", ok ("{\"a\":" ++ count "a" 1 ++ "}"))]) (some "/w/c") ==
          (["err fetch: " ++ cu "a,b" ++ ": the answer names other packages than the request\n"],
            some 2) &&
        errOf (fileWorld "a\nb\n" [(cu "a,b", ok "[]")]) (some "/w/c") ==
          (["err fetch: " ++ cu "a,b" ++ ": the answer is not a JSON object\n"], some 2)),
    ("grow rank: I7 — HTTP 302, 429, 503 = refused once (no follow, no retry)",
      fun _ =>
      ["302", "429", "503"].all fun c =>
        goodFails { status := c } s!"HTTP {c}" &&
          ((run (good { status := c })).1.filter (· == req (cu "good"))).length == 1),
    ("grow rank: I7 — a lone name accepts 404 alone besides 200; a batch accepts 200 alone",
      fun _ =>
      errOf (fileWorld "a\nb\n" [(cu "a,b", { status := "404" })]) (some "/w/c") ==
        (["err fetch: " ++ cu "a,b" ++ ": HTTP 404\n"], some 2)),
    ("grow rank: I7 — curl's nonzero exit = its first stderr line, escaped; no retry",
      fun _ =>
      errOf
          (good
            { exit := some 28
              status := "000"
              err := "timed\t" ++ "\x1b" ++ "out\nnot a result\n" }) ==
        (["err fetch: " ++ cu "good" ++ ": timed\\t\\u001Bout\n"], some 2)),
    ("grow rank: I7 — a written status other than three digits (200X) = no status",
      fun _ =>
      goodFails { status := "200X", body := some (count "good" 1).toUTF8 }
        "curl wrote no HTTP status"),
    ("grow rank: I7 — an answer past its cap after curl's 200 = refused",
      fun _ => goodFails { over := true } "the answer passes 1048576 bytes"),
    ("grow rank: I7 — a signal, the backstop, a nonzero exit without stderr",
      fun _ =>
      goodFails { exit := none } "curl was ended by a signal" &&
        goodFails { killed := true } "curl passed its time or output bound" &&
        goodFails { exit := some 7, status := "000" } "curl exited with code 7"),
    ("grow rank: K2 — the deadline: checked before each request against the fetch's first " ++
        "reading; 3,600,000 ms after it = stop, 1 ms less = on",
      fun _ =>
      let n := { good (ok (count "good" 1)) with monos := [0, 0, 3600000] }
      let n' := { good (ok (count "good" 1)) with monos := [0, 0, 3599999] }
      errOf n == (["err fetch: rank passed its 3600 s deadline\n"], some 2) &&
        ((run n).1.filter (·.startsWith "http")).length == 1 &&
        (run n').2 == some 0),
    ("grow rank: F1 — the floor before any staging: below it = io, no staging, no request",
      fun _ =>
      let n := { good (ok (count "good" 1)) with frees := [.ok (1023 * 1048576)] }
      errOf n == (["err io: /g has 1023 MiB free, below the floor of 1024 MiB\n"], some 2) &&
        !(run n).1.contains "stage" && quiet n),
    ("grow rank: F1 — the floor again at the commit: below it = io under the lock, no publish",
      fun _ =>
      let n := { good (ok (count "good" 1)) with frees := [.ok 4294967296, .ok 0] }
      errOf n == (["err io: /g has 0 MiB free, below the floor of 1024 MiB\n"], some 2) &&
        (run n).1.contains ("unlock " ++ lk) && quiet n = false &&
        (run n).1.all fun e => !e.startsWith "publish" && e != "put"),
    ("grow rank: F1 — an unread figure = io; min_free_mib 0 passes 0 bytes",
      fun _ =>
      errOf { good (ok (count "good" 1)) with frees := [.error "EIO"] } ==
          (["err io: the free space of /g could not be read: EIO\n"], some 2) &&
        (run
              { good (ok (count "good" 1)) with
                config := .bytes "schema = 1\nmin_free_mib = 0\n".toUTF8
                frees := [.ok 0] }).2 ==
          some 0),
    ("grow rank: A2 + K3 — a snapshot file present with the same bytes = kept (the replace " ++
        "follows); other bytes = io, no replace; a fault = io",
      fun _ =>
      let b := snapOf [⟨1, "good"⟩] "ecosyste.ms npmjs.org package_names downloads 200"
      let d := sha b
      let base := good (ok (count "good" 1))
      (run { base with pub := .present (.bytes b) }).2 == some 0 &&
        (putOf { base with pub := .present (.bytes b) }).isSome &&
        errOf { base with pub := .present (.bytes .empty) } ==
          (["err io: /g/rankings/" ++ d ++ ".json holds other bytes\n"], some 2) &&
        (putOf { base with pub := .present (.bytes .empty) }).isNone &&
        errOf { base with pub := .fault "EROFS" } ==
          (["err io: /g/rankings/" ++ d ++ ".json could not be written: EROFS\n"], some 2)),
    ("grow rank: K + I7 — K's URLs + the candidate file's cap, as the contract spells them",
      fun _ =>
      pageUrl 200 ==
          "https://packages.ecosyste.ms/api/v1/registries/npmjs.org/package_names" ++
            "?sort=downloads&order=desc&per_page=200" &&
        windowUrl == "https://api.npmjs.org/downloads/point/last-week" &&
        (Req.batch ["a", "b"]).url W0 W1 ==
          "https://api.npmjs.org/downloads/point/2026-07-07:2026-07-13/a,b" &&
        (Req.single "@s/p").url W0 W1 ==
          "https://api.npmjs.org/downloads/point/2026-07-07:2026-07-13/@s%2fp" &&
        readCap (fileWorld "good\n" [(cu "good", ok (count "good" 1))]) "/w/c" "/w" "c" ==
          some 1048576),
    ("grow rank: A2 + S7 — a commit past S7's headroom = io before any publish or replace",
      fun u => capRefuses u 66000),
    ("grow rank: A2 — the staging refused = io; an answer that is no plain name = internal",
      fun _ =>
      errOf { good (ok (count "good" 1)) with staged := .error "EACCES" } ==
          (["err io: a staging directory in /g/stage could not be created: EACCES\n"], some 2) &&
        ["", ".", "..", "a/b", "../x"].all fun u =>
          errOf { good (ok (count "good" 1)) with staged := .ok u } ==
            (["err internal: the staging answered outside its kind\n"], some 2)),
    ("grow rank: S5 — config.toml refused = its config line, before any read of the candidates",
      fun _ =>
      errOf { config := .bytes "schema = 2\n".toUTF8 } ==
          (["err config: /g/config.toml: schema: must be 1\n"], some 2) &&
        quiet { config := .bytes "schema = 2\n".toUTF8 }),
    ("grow rank: K1 — a candidate path's directory + name (bare, under the root, nested)",
      fun _ =>
      splitPath "c" == (".", "c") && splitPath "/c" == ("/", "c") &&
        splitPath "a/b/c" == ("a/b", "c") && splitPath "/a/" == ("/a", ""))]

end GrowRankT

namespace GrowNextT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next

/-- main's commit (40 lowercase hex), its first 12 characters, index.json's blob name. -/
def c40 : String := String.ofList (List.replicate 40 'c')

def c12 : String := String.ofList (List.replicate 12 'c')

def oid : String := String.ofList (List.replicate 40 'b')

/-- An index's canonical bytes (empty when the encoder refuses it: no case then passes). -/
def idxBytes (i : FvdepCore.Index.IndexFile) : ByteArray :=
  match FvdepCore.Index.encodeIndex i with
  | .ok b => b
  | .error _ => .empty

/-- The base index: schema 1, no entry. -/
def base1 : ByteArray := idxBytes ⟨FvdepCore.Index.Command.toolchain, [], [], [], none⟩

/-- A schema-2 base index whose one removed record = profile npm:exists@1.2.3, named by its
notice (V9). -/
def base2 : ByteArray :=
  idxBytes
    ⟨FvdepCore.Index.Command.toolchain, [],
      [⟨.profile "npm:exists@1.2.3", Doc.ver, "withdrawn", none⟩],
      [⟨.profile "npm:exists@1.2.3", Doc.ver, Doc.d64 '1', Doc.cm,
          FvdepCore.Index.Command.toolchain⟩],
      some []⟩

/-- A git run that exited code, printing out (stdout) + err. -/
def ran (code : Nat) (out : String := "") (err : String := "") : Grow.GitObs :=
  .ran (some code) false out.toUTF8 false err.toUTF8

/-- ls-tree -l -z's record: its size column (right-aligned in 7), mode, kind + path. -/
def lsRec (size : String) (mode : String := "100644") (kind : String := "blob")
    (path : String := "index.json") : String :=
  mode ++ " " ++ kind ++ " " ++ oid ++ " " ++
    String.ofList (List.replicate (7 - size.length) ' ') ++ size ++ "\t" ++ path ++
    String.singleton (Char.ofNat 0)

/-- A next run's scripted world: the root's kind, the files, the clock, the three git reads, the
staging, the registry's answers by URL. -/
structure Net where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  state : FvdepCore.Project.FileObs := .absent
  snap : FvdepCore.Project.FileObs := .absent
  now : Nat := 1800000000
  main : Grow.GitObs := ran 0 (c40 ++ "\n")
  list : Grow.GitObs := ran 0 (lsRec (toString base1.size))
  blob : Grow.GitObs := .ran (some 0) false base1 false .empty
  staged : Except String String := .ok "7-0"
  routes : List (String × GrowRankT.Rt) := []

def answer (n : Net) (u : String) : FvdepCore.Eff → FvdepCore.Response × String
  | .grow .setting => (.grow (.setting (some "/g")), u)
  | .grow (.examine _) => (.grow (.examine n.root), u)
  | .grow .now => (.grow (.now n.now), u)
  | .grow (.git _ args _ _) =>
    let o :=
      match args.drop 3 with
      | "rev-parse" :: _ => n.main
      | "ls-tree" :: _ => n.list
      | _ => n.blob
    (.grow (.git o), u)
  | .grow (.stage _) => (.grow (.staged n.staged), u)
  | .grow (.unstage _) => (.grow (.written (.ok ())), u)
  | .grow (.http url _ _ _) =>
    match n.routes.lookup url with
    | some r => (.grow (.http (.ran r.exit r.killed r.status.toUTF8 r.err.toUTF8)), url)
    | none => (.grow (.http (.ran (some 97) false "000".toUTF8 "no route".toUTF8)), url)
  | .file _ "config.toml" _ => (.file n.config, u)
  | .file _ "state.json" _ => (.file n.state, u)
  | .file _ "answer" _ =>
    match n.routes.lookup u with
    | some r =>
      (.file
          (if r.over then .tooLarge
          else
            match r.body with
            | some b => .bytes b
            | none => .absent),
        u)
    | none => (.file .absent, u)
  | .file _ _ _ => (.file n.snap, u)
  | _ => (.done, u)

def traceS {α : Type} (n : Net) : Nat → String → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, u, .step e c =>
    let (r, u') := answer n u e
    let (es, v) := traceS n k u' (c r)
    (e :: es, v)

/-- An effect's name (a git read: its repository, argv, cap + time). -/
def name : FvdepCore.Eff → String
  | .grow (.git r args c s) => "git " ++ r ++ " " ++ " ".intercalate args ++ s!" {c} {s}"
  | e => GrowRankT.name e

def run (n : Net) : List String × Option UInt32 :=
  let (es, r) := traceS n 4000 "" (Next.plan GrowRankT.sha)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (n : Net) : List String × Option UInt32 :=
  let (es, r) := run n
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run read no base, staged nothing + asked the registry nothing. -/
def baseFree (n : Net) : Bool :=
  (run n).1.all fun e => !e.startsWith "git " && e != "stage" && !e.startsWith "http "

def gitPre : String := "git /g/repo.git -c core.hooksPath=/dev/null --git-dir=/g/repo.git "

def gMain : String :=
  gitPre ++ "rev-parse --verify --quiet --end-of-options refs/heads/main^{commit} 64 60"

def gList : String := gitPre ++ "ls-tree -l -z " ++ c40 ++ " -- index.json 4096 60"

def gBlob (size : Nat) : String := gitPre ++ "cat-file blob " ++ oid ++ s!" {size} 60"

def reg (path : String) : String := "https://registry.npmjs.org/" ++ path

def dir : String := "/g/stage/7-0"

def req (url : String) : String := s!"http {url} 16777216 60 {dir}"

def ans : String := "file /g/stage/7-0/answer"

/-- A canonical sha512 token over 64 zero bytes (86 A + two =), built from parts. -/
def sri : String := "sha512-" ++ String.ofList (List.replicate 86 'A') ++ "=="

def tgz (pkg ver : String) : String := reg (pkg ++ "/-/" ++ pkg ++ "-" ++ ver ++ ".tgz")

/-- A registry document: dist (integrity, tarball), the extra members, name, version. -/
def doc (pkg ver : String) (tarball : String := tgz pkg ver) (integrity : String := sri)
    (extra : String := "") : String :=
  "{\"dist\":{\"integrity\":\"" ++ integrity ++ "\",\"tarball\":\"" ++ tarball ++ "\"}" ++ extra ++
    ",\"name\":\"" ++ pkg ++ "\",\"version\":\"" ++ ver ++ "\"}"

/-- A state over a queue of these targets (ids 1, 2, …, added at 1). -/
def qst (targets : List String) (ranking : Option String := none) : State :=
  ⟨[], 1, targets.length + 1,
    (List.range targets.length).zipWith (fun k t => ⟨1, k + 1, t⟩) targets, ranking⟩

/-- A world over a queue + the registry's answers (+ settings after schema = 1). -/
def world (targets : List String) (routes : List (String × GrowRankT.Rt)) (cfg : String := "")
    (ranking : Option String := none) : Net :=
  { config := if cfg.isEmpty then .absent else .bytes ("schema = 1\n" ++ cfg).toUTF8
    state := .bytes (GrowQueueT.bytesOf (qst targets ranking))
    routes := routes }

def ok (body : String) : GrowRankT.Rt := GrowRankT.ok body

def gone : GrowRankT.Rt := { status := "404" }

/-- The ranking snapshot (fixture-grow) + its digest. -/
def snapB : ByteArray :=
  match
    encodeSnapshot
      ⟨[⟨5, "fixture-grow"⟩], 1700000000, "2026-07-13", "2026-07-07",
        "ecosyste.ms npmjs.org package_names downloads 200"⟩ with
  | .ok b => b
  | .error _ => .empty

def snapD : String := GrowRankT.sha snapB

/-- An open attempt 1 for npm:a@1.0.0 from the queue (entry 1 kept), started 5 minutes before
1800000000, reserved 10 minutes: its lease 1800000300. -/
def openSt : State :=
  match FvdepCore.Ids.Commit.parse c40 with
  | none => State.empty
  | some cm =>
    ⟨[⟨cm, none, [], [], 1800000300, 1, some 1, none, 10, .queue, 1799999700, [], "npm:a@1.0.0"⟩],
      2, 2, [⟨1799999000, 1, "npm:a@1.0.0"⟩], none⟩

def m0 : Grow.GitObs := ran 0 (c40 ++ "\n")

def l0 : Grow.GitObs := ran 0 (lsRec (toString base1.size))

/-- A queue of npm:a whose base read answers m (rev-parse), l (ls-tree), b (cat-file): the stderr
line, exit 2, no staging + no request. -/
def baseFails (line : String) (m : Grow.GitObs := m0) (l : Grow.GitObs := l0)
    (b : Grow.GitObs := .ran (some 0) false base1 false .empty) : Bool :=
  let n : Net :=
    { world ["npm:a"] [(reg "a/latest", ok (doc "a" "1.0.0"))] with
      main := m
      list := l
      blob := b }
  writes n == (["err " ++ line ++ "\n"], some 2) &&
    (run n).1.all fun e => e != "stage" && !e.startsWith "http "

def rd (why : String) : String := "io: the growth repository /g/repo.git could not be read: " ++ why

def ix (why : String) : String := "io: the growth repository's main " ++ c12 ++ " " ++ why

/-- npm:fixture-grow (or target) answered body at path: skipped unsupported (cause), one request,
exit 0. -/
def skipsAs (body cause : String) (target : String := "npm:fixture-grow")
    (path : String := "fixture-grow/latest") : Bool :=
  let n := world [target] [(reg path, ok body)]
  writes n ==
      (["out skip " ++ target ++ ": unsupported: " ++ cause ++
            "\nNOTHING TO DO: no eligible candidate (1 queued, 0 ranked)\n"],
        some 0) &&
    ((run n).1.filter (·.startsWith "http ")) == [req (reg path)]

/-- npm:fixture-grow answered body: picked at 1.2.3. -/
def picks (body : String) : Bool :=
  writes (world ["npm:fixture-grow"] [(reg "fixture-grow/latest", ok body)]) ==
    (["out NEXT npm:fixture-grow@1.2.3 (queue, 240 minutes until 2027-01-15T12:00:00Z)\n"], some 0)

def jsonCause : String := "the registry document is outside fvdep's JSON profile"

def tokenCause : String := "dist.integrity is not one canonical sha512 token"

/-- A member nesting k arrays. -/
def nest (k : Nat) : String :=
  ",\"x\":" ++ String.ofList (List.replicate k '[') ++ String.ofList (List.replicate k ']')

def aChars (k : Nat) : String := String.ofList (List.replicate k 'A')

/-- An ended attempt 1 (abandoned; its lease 1799990600 long passed) + an open attempt 2 for
npm:a@1.0.0 from queue entry 3 (its lease 1800000300); the queue npm:gone@2.3, npm:a@1.0.0. -/
def mixedSt : State :=
  match FvdepCore.Ids.Commit.parse c40 with
  | none => State.empty
  | some cm =>
    ⟨[⟨cm, some ⟨none, 1799990100, 5, some "gave up", .abandoned, none⟩, [], [], 1799990600, 1,
          some 1, none, 10, .queue, 1799990000, [], "npm:old@1.0.0"⟩,
        ⟨cm, none, [], [], 1800000300, 2, some 3, none, 10, .queue, 1799999700, [],
          "npm:a@1.0.0"⟩],
      3, 4, [⟨1799999000, 2, "npm:gone@2.3"⟩, ⟨1799999000, 3, "npm:a@1.0.0"⟩], none⟩

/-- The caps of the run's reads of a staged answer. -/
def answerCaps (n : Net) : List Nat :=
  (traceS n 4000 "" (Next.plan GrowRankT.sha)).1.filterMap fun
    | .file d m c => if d == dir && m == "answer" then some c else none
    | _ => none

def cases : List (String × (Unit → Bool)) :=
  [("grow next: C3 + E5 + G2 + I5 — state, settings, snapshot, clock, main's index.json by " ++
        "three git reads, one staging, a 404 skipped, a pick; the staging removed; the lines",
      fun _ =>
      let n :=
        world ["npm:gone@2.3", "npm:fixture-grow#strict"]
          [(reg "gone/2.3", gone), (reg "fixture-grow/latest", ok (doc "fixture-grow" "1.2.3"))]
          "attempt_minutes = 10\n" (some snapD)
      run { n with snap := .bytes snapB } ==
        (["setting", "examine", "file /g/state.json", "file /g/config.toml",
            "file /g/rankings/" ++ snapD ++ ".json", "now", gMain, gList, gBlob base1.size,
            "stage", req (reg "gone/2.3"), ans, req (reg "fixture-grow/latest"), ans,
            "unstage " ++ dir,
            "out skip npm:gone@2.3: unavailable: no such version\n" ++
              "NEXT npm:fixture-grow@1.2.3#strict (queue, 10 minutes until " ++
              "2027-01-15T08:10:00Z)\n"],
          some 0)),
    ("grow next: S1 + S4 + S5 + S6 — no setting = the production root; the state, settings + " ++
        "snapshot read within their caps; settings past theirs = io, exit 2",
      fun _ =>
      let n : Net :=
        { world ["npm:q"] [(reg "q/latest", gone)] "" (some snapD) with snap := .bytes snapB }
      let reads :=
        (traceS n 4000 "" (Next.plan GrowRankT.sha)).1.filterMap fun
          | .file d m c => if d == dir then none else some (d, m, c)
          | _ => none
      reads ==
          [("/g", "state.json", 16777216), ("/g", "config.toml", 65536),
            ("/g/rankings", snapD ++ ".json", 16777216)] &&
        (match Next.plan GrowRankT.sha with
          | .step (.grow .setting) c =>
            match c (.grow (.setting none)) with
            | .step (.grow (.examine r)) _ => r == "/srv/data/fvdep/growth"
            | _ => false
          | _ => false) &&
        writes { n with config := .tooLarge } ==
          (["err io: /g/config.toml is over 64 KiB\n"], some 2)),
    ("grow next: E2 — the snapshot after the queue (a schema-1 index); the default reservation",
      fun _ =>
      let n :=
        world ["npm:q"]
          [(reg "q/latest", gone), (reg "fixture-grow/latest", ok (doc "fixture-grow" "1.2.3"))]
          "" (some snapD)
      writes { n with snap := .bytes snapB } ==
        (["out skip npm:q: unavailable: no such version\n" ++
              "NEXT npm:fixture-grow@1.2.3 (ranking, 240 minutes until 2027-01-15T12:00:00Z)\n"],
          some 0)),
    ("grow next: C3 — a fault after a skip: its fetch line on stderr alone (stdout empty), " ++
        "exit 2; the staging removed first",
      fun _ =>
      let n :=
        world ["npm:gone@2.3", "npm:fixture-grow"]
          [(reg "gone/2.3", gone), (reg "fixture-grow/latest", { status := "503" })]
      writes n ==
          (["err fetch: https://registry.npmjs.org/fixture-grow/latest: HTTP 503\n"], some 2) &&
        (run n).1.contains ("unstage " ++ dir)),
    ("grow next: E2 — the resolve limit per command: one request for a package + version, its " ++
        "answer reused; 2 candidates walked",
      fun _ =>
      let n := world ["npm:x", "npm:x#v", "npm:y"] [(reg "x/latest", gone)] "resolve_limit = 1\n"
      writes n ==
          (["out skip npm:x: unavailable: no such version\nskip npm:x#v: unavailable: no such " ++
                "version\nNOTHING TO DO: resolve limit 1 reached (2 candidates walked)\n"],
            some 0) &&
        ((run n).1.filter (·.startsWith "http ")) == [req (reg "x/latest")]),
    ("grow next: G2 + E4 — the base read reaches the walk: a key a schema-2 index lists (a " ++
        "removed profile record) = skipped",
      fun _ =>
      let n := world ["npm:exists"] [(reg "exists/latest", ok (doc "exists" "1.2.3"))]
      let m : Net :=
        { n with
          list := ran 0 (lsRec (toString base2.size))
          blob := .ran (some 0) false base2 false .empty }
      decide (0 < base2.size) &&
        writes m ==
          (["out skip npm:exists: listed: the library lists npm:exists@1.2.3\n" ++
                "NOTHING TO DO: no eligible candidate (1 queued, 0 ranked)\n"],
            some 0)),
    ("grow next: S1 — an absent root: the empty state + every default, nothing created, no read",
      fun _ =>
      run { root := .absent } ==
        (["setting", "examine", "now",
            "out NOTHING TO DO: no ranking snapshot and an empty queue\n"],
          some 0)),
    ("grow next: S1 — a root that is no directory = io, exit 2",
      fun _ => writes { root := .other } == (["err io: /g is not a directory\n"], some 2)),
    ("grow next: E5 — an empty queue + no snapshot: decided before any base read",
      fun _ =>
      run {} ==
        (["setting", "examine", "file /g/state.json", "file /g/config.toml", "now",
            "out NOTHING TO DO: no ranking snapshot and an empty queue\n"],
          some 0)),
    ("grow next: E5 — a live attempt: decided before any base read or request",
      fun _ =>
      let n : Net := { state := .bytes (GrowQueueT.bytesOf openSt) }
      writes n ==
          (["out NOTHING TO DO: attempt 1 (npm:a@1.0.0) is live until 2027-01-15T08:05:00Z\n"],
            some 0) &&
        baseFree n),
    ("grow next: B2 — the UTC day ends in under a minute: decided before any base read",
      fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf (qst ["npm:a"]))
          now := 1800057570 }
      writes n == (["out NOTHING TO DO: the UTC day ends in under a minute\n"], some 0) &&
        baseFree n),
    ("grow next: A1 + C3 — an open attempt past its lease: its line first, then the walk (read " ++
        "as superseded: its key picked again)",
      fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf openSt)
          now := 1800000300
          routes := [(reg "a/1.0.0", ok (doc "a" "1.0.0"))] }
      writes n ==
        (["out attempt 1 (npm:a@1.0.0) passed its cutoff at 2027-01-15T08:05:00Z: the next " ++
              "committing start records it superseded\n" ++
              "NEXT npm:a@1.0.0 (queue, 240 minutes until 2027-01-15T12:05:00Z)\n"],
          some 0)),
    ("grow next: C3 + A1 — an exit-0 report = the expired open attempt's line, the skips, the " ++
        "result; an ended attempt past its lease prints no line",
      fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf mixedSt)
          now := 1800000300
          routes := [(reg "gone/2.3", gone), (reg "a/1.0.0", ok (doc "a" "1.0.0"))] }
      writes n ==
        (["out attempt 2 (npm:a@1.0.0) passed its cutoff at 2027-01-15T08:05:00Z: the next " ++
              "committing start records it superseded\n" ++
              "skip npm:gone@2.3: unavailable: no such version\n" ++
              "NEXT npm:a@1.0.0 (queue, 240 minutes until 2027-01-15T12:05:00Z)\n"],
          some 0)),
    ("grow next: C3 — an expired attempt + a fault = the fetch line alone (stdout empty, exit 2)",
      fun _ =>
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf openSt)
          now := 1800000300
          routes := [(reg "a/1.0.0", { status := "503" })] }
      writes n == (["err fetch: https://registry.npmjs.org/a/1.0.0: HTTP 503\n"], some 2)),
    ("grow next: B6 — a clock before the state's latest time = io before any base read; equal " ++
        "passes; past 9999-12-31T23:59:59Z = io",
      fun _ =>
      let st : State := ⟨[], 1, 2, [⟨1800000005, 1, "npm:a"⟩], none⟩
      let n : Net :=
        { state := .bytes (GrowQueueT.bytesOf st)
          routes := [(reg "a/latest", gone)] }
      writes n ==
          (["err io: the clock reads 1800000000, before the state's latest time 1800000005\n"],
            some 2) &&
        baseFree n &&
        (writes { n with now := 1800000005 }).2 == some 0 &&
        writes { now := 253402300800 } ==
          (["err io: the clock reads 253402300800, past 9999-12-31T23:59:59Z\n"], some 2)),
    ("grow next: S6 — the named snapshot absent, a link, misnamed = io naming its path, before " ++
        "any base read",
      fun _ =>
      let p := "/g/rankings/" ++ snapD ++ ".json"
      let n : Net := { state := .bytes (GrowQueueT.bytesOf (qst [] (some snapD))) }
      writes n == (["err io: the ranking snapshot " ++ p ++ " does not exist\n"], some 2) &&
        writes { n with snap := .nonregular .link } ==
          (["err io: the ranking snapshot " ++ p ++ " is a link\n"], some 2) &&
        writes { n with snap := .bytes base1 } ==
          (["err io: the ranking snapshot " ++ p ++ " is not named by its SHA-256\n"], some 2) &&
        baseFree n),
    ("grow next: S4 + S5 — a damaged state.json = io before the settings; a refused " ++
        "config.toml = its config line",
      fun _ =>
      run { state := .tooLarge } ==
          (["setting", "examine", "file /g/state.json",
              "err io: the growth state /g/state.json is damaged: state.json is over 16 MiB\n"],
            some 2) &&
        writes { config := .bytes "schema = 2\n".toUTF8 } ==
          (["err config: /g/config.toml: schema: must be 1\n"], some 2)),
    ("grow next: G2 — no main (rev-parse exit 1, nothing printed) = its line, no prefix",
      fun _ => baseFails "the growth repository has no main: push main first" (ran 1)),
    ("grow next: G2 — rev-parse's failures: no repository, could not start, its deadline, its " ++
        "output bound, a signal, an exit without stderr, no commit line",
      fun _ =>
      baseFails (rd "fatal: not a git repository: '/g/repo.git'")
          (ran 128 "" "fatal: not a git repository: '/g/repo.git'\n") &&
        baseFails (rd "git could not start: ENOENT") (.unstarted "git could not start: ENOENT") &&
        baseFails (rd "git passed its deadline") (.ran none true .empty false .empty) &&
        baseFails (rd "git printed more than its output bound")
            (.ran none false .empty true .empty) &&
        baseFails (rd "git died by a signal") (.ran none false .empty false .empty) &&
        baseFails (rd "git exited with 2") (ran 2) &&
        baseFails (rd "git exited with 1") (ran 1 "x") &&
        baseFails (rd "git printed no commit") (ran 0 "zz\n") &&
        baseFails (rd "git printed no commit")
          (ran 0 (String.ofList (List.replicate 40 'C') ++ "\n"))),
    ("grow next: G2 — rev-parse exit 1 with stderr = its reason (no main = nothing printed on " ++
        "either stream); a commit line of 39 or 41 hex = no commit",
      fun _ =>
      baseFails (rd "fatal: planted") (ran 1 "" "fatal: planted\n") &&
        [39, 41].all fun k =>
          baseFails (rd "git printed no commit")
            (ran 0 (String.ofList (List.replicate k 'c') ++ "\n"))),
    ("grow next: G2 — main's index.json: absent, a link, a tree, a submodule, mode 100755, over " ++
        "1 MiB, a listing outside ls-tree's format",
      fun _ =>
      baseFails (ix "holds no index.json") m0 (ran 0) &&
        baseFails (ix "holds index.json as a link") m0 (ran 0 (lsRec "12" "120000")) &&
        baseFails (ix "holds index.json as a tree") m0 (ran 0 (lsRec "-" "040000" "tree")) &&
        baseFails (ix "holds index.json as a submodule") m0 (ran 0 (lsRec "-" "160000" "commit")) &&
        baseFails (ix "holds index.json as an entry of mode 100755") m0
          (ran 0 (lsRec "12" "100755")) &&
        baseFails (ix "holds an index.json over 1 MiB") m0 (ran 0 (lsRec "1048577")) &&
        baseFails (ix "printed a tree listing outside git's ls-tree format") m0 (ran 0 "junk")),
    ("grow next: G2 — main's listing: another path, index.json twice; a blob record without a " ++
        "size (ls-tree's reader gives none: the entry rule alone)",
      fun _ =>
      baseFails (ix "lists other.json for index.json") m0
          (ran 0 (lsRec "12" (path := "other.json"))) &&
        baseFails (ix "lists index.json more than once") m0 (ran 0 (lsRec "12" ++ lsRec "12")) &&
        match Base.indexEntry "main" c40 [⟨Library.modeFile, .blob, [], none, "index.json"⟩] with
        | .error e => e == ix "lists index.json without a size"
        | .ok _ => false),
    ("grow next: G2 — a listing of exactly 1 MiB passes (cat-file asked for that size); a blob " ++
        "other than its listing; cat-file's failure; bytes outside schemas 1 + 2",
      fun _ =>
      let n : Net := { world ["npm:a"] [] with list := ran 0 (lsRec "1048576") }
      let bad := "fatal: git cat-file " ++ oid ++ ": bad file"
      let n2 : Net :=
        { world ["npm:a"] [] with
          list := ran 0 (lsRec "3")
          blob := ran 0 "{}\n" }
      (run n).1.contains (gBlob 1048576) &&
        baseFails (ix "holds an index.json other than its listing") m0 (ran 0 (lsRec "1048576")) &&
        baseFails (rd bad) m0 l0 (ran 128 "" (bad ++ "\n")) &&
        (match writes n2 with
          | ([e], some 2) =>
            e.startsWith ("err " ++ ix "holds an index.json outside schemas 1 and 2: ")
          | _ => false)),
    ("grow next: A2 + F3 — the staging refused = io after the base read; an answer that is no " ++
        "plain name = internal",
      fun _ =>
      let n := world ["npm:a"] [(reg "a/latest", ok (doc "a" "1.0.0"))]
      writes { n with staged := .error "EACCES" } ==
          (["err io: a staging directory in /g/stage could not be created: EACCES\n"], some 2) &&
        ["", ".", "..", "a/b", "../x"].all fun u =>
          writes { n with staged := .ok u } ==
            (["err internal: the staging answered outside its kind\n"], some 2)),
    ("grow next: I2 — the document's shape: not an object, no name, another name, no version, " ++
        "no dist object",
      fun _ =>
      skipsAs "[]" "the registry document is not a JSON object" &&
        skipsAs "{\"version\":\"1.2.3\"}" "the registry document has no name" &&
        skipsAs (doc "other" "1.2.3") "the registry document names another package" &&
        skipsAs "{\"name\":\"fixture-grow\"}" "the registry document has no version" &&
        skipsAs "{\"name\":\"fixture-grow\",\"version\":\"1.2.3\"}"
          "the registry document has no dist object" &&
        skipsAs "{\"dist\":[],\"name\":\"fixture-grow\",\"version\":\"1.2.3\"}"
          "the registry document has no dist object"),
    ("grow next: I1 + I2 — the version: outside I1's class; a pinned version answered another; " ++
        "a key past the profile id's 256 bytes",
      fun _ =>
      let long := String.ofList (List.replicate 250 '7')
      skipsAs (doc "fixture-grow" ".not-a-version")
          "the registry document's version is not an npm version" &&
        skipsAs (doc "fixture-grow" "7.0.0") "the registry names version 7.0.0"
          "npm:fixture-grow@1.2.3" "fixture-grow/1.2.3" &&
        skipsAs (doc "fixture-grow" long)
          ("npm:fixture-grow@" ++ long ++ " is not a valid profile id")),
    ("grow next: I2 — dist.tarball: absent, another host, http, a host that only begins alike",
      fun _ =>
      skipsAs ("{\"dist\":{\"integrity\":\"" ++ sri ++ "\"},\"name\":\"fixture-grow\"," ++
            "\"version\":\"1.2.3\"}")
          "the registry document has no dist.tarball" &&
        ["https://evil.example/f.tgz", "http://registry.npmjs.org/f.tgz",
            "https://registry.npmjs.org.evil/f.tgz"].all fun t =>
          skipsAs (doc "fixture-grow" "1.2.3" t)
            "dist.tarball is not under https://registry.npmjs.org/"),
    ("grow next: I2 — dist.integrity: absent, two tokens, no padding, non-canonical bits, one " ++
        "byte, another algorithm; the canonical token picks",
      fun _ =>
      let tok (i : String) : String := doc "fixture-grow" "1.2.3" (integrity := i)
      skipsAs ("{\"dist\":{\"tarball\":\"" ++ tgz "fixture-grow" "1.2.3" ++ "\"}," ++
            "\"name\":\"fixture-grow\",\"version\":\"1.2.3\"}")
          "the registry document has no dist.integrity" &&
        skipsAs (tok (sri ++ " " ++ sri)) tokenCause &&
        skipsAs (tok ("sha512-" ++ aChars 86)) tokenCause &&
        skipsAs (tok ("sha512-" ++ aChars 85 ++ "B==")) tokenCause &&
        skipsAs (tok ("sha512-" ++ aChars 2 ++ "==")) tokenCause &&
        skipsAs (tok ("sha256-" ++ aChars 43 ++ "=")) tokenCause &&
        picks (doc "fixture-grow" "1.2.3")),
    ("grow next: I2 — outside J's profile: a repeated member, a fraction, an exponent, 2^53, 32 " ++
        "arrays inside the object; 2^53 − 1, 31 arrays + a string past 64 KiB pass",
      fun _ =>
      skipsAs
          ("{\"name\":\"fixture-grow\"," ++
            String.ofList ((doc "fixture-grow" "1.2.3").toList.drop 1))
          jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := ",\"x\":1.5")) jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := ",\"x\":1e3")) jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := ",\"x\":9007199254740992")) jsonCause &&
        skipsAs (doc "fixture-grow" "1.2.3" (extra := nest 32)) jsonCause &&
        picks (doc "fixture-grow" "1.2.3" (extra := ",\"x\":9007199254740991")) &&
        picks (doc "fixture-grow" "1.2.3" (extra := nest 31)) &&
        picks
          (doc "fixture-grow" "1.2.3"
            (extra := ",\"readme\":\"" ++ String.ofList (List.replicate 65537 'x') ++ "\""))),
    ("grow next: I1 + I5 + G1 + G2 — the registry URL, cap + time; the git argv + environment " ++
        "as the contract spells them",
      fun _ =>
      Registry.url ⟨"@s/p", some "1.0.0"⟩ == "https://registry.npmjs.org/@s%2fp/1.0.0" &&
        Registry.url ⟨"left-pad", none⟩ == "https://registry.npmjs.org/left-pad/latest" &&
        Registry.cap == 16777216 && Registry.secs == 60 && Registry.accepts == [200, 404] &&
        Base.args "/g" Base.mainArgs ==
          ["-c", "core.hooksPath=/dev/null", "--git-dir=/g/repo.git", "rev-parse", "--verify",
            "--quiet", "--end-of-options", "refs/heads/main^{commit}"] &&
        Base.listArgs "c" == ["ls-tree", "-l", "-z", "c", "--", "index.json"] &&
        Base.blobArgs "o" == ["cat-file", "blob", "o"] &&
        Base.env "/g/repo.git" (some "/usr/bin") ==
          ["PATH=/usr/bin", "LC_ALL=C", "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null",
            "GIT_TERMINAL_PROMPT=0", "GIT_ASKPASS=", "SSH_ASKPASS=", "HOME=/g/repo.git",
            "GIT_NO_REPLACE_OBJECTS=1"]),
    ("grow next: I5 + I7 — each staged answer read under the request's cap, 16,777,216 bytes",
      fun _ =>
      let n :=
        world ["npm:gone@2.3", "npm:fixture-grow"]
          [(reg "gone/2.3", gone), (reg "fixture-grow/latest", ok (doc "fixture-grow" "1.2.3"))]
      answerCaps n == [16777216, 16777216]),
    ("grow next: E4 + E5 — the skip + result lines the flows above do not reach",
      fun _ =>
      skipText (.admitted 3) == "admitted at attempt 3" &&
        skipText (.declined 4) == "declined at attempt 4" &&
        skipText (.backoff 1800000000) == "in backoff until 2027-01-15T08:00:00Z" &&
        resText 0 (.budget (.budget 2 4)) == "NOTHING TO DO: budget (2 of 4 minutes used today)" &&
        resText 0 (.none 0 2) == "NOTHING TO DO: no eligible candidate (0 queued, 2 ranked)")]

end GrowNextT

namespace GrowStatusT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Overview

/-- A commit of 40 equal hex digits + its text. -/
def cOf (d : Fin 16) : Ids.Commit := ⟨List.replicate 40 d, by simp⟩

def hx (d : Fin 16) : String := toString (cOf d)

/-- Attempt n (npm:p<n>@1.0.0), ended r at t with tip tip; started 1799990000, charged 5. -/
def endA (n : Nat) (r : Grow.Result) (t : Nat) (tip : Option Ids.Commit := some (cOf 10))
    (adm : Option Rec := none) (inputs : List Input := []) (files : List Rec := [])
    (started : Nat := 1799990000) : Attempt :=
  ⟨cOf 12, some ⟨adm, t, 5, none, r, tip⟩, files, inputs, started + 600, n, none, none, 10,
    .ranking, started, [], s!"npm:p{n}@1.0.0"⟩

/-- An open attempt n started at started, its lease lease, 10 minutes reserved. -/
def openA (n started lease : Nat) : Attempt :=
  ⟨cOf 12, none, [], [], lease, n, none, none, 10, .ranking, started, [], s!"npm:p{n}@1.0.0"⟩

def stOf (as : List Attempt) (next : Nat) : State := ⟨as, next, 1, [], none⟩

def refsOf (s : String) : List Refs.Ref := (Refs.read s.toUTF8).getD []

/-- One ref listing line: 40 hex digits d, then refs/heads/<name>. -/
def rl (d : Fin 16) (name : String) : String := hx d ++ " refs/heads/" ++ name ++ "\n"

def repoOf (main : Option String) (refs merged : String) : Repo :=
  .read main (refsOf refs) (refsOf merged)

def now0 : Nat := 1800000000

def seenOf (repo : Repo := .absent) (attempts : Dir := .absent) (dirs : List Dirs := [])
    (now : Nat := now0) : Seen := ⟨now, 1073741824, repo, attempts, dirs⟩

def outOf (st : State) (s : Seen) : List String :=
  (render "/g" (judge Config.defaults st none s)).out

def errOf (st : State) (s : Seen) : List String × UInt32 :=
  let o := render "/g" (judge Config.defaults st none s)
  (o.err, o.code)

def ent (name : String) (kind : Phase.Kind := .regular) (bytes : Nat := 0) : DirEntry :=
  ⟨name.toUTF8.data.toList, kind, bytes⟩

def dirsOf (inputs record files : Dir) : Dirs := ⟨inputs, record, files⟩

def e1 : Attempt := endA 1 .admitted 1799999000

def stored (name : String) (bytes : Nat) : Input := .stored 1799990000 bytes name (hx 0) "u"

/-- A status run's scripted world: the root's + repo.git's kinds, the files, the clock, the free
space, the three git reads, the listings by path (absent unless named). -/
structure W where
  root : RootKind := .dir
  repo : RootKind := .absent
  config : FvdepCore.Project.FileObs := .absent
  state : FvdepCore.Project.FileObs := .absent
  now : Nat := 1800000000
  free : Except String Nat := .ok 1073741824
  main : Grow.GitObs := GrowNextT.ran 1
  refs : Grow.GitObs := GrowNextT.ran 0
  merged : Grow.GitObs := GrowNextT.ran 0
  dirs : List (List String × Listing) := []

def answer (w : W) : FvdepCore.Eff → FvdepCore.Response
  | .grow .setting => .grow (.setting (some "/g"))
  | .grow (.examine p) => .grow (.examine (if p == "/g" then w.root else w.repo))
  | .grow .now => .grow (.now w.now)
  | .grow (.free _) => .grow (.free w.free)
  | .grow (.git _ args _ _) =>
    .grow
      (.git
        (match args.drop 3 with
        | "rev-parse" :: _ => w.main
        | "for-each-ref" :: m :: _ => if m.startsWith "--merged=" then w.merged else w.refs
        | _ => w.refs))
  | .grow (.list _ rel _) => .grow (.listed ((w.dirs.lookup rel).getD .absent))
  | .file _ "config.toml" _ => .file w.config
  | .file _ "state.json" _ => .file w.state
  | .file _ _ _ => .file .absent
  | _ => .done

def name : FvdepCore.Eff → String
  | .grow (.list r rel c) => "list " ++ r ++ " " ++ "/".intercalate rel ++ s!" {c}"
  | .grow (.examine p) => "examine " ++ p
  | e => GrowNextT.name e

def run (w : W) : List String × Option UInt32 :=
  let (es, r) := GrowQueueT.trace (answer w) 4000 (Overview.plan GrowRankT.sha)
  (es.map name, r)

def writes (w : W) : List String × Option UInt32 :=
  let (es, r) := run w
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run stopped on stderr's one line, stdout empty, exit 2. -/
def stops (w : W) (line : String) : Bool := writes w == (["err " ++ line ++ "\n"], some 2)

def gitP : String := GrowNextT.gitPre

def gRefs : String :=
  gitP ++ "for-each-ref --format=%(objectname) %(refname) --end-of-options refs/heads/attempt/ " ++
    "refs/heads/admitted/ 16777216 60"

def gMerged (h : String) : String :=
  gitP ++ "for-each-ref --merged=" ++ h ++ " --format=%(objectname) %(refname) --end-of-options " ++
    "refs/heads/admitted/ 16777216 60"

def openBytes : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf GrowNextT.openSt)

/-- S4-valid: attempt 1 ended `admitted` at 1799999761 (started 1799999700 from queue entry 1), its
admission recorded (7 bytes); next 2, the queue empty. -/
def admBytes : FvdepCore.Project.FileObs :=
  match FvdepCore.Ids.Commit.parse GrowNextT.c40 with
  | none => .absent
  | some cm =>
    .bytes
      (GrowQueueT.bytesOf
        ⟨[⟨cm, some ⟨some ⟨7, "admission.txt", String.ofList (List.replicate 64 'a')⟩, 1799999761,
                2, none, .admitted, some cm⟩, [], [], 1800000300, 1, some 1, none, 10, .queue,
              1799999700, [], "npm:a@1.0.0"⟩],
          2, 2, [], none⟩)

def rd (why : String) : String := "io: the growth repository /g/repo.git could not be read: " ++ why

def cases : List (String × (Unit → Bool)) :=
  [("grow status: G4 — a verdict per reading: no repository, admitted/<n> absent or at another " ++
        "object = lost; no main = unmerged; the merged listing at the tip = merged, at another " ++
        "object = lost, without it = unmerged; no recorded tip = lost; admitted/01 ≠ admitted/1",
      fun _ =>
      let t := rl 10 "admitted/1"
      verdict .absent now0 e1 == .lost && verdict (repoOf none "" "") now0 e1 == .lost &&
        verdict (repoOf none (rl 11 "admitted/1") "") now0 e1 == .lost &&
        verdict (repoOf none t "") now0 e1 == .unmerged 1000 &&
        verdict (repoOf (some (hx 13)) t t) now0 e1 == .merged (hx 13) &&
        verdict (repoOf (some (hx 13)) t (rl 11 "admitted/1")) now0 e1 == .lost &&
        verdict (repoOf (some (hx 13)) t "") now0 e1 == .unmerged 1000 &&
        verdict (repoOf none t "") now0 (endA 1 .admitted 1799999000 (tip := none)) == .lost &&
        verdict (repoOf none (rl 10 "admitted/01") "") now0 e1 == .lost),
    ("grow status: C4 — the lines in order: the budget (the live attempt's reservation named), " ++
        "the open attempt, the latest ends, the repository, G4's lines, the queue, " ++
        "the snapshot, " ++
        "the free space",
      fun _ =>
      let st :=
        stOf
          [endA 1 .admitted 1799999000, endA 2 .refused 1799999500,
            openA 3 1799999700 1800000300]
          4
      let s :=
        seenOf
          (repoOf (some (hx 13)) (rl 10 "admitted/1" ++ rl 12 "attempt/3") (rl 10 "admitted/1"))
      outOf st s ==
        ["budget 20/480 minutes today (10 reserved by attempt 3)",
          "attempt 3 (npm:p3@1.0.0) is live until 2027-01-15T08:05:00Z",
          "attempt 2 (npm:p2@1.0.0) refused, started 2027-01-15T05:13:20Z, charged 5 minutes",
          "attempt 1 (npm:p1@1.0.0) admitted, started 2027-01-15T05:13:20Z, charged 5 minutes",
          "growth repository /g/repo.git at main dddddddddddd",
          "attempt 1 (npm:p1@1.0.0) merged into main dddddddddddd", "queue 0 entries",
          "no ranking snapshot", "free 1024 MiB on /g"]),
    ("grow status: C4 + F2 — an expired open attempt: its cutoff line, its reservation counted " ++
        "unnamed; a live one without attempt/<n>: the missing line; no main; no repository",
      fun _ =>
      let expired :=
        outOf (stOf [openA 1 1799999000 1799999600] 2)
          (seenOf (repoOf none (rl 12 "attempt/1") ""))
      let missing := outOf (stOf [openA 1 1799999700 1800000300] 2) (seenOf)
      expired.take 3 ==
          ["budget 10/480 minutes today",
            "attempt 1 (npm:p1@1.0.0) passed its cutoff at 2027-01-15T07:53:20Z: the next " ++
              "committing start records it superseded",
            "growth repository /g/repo.git has no main"] &&
        missing.take 4 ==
          ["budget 10/480 minutes today (10 reserved by attempt 1)",
            "attempt 1 (npm:p1@1.0.0) is live until 2027-01-15T08:05:00Z", "attempt/1 is missing",
            "no growth repository at /g/repo.git"]),
    ("grow status: C4 + G4 — the 10 latest ends, newest first; G4's lines = those + an older " ++
        "unmerged one (an older merged one omitted); drafted = merged (preview); the oldest " ++
        "unmerged age",
      fun _ =>
      let as :=
        (List.range 12).map fun k =>
          endA (k + 1) (if k == 11 then .drafted else .admitted) (1799990000 + 100 * (k + 1))
      let all := String.join ((List.range 12).map fun k => rl 10 s!"admitted/{k + 1}")
      let merged := rl 10 "admitted/1" ++ rl 10 "admitted/12"
      let o := outOf (stOf as 13) (seenOf (repoOf (some (hx 13)) all merged))
      let ends := o.filter fun l => l.endsWith "charged 5 minutes"
      let marks := o.filter fun l => l.startsWith "attempt " && (l.splitOn "merged").length > 1
      ends.length == 10 &&
          ends.head? ==
            some
              ("attempt 12 (npm:p12@1.0.0) drafted, started 2027-01-15T05:13:20Z, " ++
                "charged 5 minutes") &&
          marks.length == 11 &&
          marks.head? ==
            some ("attempt 12 (npm:p12@1.0.0) merged (preview) into main " ++ "dddddddddddd") &&
          marks.getLast? == some "attempt 2 (npm:p2@1.0.0) not merged, admitted 2 hours ago" &&
          mergeLine (endA 3 .drafted 1799999000, .unmerged 1000) ==
            "attempt 3 (npm:p3@1.0.0) not merged, admitted 16 minutes ago" &&
        o.contains "oldest unmerged 2 hours"),
    ("grow status: F3 — orphans: attempts/<n> ≥ next (canonical, any kind, ascending n); " ++
        "unnamed inputs/, record/ + record/files/ entries (name byte order); refs attempt/<n> ≥ " ++
        "next, then admitted/<n> not ended admitted or drafted (ascending n)",
      fun _ =>
      let a1 :=
        endA 1 .admitted 1799999000 (adm := some ⟨0, "admission.txt", hx 0⟩)
          (inputs := [stored "registry.json" 3, .absent "gone" 1799990000 "source.tar.gz" none])
          (files := [⟨4, "transcript.jsonl", hx 0⟩])
      let a2 := endA 2 .declined 1799999500 (tip := none)
      let attempts :=
        Dir.entries
          [ent "1" .directory, ent "10" .directory, ent "07", ent "x", ent ".tmp", ent "5",
            ent "4" .link, ent "2" .directory]
      let d1 :=
        dirsOf
          (.entries [ent "zzz", ent "registry.json" .regular 3, ent "source.tar.gz", ent "aaa"])
          (.entries [ent "files" .directory, ent "admission.txt", ent "extra"])
          (.entries [ent "transcript.jsonl" .regular 4, ent "help.md"])
      let d2 := dirsOf (.entries []) (.entries [ent "admission.txt"]) .absent
      let refs :=
        rl 10 "attempt/1" ++ rl 10 "attempt/10" ++ rl 10 "attempt/5" ++ rl 10 "attempt/04" ++
            rl 10 "attempt/4" ++
            rl 10 "admitted/1" ++ rl 10 "admitted/2" ++ rl 10 "admitted/9" ++ rl 10 "admitted/x"
      let o := outOf (stOf [a1, a2] 4) (seenOf (repoOf none refs "") attempts [d1, d2])
      o.filter (·.startsWith "orphan") ==
        ["orphan /g/attempts/4", "orphan /g/attempts/5", "orphan /g/attempts/10",
          "orphan /g/attempts/1/inputs/aaa", "orphan /g/attempts/1/inputs/source.tar.gz",
          "orphan /g/attempts/1/inputs/zzz", "orphan /g/attempts/1/record/extra",
          "orphan /g/attempts/1/record/files/help.md", "orphan /g/attempts/2/record/admission.txt",
          "orphan ref refs/heads/attempt/4", "orphan ref refs/heads/attempt/5",
          "orphan ref refs/heads/attempt/10",
          "orphan ref refs/heads/admitted/2", "orphan ref refs/heads/admitted/9"] &&
        (errOf (stOf [a1, a2] 4) (seenOf (repoOf none refs "") attempts [d1, d2])).2 == 0),
    ("grow status: F3 — a damaged record per cause: another size, a link, missing, below a " ++
        "non-directory, a directory, a special file; its directory absent; stderr lines, exit 2",
      fun _ =>
      let a :=
        endA 1 .admitted 1799999000 (adm := some ⟨7, "admission.txt", hx 0⟩)
          (inputs := [stored "registry.json" 3, stored "package.tgz" 3, stored "x" 3])
          (files := [⟨4, "t", hx 0⟩, ⟨4, "u", hx 0⟩, ⟨4, "v", hx 0⟩])
      let d :=
        dirsOf (.entries [ent "registry.json" .regular 4, ent "package.tgz" .link]) .notDir
          (.entries [ent "t" .directory, ent "u" .fifo, ent "v" .regular 4])
      let pre := "damaged record: /g/attempts/1/"
      errOf (stOf [a] 2) (seenOf .absent (.entries []) [d]) ==
          ([pre ++ "inputs/registry.json: holds 4 bytes, the state records 3",
              pre ++ "inputs/package.tgz: is a link", pre ++ "inputs/x: does not exist",
              pre ++ "record/admission.txt: lies below a link or a non-directory",
              pre ++ "record/files/t: is a directory",
              pre ++ "record/files/u: is not a regular file"],
            2) &&
        (errOf (stOf [a] 2)
                (seenOf .absent (.entries []) [dirsOf .absent .absent .absent])).1.head? ==
          some (pre ++ "inputs/registry.json: does not exist")),
    ("grow status: C4 — ages: minutes below 2 hours, hours below 48, then days; one = singular",
      fun _ =>
      ageText 59 == "0 minutes" && ageText 60 == "1 minute" && ageText 7199 == "119 minutes" &&
        ageText 7200 == "2 hours" && ageText 172799 == "47 hours" && ageText 172800 == "2 days"),
    ("grow status: G4 — the ref listing read exactly: lines of 40 lowercase hex, SP, a " ++
        "refs/heads/ name of bytes above the space but DEL; anything else refused",
      fun _ =>
      let rd (s : String) := Refs.read s.toUTF8
      let raw (bs : Array UInt8) := Refs.read ((hx 10 ++ " refs/heads/").toUTF8 ++ ⟨bs⟩)
      Refs.read ByteArray.empty == some [] &&
        (rd (rl 10 "attempt/1" ++ rl 11 "admitted/2")).map (·.length) == some 2 &&
        rd (hx 10 ++ " refs/heads/attempt/1") == none &&
        rd (String.ofList (List.replicate 40 'A') ++ " refs/heads/x\n") == none &&
        rd (String.ofList (List.replicate 39 'a') ++ " refs/heads/x\n") == none &&
        rd (hx 10 ++ " refs/tags/x\n") == none && rd (hx 10 ++ " refs/heads/a b\n") == none &&
        rd (hx 10 ++ " refs/heads/a\tb\n") == none && rd (hx 10 ++ " refs/heads/a\r\n") == none &&
        rd (hx 10 ++ "  refs/heads/a\n") == none && rd (hx 10 ++ "\trefs/heads/a\n") == none &&
        raw #[0x61, 0x7f, 10] == none &&
        (raw #[0xc3, 0xa9, 10]).isSome && (raw #[0xff, 10]).isSome),
    ("grow status: F3 + G4 — growth's names: canonical decimals ≥ 1, attempt/ + admitted/ alone",
      fun _ =>
      let b (s : String) := s.toUTF8.data.toList
      Refs.decimal (b "1") == some 1 && Refs.decimal (b "10") == some 10 &&
        Refs.decimal (b "0") == none && Refs.decimal (b "01") == none &&
        Refs.decimal (b "") == none && Refs.decimal (b "1a") == none &&
        Refs.ours (b "refs/heads/attempt/12") == some (.attempt, 12) &&
        Refs.ours (b "refs/heads/admitted/3") == some (.admitted, 3) &&
        Refs.ours (b "refs/heads/attempt/0") == none &&
        Refs.ours (b "refs/heads/attempt/3/x") == none &&
        Refs.ours (b "refs/heads/attemptx/3") == none && Refs.ours (b "refs/heads/main") == none),
    ("grow status: F3 — an orphan's name that is no UTF-8 text shows U+FFFD per byte ≥ 128",
      fun _ =>
      orphanLine "/g" (.path ["attempts", "1", "inputs"] [0xff, 0x41]) ==
          "orphan /g/attempts/1/inputs/�A" &&
        orphanLine "/g" (.ref [0x72, 0xc3, 0xa9]) == "orphan ref ré"),
    ("grow status: C4 — the oldest unmerged age = the largest; at its lease an open attempt " ++
        "has passed its cutoff; the snapshot line names its digest, count, period + fetch",
      fun _ =>
      let as :=
        [endA 1 .admitted (now0 - 3 * 3600), endA 2 .admitted (now0 - 3600),
          openA 3 (now0 - 600) now0]
      let o :=
        outOf (stOf as 4)
          (seenOf (repoOf none (rl 10 "admitted/1" ++ rl 10 "admitted/2" ++ rl 12 "attempt/3") ""))
      let snap : Snapshot :=
        ⟨[⟨5, "a"⟩, ⟨3, "b"⟩], 1700000000, "2026-07-13", "2026-07-07", "ecosyste.ms"⟩
      let withSnap :=
        (render "/g"
            (judge Config.defaults { stOf [] 1 with ranking := some (hx 14) } (some snap)
              (seenOf))).out
      o.contains "oldest unmerged 3 hours" &&
          o.contains
            ("attempt 3 (npm:p3@1.0.0) passed its cutoff at 2027-01-15T08:00:00Z: the next " ++
              "committing start records it superseded") &&
          o.head? == some "budget 20/480 minutes today" &&
        withSnap.contains
          "snapshot eeeeeeeeeeee: 2 ranked, 2026-07-07..2026-07-13, fetched 2023-11-14T22:13:20Z"),
    ("grow status: S1 — an absent root = its one line, exit 0, nothing created (the setting + " ++
        "one lstat)",
      fun _ =>
      run { root := .absent } ==
        (["setting", "examine /g", "out no growth state at /g\n"], some 0)),
    ("grow status: C4 — the empty state, no repository: the reads in order, the report, exit 0",
      fun _ =>
      run {} ==
        (["setting", "examine /g", "file /g/state.json", "file /g/config.toml", "now", "free /g",
            "examine /g/repo.git", "list /g attempts 1048576",
            "out budget 0/480 minutes today\nno growth repository at /g/repo.git\n" ++
              "queue 0 entries\nno ranking snapshot\nfree 1024 MiB on /g\n"],
          some 0)),
    ("grow status: G4 — no main: rev-parse + the ref listing alone; main: + the merged listing " ++
        "(argv as G4 spells them)",
      fun _ =>
      let gits (w : W) := (run w).1.filter (·.startsWith "git ")
      gits { repo := .dir } == [GrowNextT.gMain, gRefs] &&
        gits { repo := .dir, main := GrowNextT.ran 0 (hx 13 ++ "\n") } ==
          [GrowNextT.gMain, gRefs, gMerged (hx 13)] &&
        gits { repo := .other } == [GrowNextT.gMain, gRefs]),
    ("grow status: C4 — every unread fact stops the run: stderr's line, stdout empty, exit 2",
      fun _ =>
      let main := GrowNextT.ran 0 (hx 13 ++ "\n")
      stops { free := .error "EIO" } "io: the free space of /g could not be read: EIO" &&
        stops { repo := .dir, main := GrowNextT.ran 128 "" "fatal: bad\n" } (rd "fatal: bad") &&
        stops { repo := .dir, refs := GrowNextT.ran 0 "junk\n" }
          (rd "git printed an unexpected ref listing") &&
        stops { repo := .dir, refs := .ran (some 0) false .empty true .empty }
          (rd "git printed more than its output bound") &&
        stops { repo := .dir, main, merged := GrowNextT.ran 129 "" "error: not a commit\n" }
          (rd "error: not a commit") &&
        stops { repo := .dir, refs := GrowNextT.ran 2 "" "" } (rd "git exited with 2") &&
        stops { dirs := [(["attempts"], .over)] }
          "io: /g/attempts holds more than 1048576 entries" &&
        stops { dirs := [(["attempts"], .fault "EACCES")] }
          "io: /g/attempts could not be listed: EACCES" &&
        stops { state := openBytes, dirs := [(["attempts", "1", "inputs"], .over)] }
          "io: /g/attempts/1/inputs holds more than 4096 entries" &&
        stops { state := openBytes, now := 1799999000 }
          "io: the clock reads 1799999000, before the state's latest time 1799999700" &&
        match readState (.bytes "{}".toUTF8) with
        | .damaged why => stops { state := .bytes "{}".toUTF8 } (damagedText "/g" why)
        | _ => false),
    ("grow status: F3 — each state attempt's three listings, in order, after attempts/",
      fun _ =>
      (run { state := openBytes }).1.filter (·.startsWith "list ") ==
        ["list /g attempts 1048576", "list /g attempts/1/inputs 4096",
          "list /g attempts/1/record 4096", "list /g attempts/1/record/files 4096"]),
    ("grow status: F3 — a listing answering not-a-directory stays apart from an absent one: " ++
        "the recorded file below it lies below one (exit 2), else it does not exist",
      fun _ =>
      let w (d : Listing) : W := { state := admBytes, dirs := [(["attempts", "1", "record"], d)] }
      let pre := "err damaged record: /g/attempts/1/record/admission.txt: "
      (match admBytes with
        | .bytes b => !b.isEmpty
        | _ => false) &&
          (writes (w .notDir)).1.contains (pre ++ "lies below a link or a non-directory\n") &&
          (writes (w .notDir)).2 == some 2 &&
        (writes (w .absent)).1.contains (pre ++ "does not exist\n"))]

end GrowStatusT

namespace GrowStartT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Start

/-- The registry document's gitHead (40 hex digits). -/
def head40 : String := String.ofList (List.replicate 40 'a')

/-- The source archive's URL of repository o/r at `head40`. -/
def codeloadU : String := "https://codeload.github.com/o/r/tar.gz/" ++ head40

/-- A registry document of npm:fixture-grow@1.2.3 with a gitHead + the repository member `repo`
(its JSON text). -/
def gdoc (repo : String := "\"github:o/r\"") : String :=
  GrowNextT.doc "fixture-grow" "1.2.3"
    (extra := ",\"gitHead\":\"" ++ head40 ++ "\",\"repository\":" ++ repo)

/-- The digest the tests' SHA-512 returns: the canonical token's (64 zero bytes). -/
def z128 : String := String.ofList (List.replicate 128 '0')

def tgz : String := GrowNextT.tgz "fixture-grow" "1.2.3"

def regU : String := GrowNextT.reg "fixture-grow/latest"

/-- The routes of a complete start: the document, the package (PKG), the source (SRC). -/
def routesOf (doc : String := gdoc) : List (String × GrowRankT.Rt) :=
  [(regU, GrowNextT.ok doc), (tgz, GrowNextT.ok "PKG"), (codeloadU, GrowNextT.ok "SRC")]

/-- The queue state of npm:fixture-grow (+ more targets), as its canonical bytes. -/
def qb (targets : List String := ["npm:fixture-grow"]) : FvdepCore.Project.FileObs :=
  .bytes (GrowQueueT.bytesOf (GrowNextT.qst targets))

/-- A start run's scripted world: the state's successive reads (each round's, each commit's), the
clock's successive readings, the three base reads, the ref listing, the ref updates, the staging,
the free space, the lock, the replace, the attempt's removal + its file writes, the registry's +
the archives' answers by URL. -/
structure Sw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [qb, qb]
  snap : FvdepCore.Project.FileObs := .absent
  nows : List Nat := [1800000000, 1800000000]
  main : Grow.GitObs := GrowNextT.m0
  list : Grow.GitObs := GrowNextT.l0
  blob : Grow.GitObs := .ran (some 0) false GrowNextT.base1 false .empty
  refs : Grow.GitObs := GrowNextT.ran 0
  update : Grow.GitObs := GrowNextT.ran 0
  staged : Except String String := .ok "7-0"
  free : Except String Nat := .ok 1099511627776
  lock : LockObs := .held
  put : Except String Unit := .ok ()
  removal : Except String Unit := .ok ()
  files : Except String Unit := .ok ()
  routes : List (String × GrowRankT.Rt) := routesOf

/-- The trace's cursor: the next state read, the next clock reading, the last URL requested. -/
structure Cur where
  st : Nat := 0
  now : Nat := 0
  url : String := ""

def answer (w : Sw) (c : Cur) : FvdepCore.Eff → FvdepCore.Response × Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.git _ args _ _) =>
    let o :=
      match args.drop 3 with
      | "rev-parse" :: _ => w.main
      | "ls-tree" :: _ => w.list
      | "cat-file" :: _ => w.blob
      | "for-each-ref" :: _ => w.refs
      | _ => w.update
    (.grow (.git o), c)
  | .grow (.stage _) => (.grow (.staged w.staged), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.lock _) => (.grow (.lock w.lock), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow (.remove _ _) => (.grow (.written w.removal), c)
  | .grow (.put _ _ _ _) => (.grow (.written w.files), c)
  | .grow (.http url _ _ _) =>
    match w.routes.lookup url with
    | some r =>
      (.grow (.http (.ran r.exit r.killed r.status.toUTF8 r.err.toUTF8)), { c with url := url })
    | none =>
      (.grow (.http (.ran (some 97) false "000".toUTF8 "no route".toUTF8)), { c with url := url })
  | .grow _ => (.grow (.written (.ok ())), c)
  | .file _ "config.toml" _ => (.file w.config, c)
  | .file _ "state.json" _ => (.file (w.states.getD c.st .absent), { c with st := c.st + 1 })
  | .file _ "answer" _ =>
    match w.routes.lookup c.url with
    | some r =>
      (.file
          (if r.over then .tooLarge
          else
            match r.body with
            | some b => .bytes b
            | none => .absent),
        c)
    | none => (.file .absent, c)
  | .file _ _ _ => (.file w.snap, c)
  | _ => (.done, c)

def traceS {α : Type} (w : Sw) : Nat → Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

/-- An effect's name (an attempt's file: its path; a put: + its size). -/
def name : FvdepCore.Eff → String
  | .grow (.remove r rel) => "remove " ++ "/".intercalate (r :: rel)
  | .grow (.mkdir r rel) => "mkdir " ++ "/".intercalate (r :: rel)
  | .grow (.put r rel n b) => "putf " ++ "/".intercalate (r :: rel ++ [n]) ++ s!" {b.size}"
  | e => GrowNextT.name e

/-- `start` over SHA-256 + `sha512` (by default the canonical token's digest, `z128`). -/
def plan (sha512 : ByteArray → String := fun _ => z128) : Plan UInt32 :=
  Start.plan GrowRankT.sha sha512

def run (w : Sw) (sha512 : ByteArray → String := fun _ => z128) : List String × Option UInt32 :=
  let (es, r) := traceS w 4000 {} (plan sha512)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Sw) (sha512 : ByteArray → String := fun _ => z128) :
    List String × Option UInt32 :=
  let (es, r) := run w sha512
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Sw) (e : String) : Nat := ((run w).1.filter (· == e)).length

/-- The state the run replaced, decoded. -/
def written (w : Sw) : Option State :=
  ((traceS w 4000 {} (plan)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def gitP : String := GrowNextT.gitPre

def zeros : String := String.ofList (List.replicate 40 '0')

def refList : String :=
  gitP ++ "for-each-ref --format=%(objectname) %(refname) --end-of-options refs/heads/attempt/1 " ++
    "16777216 60"

def refCreate : String :=
  gitP ++ "update-ref --no-deref --end-of-options refs/heads/attempt/1 " ++ GrowNextT.c40 ++ " " ++
    zeros ++ " 4096 60"

def arch (u : String) : String := s!"http {u} 268435456 300 {GrowNextT.dir}"

/-- A3's lines for attempt 1 at the cutoff `t` (`r` minutes). -/
def attemptOut (t : String) (r : Nat) : String :=
  "out ATTEMPT 1 npm:fixture-grow@1.2.3\nbase " ++ GrowNextT.c40 ++
    "\nbranch refs/heads/attempt/1 in /g/repo.git\ninputs /g/attempts/1/inputs\n" ++
    s!"drop /g/attempts/1/drop\ncutoff {t} ({r} minutes)\n"

/-- The effects of a complete start over the default world (sizes: the document's, PKG, SRC). -/
def fullRun : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now", GrowNextT.gMain,
    GrowNextT.gList, GrowNextT.gBlob GrowNextT.base1.size, "free /g", "stage",
    GrowNextT.req regU, GrowNextT.ans, arch tgz, GrowNextT.ans, arch codeloadU, GrowNextT.ans,
    "unstage " ++ GrowNextT.dir, "lock /g/.fvdep-grow.lock", "file /g/state.json", "now",
    "free /g", "remove /g/attempts/1", "mkdir /g/attempts/1/inputs", "mkdir /g/attempts/1/drop",
    "mkdir /g/attempts/1/record",
    s!"putf /g/attempts/1/inputs/registry.json {gdoc.toUTF8.size}",
    "putf /g/attempts/1/inputs/package.tgz 3", "putf /g/attempts/1/inputs/source.tar.gz 3",
    refList, refCreate, "put", "sweep", "unlock /g/.fvdep-grow.lock",
    attemptOut "2027-01-15T12:00:00Z" 240]

/-- The S4 inputs a complete start records at the commit's reading `t` (the source: `src`). -/
def inputsAt (t : Nat) (src : Input) : List Input :=
  [.stored t gdoc.toUTF8.size "registry.json" (GrowRankT.sha gdoc.toUTF8) regU,
    .stored t 3 "package.tgz" (GrowRankT.sha "PKG".toUTF8) tgz, src]

def srcStored (t : Nat) : Input :=
  .stored t 3 "source.tar.gz" (GrowRankT.sha "SRC".toUTF8) codeloadU

/-- `s` holds `p` somewhere. -/
def has (s p : String) : Bool := (s.splitOn p).length > 1

/-- The repository forms (I3) as document members. -/
def urlFor (repo : FvdepCore.Json.Value) (head : String := head40) : Except String String :=
  Source.urlOf [("gitHead", .str head), ("repository", repo)]

def gives (e : Except String String) (u : String) : Bool :=
  match e with
  | .ok v => v == u
  | .error _ => false

def refuses (e : Except String String) (why : String) : Bool :=
  match e with
  | .ok _ => false
  | .error w => w == why

def cases : List (String × (Unit → Bool)) :=
  [("grow start: A3 — the state, the settings, the clock, G2's base, F1's floor, one staging, " ++
        "the request, the package + the source archive, the staging removed, A2's commit: the " ++
        "lock, the re-read state, the clock, the floor, the attempt's files, its ref, the " ++
        "state, the sweep, the unlock, the lines",
      fun _ => run {} == (fullRun, some 0)),
    ("grow start: A3 + I3 — the new attempt (queue, B2's reservation at the commit's reading), " ++
        "its stored inputs in I's order, next + 1, the queue kept",
      fun _ =>
      match written {} with
      | some st =>
        st.next == 2 && st.queue.length == 1 &&
          match st.attempts with
          | [a] =>
            a.n == 1 && a.reserved == 240 && a.lease == 1800014400 && a.started == 1800000000 &&
                a.queued == some 1 && a.target == "npm:fixture-grow@1.2.3" && a.ended == none &&
                  a.inputs == inputsAt 1800000000 (srcStored 1800000000)
          | _ => false
      | none => false),
    ("grow start: E5 — a live open attempt = busy (exit 2), no base read, staging or request",
      fun _ =>
      let w : Sw := { states := [.bytes (GrowQueueT.bytesOf GrowNextT.openSt)] }
      writes w ==
          (["err busy: attempt 1 (npm:a@1.0.0) is live until 2027-01-15T08:05:00Z\n"], some 2) &&
        (run w).1.all fun e => !e.startsWith "git " && e != "stage" && !e.startsWith "http "),
    ("grow start: A3 — next = 2^31 = exhausted before any other effect (no settings read)",
      fun _ =>
      let w : Sw :=
        { states :=
            [.bytes (GrowQueueT.bytesOf { GrowNextT.qst ["npm:a"] with next := 2147483648 })] }
      run w ==
        (["setting", "examine", "file /g/state.json", "err attempt numbers are exhausted\n"],
          some 2)),
    ("grow start: E5 — an empty queue + no snapshot = its line, exit 0, no base read",
      fun _ =>
      let w : Sw := { states := [qb []] }
      writes w == (["out NOTHING TO DO: no ranking snapshot and an empty queue\n"], some 0) &&
        (run w).1.all fun e => !e.startsWith "git " && e != "stage"),
    ("grow start: E2 — the resolve limit = the skips + its line, the staging removed, no lock",
      fun _ =>
      let w : Sw :=
        { config := .bytes "schema = 1\nresolve_limit = 1\n".toUTF8
          states := [qb ["npm:gone@2.3", "npm:fixture-grow"]]
          routes := (GrowNextT.reg "gone/2.3", GrowNextT.gone) :: routesOf }
      let (out, code) := writes w
      code == some 0 &&
        (match out with
          | [o] => has o "NOTHING TO DO: resolve limit 1 reached"
          | _ => false) &&
          count w "unstage /g/stage/7-0" == 1 && count w "lock /g/.fvdep-grow.lock" == 0 &&
            ((run w).1.filter (·.startsWith "http ")).length == 1),
    ("grow start: I3 — a package whose SHA-512 differs from the registry token = integrity " ++
        "mismatch (exit 2), the staging removed, no source request, no commit",
      fun _ =>
      writes {} (fun _ => "bad") == (["err fetch: " ++ tgz ++ ": integrity mismatch\n"], some 2) &&
        let es := (run {} (fun _ => "bad")).1
        es.contains ("unstage " ++ GrowNextT.dir) && !es.contains (arch codeloadU) &&
          !es.contains "lock /g/.fvdep-grow.lock"),
    ("grow start: I3 — a repository on another host = the source absent (why, no URL, no " ++
        "request); the attempt opens",
      fun _ =>
      let w : Sw := { routes := routesOf (gdoc "\"https://gitlab.com/o/r\"") }
      (writes w).2 == some 0 && !(run w).1.contains (arch codeloadU) &&
        match written w with
        | some st =>
          (st.attempts.map (·.inputs)).getLast? ==
            some
              ([.stored 1800000000 (gdoc "\"https://gitlab.com/o/r\"").toUTF8.size "registry.json"
                    (GrowRankT.sha (gdoc "\"https://gitlab.com/o/r\"").toUTF8) regU,
                  .stored 1800000000 3 "package.tgz" (GrowRankT.sha "PKG".toUTF8) tgz,
                  .absent Source.formText 1800000000 "source.tar.gz" none])
        | none => false),
    ("grow start: I3 — a source archive answered 302 = absent naming the fetch, the URL kept; " ++
        "the attempt opens",
      fun _ =>
      let w : Sw :=
        { routes :=
            [(regU, GrowNextT.ok gdoc), (tgz, GrowNextT.ok "PKG"),
              (codeloadU, { status := "302" })] }
      (writes w).2 == some 0 &&
        match written w with
        | some st =>
          match ((st.attempts.map (·.inputs)).getLast? : Option (List FvdepCore.Grow.Input)) with
          | some [_, _, .absent why 1800000000 "source.tar.gz" (some u)] =>
            u == codeloadU && has why "the source archive could not be fetched"
          | _ => false
        | none => false),
    ("grow start: A3 — the state changed under the commit = the lock released, a second round " ++
        "over fresh reads from the first one's answers (no second registry request); its commit " ++
        "opens the attempt",
      fun _ =>
      let x := qb ["npm:fixture-grow", "npm:other"]
      let w : Sw := { states := [qb, x, x, x], nows := [1800000000, 1800000000, 1800000000,
                        1800000000] }
      (writes w).1 == [attemptOut "2027-01-15T12:00:00Z" 240] && (writes w).2 == some 0 &&
        count w (GrowNextT.req regU) == 1 && count w (arch tgz) == 2 &&
          count w "lock /g/.fvdep-grow.lock" == 2 && count w "unlock /g/.fvdep-grow.lock" == 2),
    ("grow start: A3 — a second change = busy: the state changed during start (exit 2), no " ++
        "write",
      fun _ =>
      let x := qb ["npm:fixture-grow", "npm:other"]
      let y := qb ["npm:fixture-grow", "npm:other", "npm:third"]
      let w : Sw := { states := [qb, x, x, y], nows := [1800000000, 1800000000, 1800000000,
                        1800000000] }
      writes w == (["err busy: the state changed during start\n"], some 2) &&
        count w "put" == 0 && count w "unlock /g/.fvdep-grow.lock" == 2),
    ("grow start: A2 — a re-read state found damaged = io (exit 2), never a change",
      fun _ =>
      let w : Sw := { states := [qb, .tooLarge] }
      writes w ==
          (["err io: the growth state /g/state.json is damaged: state.json is over 16 MiB\n"],
            some 2) &&
        count w "stage" == 1 && count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: G1 — a leftover ref at attempt/1 deleted at its listed value, then created " ++
        "with the expected old value none",
      fun _ =>
      let old := String.ofList (List.replicate 40 'd')
      let w : Sw := { refs := GrowNextT.ran 0 (old ++ " refs/heads/attempt/1\n") }
      let es := (run w).1
      let del :=
        gitP ++ "update-ref --no-deref -d --end-of-options refs/heads/attempt/1 " ++ old ++
          " 4096 60"
      (writes w).2 == some 0 &&
        (es.dropWhile (· != refList)).take 3 == [refList, del, refCreate]),
    ("grow start: G1 — a listed ref of another name (below attempt/1) is no leftover: no " ++
        "delete, the create runs",
      fun _ =>
      let old := String.ofList (List.replicate 40 'd')
      let w : Sw := { refs := GrowNextT.ran 0 (old ++ " refs/heads/attempt/1/x\n") }
      let es := (run w).1
      (writes w).2 == some 0 && (es.dropWhile (· != refList)).take 2 == [refList, refCreate]),
    ("grow start: A2 — a failed removal of the leftover attempts/1 = io naming it (exit 2): no " ++
        "directory, file, ref or state written",
      fun _ =>
      let w : Sw := { removal := .error "busy" }
      writes w == (["err io: /g/attempts/1 could not be removed: busy\n"], some 2) &&
        count w "mkdir /g/attempts/1/inputs" == 0 && count w refList == 0 && count w "put" == 0 &&
          count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: A2 — a failed file write = io naming it (exit 2): no later file, ref or state",
      fun _ =>
      let w : Sw := { files := .error "full" }
      writes w ==
          (["err io: /g/attempts/1/inputs/registry.json could not be written: full\n"], some 2) &&
        count w "putf /g/attempts/1/inputs/package.tgz 3" == 0 && count w refList == 0 &&
          count w "put" == 0 && count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: A2 + B2 — the reservation is the commit's (B2 at its reading)",
      fun _ =>
      let w : Sw := { nows := [1800057500, 1800057540] }
      (writes w).1 == [attemptOut "2027-01-16T00:00:00Z" 1] &&
        match written w with
        | some st =>
          match st.attempts with
          | [a] => a.started == 1800057540 && a.reserved == 1 && a.lease == 1800057600
          | _ => false
        | none => false),
    ("grow start: A2 — B2 refusing at the commit's reading names the commit (exit 2)",
      fun _ =>
      let w : Sw := { nows := [1800057500, 1800057570] }
      writes w ==
        (["err start stopped at its commit: the UTC day ends in under a minute\n"], some 2)),
    ("grow start: A3 — a live open attempt at the commit's reading (the clock read below its " ++
        "lease after E5's takeover) = busy naming it (exit 2), nothing written",
      fun _ =>
      let ob := GrowQueueT.bytesOf GrowNextT.openSt
      let w : Sw :=
        { states := [.bytes ob, .bytes ob]
          nows := [1800000400, 1800000200]
          routes :=
            [(GrowNextT.reg "a/1.0.0", GrowNextT.ok (GrowNextT.doc "a" "1.0.0")),
              (GrowNextT.tgz "a" "1.0.0", GrowNextT.ok "PKG")] }
      writes w ==
          (["err busy: attempt 1 (npm:a@1.0.0) is live until 2027-01-15T08:05:00Z\n"], some 2) &&
        count w "put" == 0 && count w "remove /g/attempts/2" == 0 &&
          count w "unlock /g/.fvdep-grow.lock" == 1),
    ("grow start: A3 + I3 — the archives' origin check refuses a tarball off the registry " ++
        "(no request)",
      fun _ =>
      let d : Registry.Doc := ⟨"x".toUTF8, "https://evil.example/x.tgz", z128, []⟩
      let (es, r) :=
        traceS {} 100 {}
          (Start.archives GrowRankT.sha (fun _ => z128) "/d" { pkg := "x", ver := none } d)
      es.isEmpty &&
        match r with
        | some (.error o) =>
          o == refusal [Rank.fetchLine "https://evil.example/x.tgz" Start.originText]
        | _ => false),
    ("grow start: I3 — the repository forms → codeload at gitHead",
      fun _ =>
      gives (urlFor (.str "github:o/r")) codeloadU && gives (urlFor (.str "o/r")) codeloadU &&
        gives (urlFor (.str "https://github.com/o/r")) codeloadU &&
          gives (urlFor (.str "https://github.com/o/r.git")) codeloadU &&
            gives (urlFor (.str "git+https://github.com/o/r.git")) codeloadU &&
              gives (urlFor (.str "git://github.com/o/r.git")) codeloadU &&
                gives (urlFor (.obj [("url", .str "https://github.com/o/r")])) codeloadU),
    ("grow start: I3 — a final .git stays in <r> in the github: + <o>/<r> forms (the URL " ++
        "forms alone drop it)",
      fun _ =>
      let u := "https://codeload.github.com/o/r.git/tar.gz/" ++ head40
      gives (urlFor (.str "github:o/r.git")) u && gives (urlFor (.str "o/r.git")) u),
    ("grow start: I3 — no gitHead, a gitHead not 40 hex digits, no repository, another host, a " ++
        "dot-led owner, a URL past 2048 bytes = absent naming why",
      fun _ =>
      refuses (Source.urlOf [("repository", .str "o/r")]) Source.noHeadText &&
        refuses (urlFor (.str "o/r") (String.ofList (List.replicate 39 'a'))) Source.badHeadText &&
          refuses (Source.urlOf [("gitHead", .str head40)]) Source.noRepoText &&
            refuses (urlFor (.str "https://gitlab.com/o/r")) Source.formText &&
              refuses (urlFor (.str ".o/r")) Source.formText &&
                refuses (urlFor (.str (String.ofList (List.replicate 2100 'o') ++ "/r")))
                  Source.longText),
    ("grow start: A3 — the premise = the same read (absent again, or equal bytes)",
      fun _ =>
      sameObs .absent .absent && sameObs (.bytes "a".toUTF8) (.bytes "a".toUTF8) &&
        !sameObs (.bytes "a".toUTF8) (.bytes "b".toUTF8) && !sameObs .absent (.bytes "a".toUTF8) &&
          !sameObs (.bytes "a".toUTF8) .absent && !sameObs .tooLarge .tooLarge)]

end GrowStartT

namespace GrowInputT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Download

/-- The default input's URL (tester-16's form: its query kept whole in the record). -/
def stdU : String := "https://std.example.invalid/path/a:b,c!.txt?omit=query"

/-- An open attempt 1 for npm:a@1.0.0 (live until 1800000300) holding `ins` (+ an end `e`). -/
def stOf (ins : List Input := []) (e : Option End := none) : State :=
  { GrowNextT.openSt with
    attempts := GrowNextT.openSt.attempts.map fun a => { a with inputs := ins, ended := e } }

def sb (st : State := stOf) : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf st)

/-- A stored input of attempt 1 named `name`. -/
def inp (name : String) : Input :=
  .stored 1799999800 3 name (GrowRankT.sha "ABC".toUTF8) "https://x.example.invalid/a"

/-- `k` stored inputs named `1-x` … `k-x`. -/
def inps (k : Nat) : List Input := (List.range k).map fun i => inp s!"{i + 1}-x"

/-- An input run's scripted world: the state's reads (the preflight's, the commit's), the clock's
readings, each listing by its last component, the staging, the free space, the lock, a removal's
answer, the replace, the request's answer. -/
structure Iw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [sb, sb]
  nows : List Nat := [1800000000, 1800000100]
  inputs : Grow.Listing := .entries []
  record : Grow.Listing := .entries []
  files : Grow.Listing := .entries []
  staged : Except String String := .ok "7-0"
  free : Except String Nat := .ok 1099511627776
  lock : LockObs := .held
  removed : Except String Unit := .ok ()
  put : Except String Unit := .ok ()
  route : GrowRankT.Rt := GrowRankT.ok "STD"

/-- The trace's cursor: the next state read, the next clock reading. -/
structure Cur where
  st : Nat := 0
  now : Nat := 0

def answer (w : Iw) (c : Cur) : FvdepCore.Eff → FvdepCore.Response × Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.list _ rel _) =>
    let l :=
      match rel.getLast? with
      | some "inputs" => w.inputs
      | some "files" => w.files
      | _ => w.record
    (.grow (.listed l), c)
  | .grow (.stage _) => (.grow (.staged w.staged), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.lock _) => (.grow (.lock w.lock), c)
  | .grow (.remove _ _) => (.grow (.written w.removed), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow (.http _ _ _ _) =>
    (.grow (.http (.ran w.route.exit w.route.killed w.route.status.toUTF8 w.route.err.toUTF8)),
      c)
  | .grow _ => (.grow (.written (.ok ())), c)
  | .file _ "config.toml" _ => (.file w.config, c)
  | .file _ "state.json" _ => (.file (w.states.getD c.st .absent), { c with st := c.st + 1 })
  | .file _ "answer" _ =>
    (.file
        (if w.route.over then .tooLarge
        else
          match w.route.body with
          | some b => .bytes b
          | none => .absent),
      c)
  | .file _ _ _ => (.file .absent, c)
  | _ => (.done, c)

def traceS {α : Type} (w : Iw) : Nat → Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

/-- An effect's name (a listing: its path + cap). -/
def name : FvdepCore.Eff → String
  | .grow (.list r rel c) => "list " ++ "/".intercalate (r :: rel) ++ s!" {c}"
  | e => GrowStartT.name e

def run (w : Iw) (n : Nat := 1) (u : String := stdU) : List String × Option UInt32 :=
  let (es, r) := traceS w 400 {} (Download.plan GrowRankT.sha n u)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Iw) (n : Nat := 1) (u : String := stdU) : List String × Option UInt32 :=
  let (es, r) := run w n u
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Iw) (e : String) : Nat := ((run w).1.filter (· == e)).length

/-- The state the run replaced, decoded. -/
def written (w : Iw) : Option State :=
  ((traceS w 400 {} (Download.plan GrowRankT.sha 1 stdU)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def lk : String := "/g/.fvdep-grow.lock"

def dir : String := "/g/stage/7-0"

/-- The effects of a complete input over the default world. -/
def fullRun : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now",
    "list /g/attempts/1/inputs 4096", "list /g/attempts/1/record 4096",
    "list /g/attempts/1/record/files 4096", "free /g", "stage",
    s!"http {stdU} 67108864 300 {dir}", "file /g/stage/7-0/answer", "unstage " ++ dir,
    "lock " ++ lk, "file /g/state.json", "now", "free /g", "mkdir /g/attempts/1/inputs",
    "putf /g/attempts/1/inputs/1-abc.txt 3", "put", "sweep", "unlock " ++ lk,
    "out Input 1-abc.txt sha256 " ++ GrowRankT.sha "STD".toUTF8 ++ " (3 bytes)\n"]

/-- `input` stopped at the preflight: `line` on stderr (exit 2), no listing, staging or request. -/
def preStop (w : Iw) (line : String) (n : Nat := 1) : Bool :=
  writes w n == (["err " ++ line ++ "\n"], some 2) &&
    (run w n).1.all fun e => !e.startsWith "list " && e != "stage" && !e.startsWith "http "

/-- `input` stopped at the commit: `line` on stderr (exit 2), nothing written, the lock released. -/
def commitStop (w : Iw) (line : String) : Bool :=
  writes w == (["err " ++ line ++ "\n"], some 2) && count w "put" == 0 &&
    count w "mkdir /g/attempts/1/inputs" == 0 && count w ("unlock " ++ lk) == 1 &&
      count w s!"http {stdU} 67108864 300 {dir}" == 1

def cases : List (String × (Unit → Bool)) :=
  [("grow input: A7 — the state, the settings, the clock, the fence + the slots, F3's listings, " ++
        "F1's floor, one staging, the request, the staging removed, A2's commit: the lock, the " ++
        "re-read state, the clock, the floor, inputs/, the input, the state, the sweep, the " ++
        "unlock, the line",
      fun _ => run {} == (fullRun, some 0)),
    ("grow input: A7 — the input appended at the commit's reading (its size, SHA-256, the URL " ++
        "whole), nothing else changed",
      fun _ =>
      match written {} with
      | some st =>
        st == stOf [.stored 1800000100 3 "1-abc.txt" (GrowRankT.sha "STD".toUTF8) stdU]
      | none => false),
    ("grow input: A7 — the segment: the query + fragment stripped, the path's last segment, the " ++
        "name class, 100 bytes, `input` when empty",
      fun _ =>
      segOf stdU == "abc.txt" && segOf "https://h.example/x/" == "input" &&
        segOf "https://h.example" == "input" && segOf "https://h.example?x=a/b" == "input" &&
          segOf "https://h.example/a.txt#f/g" == "a.txt" &&
            segOf ("https://h.example/" ++ String.ofList (List.replicate 101 'x')) ==
              String.ofList (List.replicate 100 'x') &&
              nameOf 4 stdU == "4-abc.txt"),
    ("grow input: A7 — the next position = the attempt's inputs + 1",
      fun _ =>
      let w : Iw := { states := [sb (stOf (inps 3)), sb (stOf (inps 3))] }
      (writes w).1 ==
        ["out Input 4-abc.txt sha256 " ++ GrowRankT.sha "STD".toUTF8 ++ " (3 bytes)\n"]),
    ("grow input: A7 — a 17th input at the preflight = its line (exit 2), no request",
      fun _ =>
      preStop { states := [sb (stOf (inps 16))] } "io: attempt 1 holds 16 inputs"),
    ("grow input: A7 — the 16 slots filled before the commit = its line, nothing written",
      fun _ =>
      commitStop { states := [sb (stOf (inps 15)), sb (stOf (inps 16))] }
        "io: attempt 1 holds 16 inputs"),
    ("grow input: A4 — an unknown attempt = `no attempt <n>` (exit 2), no request",
      fun _ => preStop {} "no attempt 2" 2),
    ("grow input: A4 — an absent state (the root created) = `no attempt 1`",
      fun _ =>
      let w : Iw := { root := .absent, states := [.absent] }
      writes w == (["err no attempt 1\n"], some 2) && count w "mkroot" == 1),
    ("grow input: A4 — past the lease at the preflight = expired at the lease (exit 2), no " ++
        "request",
      fun _ =>
      preStop { nows := [1800000300] } "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"),
    ("grow input: A4 — the lease passing before the commit = expired, the fetch done, nothing " ++
        "written",
      fun _ =>
      commitStop { nows := [1800000000, 1800000300] }
        "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"),
    ("grow input: A4 — an ended attempt = ended <result>; a superseded one = superseded",
      fun _ =>
      preStop
          { states := [sb (stOf [] (some ⟨none, 1799999900, 5, some "why", .abandoned, none⟩))] }
          "attempt 1 is not live: ended abandoned" &&
        preStop
          { states := [sb (stOf [] (some ⟨none, 1800000300, 10, none, .superseded, none⟩))]
            nows := [1800000400, 1800000400] }
          "attempt 1 is not live: superseded"),
    ("grow input: I4 — HTTP 404 = the fetch line (exit 2), its answer never read, the staging " ++
        "removed, no commit",
      fun _ =>
      let w : Iw := { route := { status := "404" } }
      writes w == (["err fetch: " ++ stdU ++ ": HTTP 404\n"], some 2) &&
        count w ("file " ++ dir ++ "/answer") == 0 && count w ("unstage " ++ dir) == 1 &&
        count w ("lock " ++ lk) == 0),
    ("grow input: I4 — an answer past 64 MiB = the fetch line, no commit",
      fun _ =>
      let w : Iw := { route := { over := true } }
      writes w == (["err fetch: " ++ stdU ++ ": the answer passes 67108864 bytes\n"], some 2) &&
        count w ("lock " ++ lk) == 0),
    ("grow input: I4 — the answer read at 64 MiB in the staging",
      fun _ =>
      ((traceS {} 400 {} (Download.plan GrowRankT.sha 1 stdU)).1.filter fun
            | .file d "answer" c => d == dir && c == 67108864
            | _ => false).length ==
        1),
    ("grow input: F3 — a listing past its cap or a fault = io before any request",
      fun _ =>
      let stops (w : Iw) (l : String) : Bool :=
        writes w == (["err " ++ l ++ "\n"], some 2) &&
          (run w).1.all fun e => e != "stage" && !e.startsWith "http " && !e.startsWith "free "
      stops { inputs := .over } "io: /g/attempts/1/inputs holds more than 4096 entries" &&
        stops { files := .fault "EIO" } "io: /g/attempts/1/record/files could not be listed: EIO"),
    ("grow input: F3 — the attempt's unnamed files removed at the commit (a name not UTF-8 + " ++
        "the new input's own name kept), before inputs/ + the input",
      fun _ =>
      let w : Iw :=
        { inputs :=
            .entries [GrowStatusT.ent "junk", ⟨[255], .regular, 1⟩, GrowStatusT.ent "1-abc.txt"]
          record := .entries [GrowStatusT.ent "files", GrowStatusT.ent "x"]
          files := .entries [GrowStatusT.ent "y"] }
      let es := (run w).1
      (writes w).2 == some 0 &&
        es.filter (fun e => e.startsWith "remove " || e.startsWith "mkdir ") ==
          ["remove /g/attempts/1/inputs/junk", "remove /g/attempts/1/record/x",
            "remove /g/attempts/1/record/files/y", "mkdir /g/attempts/1/inputs"]),
    ("grow input: F3 — a removal's fault = io naming the path (exit 2), the input not put",
      fun _ =>
      let w : Iw := { inputs := .entries [GrowStatusT.ent "junk"], removed := .error "is a link" }
      writes w ==
          (["err io: /g/attempts/1/inputs/junk could not be removed: is a link\n"], some 2) &&
        count w "put" == 0 && count w ("unlock " ++ lk) == 1),
    ("grow input: A2 — another input landed before the commit = its position recomputed",
      fun _ =>
      let w : Iw := { states := [sb, sb (stOf [inp "1-other"])] }
      (writes w).1 ==
        ["out Input 2-abc.txt sha256 " ++ GrowRankT.sha "STD".toUTF8 ++ " (3 bytes)\n"]),
    ("grow input: A7 — the position counts attempt n's own inputs (another attempt's ignored)",
      fun _ =>
      let st0 := stOf (inps 3) (some ⟨none, 1799999900, 5, some "why", .abandoned, none⟩)
      let st : State :=
        { st0 with
          attempts := st0.attempts ++ (stOf []).attempts.map fun a => { a with n := 2 }
          next := 3 }
      match Download.decide Config.defaults 2 stdU "ABC".toUTF8 "h" ⟨.absent, .absent, .absent⟩ st
          1800000100 with
      | .write _ _ _ out => out == ["Input 1-abc.txt sha256 h (3 bytes)"]
      | _ => false),
    ("grow input: A7 — a name the attempt already holds = its line, nothing written",
      fun _ =>
      commitStop { states := [sb, sb (stOf [inp "2-abc.txt"])] }
        "io: attempt 1 already holds an input named 2-abc.txt"),
    ("grow input: S4 + B6 — a damaged state or a clock before the state's latest time = io, " ++
        "no listing",
      fun _ =>
      match readState (.bytes "x".toUTF8) with
      | .damaged why =>
        preStop { states := [.bytes "x".toUTF8] } (damagedText "/g" why) &&
          preStop { nows := [1799999000] }
            "io: the clock reads 1799999000, before the state's latest time 1799999700"
      | _ => false),
    ("grow input: F1 + F3 — the floor, the staging's fault + a busy lock",
      fun _ =>
      let (e1, c1) := writes { free := .ok 0 }
      let (e2, c2) := writes { staged := .error "EACCES" }
      c1 == some 2 && e1 == ["err io: /g has 0 MiB free, below the floor of 1024 MiB\n"] &&
        c2 == some 2 &&
          e2 == ["err io: a staging directory in /g/stage could not be created: EACCES\n"] &&
            writes { lock := .busy } == (["err busy: " ++ lk ++ "\n"], some 2) &&
              count { lock := .busy } ("unstage " ++ dir) == 1),
    ("grow input: F3 — a staging answer that is no plain name = internal (exit 2): no request, " ++
        "nothing removed",
      fun _ =>
      ["../x", "a/b", ".."].all fun s =>
        let w : Iw := { staged := .ok s }
        writes w == (["err internal: the staging answered outside its kind\n"], some 2) &&
          (run w).1.all fun e => !e.startsWith "http " && !e.startsWith "unstage ")]

end GrowInputT

namespace GrowFinishT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Finish

/-- Open attempt 1 of npm:a@1.0.0 (started 1799999700, live until 1800000300, queue entry 1)
holding the files `fs` (+ an end `e`). -/
def stOf (fs : List Rec := []) (e : Option End := none) : State :=
  { GrowNextT.openSt with
    attempts := GrowNextT.openSt.attempts.map fun a => { a with files := fs, ended := e } }

def sb (st : State := stOf) : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf st)

/-- A drop entry named `s` (its listed kind + size). -/
def de (s : String) (k : Nat := 3) (kind : FvdepCore.Phase.Kind := .regular) : DirEntry :=
  ⟨s.toUTF8.data.toList, kind, k⟩

/-- The file `s`'s record when its bytes are its name (the default world's reads). -/
def rc (s : String) : Rec := ⟨s.toUTF8.size, s, GrowRankT.sha s.toUTF8⟩

/-- A finish or attach run's scripted world: the state's reads (the preflight's, the commit's), the
clock's readings, each listing by its last component, each drop file's read by name (default: its
name's bytes), the free space, the lock, a removal's answer, the replace. -/
structure Fw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [sb, sb]
  nows : List Nat := [1800000000, 1800000100]
  inputs : Grow.Listing := .entries []
  record : Grow.Listing := .entries []
  files : Grow.Listing := .entries []
  drop : Grow.Listing := .entries [de "transcript.jsonl", de "help.md"]
  reads : String → FvdepCore.Project.FileObs := fun s => .bytes s.toUTF8
  free : Except String Nat := .ok 1099511627776
  lock : LockObs := .held
  removed : Except String Unit := .ok ()
  put : Except String Unit := .ok ()

def answer (w : Fw) (c : GrowInputT.Cur) : FvdepCore.Eff → FvdepCore.Response × GrowInputT.Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.list _ rel _) =>
    let l :=
      match rel.getLast? with
      | some "inputs" => w.inputs
      | some "files" => w.files
      | some "drop" => w.drop
      | _ => w.record
    (.grow (.listed l), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.lock _) => (.grow (.lock w.lock), c)
  | .grow (.remove _ _) => (.grow (.written w.removed), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow _ => (.grow (.written (.ok ())), c)
  | .file d n _ =>
    if d.endsWith "/drop" then (.file (w.reads n), c)
    else if n == "config.toml" then (.file w.config, c)
    else if n == "state.json" then
      (.file (w.states.getD c.st .absent), { c with st := c.st + 1 })
    else (.file .absent, c)
  | _ => (.done, c)

def traceS {α : Type} (w : Fw) : Nat → GrowInputT.Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

def decl : Mode := .decline "out of scope"

def run (w : Fw) (m : Mode := decl) (n : Nat := 1) : List String × Option UInt32 :=
  let (es, r) := traceS w 600 {} (Finish.plan GrowRankT.sha m n)
  (es.map GrowInputT.name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Fw) (m : Mode := decl) (n : Nat := 1) : List String × Option UInt32 :=
  let (es, r) := run w m n
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Fw) (e : String) (m : Mode := decl) : Nat := ((run w m).1.filter (· == e)).length

/-- The run's effects starting with `p`. -/
def countP (w : Fw) (p : String) (m : Mode := decl) : Nat :=
  ((run w m).1.filter (·.startsWith p)).length

/-- The state the run replaced, decoded. -/
def written (w : Fw) (m : Mode := decl) : Option State :=
  ((traceS w 600 {} (Finish.plan GrowRankT.sha m 1)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def lk : String := "/g/.fvdep-grow.lock"

def dd : String := "/g/attempts/1/drop"

/-- The effects of a complete `finish` over the default world (two new drop files). -/
def fullRun (out : String) : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now",
    "list /g/attempts/1/inputs 4096", "list /g/attempts/1/record 4096",
    "list /g/attempts/1/record/files 4096", "list /g/attempts/1/drop 4096",
    "file " ++ dd ++ "/help.md", "file " ++ dd ++ "/transcript.jsonl", "lock " ++ lk,
    "file /g/state.json", "now", "free /g", "mkdir /g/attempts/1/record/files",
    "putf /g/attempts/1/record/files/help.md 7",
    "putf /g/attempts/1/record/files/transcript.jsonl 16", "put", "sweep", "unlock " ++ lk, out]

/-- Stopped at the preflight: `line` on stderr (exit 2), no drop listing, no read, no lock. -/
def preStop (w : Fw) (line : String) (m : Mode := decl) (n : Nat := 1) : Bool :=
  writes w m n == (["err " ++ line ++ "\n"], some 2) &&
    (run w m n).1.all fun e => !e.startsWith ("list " ++ dd) && !e.startsWith ("file " ++ dd) &&
      !e.startsWith "lock "

/-- Stopped by R3 before the commit: `line` on stderr (exit 2), no lock, nothing written. -/
def dropStop (w : Fw) (line : String) (m : Mode := decl) : Bool :=
  writes w m == (["err " ++ line ++ "\n"], some 2) && countP w "lock " m == 0

/-- Stopped at the commit: `line` on stderr (exit 2), nothing written, the lock released. -/
def commitStop (w : Fw) (line : String) (m : Mode := decl) : Bool :=
  writes w m == (["err " ++ line ++ "\n"], some 2) && count w "put" m == 0 &&
    countP w "putf " m == 0 && countP w "mkdir " m == 0 && count w ("unlock " ++ lk) m == 1

def endAt (r : Grow.Result) (why : String) : End := ⟨none, 1800000100, 7, some why, r, none⟩

/-- `k` zero bytes (a push loop: no boxed array). -/
def zeros (k : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for _ in [0:k] do
    b := b.push 0
  return b

def cases : List (String × (Unit → Bool)) :=
  [("grow finish: A6 — the state, the settings, the clock, the fence, F3's listings, R3's " ++
        "intake (the drop listed, each file read in name order), A2's commit: the lock, the " ++
        "re-read state, the clock, the floor, record/files/, the copies, the state, the sweep, " ++
        "the unlock, the line",
      fun _ => run {} == (fullRun "out ATTEMPT 1 npm:a@1.0.0 declined: out of scope\n", some 0)),
    ("grow finish: A6 + Q5 — decline ends the attempt at the commit's reading (7 minutes " ++
        "charged), the files recorded, its queue entry removed",
      fun _ =>
      written {} ==
        some
          { stOf [rc "help.md", rc "transcript.jsonl"] (some (endAt .declined "out of scope"))
            with queue := [] }),
    ("grow finish: A6 — abandon keeps the queue entry",
      fun _ =>
      writes {} (.abandon "later") == (["out ATTEMPT 1 npm:a@1.0.0 abandoned: later\n"], some 0) &&
        written {} (.abandon "later") ==
          some (stOf [rc "help.md", rc "transcript.jsonl"] (some (endAt .abandoned "later")))),
    ("grow attach: A8 — one line per new file in name order, the files appended, the attempt open",
      fun _ =>
      writes {} .attach ==
          (["out Attached help.md sha256 " ++ GrowRankT.sha "help.md".toUTF8 ++ "\n" ++
                "Attached transcript.jsonl sha256 " ++ GrowRankT.sha "transcript.jsonl".toUTF8 ++
              "\n"],
            some 0) &&
        written {} .attach == some (stOf [rc "help.md", rc "transcript.jsonl"])),
    ("grow attach: A8 — nothing new (an empty drop, or every name recorded with equal bytes) = " ++
        "no write, no line, exit 0",
      fun _ =>
      let w1 : Fw := { drop := .entries [] }
      let st := stOf [rc "help.md", rc "transcript.jsonl"]
      let w2 : Fw := { states := [sb st, sb st] }
      writes w1 .attach == ([], some 0) && count w1 "put" .attach == 0 &&
          countP w1 "putf " .attach == 0 &&
        writes w2 .attach == ([], some 0) && count w2 "put" .attach == 0 &&
          countP w2 "putf " .attach == 0 && count w2 ("unlock " ++ lk) .attach == 1),
    ("grow attach: A8 — an ended attempt other than superseded: the files appended, its end kept",
      fun _ =>
      let e : End := ⟨none, 1799999900, 5, some "why", .abandoned, none⟩
      let w : Fw := { states := [sb (stOf [] (some e)), sb (stOf [] (some e))] }
      (writes w .attach).2 == some 0 &&
        written w .attach == some (stOf [rc "help.md", rc "transcript.jsonl"] (some e))),
    ("grow attach: A4 — a superseded attempt = its line (exit 2), no drop read",
      fun _ =>
      let e : End := ⟨none, 1800000300, 10, none, .superseded, none⟩
      preStop { states := [sb (stOf [] (some e))], nows := [1800000400] }
        "attempt 1 is not live: superseded" .attach),
    ("grow finish: A4 — an ended attempt = ended <result> (exit 2), no drop read",
      fun _ =>
      let e : End := ⟨none, 1799999900, 5, some "why", .abandoned, none⟩
      preStop { states := [sb (stOf [] (some e))] } "attempt 1 is not live: ended abandoned"),
    ("grow finish: A4 — an unknown attempt = `no attempt <n>`; an absent state = the root created",
      fun _ =>
      preStop {} "no attempt 2" decl 2 &&
        let w : Fw := { root := .absent, states := [.absent] }
        writes w == (["err no attempt 1\n"], some 2) && count w "mkroot" == 1),
    ("grow finish: A4 — past the lease at the preflight = expired at the lease, no drop read",
      fun _ =>
      preStop { nows := [1800000300] } "attempt 1 is not live: expired at 2027-01-15T08:05:00Z" &&
        preStop { nows := [1800000300] } "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"
          .attach),
    ("grow finish: A4 — the attempt ended between the preflight + the commit = the fence's " ++
        "line, before R3's comparison with its recorded files",
      fun _ =>
      commitStop
        { states :=
            [sb,
              sb (stOf [⟨2, "help.md", GrowRankT.sha "xx".toUTF8⟩] (some (endAt .abandoned "x")))] }
        "attempt 1 is not live: ended abandoned"),
    ("grow finish: A4 — the lease passing before the commit = expired, the drop read, nothing " ++
        "written",
      fun _ =>
      let w : Fw := { nows := [1800000000, 1800000300] }
      commitStop w "attempt 1 is not live: expired at 2027-01-15T08:05:00Z" &&
        commitStop w "attempt 1 is not live: expired at 2027-01-15T08:05:00Z" .attach &&
          count w ("file " ++ dd ++ "/help.md") == 1),
    ("grow attach: R3 — a recorded name with other bytes refuses the whole batch at the commit",
      fun _ =>
      let st := stOf [⟨3, "transcript.jsonl", GrowRankT.sha "old".toUTF8⟩]
      commitStop { states := [sb st, sb st] }
        "io: drop/transcript.jsonl changed since it was recorded" .attach),
    ("grow attach: R3 — the same size with another SHA-256, or the same SHA-256 with another " ++
        "size, = other bytes: the batch refused",
      fun _ =>
      let st1 := stOf [⟨16, "transcript.jsonl", GrowRankT.sha "old".toUTF8⟩]
      let st2 := stOf [⟨3, "transcript.jsonl", GrowRankT.sha "transcript.jsonl".toUTF8⟩]
      commitStop { states := [sb st1, sb st1] }
          "io: drop/transcript.jsonl changed since it was recorded" .attach &&
        commitStop { states := [sb st2, sb st2] }
          "io: drop/transcript.jsonl changed since it was recorded" .attach),
    ("grow attach: S7 + A8 — a 65th file = `io: attempt 1 holds 64 files`, nothing written",
      fun _ =>
      let st := stOf ((List.range 64).map fun i => rc s!"p{i}")
      commitStop { states := [sb st, sb st], drop := .entries [de "new"] }
        "io: attempt 1 holds 64 files" .attach),
    ("grow attach: R3 — an entry refused before any read: the reserved name, a link, a " ++
        "directory, a FIFO, a dot-led name, a name past 128 bytes, a file past 64 MiB",
      fun _ =>
      let one (e : DirEntry) (line : String) : Bool :=
        dropStop { drop := .entries [e, de "zz"] } line .attach &&
          countP { drop := .entries [e, de "zz"] } ("file " ++ dd) .attach == 0
      one (de "admission.txt")
          (s!"io: {dd}/admission.txt: is reserved for the admission's record") &&
        one (de "a" 3 .link) s!"io: {dd}/a: is a link" &&
          one (de "a" 3 .directory) s!"io: {dd}/a: is a directory" &&
            one (de "a" 3 .fifo) s!"io: {dd}/a: is not a regular file" &&
              one (de ".hidden")
                  (s!"io: {dd}/.hidden: has a name outside [A-Za-z0-9._-] " ++
                    "(1-128 characters, not led by .)") &&
                one (de (String.ofList (List.replicate 129 'z'))) (s!"io: {dd}/" ++
                    String.ofList (List.replicate 129 'z') ++ ": " ++ Drop.nameCause) &&
                  one (de "a" 67108865) s!"io: {dd}/a: holds more than 64 MiB"),
    ("grow attach: R3 — the first refused entry in name-byte order; a name outside UTF-8 shown " ++
        "with U+FFFD; a Unicode Cc escaped on stderr",
      fun _ =>
      dropStop { drop := .entries [de "b" 3 .link, de "a" 3 .directory] }
          s!"io: {dd}/a: is a directory" .attach &&
        dropStop { drop := .entries [⟨[0x61, 0xff], .regular, 3⟩] }
          (s!"io: {dd}/a\uFFFD: " ++ Drop.nameCause) .attach &&
          writes { drop := .entries [de "a\u0085b"] } .attach ==
            (["err io: " ++ dd ++ "/a\\u0085b: " ++ Drop.nameCause ++ "\n"], some 2)),
    ("grow attach: R3 — each drop file read once, at most 64 MiB (U5 S1's read)",
      fun _ =>
      ((traceS {} 600 {} (Finish.plan GrowRankT.sha .attach 1)).1.filterMap fun
          | .file d _ c => if d.endsWith "/drop" then some c else none
          | _ => none) ==
        [67108864, 67108864]),
    ("grow attach: R3 — 65 entries = the count line; 4 × 64 MiB + 1 byte listed = the batch line",
      fun _ =>
      dropStop { drop := .entries ((List.range 65).map fun i => de s!"n{i}") }
          s!"io: {dd}: holds more than 64 files" .attach &&
        dropStop
          { drop := .entries ((List.range 4).map (fun i => de s!"s{i}" 67108864) ++ [de "t" 1]) }
          s!"io: {dd}: holds more than 256 MiB" .attach),
    ("grow attach: R3 — a read that gives no bytes: gone, another kind, past 64 MiB, a fault; " ++
        "the read bytes past 256 MiB",
      fun _ =>
      let one (o : FvdepCore.Project.FileObs) (line : String) : Bool :=
        dropStop { reads := fun s => if s == "help.md" then o else .bytes s.toUTF8 } line .attach
      one .absent s!"io: {dd}/help.md: does not exist" &&
        one (.nonregular .link) s!"io: {dd}/help.md: is a link" &&
          one .tooLarge s!"io: {dd}/help.md: holds more than 64 MiB" &&
            one (.fault "input/output error")
                s!"io: {dd}/help.md could not be read: input/output error" &&
              let big := zeros 67108864
              dropStop
                { drop := .entries ((List.range 5).map fun i => de s!"s{i}")
                  reads := fun _ => .bytes big }
                s!"io: {dd}: holds more than 256 MiB" .attach),
    ("grow finish: R3 — an absent drop = no files (finish ends the attempt); not a directory or " ++
        "past 4096 entries = io",
      fun _ =>
      written { drop := .absent } == some { stOf [] (some (endAt .declined "out of scope")) with
          queue := [] } &&
        dropStop { drop := .notDir } s!"io: {dd} is not a directory" &&
          dropStop { drop := .over } s!"io: {dd} holds more than 4096 entries"),
    ("grow finish: F3 — the attempt's unnamed files removed at the commit (a leftover copy of a " ++
        "new file's name kept), before record/files/ + the copies",
      fun _ =>
      let w : Fw :=
        { inputs := .entries [GrowStatusT.ent "junk"]
          record := .entries [GrowStatusT.ent "files", GrowStatusT.ent "x"]
          files := .entries [GrowStatusT.ent "y", GrowStatusT.ent "help.md"] }
      (writes w).2 == some 0 &&
        (run w).1.filter (fun e => e.startsWith "remove " || e.startsWith "mkdir ") ==
          ["remove /g/attempts/1/inputs/junk", "remove /g/attempts/1/record/x",
            "remove /g/attempts/1/record/files/y", "mkdir /g/attempts/1/record/files"]),
    ("grow attach: A2 — a name another attach recorded with equal bytes before the commit is " ++
        "not copied again",
      fun _ =>
      let w : Fw := { states := [sb, sb (stOf [rc "help.md"])] }
      writes w .attach ==
          (["out Attached transcript.jsonl sha256 " ++
                GrowRankT.sha "transcript.jsonl".toUTF8 ++ "\n"],
            some 0) &&
        countP w "putf " .attach == 1),
    ("grow finish: S4 + B6 — a damaged state or a clock before the state's latest time = io, no " ++
        "listing",
      fun _ =>
      match readState (.bytes "x".toUTF8) with
      | .damaged why =>
        preStop { states := [.bytes "x".toUTF8] } (damagedText "/g" why) &&
          preStop { nows := [1799999000] }
            "io: the clock reads 1799999000, before the state's latest time 1799999700"
      | _ => false),
    ("grow finish: F1 + S3 — the floor at the commit + a busy lock = their lines, nothing written",
      fun _ =>
      commitStop { free := .ok 0 } "io: /g has 0 MiB free, below the floor of 1024 MiB" &&
        writes { lock := .busy } == (["err busy: " ++ lk ++ "\n"], some 2)),
    ("grow finish: A6 — a 1024-byte reason printed whole",
      fun _ =>
      let r := String.ofList (List.replicate 512 'é')
      writes {} (.decline r) == (["out ATTEMPT 1 npm:a@1.0.0 declined: " ++ r ++ "\n"], some 0))]

end GrowFinishT

namespace GrowJudgingT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Judging
open FvdepCore.Ids (Commit)

/-- Attempt 1's draft tip (40 hex digits). -/
def tip40 : String := String.ofList (List.replicate 40 'b')

/-- The stored registry document (its integrity = the tests' SHA-512, `GrowStartT.z128`). -/
def regB : ByteArray := GrowStartT.gdoc.toUTF8

def pkgB : ByteArray := "PKG".toUTF8

/-- Attempt 1's stored inputs: the registry document + the package. -/
def stored : List Input :=
  [.stored 1799999700 regB.size "registry.json" (GrowRankT.sha regB) GrowStartT.regU,
    .stored 1799999700 pkgB.size "package.tgz" (GrowRankT.sha pkgB) GrowStartT.tgz]

/-- Open attempt 1 of npm:a@1.0.0 (`GrowNextT.openSt`) holding the stored inputs `ins`, the stops
`ss`, the files `fs` (+ an end `e`). -/
def stOf (ss : List Stop := []) (fs : List Rec := []) (e : Option End := none)
    (ins : List Input := stored) : State :=
  { GrowNextT.openSt with
    attempts :=
      GrowNextT.openSt.attempts.map fun a =>
        { a with inputs := ins, stops := ss, files := fs, ended := e } }

def sb (st : State := stOf) : FvdepCore.Project.FileObs := .bytes (GrowQueueT.bytesOf st)

/-- The stored inputs' reads by name. -/
def storedOf : String → FvdepCore.Project.FileObs
  | "registry.json" => .bytes regB
  | "package.tgz" => .bytes pkgB
  | _ => .absent

/-- An admit run's scripted world: the state's reads (the preflight's, the commit's), the clock's
readings, the admit lock + the state lock, the git runs by subcommand, the listings by their last
component, the stored inputs' + the drop files' reads by name, the free space, the admission
directory, the admission's cache + its first answer (its destinations), a removal's answer, the
replace. -/
structure Jw where
  root : RootKind := .dir
  config : FvdepCore.Project.FileObs := .absent
  states : List FvdepCore.Project.FileObs := [sb, sb]
  nows : List Nat := [1800000000, 1800000100]
  alock : LockObs := .held
  lock : LockObs := .held
  tip : Grow.GitObs := GrowNextT.ran 0 (tip40 ++ "\n")
  anc : Grow.GitObs := GrowNextT.ran 0
  delta : Grow.GitObs := GrowNextT.ran 0
  list : Grow.GitObs := GrowNextT.l0
  blob : Grow.GitObs := .ran (some 0) false GrowNextT.base1 false .empty
  clone : Grow.GitObs := GrowNextT.ran 0
  checkout : Grow.GitObs := GrowNextT.ran 0
  refs : Grow.GitObs := GrowNextT.ran 0
  update : Grow.GitObs := GrowNextT.ran 0
  inputs : Grow.Listing := .entries []
  record : Grow.Listing := .entries []
  files : Grow.Listing := .entries []
  drop : Grow.Listing := .absent
  reads : String → FvdepCore.Project.FileObs := fun s => .bytes s.toUTF8
  stored : String → FvdepCore.Project.FileObs := storedOf
  free : Except String Nat := .ok 1099511627776
  staged : Except String String := .ok "1-7-0"
  cache : Except String Unit := .ok ()
  dest : Except String Admit.Dest := .error "infra io: x"
  removed : Except String Unit := .ok ()
  put : Except String Unit := .ok ()

/-- A git run's answer by its subcommand. -/
def gitOf (w : Jw) (args : List String) : Grow.GitObs :=
  if args.contains "clone" then w.clone
  else
    if args.contains "checkout" then w.checkout
    else
      match args.drop 3 with
      | "rev-parse" :: _ => w.tip
      | "merge-base" :: _ => w.anc
      | "diff-tree" :: _ => w.delta
      | "ls-tree" :: _ => w.list
      | "cat-file" :: _ => w.blob
      | "for-each-ref" :: _ => w.refs
      | _ => w.update

/-- A file read's answer: a drop file's, a stored input's, the settings', the state's (the next
of `states`). -/
def fileOf (w : Jw) (c : GrowInputT.Cur) (d n : String) :
    FvdepCore.Project.FileObs × GrowInputT.Cur :=
  if d.endsWith "/drop" then (w.reads n, c)
  else
    if d.endsWith "/inputs" then (w.stored n, c)
    else
      if n == "config.toml" then (w.config, c)
      else
        if n == "state.json" then (w.states.getD c.st .absent, { c with st := c.st + 1 })
        else (.absent, c)

def answer (w : Jw) (c : GrowInputT.Cur) : FvdepCore.Eff → FvdepCore.Response × GrowInputT.Cur
  | .grow .setting => (.grow (.setting (some "/g")), c)
  | .grow (.examine _) => (.grow (.examine w.root), c)
  | .grow .now => (.grow (.now (w.nows.getD c.now 0)), { c with now := c.now + 1 })
  | .grow (.lock p) => (.grow (.lock (if p.endsWith ".admit.lock" then w.alock else w.lock)), c)
  | .grow (.git _ args _ _) => (.grow (.git (gitOf w args)), c)
  | .grow (.list _ rel _) =>
    let l :=
      match rel.getLast? with
      | some "inputs" => w.inputs
      | some "files" => w.files
      | some "drop" => w.drop
      | _ => w.record
    (.grow (.listed l), c)
  | .grow (.free _) => (.grow (.free w.free), c)
  | .grow (.admitDir _ _) => (.grow (.staged w.staged), c)
  | .grow (.admitCache _) => (.grow (.written w.cache), c)
  | .grow (.remove _ _) => (.grow (.written w.removed), c)
  | .grow (.putState _ _) => (.grow (.written w.put), c)
  | .grow _ => (.grow (.written (.ok ())), c)
  | .admit (.dest _) => (.admit (.dest w.dest), c)
  | .admit _ => (.admit (.tools (.error ⟨.io, "unexpected"⟩)), c)
  | .file d n _ =>
    let (o, c') := fileOf w c d n
    (.file o, c')
  | _ => (.done, c)

def traceS {α : Type} (w : Jw) : Nat → GrowInputT.Cur → Plan α → List FvdepCore.Eff × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .pure a => ([], some a)
  | k + 1, c, .step e f =>
    let (r, c') := answer w c e
    let (es, v) := traceS w k c' (f r)
    (e :: es, v)

def name : FvdepCore.Eff → String
  | .grow (.admitDir r n) => s!"admitDir {r} {n}"
  | .grow (.reclaim r n) => s!"reclaim {r} {n}"
  | .grow (.admitCache d) => "admitCache " ++ d
  | .admit (.dest d) => "admit dest " ++ d
  | .admit _ => "admit"
  | e => GrowInputT.name e

/-- The tests' SHA-512: the registry document's integrity digest for every input. -/
def z (_ : ByteArray) : String := GrowStartT.z128

def run (w : Jw) (sha512 : ByteArray → String := z) (n : Nat := 1) :
    List String × Option UInt32 :=
  let (es, r) := traceS w 800 {} (Judging.plan GrowRankT.sha sha512 n)
  (es.map name, r)

/-- The run's writes (stdout, stderr) + its exit. -/
def writes (w : Jw) (sha512 : ByteArray → String := z) (n : Nat := 1) :
    List String × Option UInt32 :=
  let (es, r) := run w sha512 n
  (es.filter fun e => e.startsWith "out " || e.startsWith "err ", r)

/-- The run's effects named `e` (exactly). -/
def count (w : Jw) (e : String) (sha512 : ByteArray → String := z) : Nat :=
  ((run w sha512).1.filter (· == e)).length

/-- The run's effects starting with `p`. -/
def countP (w : Jw) (p : String) (sha512 : ByteArray → String := z) : Nat :=
  ((run w sha512).1.filter (·.startsWith p)).length

/-- The state the run replaced, decoded. -/
def written (w : Jw) : Option State :=
  ((traceS w 800 {} (Judging.plan GrowRankT.sha z 1)).1.filterMap fun
      | .grow (.putState _ b) =>
        match readState (.bytes b) with
        | .valid st => some st
        | _ => none
      | _ => none).head?

def lk : String := "/g/.fvdep-grow.lock"

def alk : String := "/g/attempts/1/.admit.lock"

def adir : String := "/g/admit/1-7-0"

def gP : String := GrowNextT.gitPre

def gTip : String :=
  gP ++ "rev-parse --verify --quiet --end-of-options refs/heads/attempt/1^{commit} 64 60"

def gAnc : String :=
  gP ++ "merge-base --is-ancestor " ++ GrowNextT.c40 ++ " " ++ tip40 ++ " 4096 60"

def gDelta : String :=
  gP ++ "diff-tree -r -z --no-renames --ignore-submodules=none --raw " ++ GrowNextT.c40 ++ " " ++
    tip40 ++ " 16777216 60"

def gClone : String :=
  "git /g/repo.git -c core.hooksPath=/dev/null clone --quiet --no-checkout --no-hardlinks -- " ++
    "/g/repo.git " ++ adir ++ "/tree 4096 600"

def gCheckout : String :=
  "git /g/repo.git -c core.hooksPath=/dev/null --git-dir=" ++ adir ++ "/tree/.git --work-tree=" ++
    adir ++ "/tree checkout --quiet --detach " ++ tip40 ++ " 4096 600"

/-- The effects through the admission's first answer over the default world. -/
def pre : List String :=
  ["setting", "examine", "file /g/state.json", "file /g/config.toml", "now", "lock " ++ alk,
    "reclaim /g 1", gTip, gAnc, gDelta, GrowNextT.gList, GrowNextT.gBlob GrowNextT.base1.size,
    "file /g/attempts/1/inputs/registry.json", "file /g/attempts/1/inputs/package.tgz",
    "list /g/attempts/1/inputs 4096", "list /g/attempts/1/record 4096",
    "list /g/attempts/1/record/files 4096", "list /g/attempts/1/drop 4096", "free /g",
    "admitDir /g 1", gClone, gCheckout, "admitCache /g/cache", "admit dest " ++ adir ++ "/tree"]

/-- A commit writing the state alone: the lock, the re-read, the clock, the floor, the replace,
the sweep, the unlock. -/
def stateOnly : List String :=
  ["lock " ++ lk, "file /g/state.json", "now", "free /g", "put", "sweep", "unlock " ++ lk]

/-- Stopped before the admit lock: `line` on stderr (exit 2), no lock, no git. -/
def preStop (w : Jw) (line : String) (n : Nat := 1) : Bool :=
  writes w z n == (["err " ++ line ++ "\n"], some 2) &&
    (run w z n).1.all fun e => !e.startsWith "lock " && !e.startsWith "git "

/-- Stopped under the admit lock before the commit: `line` on stderr (exit 2), no state lock, no
admission, nothing written, the admit lock released once. -/
def lockedStop (w : Jw) (line : String) (sha512 : ByteArray → String := z) : Bool :=
  writes w sha512 == (["err " ++ line ++ "\n"], some 2) && countP w ("lock " ++ lk) sha512 == 0 &&
    count w "admit" sha512 == 0 && countP w "admit dest" sha512 == 0 && count w "put" sha512 == 0 &&
    count w ("unlock " ++ alk) sha512 == 1

def cfg : Config := ⟨480, 240, 24, 768, 1024, 200, 50⟩

def none3 : Overview.Dirs := ⟨.entries [], .entries [], .entries []⟩

def recB : ByteArray := "REC".toUTF8

/-- `decide` for the class `c` over `st` at `now` (the admission's stdout `["OUT"]`, the record
`recB`, the drop items `items`). -/
def dec (c : Classify.Class) (st : State := stOf) (items : List Drop.Item := [])
    (now : Nat := 1800000100) : Option Choice :=
  (Commit.parse tip40).map fun t => Judging.decide cfg 1 t c ["OUT"] recB "rh" items none3 st now

def opName : Op → String
  | .pub _ => "pub"
  | .remove rel => "remove " ++ "/".intercalate rel
  | .mkdir rel => "mkdir " ++ "/".intercalate rel
  | .put rel n b => "put " ++ "/".intercalate (rel ++ [n]) ++ s!" {b.size}"

def refName : RefOp → String
  | .create n o => n ++ " " ++ o

/-- A write's ops, refs, lines + attempt 1's end + stops in the next state. -/
def wrote :
    Option Choice → Option (List String × List String × List String × Option End × List Stop)
  | some (.write next ops refs out) =>
    (next.attempts.find? (·.n == 1)).map fun a =>
      (ops.map opName, refs.map refName, out, a.ended, a.stops)
  | _ => none

/-- A stop's lines + code. -/
def stopped : Option Choice → Option (List String × UInt32)
  | some (.stop ls code) => some (ls, code)
  | _ => none

def tipC : Option Commit := Commit.parse tip40

def recR : Rec := ⟨3, "admission.txt", "rh"⟩

def expired : String := "attempt 1 is not live: expired at 2027-01-15T08:05:00Z"

def ended : Option End := some ⟨none, 1800000000, 5, some "r", .abandoned, none⟩

/-- A drop item named `s` whose bytes are its name. -/
def item (s : String) : Drop.Item := ⟨s, s.toUTF8, GrowRankT.sha s.toUTF8⟩

def writtenRec : List String := ["mkdir attempts/1/record", "put attempts/1/record/admission.txt 3"]

def cases : List (String × (Unit → Bool)) :=
  [("grow admit: A5 — the preflight, the admit lock, the leftovers, R0, the ancestry, G3, the " ++
        "base's index, the re-hash, F3's listings, R3, F1, the admission directory, the clone + " ++
        "checkout, the cache, the admission (a global stop), its stderr line at once, the clone " ++
        "removed, A2's commit, both locks released, the A5 line, exit 2",
      fun _ =>
      run {} ==
          (pre ++ ["err infra io: x\n", "unstage " ++ adir] ++ stateOnly ++
              ["unlock " ++ alk, "out ATTEMPT 1 npm:a@1.0.0 not admitted: infra io: x\n"],
            some 2) &&
        match written {}, tipC with
        | some st, some t =>
          (st.attempts.find? (·.n == 1)).map (fun a => (a.ended, a.stops)) ==
            some (none, [⟨1800000100, "infra io: x", .infrastructure, t⟩])
        | _, _ => false),
    ("grow admit: A4 — the preflight's fence: no attempt, an ended attempt, a lease past = its " ++
        "line (exit 2), no lock, no git",
      fun _ =>
      preStop {} "no attempt 2" 2 && preStop { states := [sb (stOf [] [] ended)] }
            "attempt 1 is not live: ended abandoned" &&
        preStop { nows := [1800000300] } expired),
    ("grow admit: S1 + S4 + B6 — an absent root is created, an absent state holds no attempt; a " ++
        "damaged state and a clock before the state's latest time = their lines; no lock, no git",
      fun _ =>
      let w : Jw := { root := .absent, states := [.absent] }
      let bad := FvdepCore.Project.FileObs.bytes "{}".toUTF8
      preStop w "no attempt 1" && count w "mkroot" == 1 &&
        preStop { nows := [1700000000] } (beforeText 1700000000 (latest stOf)) &&
        match readState bad with
        | .damaged why => preStop { states := [bad] } (damagedText "/g" why)
        | _ => false),
    ("grow admit: S3 — the admit lock held elsewhere = busy: <path>; a fault = its line; no git",
      fun _ =>
      writes { alock := .busy } == (["err busy: " ++ alk ++ "\n"], some 2) &&
        countP { alock := .busy } "git " == 0 &&
        writes { alock := .fault "EACCES" } ==
          (["err io: " ++ alk ++ " could not be locked: EACCES\n"], some 2)),
    ("grow admit: A5 — the leftovers reclaimed under the admit lock, before R0",
      fun _ =>
      let es := (run {}).1
      es.take 8 == pre.take 8),
    ("grow admit: R0 — no attempt/<n> (exit 1, nothing printed) = push the draft first; another " ++
        "exit or no commit line = the repository's read line; the admit lock released",
      fun _ =>
      lockedStop { tip := GrowNextT.ran 1 }
          "the growth repository has no attempt/1: push the draft first" &&
        lockedStop { tip := GrowNextT.ran 128 "" "fatal: bad\n" }
          "io: the growth repository /g/repo.git could not be read: fatal: bad" &&
        lockedStop { tip := GrowNextT.ran 0 "zz\n" }
          "io: the growth repository /g/repo.git could not be read: git printed no commit" &&
        countP { tip := GrowNextT.ran 1 } (gP ++ "merge-base") == 0),
    ("grow admit: A5 — the base not an ancestor of R0 (exit 1, nothing printed) = its line; " ++
        "another exit = the read line; no delta read",
      fun _ =>
      lockedStop { anc := GrowNextT.ran 1 }
          ("attempt/1 bbbbbbbbbbbb does not descend from the attempt's base " ++ GrowNextT.c12) &&
        lockedStop { anc := GrowNextT.ran 128 "" "fatal: x\n" }
          "io: the growth repository /g/repo.git could not be read: fatal: x" &&
        countP { anc := GrowNextT.ran 1 } (gP ++ "diff-tree") == 0),
    ("grow admit: G3 — a refused path = R2's growth stop at once (no base read, re-hash, " ++
        "clone or admission): the stop entry, stdout the A5 line alone, exit 1",
      fun _ =>
      let d := GrowDeltaT.bs [GrowDeltaT.addR "tests/check.py"]
      let w : Jw := { delta := .ran (some 0) false d false .empty }
      let t := "the draft changes tests/check.py outside the growth file set"
      run w ==
          (pre.take 10 ++ stateOnly ++
              ["unlock " ++ alk, "out ATTEMPT 1 npm:a@1.0.0 not admitted: " ++ t ++ "\n"],
            some 1) &&
        match written w, tipC with
        | some st, some tc =>
          (st.attempts.find? (·.n == 1)).map (·.stops) == some [⟨1800000100, t, .growth, tc⟩]
        | _, _ => false),
    ("grow admit: A5 — a merge-base that prints and exits 1 = the read line, never an answer; a " ++
        "refused path past the stop line's cap = the cut line",
      fun _ =>
      let long := "tests/" ++ String.ofList (List.replicate 1100 'p')
      let d := GrowDeltaT.bs [GrowDeltaT.addR long]
      let w : Jw := { delta := .ran (some 0) false d false .empty }
      let t := Classify.stopText (Delta.text long.toUTF8.toList)
      lockedStop { anc := GrowNextT.ran 1 "x" }
          "io: the growth repository /g/repo.git could not be read: git exited with 1" &&
        t.utf8ByteSize ≤ 1024 &&
        writes w == (["out ATTEMPT 1 npm:a@1.0.0 not admitted: " ++ t ++ "\n"], some 1)),
    ("grow admit: G3 — bytes outside git's layout = the read line (exit 2), nothing committed",
      fun _ =>
      lockedStop { delta := GrowNextT.ran 0 "junk" }
        "io: the growth repository /g/repo.git could not be read: git printed an unexpected delta"),
    ("grow admit: G2 — the base's index read at the attempt's base, its refusals named base",
      fun _ =>
      lockedStop { list := GrowNextT.ran 0 (GrowNextT.lsRec "12" (path := "other.json")) }
        ("io: the growth repository's base " ++ GrowNextT.c12 ++
          " lists other.json for index.json")),
    ("grow admit: I3 — the stored inputs re-hashed: registry.json's SHA-256, package.tgz's " ++
        "SHA-256 + SHA-512 = the document's integrity; else changed since start; an input the " ++
        "attempt lacks = its line; a read fault = its line; nothing cloned",
      fun _ =>
      let other (n : String) : String → FvdepCore.Project.FileObs := fun x =>
        if x == n then .bytes "other".toUTF8 else storedOf x
      let noSri : String → FvdepCore.Project.FileObs := fun x =>
        if x == "registry.json" then .bytes "{}".toUTF8 else storedOf x
      let bare : List Input :=
        .stored 1799999700 2 "registry.json" (GrowRankT.sha "{}".toUTF8) GrowStartT.regU ::
          stored.drop 1
      lockedStop { stored := other "registry.json" }
          "io: inputs/registry.json changed since start" &&
        lockedStop { stored := other "package.tgz" } "io: inputs/package.tgz changed since start" &&
        lockedStop {} "io: inputs/package.tgz changed since start" (fun _ => "bad") &&
        lockedStop { stored := fun _ => .absent } "io: inputs/registry.json changed since start" &&
        lockedStop { stored := fun _ => .fault "EIO" }
          "io: /g/attempts/1/inputs/registry.json could not be read: EIO" &&
        lockedStop { states := [sb (stOf [] [] none (stored.take 1)), sb] }
          "io: attempt 1 holds no stored inputs/package.tgz" &&
        lockedStop { stored := noSri } "io: inputs/registry.json changed since start" &&
        lockedStop { stored := noSri, states := [sb (stOf [] [] none bare), sb] }
          "io: inputs/registry.json changed since start"),
    ("grow admit: I2 + I3 — the re-hash reads registry.json within 16 MiB, package.tgz within " ++
        "256 MiB",
      fun _ =>
      ((traceS {} 800 {} (Judging.plan GrowRankT.sha z 1)).1.filterMap fun
            | .file d n c => if d == "/g/attempts/1/inputs" then some (n, c) else none
            | _ => none) ==
        [("registry.json", 16777216), ("package.tgz", 268435456)]),
    ("grow admit: A5 — the admission directory: a fault = its line; an answer that is no plain " ++
        "name = internal; nothing cloned",
      fun _ =>
      lockedStop { staged := .error "EACCES" }
          "io: a directory in /g/admit could not be created: EACCES" &&
        lockedStop { staged := .ok "../x" }
          "internal: the admission directory answered outside its kind" &&
        countP { staged := .error "EACCES" } "git /g/repo.git -c core.hooksPath=/dev/null clone" ==
          0),
    ("grow admit: G2 — a failed clone or checkout = io: the draft could not be cloned (exit 2), " ++
        "the directory removed, no admission",
      fun _ =>
      let wc : Jw := { clone := GrowNextT.ran 128 "" "fatal: x\n" }
      let wk : Jw := { checkout := GrowNextT.ran 1 "" "error: y\n" }
      lockedStop wc "io: the draft could not be cloned: fatal: x" &&
        count wc ("unstage " ++ adir) == 1 &&
        lockedStop wk "io: the draft could not be cloned: error: y" &&
        count wk ("unstage " ++ adir) == 1 && count wk "admitCache /g/cache" == 0),
    ("grow admit: A5 — a clone past its deadline or a checkout dead by a signal = that line, " ++
        "the directory removed, no admission",
      fun _ =>
      let wt : Jw := { clone := .ran none true .empty false .empty }
      let ws : Jw := { checkout := .ran none false .empty false .empty }
      lockedStop wt "io: the draft could not be cloned: git passed its deadline" &&
        count wt ("unstage " ++ adir) == 1 &&
        lockedStop ws "io: the draft could not be cloned: git died by a signal" &&
        count ws ("unstage " ++ adir) == 1 && count ws "admitCache /g/cache" == 0),
    ("grow admit: A5 — the admission's cache not set = its io line (exit 2), the directory " ++
        "removed, no admission",
      fun _ =>
      let w : Jw := { cache := .error "EIO" }
      lockedStop w "io: the admission's cache /g/cache could not be set: EIO" &&
        count w ("unstage " ++ adir) == 1 && count w "admitCache /g/cache" == 1),
    ("grow admit: F1 — below the floor = its line before the admission directory",
      fun _ =>
      lockedStop { free := .ok 0 } "io: /g has 0 MiB free, below the floor of 1024 MiB" &&
        count { free := .ok 0 } "admitDir /g 1" == 0),
    ("grow admit: A4 — the lease passing before the commit = expired: the admission's line " ++
        "kept, no stdout, nothing written, both locks released",
      fun _ =>
      let w : Jw := { nows := [1800000000, 1800000300] }
      writes w == (["err infra io: x\n", "err " ++ expired ++ "\n"], some 2) &&
        count w "put" == 0 && count w ("unlock " ++ lk) == 1 && count w ("unlock " ++ alk) == 1),
    ("grow admit: R1 + R4 — admitted: record/ + admission.txt, admitted/<n> = R0, the end " ++
        "(admission record, the tip, no reason), stdout the admission's lines + the A5 line",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec .admitted) ==
          some
            (writtenRec, ["refs/heads/admitted/1 " ++ tip40],
              ["OUT", "ATTEMPT 1 npm:a@1.0.0 admitted"],
              some ⟨some recR, 1800000100, 7, none, .admitted, some t⟩, [])),
    ("grow admit: R1 — drafted: the same writes, the end drafted",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec .drafted) ==
          some
            (writtenRec, ["refs/heads/admitted/1 " ++ tip40],
              ["OUT", "ATTEMPT 1 npm:a@1.0.0 drafted"],
              some ⟨some recR, 1800000100, 7, none, .drafted, some t⟩, [])),
    ("grow admit: R1 — refused: the record, no ref, the end with its reason, the refused line",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec (.refused "REFUSED a@1.0.0: no")) ==
          some
            (writtenRec, [], ["OUT", "ATTEMPT 1 npm:a@1.0.0 refused: REFUSED a@1.0.0: no"],
              some ⟨some recR, 1800000100, 7, some "REFUSED a@1.0.0: no", .refused, some t⟩, [])),
    ("grow admit: R2 — a growth or an infrastructure stop: a stops entry, no file, no ref, the " ++
        "attempt open, the not-admitted line",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec (.growth "g")) ==
            some
              ([], [], ["OUT", "ATTEMPT 1 npm:a@1.0.0 not admitted: g"], none,
                [⟨1800000100, "g", .growth, t⟩]) &&
          wrote (dec (.infra "i")) ==
            some
              ([], [], ["OUT", "ATTEMPT 1 npm:a@1.0.0 not admitted: i"], none,
                [⟨1800000100, "i", .infrastructure, t⟩])),
    ("grow admit: S7 — a 65th stop = io: attempt 1 holds 64 stops; a 65th file = 64 files",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        let ss := (List.range 64).map fun _ => (⟨1800000000, "s", .growth, t⟩ : Stop)
        let fs := (List.range 64).map fun i => GrowFinishT.rc s!"f{i}"
        stopped (dec (.growth "g") (stOf ss)) ==
            some (["io: attempt 1 holds 64 stops: finish it"], 2) &&
          stopped (dec .admitted (stOf [] fs) [item "new"]) ==
            some (["io: attempt 1 holds 64 files"], 2)),
    ("grow admit: R3 — the drop's new files ride the end (copied, recorded); a recorded name " ++
        "with other bytes = io: drop/<name> changed since it was recorded",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        wrote (dec .admitted stOf [item "help.md"]) ==
            some
              (writtenRec ++
                  ["mkdir attempts/1/record/files", "put attempts/1/record/files/help.md 7"],
                ["refs/heads/admitted/1 " ++ tip40], ["OUT", "ATTEMPT 1 npm:a@1.0.0 admitted"],
                some ⟨some recR, 1800000100, 7, none, .admitted, some t⟩, []) &&
          stopped (dec .admitted (stOf [] [⟨2, "help.md", "00"⟩]) [item "help.md"]) ==
            some (["io: drop/help.md changed since it was recorded"], 2)),
    ("grow admit: F3 — an end's commit removes the attempt's unnamed files (its inputs, " ++
        "record/files, admission.txt + a new copy's name kept), before record/ + the copies; a " ++
        "stop's commit removes none",
      fun _ =>
      let d : Overview.Dirs :=
        ⟨.entries [GrowStatusT.ent "junk", GrowStatusT.ent "registry.json"],
          .entries
            [GrowStatusT.ent "admission.txt", GrowStatusT.ent "files", GrowStatusT.ent "x"],
          .entries [GrowStatusT.ent "help.md", GrowStatusT.ent "y"]⟩
      let ops (c : Classify.Class) : Option (List String) :=
        tipC.bind fun t =>
          match Judging.decide cfg 1 t c ["OUT"] recB "rh" [item "help.md"] d stOf 1800000100 with
          | .write _ ops _ _ => some (ops.map opName)
          | _ => none
      ops .admitted ==
          some
            (["remove attempts/1/inputs/junk", "remove attempts/1/record/x",
                "remove attempts/1/record/files/y"] ++
              writtenRec ++
              ["mkdir attempts/1/record/files", "put attempts/1/record/files/help.md 7"]) &&
        ops (.growth "g") == some []),
    ("grow admit: A4 — the fence at the commit: ended meanwhile, expired = the fence's line, " ++
        "before R3's comparison (a recorded name with other bytes)",
      fun _ =>
      let fs : List Rec := [⟨2, "help.md", "00"⟩]
      let is := [item "help.md"]
      let over := ["attempt 1 is not live: ended abandoned"]
      stopped (dec .admitted (now := 1800000300)) == some ([expired], 2) &&
        stopped (dec .admitted (stOf [] [] ended)) == some (over, 2) &&
        stopped (dec .admitted (stOf [] fs) is 1800000300) == some ([expired], 2) &&
        stopped (dec .admitted (stOf [] fs ended) is) == some (over, 2))]

/-- The plan past the admission, the command line's `admit`, the texts. -/
def judgedCases : List (String × (Unit → Bool)) :=
  [("grow admit: A10 — the admission judges the checked-out draft against the attempt's base",
      fun _ =>
      let w : Jw := { dest := .ok ⟨"/lib", ["/cache/runs"]⟩ }
      ((traceS w 800 {} (Judging.plan GrowRankT.sha z 1)).1.filterMap fun
            | .admit (.base d r) => some (d, r)
            | _ => none) ==
        [(adir ++ "/tree", GrowNextT.c40)]),
    ("grow admit: R2 + R4 — past the admission: the class over the attempt's target + the " ++
        "archive's SHA-512, stdout its lines then the A5 line, the record's size + SHA-256",
      fun _ =>
      match tipC, stOf.attempts.find? (·.n == 1) with
      | some t, some a =>
        let pe := GrowAdmitT.prof "1.0.0" [AdmitT.pop "op" `C.a] false (id := "npm:a@1.0.0")
        let j := GrowAdmitT.res (GrowAdmitT.lists [] [pe] []) [.admitted "s"]
        let b := recordOf j.text.1 j.text.2.1
        let p :=
          Judging.judged GrowRankT.sha "/g" cfg 1 a t GrowAdmitT.base0 GrowAdmitT.hex [] none3
            adir j
        let (es, o) := traceS { nows := [1800000100] } 800 {} p
        !j.text.1.isEmpty &&
          o == some ⟨j.text.1 ++ ["ATTEMPT 1 npm:a@1.0.0 admitted"], [], 0⟩ &&
          (es.filterMap fun
                | .grow (.putState _ s) =>
                  match readState (.bytes s) with
                  | .valid st => (st.attempts.find? (·.n == 1)).bind (·.ended)
                  | _ => none
                | _ => none) ==
            [⟨some ⟨b.size, "admission.txt", GrowRankT.sha b⟩, 1800000100, 7, none, .admitted,
                some t⟩]
      | _, _ => false),
    ("grow cli: C1 — admit <n> runs attempt <n>'s plan with SHA-256 + SHA-512: a package whose " ++
        "SHA-512 is the document's integrity reaches the admission",
      fun _ =>
      let sri :=
        "sha" ++ "512-" ++ "RLDyUAiliXMMsZpLajMm6wMXqilLmkWFn+xsXSNvVDAQ" ++
          "rz05eZ2ZDNKGuzTweHfp3zltt018chKUss0GX9DfHg=="
      let d := (GrowNextT.doc "a" "1.0.0" (integrity := sri)).toUTF8
      let reg : Input := .stored 1799999700 d.size "registry.json" (GrowRankT.sha d) GrowStartT.regU
      let st := sb (stOf [] [] none (reg :: stored.drop 1))
      let w : Jw :=
        { states := [st, st]
          stored := fun x => if x == "registry.json" then .bytes d else storedOf x }
      ((traceS w 800 {} (Grow.Cli.plan ["admit", "1"])).1.map name).contains
        ("admit dest " ++ adir ++ "/tree")),
    ("grow admit: C2 — a written state exits with the class's code; a refusal keeps its own",
      fun _ =>
      let o : Grow.Outcome := ⟨["x"], [], 0⟩
      (exitAs (.growth "g") o).code == 1 && (exitAs (.infra "i") o).code == 2 &&
        (exitAs (.refused "r") o).code == 1 && (exitAs .admitted o).code == 0 &&
        (exitAs .drafted o).code == 0 && (exitAs .admitted (refusal ["busy"])).code == 2),
    ("grow admit: R4 — admission.txt = the stdout lines, --- stderr, the stderr lines (§1-escaped)",
      fun _ =>
      recordOf ["a", "b\u0007"] ["c"] == "a\nb\\u0007\n--- stderr\nc\n".toUTF8 &&
        recordOf [] [] == "--- stderr\n".toUTF8),
    ("grow admit: A2 — an admitted commit: record/, admission.txt, the ref (listed, then " ++
        "created at R0), the state, the sweep, the unlock; exit 0",
      fun _ =>
      match tipC with
      | none => false
      | some t =>
        let p := Judging.committed "/g" cfg 1 t .admitted ["OUT"] recB (GrowRankT.sha recB) [] none3
        let (es, r) := traceS {} 100 {} p
        let ns := es.map name
        ns.take 4 == ["lock " ++ lk, "file /g/state.json", "now", "free /g"] &&
          ns.contains "mkdir /g/attempts/1/record" &&
          ns.contains "putf /g/attempts/1/record/admission.txt 3" &&
          ns.any (·.startsWith (gP ++ "for-each-ref")) &&
          ns.any
              (fun e =>
                e.startsWith
                  (gP ++ "update-ref --no-deref --end-of-options refs/heads/admitted/1 " ++
                    tip40)) &&
          ns.drop (ns.length - 3) == ["put", "sweep", "unlock " ++ lk] &&
          r.map (fun o => (o.out, o.code)) == some (["OUT", "ATTEMPT 1 npm:a@1.0.0 admitted"], 0))]

end GrowJudgingT

namespace GrowIOT

open FvdepCore

def g (gs : IO.Ref FvdepIO.Grow.State) (e : Grow.Eff) : IO Grow.Response := do
  FvdepIO.Grow.perform gs (← IO.mkRef ({} : FvdepIO.Admit.State)) e

def modeOf (p : String) : IO String := do
  let o ← IO.Process.output { cmd := "stat", args := #["-c", "%a", p] }
  return o.stdout.trimAscii.toString

/-- The built `fvdep-grow` under `timeout 20` (a blocked run = exit 124) with `FVDEP_GROWTH_STATE`
= `root`: its exit, stdout + stderr. -/
def runGrow (root : String) (args : List String) : IO (UInt32 × String × String) := do
  let o ←
    IO.Process.output
      { cmd := "timeout"
        args := #["20", ".lake/build/bin/fvdep-grow"] ++ args.toArray
        env := #[("FVDEP_GROWTH_STATE", some root)] }
  return (o.exitCode, o.stdout, o.stderr)

/-- POSIX seconds by `date +%s` (a clock apart from the shipped one). -/
def dateNow : IO Nat := do
  let o ← IO.Process.output { cmd := "date", args := #["+%s"] }
  return o.stdout.trimAscii.toString.toNat?.getD 0

/-- The fake curl of the I7 case: logs its argv, its exec environment's keys, its process group +
pid per call, answers the window or a count by the URL, prints status 200. -/
def fakeCurl : String :=
  "#!/bin/sh\nd=$(dirname \"$0\")\nn=$(ls \"$d\" | grep -c '^argv[.]')\n" ++
    "printf '%s\\n' \"$@\" > \"$d/argv.$n\"\n" ++
    "tr '\\0' '\\n' < /proc/$$/environ | cut -d= -f1 | sort > \"$d/env.$n\"\n" ++
    "awk '{print $5}' /proc/$$/stat > \"$d/pgrp.$n\"\necho $$ > \"$d/pid.$n\"\n" ++
    "out=''; prev=''\nfor a in \"$@\"; do [ \"$prev\" = --output ] && out=$a; prev=$a; done\n" ++
    "case $a in\n*last-week) printf '%s' " ++
    "'{\"downloads\":1,\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}' > \"$out\";;\n" ++
    "*/nobody) ;;\n*) printf '%s' " ++
    "'{\"downloads\":5,\"end\":\"2026-07-13\",\"package\":\"single\",\"start\":\"2026-07-07\"}'" ++
    " > \"$out\";;\nesac\nprintf 200\n"

/-- `fvdep-dev grow --now 1800000000` (the shipped plan + interpreter, every clock read answered:
no UTC day's end near) under `timeout 20`, `FVDEP_GROWTH_STATE` = `root`, `PATH` = `path`: its
exit, stdout + stderr. -/
def runDev (root path : String) (args : List String) : IO (UInt32 × String × String) := do
  let o ←
    IO.Process.output
      { cmd := "timeout"
        args := #["20", ".lake/build/bin/fvdep-dev", "grow", "--now", "1800000000"] ++
          args.toArray
        env := #[("FVDEP_GROWTH_STATE", some root), ("PATH", some path)] }
  return (o.exitCode, o.stdout, o.stderr)

/-- A fake git printing `blank` LFs, then `fatal: late` + LF on stderr; exit 128. -/
def fakeGitErr (blank : Nat) : String :=
  "#!/bin/sh\nhead -c " ++ toString blank ++ " /dev/zero | tr '\\0' '\\n' >&2\n" ++
    "printf 'fatal: late\\n' >&2\nexit 128\n"

/-- The fake git of the G1 case: logs its argv + its whole environment (sorted), then exits 1
printing nothing (rev-parse's answer for no main). -/
def fakeGit : String :=
  "#!/bin/sh\nd=$(dirname \"$0\")\nn=$(ls \"$d\" | grep -c '^gargv[.]')\n" ++
    "printf '%s\\n' \"$@\" > \"$d/gargv.$n\"\n" ++
    "tr '\\0' '\\n' < /proc/$$/environ | sort > \"$d/genv.$n\"\nexit 1\n"

/-- A test-only `LD_PRELOAD` library: a stat at a name below a directory descriptor (`fstatat`,
`fstatat64`, `__fxstatat`, `__fxstatat64`: the toolchain's headers compile `fstatat` to
`__fxstatat`) on the name `FVDEP_TEST_GONE` answers `ENOENT` (an entry gone since `readdir`), every
other call the real one. -/
def goneC : String :=
  "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <errno.h>\n#include <stdlib.h>\n" ++
    "#include <string.h>\nstatic int gone(const char *n) {\n" ++
    "  const char *g = getenv(\"FVDEP_TEST_GONE\");\n" ++
    "  return g != NULL && n != NULL && strcmp(g, n) == 0;\n}\n" ++
    "static void *next(const char *sym) {\n  void *p = dlvsym(RTLD_NEXT, sym, \"GLIBC_2.4\");\n" ++
    "  return p != NULL ? p : dlsym(RTLD_NEXT, sym);\n}\n" ++
    "typedef int (*at4)(int, const char *, void *, int);\n" ++
    "typedef int (*at5)(int, int, const char *, void *, int);\n" ++
    "static int four(const char *sym, int d, const char *n, void *s, int f) {\n" ++
    "  if (gone(n)) {\n    errno = ENOENT;\n    return -1;\n  }\n  at4 real;\n" ++
    "  *(void **)&real = next(sym);\n  if (real == NULL) {\n    errno = ENOSYS;\n" ++
    "    return -1;\n  }\n  return real(d, n, s, f);\n}\n" ++
    "static int five(const char *sym, int v, int d, const char *n, void *s, int f) {\n" ++
    "  if (gone(n)) {\n    errno = ENOENT;\n    return -1;\n  }\n  at5 real;\n" ++
    "  *(void **)&real = next(sym);\n  if (real == NULL) {\n    errno = ENOSYS;\n" ++
    "    return -1;\n  }\n  return real(v, d, n, s, f);\n}\n" ++
    "int fstatat(int d, const char *n, void *s, int f) {\n" ++
    "  return four(\"fstatat\", d, n, s, f);\n}\n" ++
    "int fstatat64(int d, const char *n, void *s, int f) {\n" ++
    "  return four(\"fstatat64\", d, n, s, f);\n}\n" ++
    "int __fxstatat(int v, int d, const char *n, void *s, int f) {\n" ++
    "  return five(\"__fxstatat\", v, d, n, s, f);\n}\n" ++
    "int __fxstatat64(int v, int d, const char *n, void *s, int f) {\n" ++
    "  return five(\"__fxstatat64\", v, d, n, s, f);\n}\n"

def ioCases : List (String × IO Bool) :=
  [("grow io: F1 — statvfs of a real directory = stat -f's free blocks × their size (within " ++
        "16 MiB of the readings around it; three tries); an absent path = a fault",
      do
        let d ← IO.FS.createTempDir
        let figure : IO (Option Nat) := do
          match ← FvdepIO.Grow.free d.toString with
          | .free (.ok f) => pure (some f)
          | _ => pure none
        -- the gate's parallel stages share the unit's /tmp: stat -f's figure is judged against the
        -- readings before + after it, up to three tries
        let within : IO Bool := do
          let f1 ← figure
          let st ← IO.Process.output { cmd := "stat", args := #["-f", "-c", "%a %S", d.toString] }
          let f2 ← figure
          let want :=
            match st.stdout.trimAscii.toString.splitOn " " with
            | [a, s] => a.toNat?.getD 0 * s.toNat?.getD 0
            | _ => 0
          match f1, f2 with
          | some a, some b =>
            pure
              (decide (0 < a) && decide (min a b ≤ want + 16777216) &&
                decide (want ≤ max a b + 16777216))
          | _, _ => pure false
        let ok ← (List.range 3).anyM fun _ => within
        let absent ←
          match ← FvdepIO.Grow.free (d / "none").toString with
          | .free (.error _) => pure true
          | _ => pure false
        IO.FS.removeDirAll d
        return ok && absent),
    ("grow io: A2 + F3 — stage = a plain name under stage/ (0700) with its .owner held (a " ++
        "second take = busy); the sweep keeps it; unstage removes it; the sweep removes a dead " ++
        "staging, keeps a dot-led name",
      do
        let d ← IO.FS.createTempDir
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let r := d.toString
        let u ←
          match ← g gs (.stage r) with
          | .staged (.ok u) => pure u
          | _ => pure ""
        let dir := r ++ "/stage/" ++ u
        let held ←
          match ← FvdepIO.Grow.lock (← IO.mkRef ({} : FvdepIO.Grow.State)) (dir ++ "/.owner") with
          | .lock .busy => pure true
          | _ => pure false
        let m1 ← modeOf (r ++ "/stage")
        let m2 ← modeOf dir
        discard <| g gs (.sweep r)
        let kept ← System.FilePath.isDir dir
        discard <| g gs (.unstage dir)
        let gone := !(← System.FilePath.pathExists dir)
        let pruned := !(← (d / "stage").pathExists)
        IO.FS.createDirAll (d / "stage" / "dead")
        IO.FS.writeFile (d / "stage" / "dead" / ".owner") ""
        IO.FS.createDirAll (d / "stage" / ".tmp")
        IO.FS.writeFile (d / "stage" / ".tmp" / ".owner") ""
        discard <| g gs (.sweep r)
        let dead := !(← System.FilePath.pathExists (d / "stage" / "dead"))
        let dot ← System.FilePath.isDir (d / "stage" / ".tmp")
        IO.FS.removeDirAll d
        return u != "" && !u.startsWith "." && held && m1 == "700" && m2 == "700" && kept &&
          gone && pruned && dead && dot),
    ("grow io: A5 + F3 — admitDir = a plain <n>-… name under admit/ (0700), its .owner held; " ++
        "reclaim removes attempt n's dead directories alone (11-…, a held one kept); unstage " ++
        "removes it, admit/ kept",
      do
        let d ← IO.FS.createTempDir
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let r := d.toString
        let u ←
          match ← g gs (.admitDir r 1) with
          | .staged (.ok u) => pure u
          | _ => pure ""
        let dir := r ++ "/admit/" ++ u
        let held ←
          match ← FvdepIO.Grow.lock (← IO.mkRef ({} : FvdepIO.Grow.State)) (dir ++ "/.owner") with
          | .lock .busy => pure true
          | _ => pure false
        let m1 ← modeOf (r ++ "/admit")
        let m2 ← modeOf dir
        IO.FS.createDirAll (d / "admit" / "1-dead")
        IO.FS.writeFile (d / "admit" / "1-dead" / ".owner") ""
        IO.FS.createDirAll (d / "admit" / "11-dead")
        IO.FS.writeFile (d / "admit" / "11-dead" / ".owner") ""
        discard <| g gs (.reclaim r 1)
        let dead := !(← System.FilePath.pathExists (d / "admit" / "1-dead"))
        let other ← System.FilePath.isDir (d / "admit" / "11-dead")
        let kept ← System.FilePath.isDir dir
        discard <| g gs (.unstage dir)
        let gone := !(← System.FilePath.pathExists dir)
        let admitKept ← System.FilePath.isDir (d / "admit")
        IO.FS.removeDirAll d
        return u.startsWith "1-" && u.length > 2 && held && m1 == "700" && m2 == "700" && dead &&
          other && kept && gone && admitKept),
    ("grow io: A5 — admitCache d = the admission's cache root: dest names d (destOf + the " ++
        "admission's route), not FVDEP_CACHE; the base read's run directory under d",
      do
        let d ← IO.FS.createTempDir
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let as ← IO.mkRef ({} : FvdepIO.Admit.State)
        let c := (d / "cache").toString
        discard <| FvdepIO.Grow.perform gs as (.admitCache c)
        let got ← FvdepIO.Admit.destOf (← as.get) d.toString
        let routed ← FvdepIO.Admit.perform as (.dest d.toString)
        discard <| FvdepIO.Admit.perform as (.base (d / "absent").toString "HEAD")
        let run := (← as.get).run.map fun r => r.toString.startsWith (c ++ "/runs/")
        FvdepIO.Admit.cleanup as
        let want := (← IO.FS.realPath d).toString ++ "/cache"
        IO.FS.removeDirAll d
        let ok :=
          match got with
          | .ok dst => dst.cache.head? == some want
          | .error _ => false
        let ok2 :=
          match routed with
          | .dest (.ok dst) => dst.cache.head? == some want
          | _ => false
        return ok && ok2 && run == some true),
    ("grow io: A5 — the admission's tools run under the admission's cache root (a root below a " ++
        "file = its failure, naming the root)",
      do
        let d ← IO.FS.createTempDir
        IO.FS.writeFile (d / "f") ""
        let root := (d / "f" / "cache").toString
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let as ← IO.mkRef ({} : FvdepIO.Admit.State)
        discard <| FvdepIO.Grow.perform gs as (.admitCache root)
        let why ←
          tryCatch
            (do
              match ← FvdepIO.Admit.perform as .tools with
              | .tools (.error k) => pure k.detail
              | _ => pure "")
            fun e => pure (toString e)
        FvdepIO.Admit.cleanup as
        IO.FS.removeDirAll d
        return (why.splitOn (d / "f").toString).length > 1),
    ("grow io: A2 — publish creates rankings/ (0750) + the file (0644); present = read back, " ++
        "nothing written (the same mtime)",
      do
        let d ← IO.FS.createTempDir
        let rd := (d / "rankings").toString
        let b := "abc\n".toUTF8
        let c1 ←
          match ← FvdepIO.Grow.publish rd "x.json" b with
          | .published .created => pure true
          | _ => pure false
        let md ← modeOf rd
        let mf ← modeOf (rd ++ "/x.json")
        let t1 ← (System.FilePath.mk (rd ++ "/x.json")).metadata
        IO.sleep 20
        let c2 ←
          match ← FvdepIO.Grow.publish rd "x.json" b with
          | .published (.present (.bytes b')) => pure (b'.data == b.data)
          | _ => pure false
        let t2 ← (System.FilePath.mk (rd ++ "/x.json")).metadata
        IO.FS.removeDirAll d
        return c1 && c2 && md == "750" && mf == "644" && t1.modified.sec == t2.modified.sec &&
          t1.modified.nsec == t2.modified.nsec),
    ("grow io: I7 — the built fvdep-grow rank through a fake curl first on PATH: the exact " ++
        "argv per request, the environment LANG + PATH alone, its own process group; the " ++
        "snapshot 0644 under rankings/ (0750), the staging + stage/ removed",
      do
        let d ← IO.FS.createTempDir
        let bin := d / "bin"
        IO.FS.createDirAll bin
        IO.FS.writeFile (bin / "curl") fakeCurl
        IO.setAccessRights (bin / "curl")
            { user := { read := true, write := true, execution := true } }
        IO.FS.writeFile (d / "names") "single\n"
        let root := (d / "g").toString
        let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
        let o ←
          IO.Process.output
            { cmd := "timeout"
              args := #["20", ".lake/build/bin/fvdep-grow", "rank", "--candidates",
                  (d / "names").toString]
              env := #[("FVDEP_GROWTH_STATE", some root), ("PATH", some path)] }
        let argv ← IO.FS.readFile (bin / "argv.0")
        let env ← IO.FS.readFile (bin / "env.0")
        let pg ← IO.FS.readFile (bin / "pgrp.0")
        let pid ← IO.FS.readFile (bin / "pid.0")
        let ls := argv.splitOn "\n"
        let out := ls.getD 16 ""
        let wurl := "https://api.npmjs.org/downloads/point/last-week"
        let expect :=
          ["-q", "--silent", "--show-error", "--globoff", "--proto", "=https", "--tlsv1.2",
            "--max-redirs", "0", "--max-filesize", "1048576", "--max-time", "60", "--user-agent",
            "package-growth-client/1", "--output"]
        let snaps ← (System.FilePath.mk (root ++ "/rankings")).readDir
        let mf ←
          match snaps.toList with
          | [e] => modeOf e.path.toString
          | _ => pure ""
        let md ← modeOf (root ++ "/rankings")
        let staged := !(← (System.FilePath.mk (root ++ "/stage")).pathExists)
        IO.FS.removeDirAll d
        return o.exitCode == 0 &&
          o.stdout.startsWith
            "Ranked 1 npm packages by downloads 2026-07-07..2026-07-13 (snapshot " &&
          ls.take 16 == expect && out.startsWith (root ++ "/stage/") &&
          out.endsWith "/answer" &&
          ls.drop 17 == ["--write-out", "%{http_code}", wurl, ""] &&
          env == "LANG\nPATH\n" && pg.trimAscii.toString == pid.trimAscii.toString &&
          mf == "644" && md == "750" && staged),
    ("grow io: I7 — each request's earlier answer removed first: a 200 without a body reads " ++
        "as empty bytes (never the window's answer)",
      do
        let d ← IO.FS.createTempDir
        let bin := d / "bin"
        IO.FS.createDirAll bin
        IO.FS.writeFile (bin / "curl") fakeCurl
        IO.setAccessRights (bin / "curl")
            { user := { read := true, write := true, execution := true } }
        IO.FS.writeFile (d / "names") "nobody\n"
        let root := (d / "g").toString
        let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
        let o ←
          IO.Process.output
            { cmd := "timeout"
              args := #["20", ".lake/build/bin/fvdep-grow", "rank", "--candidates",
                  (d / "names").toString]
              env := #[("FVDEP_GROWTH_STATE", some root), ("PATH", some path)] }
        IO.FS.removeDirAll d
        return o.exitCode == 2 && o.stdout.isEmpty &&
          o.stderr ==
            "fetch: https://api.npmjs.org/downloads/point/2026-07-07:2026-07-13/nobody: " ++
              "the answer is outside fvdep's JSON profile\n"),
    ("grow io: S3 — a lock file created empty + held; a second take = busy; released, taken " ++
        "again; a directory at the path = a fault",
      do
        let d ← IO.FS.createTempDir
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let p := (d / ".fvdep-grow.lock").toString
        let r1 ← g gs (.lock p)
        let r2 ← g gs (.lock p)
        let u1 ← g gs (.unlock p)
        let r3 ← g gs (.lock p)
        let size := (← (System.FilePath.mk p).metadata).byteSize
        FvdepIO.Grow.cleanup gs
        let q := (d / "dir.lock").toString
        IO.FS.createDir q
        let r4 ← g gs (.lock q)
        IO.FS.removeDirAll d
        return size == 0 &&
            match r1, r2, u1, r3, r4 with
            | .lock .held, .lock .busy, .written (.ok ()), .lock .held, .lock (.fault _) => true
            | _, _, _, _, _ => false),
    ("grow io: S1 + F2 + B6 — the root's kinds, created 0750 (again = a fault), state.json " ++
        "replaced 0644, the dev clock's list (the last repeating)",
      do
        let d ← IO.FS.createTempDir
        let gs ← IO.mkRef ({ times := some [5, 7] } : FvdepIO.Grow.State)
        let root := (d / "state").toString
        let k0 ← g gs (.examine root)
        let m1 ← g gs (.mkroot root)
        let m2 ← g gs (.mkroot root)
        let k1 ← g gs (.examine root)
        let rootMode ← modeOf root
        let p ← g gs (.putState root "{}\n".toUTF8)
        let bytes ← IO.FS.readBinFile (System.FilePath.mk root / "state.json")
        let fileMode ← modeOf (root ++ "/state.json")
        let k2 ← g gs (.examine (root ++ "/state.json"))
        IO.FS.createDirAll (d / "elsewhere")
        discard <| IO.Process.output
            { cmd := "ln", args := #["-s", (d / "elsewhere").toString, (d / "link").toString] }
        let k3 ← g gs (.examine (d / "link").toString)
        let c1 ← g gs .now
        let c2 ← g gs .now
        let c3 ← g gs .now
        IO.FS.removeDirAll d
        return rootMode == "750" && fileMode == "644" && bytes == "{}\n".toUTF8 &&
            match k0, m1, m2, k1, p, k2, k3, c1, c2, c3 with
            | .examine .absent, .written (.ok ()), .written (.error _), .examine .dir,
                .written (.ok ()), .examine .other, .examine .other, .now 5, .now 7, .now 7 =>
              true
            | _, _, _, _, _, _, _, _, _, _ => false),
    ("grow io: S1 — fvdep-grow queue add over a root that is a link to a directory or a regular " ++
        "file = `io: <root> is not a directory`, exit 2, stdout empty; the target + the file kept",
      do
        let d ← IO.FS.createTempDir
        IO.FS.createDirAll (d / "target")
        discard <| IO.Process.output
            { cmd := "ln", args := #["-s", (d / "target").toString, (d / "link").toString] }
        IO.FS.writeFile (d / "file") "x"
        let link := (d / "link").toString
        let file := (d / "file").toString
        let (c1, o1, e1) ← runGrow link ["queue", "add", "npm:a"]
        let (c2, o2, e2) ← runGrow file ["queue", "add", "npm:a"]
        let inTarget ← (d / "target").readDir
        let kept ← IO.FS.readFile (d / "file")
        IO.FS.removeDirAll d
        return c1 == 2 && o1 == "" && e1 == s!"io: {link} is not a directory\n" && c2 == 2 &&
            o2 == "" && e2 == s!"io: {file} is not a directory\n" && inTarget.isEmpty &&
          kept == "x"),
    ("grow io: S3 — a FIFO at the state lock = `io: <lock> could not be locked: the lock file " ++
        "is not a regular file`, exit 2, no state written (the run never blocks on it)",
      do
        let d ← IO.FS.createTempDir
        let root := (d / "state").toString
        IO.FS.createDir root
        let lock := root ++ "/.fvdep-grow.lock"
        discard <| IO.Process.output { cmd := "mkfifo", args := #[lock] }
        let (c, o, e) ← runGrow root ["queue", "add", "npm:a"]
        let wrote ← (System.FilePath.mk root / "state.json").pathExists
        IO.FS.removeDirAll d
        return c == 2 && o == "" &&
            e == s!"io: {lock} could not be locked: the lock file is not a regular file\n" &&
          !wrote),
    ("grow io: B6 — the shipped clock = POSIX seconds: a queue entry's `added` lies between " ++
        "`date +%s` before + after the run",
      do
        let d ← IO.FS.createTempDir
        let root := (d / "state").toString
        let t0 ← dateNow
        let (c, _, _) ← runGrow root ["queue", "add", "npm:a"]
        let t1 ← dateNow
        let bytes ← IO.FS.readBinFile (System.FilePath.mk root / "state.json")
        IO.FS.removeDirAll d
        return c == 0 && 0 < t0 &&
            match Grow.decodeState bytes with
            | .ok st => st.queue.any fun e => t0 ≤ e.added && e.added ≤ t1
            | .error _ => false),
    ("grow io: C5 — a root naming an LF + an ESC = one stderr line, its controls escaped (§1)",
      do
        let d ← IO.FS.createTempDir
        let file := (d / ("a\nb" ++ String.singleton (Char.ofNat 27))).toString
        IO.FS.writeFile file "x"
        let (c, o, e) ← runGrow file ["queue", "add", "npm:a"]
        IO.FS.removeDirAll d
        return c == 2 && o == "" && e == s!"io: {d.toString}/a\\nb\\u001B is not a directory\n"),
    ("grow io: G1 + G2 — fvdep-dev grow next (the shipped plan + interpreter) through a fake " ++
        "git first on PATH: rev-parse's exact argv (hooks off, the repository named), the whole " ++
        "environment (U5b L3's local list + GIT_NO_REPLACE_OBJECTS=1); exit 1 + nothing printed " ++
        "= no main",
      do
        let d ← IO.FS.createTempDir
        let bin := d / "bin"
        IO.FS.createDirAll bin
        IO.FS.writeFile (bin / "git") fakeGit
        IO.setAccessRights (bin / "git")
            { user := { read := true, write := true, execution := true } }
        let root := (d / "g").toString
        let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
        let (q, _, _) ← runDev root path ["queue", "add", "npm:a"]
        let (c, o, e) ← runDev root path ["next"]
        let argv ← IO.FS.readFile (bin / "gargv.0")
        let genv ← IO.FS.readFile (bin / "genv.0")
        let more ← (bin / "gargv.1").pathExists
        IO.FS.removeDirAll d
        return q == 0 && c == 2 && o.isEmpty &&
          e == "the growth repository has no main: push main first\n" &&
          argv.splitOn "\n" ==
            ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ root ++ "/repo.git", "rev-parse",
              "--verify", "--quiet", "--end-of-options", "refs/heads/main^{commit}", ""] &&
          genv.splitOn "\n" ==
            ["GIT_ASKPASS=", "GIT_CONFIG_GLOBAL=/dev/null", "GIT_CONFIG_NOSYSTEM=1",
              "GIT_NO_REPLACE_OBJECTS=1", "GIT_TERMINAL_PROMPT=0", "HOME=" ++ root ++ "/repo.git",
              "LC_ALL=C", "PATH=" ++ path, "SSH_ASKPASS=", ""] &&
          !more),
    ("grow io: G2 — git's stderr: its first 4 KiB kept, its first nonblank line named; 4,096 " ++
        "LFs first = none (git's exit), 4,095 LFs + fatal: late = the cut line f",
      do
        let d ← IO.FS.createTempDir
        let bin := d / "bin"
        IO.FS.createDirAll bin
        let root := (d / "g").toString
        let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
        let (q, _, _) ← runDev root path ["queue", "add", "npm:a"]
        let after (blank : Nat) : IO (UInt32 × String × String) := do
          IO.FS.writeFile (bin / "git") (fakeGitErr blank)
          IO.setAccessRights (bin / "git")
              { user := { read := true, write := true, execution := true } }
          runDev root path ["next"]
        let r0 ← after 0
        let r1 ← after 4095
        let r2 ← after 4096
        IO.FS.removeDirAll d
        let rd (why : String) : String :=
          "io: the growth repository " ++ root ++ "/repo.git could not be read: " ++ why ++ "\n"
        return q == 0 && r0 == (2, "", rd "fatal: late") && r1 == (2, "", rd "f") &&
          r2 == (2, "", rd "git exited with 128")),
    ("grow io: F3 — unstage removes stage/ once it leaves it empty; a second staging keeps it; " ++
        "a stage after the prune creates it again",
      do
        let d ← IO.FS.createTempDir
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let r := d.toString
        let nameOf (x : Grow.Response) : String :=
          match x with
          | .staged (.ok u) => u
          | _ => ""
        let u1 := nameOf (← g gs (.stage r))
        let u2 := nameOf (← g gs (.stage r))
        discard <| g gs (.unstage (r ++ "/stage/" ++ u1))
        let kept ← (d / "stage").isDir
        discard <| g gs (.unstage (r ++ "/stage/" ++ u2))
        let pruned := !(← (d / "stage").pathExists)
        let u3 := nameOf (← g gs (.stage r))
        let again ← (d / "stage" / u3).isDir
        discard <| g gs (.unstage (r ++ "/stage/" ++ u3))
        let pruned2 := !(← (d / "stage").pathExists)
        IO.FS.removeDirAll d
        return u1 != "" && u2 != "" && u1 != u2 && kept && pruned && u3 != "" && again && pruned2),
    ("grow io: F3 — a try whose dot-led directory meets stage/'s removal (ENOENT) answers none; " ++
        "another fault answers its text",
      do
        let d ← IO.FS.createTempDir
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let sdir := (d / "stage").toString
        let gone ←
          FvdepIO.Grow.stageIn gs sdir fun p => throw (IO.Error.noFileOrDirectory p 2 "gone")
        let denied ←
          FvdepIO.Grow.stageIn gs sdir fun p => throw (IO.Error.permissionDenied (some p) 13 "no")
        IO.FS.removeDirAll d
        return gone.isNone &&
          match denied with
          | some (.staged (.error _)) => true
          | _ => false),
    ("grow io: F3 — stage tries again while stage/ vanishes: 16 tries, the first answer kept; " ++
        "none in all 16 = the error naming it",
      do
        let n ← IO.mkRef 0
        let once (k : Nat) : IO (Option Grow.Response) := do
          n.modify (· + 1)
          return if (← n.get) < k then none else some (.staged (.ok "x"))
        let a ← FvdepIO.Grow.retry "/g/stage" (once 16)
        let c1 ← n.get
        n.set 0
        let b ← FvdepIO.Grow.retry "/g/stage" (once 17)
        let c2 ← n.get
        return c1 == 16 && c2 == 16 &&
          (match a with
            | .staged (.ok "x") => true
            | _ => false) &&
          match b with
          | .staged (.error e) => e == "/g/stage was removed under each of 16 tries"
          | _ => false),
    ("grow io: F3 — a listing = each entry's name (bytes), its type without following + its " ++
        "size; a component that is a link or a file = not a directory; absent = absent; " ++
        "past the cap = over",
      do
        let d ← IO.FS.createTempDir
        let root := d.toString
        IO.FS.createDirAll (d / "attempts" / "1" / "inputs" / "d")
        IO.FS.writeFile (d / "attempts" / "1" / "inputs" / "a") "abc"
        let sh (c : String) : IO Unit :=
          discard <| IO.Process.output { cmd := "sh", args := #["-c", c] }
        sh ("cd '" ++ root ++ "/attempts/1/inputs' && ln -s a l && mkfifo p && " ++
          ": > \"$(printf '\\377A')\"")
        sh ("cd '" ++ root ++ "/attempts' && ln -s 1 link && : > file")
        let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
        let lst (rel : List String) (cap : Nat) : IO Grow.Listing := do
          match ← g gs (.list root rel cap) with
          | .listed l => pure l
          | _ => pure (.fault "another kind")
        let es ← lst ["attempts", "1", "inputs"] 4096
        let ok :=
          match es with
          | .entries xs =>
            let ys := xs.mergeSort fun x y => decide (x.name ≤ y.name)
            ys.map (fun e => (e.name, e.kind)) ==
                [([97], .regular), ([100], .directory), ([108], .link), ([112], .fifo),
                  ([0xff, 0x41], .regular)] &&
              (ys.find? (·.name == [97])).map (·.bytes) == some 3
          | _ => false
        let viaLink ← lst ["attempts", "link", "inputs"] 4096
        let viaFile ← lst ["attempts", "file", "x"] 4096
        let atFile ← lst ["attempts", "file"] 4096
        let gone ← lst ["attempts", "9", "inputs"] 4096
        let past ← lst ["attempts", "1", "inputs"] 4
        let top ← lst [] 4096
        -- a name that is no UTF-8 text: IO.FS.removeDirAll reads names as text + misses it
        discard <| IO.Process.output { cmd := "rm", args := #["-rf", root] }
        let isNotDir (l : Grow.Listing) : Bool :=
          match l with
          | .notDir => true
          | _ => false
        return ok && isNotDir viaLink && isNotDir viaFile && isNotDir atFile &&
          (match gone with
            | .absent => true
            | _ => false) &&
            (match past with
            | .over => true
            | _ => false) &&
            match top with
            | .entries [e] =>
              e.name == [97, 116, 116, 101, 109, 112, 116, 115] && e.kind == .directory
            | _ => false),
    ("grow io: C4 — fvdep-grow status: an absent root = its line, exit 0, nothing created; an " ++
        "empty root = the report, the tree unchanged (no lock file, no stage/)",
      do
        let d ← IO.FS.createTempDir
        let absent := (d / "none").toString
        let (c1, o1, e1) ← runGrow absent ["status"]
        let made ← (d / "none").pathExists
        let (c2, o2, e2) ← runGrow d.toString ["status"]
        let entries ← d.readDir
        IO.FS.removeDirAll d
        return c1 == 0 && o1 == "no growth state at " ++ absent ++ "\n" && e1 == "" && !made &&
          c2 == 0 && o2.startsWith "budget 0/480 minutes today\nno growth repository at " &&
          e2 == "" && entries.size == 0),
    ("grow io: F3 — an entry gone between readdir + its fstatat is left out + the listing goes " ++
        "on (fvdep-grow status under an LD_PRELOAD fstatat answering ENOENT for one name)",
      do
        let d ← IO.FS.createTempDir
        let root := (d / "g").toString
        IO.FS.createDirAll (d / "g" / "attempts" / "7")
        IO.FS.createDirAll (d / "g" / "attempts" / "8")
        IO.FS.writeFile (d / "gone.c") goneC
        let so := (d / "gone.so").toString
        let cc ←
          IO.Process.output
            { cmd := "gcc"
              args := #["-shared", "-fPIC", "-o", so, (d / "gone.c").toString] }
        let status (gone : Option String) : IO (UInt32 × String × String) := do
          let o ←
            IO.Process.output
              { cmd := "timeout"
                args := #["20", ".lake/build/bin/fvdep-grow", "status"]
                env :=
                  #[("FVDEP_GROWTH_STATE", some root), ("LD_PRELOAD", some so),
                    ("FVDEP_TEST_GONE", gone)] }
          return (o.exitCode, o.stdout, o.stderr)
        let (c0, o0, e0) ← status none
        let (c1, o1, e1) ← status (some "7")
        discard <| IO.Process.output { cmd := "rm", args := #["-rf", d.toString] }
        let has (o s : String) : Bool := (o.splitOn s).length > 1
        let o7 := "orphan " ++ root ++ "/attempts/7\n"
        let o8 := "orphan " ++ root ++ "/attempts/8\n"
        return cc.exitCode == 0 && c0 == 0 && e0 == "" && has o0 o7 && has o0 o8 && c1 == 0 &&
          e1 == "" && !has o1 o7 && has o1 o8)]

/-- `sh -c cmd` (a fixture step): its exit code. -/
def shell (cmd : String) : IO UInt32 := do
  let o ← IO.Process.output { cmd := "sh", args := #["-c", cmd] }
  return o.exitCode

/-- Whether something lies at `p`, a final link included (never followed). -/
def present (p : String) : IO Bool := do
  return (← shell s!"test -e '{p}' || test -L '{p}'") == 0

def okW : Grow.Response → Bool
  | .written (.ok ()) => true
  | _ => false

def errW : Grow.Response → Bool
  | .written (.error _) => true
  | _ => false

/-- A3's file effects (U13-P4b): `remove`, `mkdirs` + `put` on real directories. -/
def startIoCases : List (String × IO Bool) :=
  [("grow io: A3 — remove: an absent path = nothing; a regular file unlinked; a directory " ++
        "removed whole, a link inside removed itself (its target kept)",
      do
        let d ← IO.FS.createTempDir
        let t ← IO.FS.createTempDir
        let r := d.toString
        let _ ←
          shell
            (s!"mkdir -p '{r}/attempts/1/inputs' && echo x > '{r}/attempts/1/inputs/old' && " ++
              s!"echo k > '{t}/keep' && ln -s '{t}' '{r}/attempts/1/lnk' && echo f > '{r}/file'")
        let a ← FvdepIO.Grow.remove r ["attempts", "9"]
        let b ← FvdepIO.Grow.remove r ["attempts", "1"]
        let c ← FvdepIO.Grow.remove r ["file"]
        let gone1 ← present s!"{r}/attempts/1"
        let kept ← present s!"{r}/attempts"
        let goneF ← present s!"{r}/file"
        let target ← present s!"{t}/keep"
        IO.FS.removeDirAll d
        IO.FS.removeDirAll t
        return okW a && okW b && okW c && !gone1 && kept && !goneF && target),
    ("grow io: A3 — remove never follows a link: a link on the way, a link or a FIFO at the " ++
        "end = a fault, nothing removed",
      do
        let d ← IO.FS.createTempDir
        let t ← IO.FS.createTempDir
        let r := d.toString
        let _ ←
          shell
            (s!"mkdir -p '{t}/1' && echo k > '{t}/1/keep' && ln -s '{t}' '{r}/attempts' && " ++
              s!"ln -s '{t}' '{r}/end' && mkfifo '{r}/fifo'")
        let a ← FvdepIO.Grow.remove r ["attempts", "1"]
        let b ← FvdepIO.Grow.remove r ["end"]
        let c ← FvdepIO.Grow.remove r ["fifo"]
        let keep ← present s!"{t}/1/keep"
        let link ← present s!"{r}/end"
        let fifo ← present s!"{r}/fifo"
        IO.FS.removeDirAll d
        IO.FS.removeDirAll t
        return errW a && errW b && errW c && keep && link && fifo),
    ("grow io: A3 — mkdir: each absent component created mode 0700 (the umask's 0755 " ++
        "tightened), a present one kept; a link or a file on the way = a fault, nothing made",
      do
        let d ← IO.FS.createTempDir
        let t ← IO.FS.createTempDir
        let r := d.toString
        let _ ← shell s!"mkdir -m 755 '{r}/p' && ln -s '{t}' '{r}/l' && echo f > '{r}/f'"
        let a ← FvdepIO.Grow.mkdirs r ["a", "b", "c"]
        let b ← FvdepIO.Grow.mkdirs r ["p", "q"]
        let c ← FvdepIO.Grow.mkdirs r ["l", "x"]
        let e ← FvdepIO.Grow.mkdirs r ["f", "x"]
        let modes ← ["a", "a/b", "a/b/c", "p", "p/q"].mapM fun s => modeOf s!"{r}/{s}"
        let through ← present s!"{t}/x"
        IO.FS.removeDirAll d
        IO.FS.removeDirAll t
        return okW a && okW b && errW c && errW e && !through &&
            modes == ["700", "700", "700", "755", "700"]),
    ("grow io: A3 — put: the bytes at <root>/<rel>/<name>, mode 0600 (the umask's 0644 " ++
        "tightened); a second put replaces them whole, no temporary file left",
      do
        let d ← IO.FS.createTempDir
        let r := d.toString
        let a ← FvdepIO.Grow.mkdirs r ["i"]
        let b ← FvdepIO.Grow.put r ["i"] "n" "first".toUTF8
        let m1 ← modeOf s!"{r}/i/n"
        let c ← FvdepIO.Grow.put r ["i"] "n" "2nd".toUTF8
        let m2 ← modeOf s!"{r}/i/n"
        let got ← IO.FS.readBinFile s!"{r}/i/n"
        let names ← (System.FilePath.mk s!"{r}/i").readDir
        IO.FS.removeDirAll d
        return okW a && okW b && okW c && m1 == "600" && m2 == "600" &&
            got.data == "2nd".toUTF8.data && names.size == 1)]

end GrowIOT

def main : IO UInt32 := do
  let seed : UInt64 ←
    do
      match (← IO.getEnv "FVDEP_TEST_SEED").bind String.toNat? with
      | some n =>
        pure n.toUInt64
      | none =>
        pure 0x5EEDF0DE00000001
  IO.println s!"seed {seed}"
  -- `FVDEP_TEST_ONLY=<text>` = the cases whose name holds it (the cli checks above always run).
  let only := (← IO.getEnv "FVDEP_TEST_ONLY").getD ""
  let keep (name : String) : Bool := only.isEmpty || (name.splitOn only).length > 1
  let generated := argLists seed 2000
  let results ←
    ([check "cli: --version prints exactly \"fvdep <version>\" + LF on stdout, rc 0" fun _ =>
                run ["--version"] == ⟨s!"fvdep {Fvdep.version}\n", "", 0⟩,
              check "cli: help + --help print usage on stdout, rc 0" fun _ =>
                run ["help"] == ⟨usage, "", 0⟩ && run ["--help"] == ⟨usage, "", 0⟩,
              check "cli: help <command> + <command> --help print usage on stdout, rc 0" fun _ =>
                run ["help", "help"] == ⟨usage, "", 0⟩ && run ["help", "--help"] == ⟨usage, "", 0⟩,
              check "cli: no argument → usage on stderr, rc 2" fun _ => run [] == ⟨"", usage, 2⟩,
              check "cli: unknown command, unknown option, extra argument → usage on stderr, rc 2"
                fun _ =>
                run ["frobnicate"] == ⟨"", usage, 2⟩ && run ["--frobnicate"] == ⟨"", usage, 2⟩ &&
                  run ["--version", "extra"] == ⟨"", usage, 2⟩ &&
                  run ["help", "help", "x"] == ⟨"", usage, 2⟩,
              check "cli: usage starts with the usage line + names every command and option"
                fun _ =>
                usage.startsWith "Usage: fvdep <command>" &&
                  ["help [<command>]", "--help", "--version", "  check ", "  lock ", "  status ",
                        "  init ", "  list ", "  show ", "  brief ", "  build-lib "].all
                    fun s => (usage.splitOn s).length > 1,
              check s!"cli: {generated.length} generated argument lists match the contract table"
                fun _ => generated.all fun args => run args == expected args,
              check "cli: generated lists reach every outcome class" fun _ =>
                [0, 2].all fun rc => generated.any fun args => (run args).exit == rc,
              check "cli: a leading --project routes oracle; two --project options = none (U8 A3)"
                fun _ =>
                (FvdepCore.Cli.oracleArgs ["--project", "p", "oracle", "base64.encode@1.0.0"]).map
                      (·.2) ==
                    some (some "p") &&
                  (FvdepCore.Cli.oracleArgs
                      ["--project", "p", "oracle", "base64.encode@1.0.0", "--project",
                        "q"]).isNone &&
                  (FvdepCore.Cli.oracleArgs ["--project", "p", "oracle", "--project"]).isNone &&
                  run ["--project", "p", "oracle", "--help"] ==
                    ⟨FvdepCore.Oracle.Command.usage, "", 0⟩ &&
                  run ["--project", "p", "oracle"] == ⟨"", FvdepCore.Oracle.Command.usage, 2⟩,
              check "cli: check's grammar (U8 C1 + A3): ids, --json once, one --project" fun _ =>
                let p := FvdepCore.Cli.checkArgs
                (p ["check"]).map (·.ids.length) == some 0 &&
                  (p ["check", "base64.encode", "semver.parse"]).map (·.ids.length) == some 2 &&
                  (p ["check", "base64.encode", "--project", "d"]).map (·.project) ==
                    some (some "d") &&
                  (p ["--project", "d", "check", "base64.encode"]).map (·.project) ==
                    some (some "d") &&
                  (p ["check", "--json"]).map (·.json) == some true &&
                  (p ["--project", "d", "check", "--project", "e"]).isNone &&
                  (p ["check", "--project", "d", "--project", "e"]).isNone &&
                  (p ["check", "--project"]).isNone &&
                  (p ["check", "--json", "--json"]).isNone &&
                  (p ["check", "--frobnicate"]).isNone &&
                  (p ["check", "Not-An-Id"]).isNone &&
                  (p ["checks"]).isNone,
              check
                "cli: every well-formed check line routes (--json too); help + usage (U8 C1, J1)"
                fun _ =>
                (FvdepCore.Cli.checkArgs ["check", "--json"]).isSome &&
                  (FvdepCore.Cli.checkArgs ["check", "base64.encode"]).isSome &&
                  run ["check", "--help"] == ⟨FvdepCore.Workflow.Check.usage, "", 0⟩ &&
                  run ["help", "check"] == ⟨FvdepCore.Workflow.Check.usage, "", 0⟩ &&
                  run ["--project", "p", "check", "--help"] ==
                    ⟨FvdepCore.Workflow.Check.usage, "", 0⟩ &&
                  run ["--project", "p", "check", "x", "--help"] ==
                    ⟨"", FvdepCore.Workflow.Check.usage, 2⟩] ++
            (Core.cases ++ Json.cases ++ Doc.cases ++ Index.cases ++ Registry.cases ++
                  Budget.cases ++
                  ObserveT.cases ++
                  AdmitT.cases ++
                  Rules.cases ++
                  ProfileRules.cases ++
                  Statuses.cases ++
                  Assemble.cases ++
                  ProfileIndex.cases ++
                  History.cases ++
                  Hash.cases ++
                  Sha512T.cases ++
                  Manifest.cases ++
                  Sandbox.cases ++
                  Step.cases ++
                  Cache.cases ++
                  Snapshot.cases ++
                  PhaseD.cases ++
                  ExportR.cases ++
                  JudgeX.cases ++
                  JudgeX.sCases ++
                  JudgeX.gCases ++
                  JudgeX.kCases ++
                  LibraryT.cases seed ++
                  LibraryR.cases seed ++
                  WireT.cases seed ++
                  OracleT.cases ++
                  CheckT.cases ++
                  StatusT.cases ++
                  InitT.cases ++
                  ListT.cases ++
                  ShowT.cases ++
                  ProfileReportT.cases ++
                  OracleProfileT.cases ++
                  ProfileCheckT.cases ++
                  BriefT.cases ++
                  AdapterT.cases ++
                  DiffT.cases ++
                  ProfileR.cases ++
                  ProfileC.cases ++
                  CLibT.cases ++
                  BuildLibT.cases ++
                  ProfileAlgT.cases ++
                  LifecycleT.cases ++
                  RecordT.cases ++
                  FetchT.cases ++
                  SnapshotT.cases ++
                  OutdatedT.cases ++
                  UpgradeT.cases ++
                  DiffCmdT.cases ++
                  TransportT.cases ++
                  TransportStageT.cases ++
                  ScanTomlT.cases ++
                  ScanYamlT.cases ++
                  ScanModelT.cases ++
                  ScanCargoT.cases ++
                  ScanUvT.cases ++
                  GrowCodecT.cases ++
                  GrowSchedT.cases ++
                  GrowAdmitT.cases ++
                  GrowDeltaT.cases ++
                  GrowCliT.cases ++
                  GrowQueueT.cases ++
                  GrowRankT.cases ++
                  GrowNextT.cases ++ GrowStatusT.cases ++ GrowStartT.cases ++ GrowInputT.cases ++
                  GrowFinishT.cases ++
                  GrowJudgingT.cases ++ GrowJudgingT.judgedCases ++
                  ScanLakeT.cases ++
                  ScanNpmT.cases ++
                  ScanPnpmT.cases ++
                  ScanCmdT.cases).filterMap
              fun c => if keep c.1 then some (check c.1 c.2) else none).mapM
        id
  let ioResults ←
    (Manifest.ioCases ++ Sys.ioCases ++ Spawn.ioCases ++ Step.ioCases ++ Cache.ioCases ++
              Snapshot.ioCases ++
              Sha512T.ioCases ++
              PhaseIO.ioCases ++
              AdmitIO.ioCases ++
              LibraryT.ioCases ++
              LibraryR.ioCases ++
              OracleT.ioCases ++
              ProfileCheckT.ioCases ++
              CheckT.ioCases ++
              LockT.ioCases ++
              StatusT.ioCases ++
              SnapshotT.ioCases ++
              OutdatedT.ioCases ++
              UpgradeT.ioCases ++
              ListT.ioCases ++
              DiffT.ioCases ++
              GrowIOT.ioCases ++ GrowIOT.startIoCases ++
              ObserveDriverT.ioCases ++
              JudgeX.ioCases ++
              ProfileC.ioCases ++
              ProfileRules.ioCases ++
              CLibT.ioCases).filter
          (fun c => keep c.1) |>.mapM
        fun c => checkIO c.1 c.2
  let results := results ++ ioResults
  let slowest := results.foldl (fun a r => if r.ms > a.ms then r else a) ⟨"none", true, 0⟩
  let failed := (results.filter (!·.ok)).length
  IO.println s!"slowest: {slowest.name} ({slowest.ms} ms)"
  IO.println s!"tests: {results.length - failed} passed, {failed} failed"
  return failed.toUInt32
