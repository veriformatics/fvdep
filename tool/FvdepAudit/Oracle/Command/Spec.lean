import FvdepAudit.Index.Command.Spec
import FvdepAudit.Oracle.Parts.Spec
import FvdepAudit.Oracle.Resolve.Spec
import FvdepCore.Oracle.Command

/-! `fvdep oracle <target> [--project <dir>]` written apart (contract
`docs/contracts/U5b-oracle.md` E1–E5, V1–V5, O1–O3): a complete run as a relation over the
observation answers, stage by stage in E1's order — project, manifest, Lake's parse, snapshot (its
notice), toolchain, `index.json`, the target's row, K's discovery + coherence, the view, export 1 +
the entry, export 2 + the signature, stdin, the staging + its budgets, the evaluation (none for no
valid request), the merge, the batch budget — then the replies in one stdout write; a profile target
(`docs/contracts/U10-profiles.md` C4): its row (an emptied entry refused), K's discovery + I1's
coherence, the view, export 1 + the entry coherent with its row, one export of the models + the
partitions, stdin, V2's staging over every partition, one evaluation per partition with a valid
request (record order, each partition's replies read + charged before the next), the merge by
position, the batch budget. Messages are written here from the contract. Shared with the shipped
code: the claimed functions (`selectProject`, `textStage`, `validate`, `toolchainRefusal`,
`decodeIndex`, `rowOf`, `coherence`, `entrySpec`, `specSig`, `Export.read`, `decodeRequest`,
`encodeArgs`, `merge`, `encodeReply`, `Protocol.lines`; U10 C4: `profileRowOf`,
`profileCoherence`, `profileEntry`, `modelRoots`, `modelParts`, `decodeAmong`), the tested
presentation (`escapeControls`, the U3 + index + export refusal renderings, `textOfBytes`), the
module naming, the driver text (residue `oracle-driver`), the effect vocabulary. -/

namespace FvdepAudit.Oracle.Command.Spec

open Lean FvdepCore FvdepCore.Ids FvdepCore.Index FvdepCore.Protocol FvdepCore.Oracle
open FvdepCore.Index.Rules (entryModule closure)
open FvdepAudit.Index.Command.Spec (Refused Out)

/-- A cause's interface code as the contract spells it. -/
def word : FvdepCore.Evidence.Infra → String
  | .sandboxSetup => "sandbox_setup"
  | .toolMissing => "tool_missing"
  | .adapter => "adapter"
  | .fetchFailed => "fetch_failed"
  | .io => "io"

/-- `infra <code>: oracle, <stage>: <detail>`. -/
def causeMsg (stage : String) (c : Cause) : String :=
  "infra " ++ word c.code ++ ": oracle, " ++ stage ++ ": " ++ c.detail

/-- A response of another effect's kind (no fitting run reaches it). -/
def kindMsg (what : String) : String := "internal: " ++ what ++ " got another effect's response"

/-- A name with plain components as K + the steps spell it (its components `.`-joined). -/
def dotted (n : Name) : String := ".".intercalate (FvdepCore.Oracle.Driver.parts n)

/-! ## V1–V5 -/

/-- V2: a request line's place in the merge. -/
def reqOf (sig : Sig) (l : ByteArray) : Req :=
  match decodeRequest sig l with
  | .error r => .invalid r
  | .ok _ => .valid

/-- V2: a request line's W1 text for `requests.txt` (a refused line stages nothing). -/
def stagedOf (sig : Sig) (l : ByteArray) : String :=
  match decodeRequest sig l with
  | .ok xs => Wire.encodeArgs xs ++ "\n"
  | .error _ => ""

/-- V2: a request line's charge against the batch budget (a refused line's `invalid` reply). -/
def chargeOf (sig : Sig) (l : ByteArray) : Nat :=
  match decodeRequest sig l with
  | .error r => (encodeReply (.invalid r)).size
  | .ok _ => 0

/-- V2: lines `ls` keep both budgets — their staged bytes + their charges. -/
def Within (lim : Command.Limits) (sig : Sig) (ls : List ByteArray) : Prop :=
  (String.join (ls.map (stagedOf sig))).utf8ByteSize ≤ lim.stagingBytes ∧
    (ls.map (chargeOf sig)).sum ≤ lim.batchBytes

/-- V2's outcome over the requests' lines: every line within both budgets → the requests in order
+ the staged text; else refused at the first line whose addition passes a budget — the staging
budget for a valid line, the batch budget for a refused one. -/
def Staged (lim : Command.Limits) (sig : Sig) (ls : List ByteArray)
    (r : Except Command.Over (List Req × String)) : Prop :=
  (Within lim sig ls ∧ r = .ok (ls.map (reqOf sig), String.join (ls.map (stagedOf sig)))) ∨
    ∃ pre l post,
      ls = pre ++ l :: post ∧
        Within lim sig pre ∧
        ¬Within lim sig (pre ++ [l]) ∧
        r = .error (if reqOf sig l = .valid then .staging else .batch)

/-- V4 + I5: the replies' bytes in order, in one stdout write (none when empty) within the batch
budget, exit 0; past it, the output refusal + no reply. -/
def Replied (lim : Command.Limits) (rs : List Reply) (evs : List (Eff × Response)) (code : UInt32) :
    Prop :=
  let b := (rs.map encodeReply).foldl (· ++ ·) .empty
  if lim.batchBytes < b.size then
    Refused
      ["infra io: oracle, output: the encoded batch exceeds " ++ toString lim.batchBytes ++
          " bytes"]
      evs code
  else if b.size = 0 then evs = [] ∧ code = 0 else evs = [(.outBytes b, .done)] ∧ code = 0

/-- V4: the replies of the requests `reqs` from the step's bytes, else the malformed-reply
refusal. -/
def Merged (lim : Command.Limits) (sig : Sig) (reqs : List Req) (b : ByteArray)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match merge sig.result reqs b with
  | .ok rs => Replied lim rs evs code
  | .error k =>
    Refused ["infra io: oracle, evaluate: the driver's reply " ++ toString k ++ " is malformed"] evs
      code

/-- V1–V3 after stdin: the batch cap, V2's staging, then the one evaluation step over the view
(the driver of entry module `M` + spec constant `spec`, `requests.txt` = the staged text) — none
when no request is valid. -/
def Input (lim : Command.Limits) (M spec : Name) (sig : Sig) (view : String) (r : FileRead)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  let over := "infra io: oracle, input: the batch exceeds " ++ toString lim.requestBytes ++ " bytes"
  match r with
  | .tooLarge => Refused [over] evs code
  | .failed x => Refused ["infra io: oracle, input: " ++ x] evs code
  | .absent => Refused [kindMsg "the input read"] evs code
  | .bytes b =>
    if lim.requestBytes < b.size then Refused [over] evs code
    else
      ∃ st,
        Staged lim sig (Protocol.lines b) st ∧
          match st with
          | .error .batch =>
            Refused
              ["infra io: oracle, output: the encoded batch exceeds " ++ toString lim.batchBytes ++
                  " bytes"]
              evs code
          | .error .staging =>
            Refused
              ["infra io: oracle, input: the staged requests.txt exceeds " ++
                  toString lim.stagingBytes ++
                  " bytes"]
              evs code
          | .ok (reqs, staged) =>
            if Req.valid ∈ reqs then
              ∃ rr rest,
                evs =
                    (.evaluate view (Driver.driverText M spec) staged.toUTF8 lim.oracleSeconds,
                        .evaluate rr) ::
                      rest ∧
                  match rr with
                  | .ok rb => Merged lim sig reqs rb rest code
                  | .error c => Refused [causeMsg "evaluate" c] rest code
            else Merged lim sig reqs .empty evs code

/-! ## U10 C4: V1–V5 over a profile entry's partitions (one per operation, record order) -/

/-- V2: a request line's slot — refused (its reason) or valid for its partition. -/
def slotOf (sigs : List Sig) (l : ByteArray) : Slot :=
  match decodeAmong sigs l with
  | .error r => .invalid r
  | .ok (k, _) => .valid k

/-- V2: a valid request line's partition + W1 line (none for a refused one). -/
def stagedAt (sigs : List Sig) (l : ByteArray) : Option (Nat × String) :=
  match decodeAmong sigs l with
  | .ok (k, xs) => some (k, Wire.encodeArgs xs ++ "\n")
  | .error _ => none

/-- V2: a request line's charge against the batch budget (a refused line's `invalid` reply). -/
def chargeAt (sigs : List Sig) (l : ByteArray) : Nat :=
  match decodeAmong sigs l with
  | .error r => (encodeReply (.invalid r)).size
  | .ok _ => 0

/-- V2 over a whole batch (one budget per kind across every partition): lines `ls` keep both — their
staged bytes + their charges. -/
def WithinAll (lim : Command.Limits) (sigs : List Sig) (ls : List ByteArray) : Prop :=
  ((ls.filterMap (stagedAt sigs)).map fun x => x.2.utf8ByteSize).sum ≤ lim.stagingBytes ∧
    (ls.map (chargeAt sigs)).sum ≤ lim.batchBytes

/-- V2's outcome over the partitions: every line within both budgets → the slots in order, the
staged lines in order + the charges; else refused at the first line whose addition passes a budget
— the staging budget for a valid line, the batch budget for a refused one. -/
def StagedAll (lim : Command.Limits) (sigs : List Sig) (ls : List ByteArray)
    (r : Except Command.Over (List Slot × List (Nat × String) × Nat)) : Prop :=
  (WithinAll lim sigs ls ∧
      r = .ok (ls.map (slotOf sigs), ls.filterMap (stagedAt sigs), (ls.map (chargeAt sigs)).sum)) ∨
    ∃ pre l post,
      ls = pre ++ l :: post ∧
        WithinAll lim sigs pre ∧
        ¬WithinAll lim sigs (pre ++ [l]) ∧
        r = .error (if (stagedAt sigs l).isSome then .staging else .batch)

/-- Partition `k`'s `requests.txt`: the W1 lines staged for it, in input order. -/
def partText (staged : List (Nat × String)) (k : Nat) : String :=
  String.join ((staged.filter fun x => x.1 == k).map fun x => x.2)

/-- The bytes a list of replies encodes to. -/
def replyBytes (rs : List Reply) : Nat := (rs.map fun x => (encodeReply x).size).sum

/-- V3–V4 over the partitions from `k` (record order): a partition with a valid request = one
evaluation step over the view (the driver of entry module `M` applying the partition's constant,
`requests.txt` = its staged lines), its replies read by `merge` (one line per valid request) +
charged to the batch budget before the next step; a partition with none = no step; none left →
the replies `Interleaved` places (one per request, each partition's at its requests' positions)
+ written. -/
def Evaluated (lim : Command.Limits) (M : Name) (view : String) (ss : List Slot)
    (staged : List (Nat × String)) :
    Nat → List Part → List (List Reply) → Nat → List (Eff × Response) → UInt32 → Prop
  | _, [], done, _, evs, code =>
    ∃ out, FvdepAudit.Oracle.Parts.Spec.Interleaved ss done.reverse out ∧ Replied lim out evs code
  | k, p :: ps, done, charged, evs, code =>
    if ss.count (.valid k) = 0 then
      Evaluated lim M view ss staged (k + 1) ps ([] :: done) charged evs code
    else
      ∃ rr rest,
        evs =
            (.evaluate view (Driver.driverText M p.fn) (partText staged k).toUTF8 lim.oracleSeconds,
                .evaluate rr) ::
              rest ∧
          match rr with
          | .error c => Refused [causeMsg p.stage c] rest code
          | .ok b =>
            match merge p.sig.result (List.replicate (ss.count (.valid k)) .valid) b with
            | .error j =>
              Refused
                ["infra io: oracle, " ++ p.stage ++ ": the driver's reply " ++ toString j ++
                    " is malformed"]
                rest code
            | .ok rs =>
              if lim.batchBytes < charged + replyBytes rs then
                Refused
                  ["infra io: oracle, output: the encoded batch exceeds " ++
                      toString lim.batchBytes ++
                      " bytes"]
                  rest code
              else
                Evaluated lim M view ss staged (k + 1) ps (rs :: done) (charged + replyBytes rs)
                  rest code

/-- V1–V4 after stdin over a profile entry's partitions: the batch cap, V2's staging over every
partition's signature, then the evaluations from the first partition. -/
def Batched (lim : Command.Limits) (M : Name) (parts : List Part) (view : String) (r : FileRead)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  let over := "infra io: oracle, input: the batch exceeds " ++ toString lim.requestBytes ++ " bytes"
  match r with
  | .tooLarge => Refused [over] evs code
  | .failed x => Refused ["infra io: oracle, input: " ++ x] evs code
  | .absent => Refused [kindMsg "the input read"] evs code
  | .bytes b =>
    if lim.requestBytes < b.size then Refused [over] evs code
    else
      ∃ st,
        StagedAll lim (parts.map fun p => p.sig) (Protocol.lines b) st ∧
          match st with
          | .error .batch =>
            Refused
              ["infra io: oracle, output: the encoded batch exceeds " ++ toString lim.batchBytes ++
                  " bytes"]
              evs code
          | .error .staging =>
            Refused
              ["infra io: oracle, input: the staged requests.txt exceeds " ++
                  toString lim.stagingBytes ++
                  " bytes"]
              evs code
          | .ok (ss, staged, charged) => Evaluated lim M view ss staged 0 parts [] charged evs code

/-! ## E1–E5 -/

/-- E3–E5's refusal texts. -/
def whyMsg (t : Target) (commit : String) (budget : Nat) : Why → String
  | .inconsistent r => "the library snapshot " ++ commit ++ " is inconsistent: " ++ r
  | .budget =>
    "infra io: the registry entry of " ++ t.text ++ " exceeds " ++ toString budget ++ " nodes"
  | .cannotCarry => "the spec of " ++ t.text ++ " has a type the adapter protocol cannot carry"

/-- U10 C4's refusal texts over a profile entry. -/
def profileWhyMsg (t : Target) (commit : String) (budget : Nat) : ProfileWhy → String
  | .why w => whyMsg t commit budget w
  | .incoherent =>
    "the library snapshot " ++ commit ++ " is incoherent: " ++ t.text ++
      "'s entry differs from its index row"
  | .cannotServe m =>
    "the model " ++ toString m ++ " of " ++ t.text ++
      " has a type the adapter protocol cannot carry"

/-- X5's refusal of export `k`. -/
def exportMsg (k : Nat) (r : Export.Refusal) : String :=
  "infra io: oracle, export " ++ toString k ++ ": the export " ++
    (match r.cls with
    | .malformed => "is malformed"
    | .profile => "is outside the reader's profile") ++
    " at line " ++
    toString r.line ++
    ": " ++
    r.reason

/-- An export answer read by X, then `next` over its declarations. -/
def Exported (k : Nat) (r : Except Cause ByteArray) (evs : List (Eff × Response)) (code : UInt32)
    (next : List Export.Decl → List (Eff × Response) → UInt32 → Prop) : Prop :=
  match r with
  | .error c => Refused [causeMsg ("export " ++ toString k) c] evs code
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error x => Refused [exportMsg k x] evs code
    | .ok ds => next ds evs code

/-- E4 after export 2 (imports = [S], roots = [`spec`]): the signature, then stdin. -/
def Signed (lim : Command.Limits) (t : Target) (commit : String) (M spec : Name) (view : String)
    (ds : List Export.Decl) (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match specSig spec ds with
  | .error w => Refused [whyMsg t commit lim.decodeNodes w] evs code
  | .ok sig =>
    ∃ r rest,
      evs = (.stdin lim.requestBytes, .stdin r) :: rest ∧ Input lim M spec sig view r rest code

/-- E3 + E5 after export 1 (imports = [M], roots = [`M.entry`]): the spec constant, then export 2
over the same view. -/
def Entered (lim : Command.Limits) (t : Target) (m : ModuleId) (v : EntryVersion) (commit : String)
    (mods : List Name) (view : String) (ds : List Export.Decl) (evs : List (Eff × Response))
    (code : UInt32) : Prop :=
  match entrySpec lim.decodeNodes m v mods ds with
  | .error w => Refused [whyMsg t commit lim.decodeNodes w] evs code
  | .ok spec =>
    ∃ r rest,
      evs =
          (.leanexport view [dotted (FvdepCore.Ids.leanModule m v)] [dotted spec], .leanexport r) ::
            rest ∧
        Exported 2 r rest code (Signed lim t commit (entryModule m v) spec view)

/-- O1 + K after the coherence check: the view of the discovery's closure, then export 1 over
it. -/
def Viewed (lim : Command.Limits) (t : Target) (m : ModuleId) (v : EntryVersion) (commit : String)
    (mods : List Name) (r : Except Cause String) (evs : List (Eff × Response)) (code : UInt32) :
    Prop :=
  match r with
  | .error c => Refused [causeMsg "the library build" c] evs code
  | .ok view =>
    ∃ r1 rest,
      evs =
          (.leanexport view [dotted (entryModule m v)] [dotted (entryModule m v) ++ ".entry"],
              .leanexport r1) ::
            rest ∧
        Exported 1 r1 rest code (Entered lim t m v commit mods view)

/-- E2 after K's discovery of the entry module + W's version module. -/
def Discovered (h : ByteArray → String) (lim : Command.Limits) (t : Target) (m : ModuleId)
    (v : EntryVersion) (s : Snap) (i : IndexFile) (o : Operation) (r : Except String (List Src))
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match r with
  | .error x => Refused ["infra io: oracle, the library: " ++ x] evs code
  | .ok srcs =>
    match
      coherence h (FvdepCore.Index.Command.textOfBytes s.toolchain) i o (entryModule m v) srcs with
    | some why =>
      Refused ["the library snapshot " ++ s.commit ++ " is inconsistent: " ++ why] evs code
    | none =>
      ∃ rv rest,
        evs =
            (.view s.tree [dotted (entryModule m v), "Fvdep.Semver.Version.V1_0_0"], .view rv) ::
              rest ∧
          Viewed lim t m v s.commit (closure (factsOf srcs) (entryModule m v)) rv rest code

/-- U10 C4 after the models' export (imports = [M], roots = the models): each operation's
partition, then stdin. -/
def Modeled (lim : Command.Limits) (t : Target) (commit : String) (M : Name)
    (ops : List Registry.ProfileOp) (view : String) (ds : List Export.Decl)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match modelParts ds ops with
  | .error w => Refused [profileWhyMsg t commit lim.decodeNodes w] evs code
  | .ok parts =>
    ∃ r rest,
      evs = (.stdin lim.requestBytes, .stdin r) :: rest ∧ Batched lim M parts view r rest code

/-- U10 C4's E3 + E5 after export 1 (imports = [M], roots = [`M.entry`]): the profile entry
coherent with its row, then one export of its models (record order, each once) over the same
view. -/
def ProfileEntered (lim : Command.Limits) (t : Target) (commit : String) (r : ProfileRow) (M : Name)
    (view : String) (ds : List Export.Decl) (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match profileEntry lim.decodeNodes r M ds with
  | .error w => Refused [profileWhyMsg t commit lim.decodeNodes w] evs code
  | .ok e =>
    ∃ r2 rest,
      evs =
          (.leanexport view [dotted M] ((modelRoots e.operations).map dotted), .leanexport r2) ::
            rest ∧
        Exported 2 r2 rest code (Modeled lim t commit M e.operations view)

/-- K after the profile's coherence check: the view, then export 1 of `M.entry` over it. -/
def ProfileViewed (lim : Command.Limits) (t : Target) (commit : String) (r : ProfileRow) (M : Name)
    (rv : Except Cause String) (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match rv with
  | .error c => Refused [causeMsg "the library build" c] evs code
  | .ok view =>
    ∃ r1 rest,
      evs = (.leanexport view [dotted M] [dotted M ++ ".entry"], .leanexport r1) :: rest ∧
        Exported 1 r1 rest code (ProfileEntered lim t commit r M view)

/-- U10 C4's E2 after K's discovery of the profile entry module + W's version module. -/
def ProfileDiscovered (h : ByteArray → String) (lim : Command.Limits) (t : Target) (s : Snap)
    (i : IndexFile) (r : ProfileRow) (M : Name) (rc : Except String (List Src))
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match rc with
  | .error x => Refused ["infra io: oracle, the library: " ++ x] evs code
  | .ok srcs =>
    match profileCoherence h (FvdepCore.Index.Command.textOfBytes s.toolchain) i r M srcs with
    | some why =>
      Refused ["the library snapshot " ++ s.commit ++ " is inconsistent: " ++ why] evs code
    | none =>
      ∃ rv rest,
        evs = (.view s.tree [dotted M, "Fvdep.Semver.Version.V1_0_0"], .view rv) :: rest ∧
          ProfileViewed lim t s.commit r M rv rest code

/-- `unknown target <t>`. -/
def unknownMsg (t : Target) (commit : String) : String :=
  "unknown target " ++ t.text ++ ": the library snapshot " ++ commit ++ " does not list it"

/-- L7 + E1 over the served snapshot: the toolchain, `index.json`, the target's row (a profile's:
U10 C4, an emptied entry refused), then K's discovery. -/
def Served (h : ByteArray → String) (lim : Command.Limits) (t : Target) (s : Snap)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match
    FvdepCore.Library.toolchainRefusal s.commit (FvdepCore.Index.Command.textOfBytes s.toolchain)
      FvdepCore.Index.Command.toolchain with
  | some x => Refused [x] evs code
  | none =>
    match decodeIndex s.index with
    | .error e =>
      Refused
        ["the library snapshot " ++ s.commit ++ " holds an index.json outside schemas 1 and 2: " ++
            e.render]
        evs code
    | .ok i =>
      match t with
      | .profile p v =>
        match profileRowOf i p v with
        | none => Refused [unknownMsg t s.commit] evs code
        | some r =>
          if r.operations = [] then Refused [t.text ++ " lists no operations"] evs code
          else
            ∃ rc rest,
              evs =
                  (.closure s.tree [dotted (nameOf r.module), "Fvdep.Semver.Version.V1_0_0"],
                      .closure rc) ::
                    rest ∧
                ProfileDiscovered h lim t s i r (nameOf r.module) rc rest code
      | .op m v =>
        match rowOf i m v with
        | none => Refused [unknownMsg t s.commit] evs code
        | some o =>
          ∃ r rest,
            evs =
                (.closure s.tree [dotted (entryModule m v), "Fvdep.Semver.Version.V1_0_0"],
                    .closure r) ::
                  rest ∧
              Discovered h lim t m v s i o r rest code

/-- L: the snapshot of `pin` (`none` = the head) under L's limits; a served head's notice first
on stderr. -/
def Fetched (h : ByteArray → String) (lim : Command.Limits) (t : Target) (pin : Option String)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  ∃ r rest,
    evs = (.snapshot pin lim.library, .snapshot r) :: rest ∧
      match r with
      | .error x => Refused [x.line] rest code
      | .ok s =>
        match s.notice with
        | none => Served h lim t s rest code
        | some n => ∃ post, rest = (.err (Out [n]), .done) :: post ∧ Served h lim t s post code

/-- U3's refusal of `<dir>/fvdep.toml`. -/
def manifestMsg (dir : String) (e : FvdepCore.Manifest.ReadError) : String :=
  "infra " ++ e.code.spelling ++ ": " ++ dir ++ "/fvdep.toml: " ++ e.detail

/-- A manifest found where a regular file must be (P1's `lstat`, U8 Q2's read). -/
def irregularMsg (dir : String) (link : Bool) : String :=
  if link then "infra io: " ++ dir ++ "/fvdep.toml is a link (never followed)"
  else "infra io: " ++ dir ++ "/fvdep.toml is not a regular file (special file)"

/-- P3's refusal (U8 Q1's typed cause). -/
def refusalMsg : FvdepCore.Project.Refused → String
  | .notFound d => "No fvdep.toml found in " ++ d ++ "."
  | .irregular d f => irregularMsg d (f == .link)
  | .fault d r => "infra io: " ++ d ++ "/fvdep.toml could not be examined: " ++ r

/-- P2 after the read: U3's text stage, Lake's parse, `validate` → the pin. -/
def ManifestRead (h : ByteArray → String) (lim : Command.Limits) (t : Target) (dir : String)
    (r : FvdepCore.Project.FileObs) (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match r with
  | .absent => Refused ["No fvdep.toml found in " ++ dir ++ "."] evs code
  | .tooLarge => Refused [manifestMsg dir (.text .tooLarge)] evs code
  | .nonregular k => Refused [irregularMsg dir (k == .link)] evs code
  | .fault x => Refused ["infra io: " ++ dir ++ "/fvdep.toml could not be read: " ++ x] evs code
  | .bytes b =>
    match FvdepCore.Manifest.textStage b with
    | .error e => Refused [manifestMsg dir (.text e)] evs code
    | .ok text =>
      ∃ pr rest,
        evs = (.parse text, .parse pr) :: rest ∧
          match pr with
          | .error e => Refused [manifestMsg dir (.parse e)] rest code
          | .ok tree =>
            match FvdepCore.Manifest.validate tree with
            | .error e => Refused [manifestMsg dir (.schema e)] rest code
            | .ok mf => Fetched h lim t (some (toString mf.library)) rest code

/-- O3: a complete run of `fvdep oracle` (`h` = the digest function; `explicit` = `--project`):
the project observation, then (a project) its manifest's pin or (none) the head. -/
def OracleRun (h : ByteArray → String) (lim : Command.Limits) (t : Target)
    (explicit : Option String) (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  ∃ seen rest,
    evs = (.project explicit, .project seen) :: rest ∧
      match FvdepCore.Project.selectProject seen with
      | .refuse x => Refused [refusalMsg x] rest code
      | .none => Fetched h lim t none rest code
      | .project dir =>
        ∃ r post,
          rest = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file r) :: post ∧
            ManifestRead h lim t dir r post code

end FvdepAudit.Oracle.Command.Spec
