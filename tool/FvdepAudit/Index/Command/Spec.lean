import FvdepAudit.Index.Assemble.Spec
import FvdepCore.Index.Command

/-! `fvdep index [--check]` written apart (contracts `docs/contracts/U4-library.md` C1 + C9,
`docs/contracts/U10-profiles.md` I4, `docs/contracts/U11-updates.md` A3): a complete run as a
relation over the observation answers, stage by stage in C9's order — library presence, toolchain
(`Trimmed`), build, load, registry form, certificate, entry rules, replay, statuses + warnings,
schema (2), the 1 MiB cap, then the lifecycle feed (A2's projection, schema 1, its 1 MiB cap) — then
the file effects: `--check` reads `index.json`, then (when equal) `lifecycle-v1.json`; without it,
`index.json` is replaced, then `lifecycle-v1.json`. Messages + record fields are written here from
C9 + A2 + A3. Shared with the shipped code: the claimed functions (`readRaw`, `Lists.ofRaw`,
`certificate`, `validate`, `assemble`, `IndexFile.ofJson`, `encodeIndex`, `statuses`, `locator`,
`lifecycleOf`, `encodeLifecycle`, `escapeControls`), the tested presentation (`render`,
`Warning.render`, `DocError.render`), the effect vocabulary. -/

namespace FvdepAudit.Index.Command.Spec

open Lean FvdepCore FvdepCore.Doc FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepCore.Index.Assemble FvdepAudit.Index.Assemble.Spec

/-- Interface §1's line rule: each message on its own line, control characters escaped. -/
def Out (ms : List String) : String := String.join (ms.map fun m => escapeControls m ++ "\n")

/-- `lean-toolchain`'s text: its UTF-8 reading, else one character per byte (its code point). -/
def TextOf (b : ByteArray) (s : String) : Prop :=
  String.fromUTF8? b = some s ∨
    String.fromUTF8? b = none ∧ s.toList = b.data.toList.map fun x => Char.ofNat x.toNat

/-- C1: the toolchain this fvdep checks = `leanprover/lean4:v` + the Lean it is built with. -/
def Toolchain : String := "leanprover/lean4:v" ++ Lean.versionString

/-- A refusal: the messages on stderr, nothing on stdout, exit 2. -/
def Refused (ms : List String) (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  evs = [(.err (Out ms), .done)] ∧ code = 2

/-- A result: one line on stdout, exit `c`. -/
def Said (m : String) (c : UInt32) (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  evs = [(.out (Out [m]), .done)] ∧ code = c

/-- C2 + A2 + U10 R4: the record types + fields of a certified registry list (both profile lists:
the profile, its operations + their deviations). -/
def FieldsOk (o : Observed) (c : Name) : Prop :=
  (c = `Fvdep.Registry.modules →
      o.fields.lookup `Fvdep.Registry.Types.V1.Module =
        some (some ["id", "version", "spec", "obligations", "abi", "compat"])) ∧
    (c = `Fvdep.Registry.profiles ∨ c = `FvdepPreview.Registry.profiles →
      o.fields.lookup `Fvdep.Registry.ProfileTypes.V1.Profile =
          some
            (some
              ["id", "version", "artifact", "runtime", "options", "notes", "operations",
                "uncovered"]) ∧
        o.fields.lookup `Fvdep.Registry.ProfileTypes.V1.Operation =
          some
            (some
              ["name", "api", "contract", "model", "modelSays", "domain", "domainSays", "input",
                "output", "adapterSays", "samples", "claim", "deviations"]) ∧
        o.fields.lookup `Fvdep.Registry.ProfileTypes.V1.Deviation =
          some (some ["name", "says", "guard", "behaviour", "witness", "claim"])) ∧
    (c = `Fvdep.Registry.notices →
      o.fields.lookup `Fvdep.Registry.Types.V1.Notice =
        some (some ["id", "version", "reason", "replacement"])) ∧
    (c = `Fvdep.Registry.removed →
      o.fields.lookup `Fvdep.Registry.Types.V1.Removed =
        some (some ["id", "version", "kind", "digest", "toolchain", "lastCommit"]))

/-- C2: the kernel certified list `c`'s literal (type + definitional equality). -/
def Certified (o : Observed) (c : Name) : Prop := FieldsOk o c ∧ o.certified.lookup c = some true

/-- B5 + U10 R4: the registry lists C2 reads, each with the registry module it reads through (the
preview list when its module is among the facts' modules). -/
def listsS (F : Facts) : List (Name × Name) :=
  [(`Fvdep.Registry.modules, `Fvdep.Registry), (`Fvdep.Registry.profiles, `Fvdep.Registry)] ++
    (if F.modules.any (·.name == `FvdepPreview.Registry) then
      [(`FvdepPreview.Registry.profiles, `FvdepPreview.Registry)]
    else []) ++
    [(`Fvdep.Registry.notices, `Fvdep.Registry), (`Fvdep.Registry.removed, `Fvdep.Registry)]

/-- B5's countdown: the first registry list whose value's walk (through its registry module) passes
`k`. -/
def overBudget (k : Nat) (F : Facts) : List (Name × Name) → Option Name
  | [] => none
  | (c, reg) :: cs =>
    match defValue? F c with
    | some v => if withinF F reg k v [] [c] = none then some c else overBudget k F cs
    | none => overBudget k F cs

/-- C2's decode budget: the walk of list `c` past 1,000,000 nodes. -/
def largeMsg (c : Name) : String :=
  s!"The registry list {c} passes its decode budget of 1000000 nodes."

def formMsg (c : Name) : String := s!"The registry uses a form fvdep cannot read: {c}."

/-- C9 registry form (each list's decode budget, then its forms) → certificate → entry rules over
the observations: the lists, or the first refusal (`certificate`'s order: `modules`, `profiles`, the
preview `profiles` when present, `notices`, `removed`). -/
def Judged (o : Observed) (j : Except String Lists) : Prop :=
  match overBudget 1000000 o.facts (listsS o.facts) with
  | some c => j = .error (largeMsg c)
  | none =>
    match readRaw o.facts with
    | .error c => j = .error (formMsg c)
    | .ok r =>
      (∃ pre x post,
          certificate r = pre ++ x :: post ∧
            ¬Certified o x.1 ∧ (∀ y ∈ pre, Certified o y.1) ∧ j = .error (formMsg x.1)) ∨
        (∀ y ∈ certificate r, Certified o y.1) ∧
          match validate o.facts (Lists.ofRaw r) with
          | some f => j = .error (render f)
          | none => j = .ok (Lists.ofRaw r)

def schemaMsg (e : DocError) : String := s!"The index is outside schema 2: {e.render}."

/-- U10 I4: the encoded index (final LF included) over 1 MiB. -/
def capMsg (n : Nat) : String := s!"The index would pass 1 MiB ({n} bytes)."

def feedSchemaMsg (e : DocError) : String := s!"The lifecycle feed is outside schema 1: {e.render}."

/-- U11 A3, after the index's cap: A2's projection of the decided index `i`, each locator taken from
the statuses C5 decided (`statuses`' counted theorems, through `locator`), encoded under schema 1,
within 1 MiB (1,048,576 bytes, final LF included) — or the refusal. -/
def Fed (o : Observed) (l : Lists) (i : IndexFile) (j : Except String ByteArray) : Prop :=
  match statuses o.facts o.axioms l with
  | .error f => j = .error (render f)
  | .ok rs =>
    match Lifecycle.encodeLifecycle (Lifecycle.lifecycleOf i (locator rs)) with
    | .error e => j = .error (feedSchemaMsg e)
    | .ok fb =>
      if fb.size ≤ 1048576 then j = .ok fb else j = .error "The lifecycle feed would pass 1 MiB."

/-- C9 after replay: statuses + warnings (`assemble`), then the schema (`IndexFile.ofJson`), then
the canonical bytes (`encodeIndex`) within I4's 1 MiB (1,048,576 bytes), then the feed (`Fed`) —
both documents + the entry count (operations + profile rows), or the warnings + the refusal. -/
def Indexed (h : ByteArray → String) (raw : String) (o : Observed) (l : Lists)
    (j : Except (List String × String) (List String × ByteArray × ByteArray × Nat)) : Prop :=
  match assemble o.facts o.axioms l raw h with
  | .error f => j = .error ([], render f)
  | .ok (v, ws) =>
    match IndexFile.ofJson v with
    | .error e => j = .error (ws.map Warning.render, schemaMsg e)
    | .ok i =>
      match encodeIndex i with
      | .error e => j = .error (ws.map Warning.render, schemaMsg e)
      | .ok b =>
        if b.size ≤ 1048576 then
          ∃ jf,
            Fed o l i jf ∧
              match jf with
              | .error m => j = .error (ws.map Warning.render, m)
              | .ok fb =>
                j =
                  .ok
                    (ws.map Warning.render, b, fb,
                      i.operations.length + (i.profiles.getD []).length)
        else j = .error (ws.map Warning.render, capMsg b.size)

/-- U11 A3 `--check`, the second file: the committed feed against the decided bytes (absent =
differs). -/
def ComparedFeed (fb : ByteArray) (rr : Except String (Option ByteArray))
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match rr with
  | .ok (some c) =>
    if c.data = fb.data then Said "index.json is current" 0 evs code
    else Said "lifecycle-v1.json differs from the library" 1 evs code
  | .ok none => Said "lifecycle-v1.json differs from the library" 1 evs code
  | .error r => Refused [s!"Could not read lifecycle-v1.json: {r}."] evs code

/-- `--check`'s result: the committed `index.json` against the decided bytes (absent or different =
differs, the feed unread), then the feed (U11 A3). -/
def Compared (b fb : ByteArray) (rr : Except String (Option ByteArray))
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  match rr with
  | .ok (some c) =>
    if c.data = b.data then
      ∃ rr' post, evs = (.read .lifecycle, .read rr') :: post ∧ ComparedFeed fb rr' post code
    else Said "index.json differs from the library" 1 evs code
  | .ok none => Said "index.json differs from the library" 1 evs code
  | .error r => Refused [s!"Could not read index.json: {r}."] evs code

/-- U11 A3: the feed replace's result (`n` = the entry count; a failure leaves `index.json` new). -/
def WroteFeed (n : Nat) (rr : Except String Unit) (evs : List (Eff × Response)) (code : UInt32) :
    Prop :=
  match rr with
  | .ok () => Said s!"Wrote index.json ({n} entries)" 0 evs code
  | .error r => Refused [s!"Could not finish writing lifecycle-v1.json: {r}."] evs code

/-- The index replace's result, then (when it succeeded) the feed's replace (U11 A3). -/
def Wrote (fb : ByteArray) (n : Nat) (rr : Except String Unit) (evs : List (Eff × Response))
    (code : UInt32) : Prop :=
  match rr with
  | .ok () =>
    ∃ rr' post, evs = (.replace .lifecycle fb, .replace rr') :: post ∧ WroteFeed n rr' post code
  | .error r => Refused [s!"Could not finish writing index.json: {r}."] evs code

/-- After the decision: the warnings (when any) on stderr, then the file effects — `--check` reads
`index.json` (then the feed) + compares, else `index.json` is replaced by the decided bytes, then
the feed. -/
def Decided (check : Bool) (ws : List String) (b fb : ByteArray) (n : Nat)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  ∃ rest,
    evs = (if ws = [] then [] else [(.err (Out ws), .done)]) ++ rest ∧
      if check then ∃ rr post, rest = (.read .index, .read rr) :: post ∧ Compared b fb rr post code
      else ∃ rr post, rest = (.replace .index b, .replace rr) :: post ∧ Wrote fb n rr post code

/-- C1 (5): the kernel accepted every safe declaration of the library's modules (`ns`). -/
def Checked (ds : List Decl) (ns : List Name) : Prop := ∀ d ∈ ds, d.safety = .safe → d.name ∈ ns

/-- The first safe declaration (`c`) it did not. -/
def LeftOut (ds : List Decl) (ns : List Name) (c : Name) : Prop :=
  ∃ pre d post, ds = pre ++ d :: post ∧ d.safety = .safe ∧ d.name ∉ ns ∧ Checked pre ns ∧ c = d.name

/-- C9 replay, then the index stages + the decision. -/
def Replayed (h : ByteArray → String) (check : Bool) (raw : String) (o : Observed) (l : Lists)
    (evs : List (Eff × Response)) (code : UInt32) : Prop :=
  ∃ rr rest,
    evs = (.replay, .replay rr) :: rest ∧
      match rr with
      | .ok (.rejected m k) => Refused [s!"Kernel replay rejected {m}: {k}"] rest code
      | .error r => Refused [s!"Could not run the kernel replay: {r}."] rest code
      | .ok (.accepted ns) =>
        (∃ c,
            LeftOut o.facts.decls ns c ∧
              Refused [s!"Could not run the kernel replay: {c} was not checked."] rest code) ∨
          Checked o.facts.decls ns ∧
            ∃ j,
              Indexed h raw o l j ∧
                match j with
                | .error (ws, m) => Refused (ws ++ [m]) rest code
                | .ok (ws, b, fb, n) => Decided check ws b fb n rest code

/-- C9 build → load → registry form → certificate → entry rules, then the replay. -/
def Built (h : ByteArray → String) (check : Bool) (raw : String) (evs : List (Eff × Response))
    (code : UInt32) : Prop :=
  ∃ rf rest,
    evs = (.libraryFacts, .facts rf) :: rest ∧
      match rf with
      | .error (.build l) => Refused [s!"Build failed: {l}"] rest code
      | .error (.load r) => Refused [s!"Could not load the built library: {r}."] rest code
      | .ok o =>
        ∃ j,
          Judged o j ∧
            match j with
            | .error m => Refused [m] rest code
            | .ok l => Replayed h check raw o l rest code

def mismatchMsg (t : String) : String :=
  s!"This library uses Lean {t}; this fvdep checks Lean {Toolchain}. Install the matching fvdep."

/-- C1 + C9: a complete run of `fvdep index` (`check` = `--check`; `h` = the digest function): the
presence probe, the toolchain (`lean-toolchain` trimmed = fvdep's), then the observations. -/
def IndexRun (h : ByteArray → String) (check : Bool) (evs : List (Eff × Response)) (code : UInt32) :
    Prop :=
  ∃ rp rest,
    evs = (.probe, .probe rp) :: rest ∧
      match rp with
      | .ok none =>
        Refused ["No fvdep library found here. Run \"fvdep index\" in a library working copy."] rest
          code
      | .error r => Refused [s!"Could not read lean-toolchain: {r}."] rest code
      | .ok (some b) =>
        ∃ raw t,
          TextOf b raw ∧
            Trimmed raw t ∧
            if t = Toolchain then Built h check raw rest code else Refused [mismatchMsg t] rest code

end FvdepAudit.Index.Command.Spec
