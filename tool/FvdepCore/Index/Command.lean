import FvdepCore.Index.Assemble
import FvdepCore.Lifecycle.Feed
import FvdepCore.Plan
import Std.Data.HashSet.Lemmas

/-! `fvdep index [--check]` as a plan (contracts `docs/contracts/U4-library.md` C1 + C9,
`docs/contracts/U10-profiles.md` I4, `docs/contracts/U11-updates.md` A3): the observation effects
(`probe`, `libraryFacts`, `replay`) answer; the pure stages decide in C9's order — library
presence, toolchain, build, load, registry form, certificate, entry rules, replay, statuses +
warnings, schema (2), the 1 MiB cap, then the lifecycle feed (A2's projection, schema 1, its 1 MiB
cap) — and only then are `index.json` + `lifecycle-v1.json` read in that order (`--check`) or
replaced in that order. Every message leaves through `line` (interface §1's line rule). -/

namespace FvdepCore.Index.Command

open Lean FvdepCore.Doc FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepCore.Index.Assemble

/-- Interface §1's line rule at the output seam: one message = one line, its control characters
escaped. -/
def line (m : String) : String := escapeControls m ++ "\n"

def lines (ms : List String) : String := String.join (ms.map line)

/-- The toolchain this fvdep checks, in `lean-toolchain` form: the Lean it is built with (the one
olean format it imports). -/
def toolchain : String := "leanprover/lean4:v" ++ Lean.versionString

/-- Bytes as text: UTF-8, else each byte as the character of that code point (total; the line rule
escapes the unprintable). -/
def textOfBytes (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => String.ofList (b.data.toList.map fun x => Char.ofNat x.toNat)

def absent : String := "No fvdep library found here. Run \"fvdep index\" in a library working copy."

def mismatch (x : String) : String :=
  s!"This library uses Lean {x}; this fvdep checks Lean {toolchain}. Install the matching fvdep."

def formLine (c : Name) : String := s!"The registry uses a form fvdep cannot read: {c}."

/-- `indexNodes` in digits (the claims' spec states both). -/
def largeLine (c : Name) : String :=
  s!"The registry list {c} passes its decode budget of 1000000 nodes."

def schemaLine (e : DocError) : String := s!"The index is outside schema 2: {e.render}."

/-- U10 I4: the index's byte cap (U5b L's per-file snapshot cap: every reader takes ≤ 1 MiB). -/
def indexCap : Nat := 1048576

/-- U10 I4: the refusal of an encoded index over the cap (`n` = its bytes, final LF included). -/
def capLine (n : Nat) : String := s!"The index would pass 1 MiB ({n} bytes)."

/-- U11 A3: the feed's refusal outside schema 1 (unreached from a V6-validated registry: a capacity
or registry fault, never a clipped document). -/
def feedSchemaLine (e : DocError) : String :=
  s!"The lifecycle feed is outside schema 1: {e.render}."

/-- U11 A1 + A3: the feed's byte cap (every old client reads it under that cap). -/
def feedCap : Nat := 1048576

/-- U11 A3: the feed over its cap (a capacity stop: nothing written). -/
def feedCapLine : String := "The lifecycle feed would pass 1 MiB."

def internal (what : String) : String := s!"internal: {what} got another effect's response"

/-- C9 presence, then toolchain: the raw `lean-toolchain` text, or the refusal. -/
def probeStage : Response → Except String String
  | .probe (.ok (some b)) =>
    let x := textOfBytes b
    if trimText x = toolchain then .ok x else .error (mismatch (trimText x))
  | .probe (.ok none) => .error absent
  | .probe (.error r) => .error s!"Could not read lean-toolchain: {r}."
  | _ => .error (internal "the library probe")

/-- C2: the record types a registry list's elements are read with + the fields fvdep reads each
with (both profile lists: the profile, its operations + their deviations; U10 R4). -/
def listType (c : Name) : List (Name × List String) :=
  if c == modulesName then [(``Fvdep.Registry.Types.V1.Module, moduleFields)]
  else
    if c == profilesName || c == previewProfilesName then
      [(``Fvdep.Registry.ProfileTypes.V1.Profile, profileFields),
        (``Fvdep.Registry.ProfileTypes.V1.Operation, operationFields),
        (``Fvdep.Registry.ProfileTypes.V1.Deviation, deviationFields)]
    else
      if c == noticesName then [(``Fvdep.Registry.Types.V1.Notice, noticeFields)]
      else if c == removedName then [(``Fvdep.Registry.Types.V1.Removed, removedFields)] else []

/-- C2's certificate of one registry list: its record types' fields = fvdep's + the kernel certified
its literal. -/
def certifiedList (o : Observed) (c : Name) : Bool :=
  (listType c).all (fun x => o.fields.lookup x.1 == some (some x.2)) &&
    o.certified.lookup c == some true

/-- C2's certificate: the first list, in `certificate` order, it does not certify. -/
def uncertified (o : Observed) (r : RawLists) : Option Name :=
  ((certificate r).find? fun x => !certifiedList o x.1).map (·.1)

/-- C9 build → load: the observations, or the refusal. -/
def factsStage : Response → Except String Observed
  | .facts (.ok o) => .ok o
  | .facts (.error (.build l)) => .error s!"Build failed: {l}"
  | .facts (.error (.load r)) => .error s!"Could not load the built library: {r}."
  | _ => .error (internal "the library observation")

/-- C9 registry form (each list's decode budget, then its forms) → certificate → entry rules over
the observations: the registry lists, or the refusal. -/
def judge (o : Observed) : Except String Lists :=
  match largeList indexNodes o.facts with
  | some c => .error (largeLine c)
  | none =>
    match readRaw o.facts with
    | .error c => .error (formLine c)
    | .ok r =>
      match uncertified o r with
      | some c => .error (formLine c)
      | none =>
        match validate o.facts (Lists.ofRaw r) with
        | some f => .error (render f)
        | none => .ok (Lists.ofRaw r)

/-- C1 (5): the library's first safe declaration the kernel never checked. An `unsafe` or `partial`
one stays out of the kernel's environment, so a safe one naming it is rejected there. -/
def unchecked (ds : List Decl) (ns : List Name) : Option Name :=
  let s := Std.HashSet.ofList ns
  (ds.find? fun d =>
        match d.safety with
        | .safe => !s.contains d.name
        | _ => false).map
    (·.name)

/-- C9 replay: `none` when the kernel accepted every declaration the facts hold, else the
refusal. -/
def replayStage (o : Observed) : Response → Option String
  | .replay (.ok (.accepted ns)) =>
    (unchecked o.facts.decls ns).map fun c =>
      s!"Could not run the kernel replay: {c} was not checked."
  | .replay (.ok (.rejected m l)) => some s!"Kernel replay rejected {m}: {l}"
  | .replay (.error r) => some s!"Could not run the kernel replay: {r}."
  | _ => some (internal "the kernel replay")

/-- U11 A3, after the index's cap: the feed — A2's projection of the decided index, each locator
from the same statuses (C5's counted theorems) — its schema, then its cap. -/
def feedStage (o : Observed) (l : Lists) (i : IndexFile) : Except String ByteArray :=
  match statuses o.facts o.axioms l with
  | .error f => .error (render f)
  | .ok rs =>
    match Lifecycle.encodeLifecycle (Lifecycle.lifecycleOf i (locator rs)) with
    | .error e => .error (feedSchemaLine e)
    | .ok b => if b.size ≤ feedCap then .ok b else .error feedCapLine

/-- C9 after replay: statuses + warnings, then the schema, then I4's cap, then the feed (U11 A3) —
the warnings + the refusal, or the warnings + both canonical byte strings + the entry count
(operations + profiles): both documents decided before any file effect. -/
def indexStage (h : ByteArray → String) (tc : String) (o : Observed) (l : Lists) :
    Except (List String × String) (List String × ByteArray × ByteArray × Nat) :=
  match assemble o.facts o.axioms l tc h with
  | .error f => .error ([], render f)
  | .ok (v, ws) =>
    match IndexFile.ofJson v with
    | .error e => .error (ws.map Warning.render, schemaLine e)
    | .ok i =>
      match encodeIndex i with
      | .error e => .error (ws.map Warning.render, schemaLine e)
      | .ok b =>
        if b.size ≤ indexCap then
          match feedStage o l i with
          | .error m => .error (ws.map Warning.render, m)
          | .ok fb =>
            .ok (ws.map Warning.render, b, fb, i.operations.length + (i.profiles.getD []).length)
        else .error (ws.map Warning.render, capLine b.size)

/-- Stderr lines (when any), then the exit code. -/
def stop (ms : List String) (code : UInt32) : Plan UInt32 :=
  if ms.isEmpty then .pure code else .step (.err (lines ms)) fun _ => .pure code

/-- The result line on stdout, then the exit code. -/
def say (m : String) (code : UInt32) : Plan UInt32 := .step (.out (lines [m])) fun _ => .pure code

def current : String := "index.json is current"

def differs : String := "index.json differs from the library"

def feedDiffers : String := "lifecycle-v1.json differs from the library"

/-- U11 A3 `--check`, the second file: the committed feed against the decided bytes (absent =
differs). -/
def compareFeed (feed : ByteArray) : Response → Plan UInt32
  | .read (.ok (some b)) => if b.data = feed.data then say current 0 else say feedDiffers 1
  | .read (.ok none) => say feedDiffers 1
  | .read (.error r) => stop [s!"Could not read lifecycle-v1.json: {r}."] 2
  | _ => stop [internal "the feed read"] 2

/-- `--check`: `index.json` first (absent or different = differs, the feed then unread), then the
feed (U11 A3). -/
def compare (bytes feed : ByteArray) : Response → Plan UInt32
  | .read (.ok (some b)) =>
    if b.data = bytes.data then .step (.read .lifecycle) (compareFeed feed) else say differs 1
  | .read (.ok none) => say differs 1
  | .read (.error r) => stop [s!"Could not read index.json: {r}."] 2
  | _ => stop [internal "the index read"] 2

/-- U11 A3: the feed replace's outcome (a failure leaves `index.json` new: a later run repairs). -/
def writtenFeed (n : Nat) : Response → Plan UInt32
  | .replace (.ok ()) => say s!"Wrote index.json ({n} entries)" 0
  | .replace (.error r) => stop [s!"Could not finish writing lifecycle-v1.json: {r}."] 2
  | _ => stop [internal "the feed replace"] 2

/-- The index replace's outcome (C1: a failure = `commit_io`), then the feed's replace (U11 A3). -/
def written (feed : ByteArray) (n : Nat) : Response → Plan UInt32
  | .replace (.ok ()) => .step (.replace .lifecycle feed) (writtenFeed n)
  | .replace (.error r) => stop [s!"Could not finish writing index.json: {r}."] 2
  | _ => stop [internal "the index replace"] 2

/-- After the decision: the warnings, then the file effects (U11 A3: the index, then the feed). -/
def finish (check : Bool) (ws : List String) (b feed : ByteArray) (n : Nat) : Plan UInt32 :=
  let act : Plan UInt32 :=
    if check then .step (.read .index) (compare b feed)
    else .step (.replace .index b) (written feed n)
  if ws.isEmpty then act else .step (.err (lines ws)) fun _ => act

/-- After the replay: the index stages, then the decision. -/
def onReplay (h : ByteArray → String) (check : Bool) (tc : String) (o : Observed) (l : Lists)
    (r : Response) : Plan UInt32 :=
  match replayStage o r with
  | some m => stop [m] 2
  | none =>
    match indexStage h tc o l with
    | .error (ws, m) => stop (ws ++ [m]) 2
    | .ok (ws, b, fb, n) => finish check ws b fb n

/-- After the observation: the registry's judgment, then the replay. -/
def onFacts (h : ByteArray → String) (check : Bool) (tc : String) (r : Response) : Plan UInt32 :=
  match factsStage r with
  | .error m => stop [m] 2
  | .ok o =>
    match judge o with
    | .error m => stop [m] 2
    | .ok l => .step .replay (onReplay h check tc o l)

/-- After the probe: the toolchain, then the observation. -/
def onProbe (h : ByteArray → String) (check : Bool) (r : Response) : Plan UInt32 :=
  match probeStage r with
  | .error m => stop [m] 2
  | .ok tc => .step .libraryFacts (onFacts h check tc)

/-- `fvdep index` (`check` = `--check`); `h` = the digest function (IO: SHA-256 hex). -/
def plan (h : ByteArray → String) (check : Bool) : Plan UInt32 := .step .probe (onProbe h check)

end FvdepCore.Index.Command
