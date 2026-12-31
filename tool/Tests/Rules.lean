import FvdepCore.Index.Rules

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
  { F with
    modules := F.modules.map fun y => if y.name == specM then x else y
    modAt := .of _ _ }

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
    ("rules: a hand-written `_unsafe_rec` (Lean compiles callers from it) → `implementedBy`",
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
      validate
          { F with
            modules := F.modules.map fun y => if y.name == entryM then M' else y
            modAt := .of _ _ }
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

/-- `n` versions of `base64.encode`, each spec naming `k` constants of its module, among `pad`
declarations no entry reaches (the entry files + the lists in the registry's order). -/
def scaled (n k pad : Nat) : Facts × Lists :=
  let v (i : Nat) := s!"V{i}_0_0"
  let specOf (i : Nat) : Name := .str `Fvdep.Base64.Encode (v i)
  let entryOf (i : Nat) : Name := .str `Fvdep.Registry.Base64.Encode (v i)
  let versions := List.range' 1 n
  let decls (i : Nat) : List Decl :=
    let own (s : String) (d : Decl) : Decl :=
      { d with
        name := .str (specOf i) s, module := specOf i }
    let reached := (List.range k).map fun j => own s!"c{j}" (defn "c")
    let value := reached.foldl (fun acc d => .app acc (.const d.name [])) (.lit (.natVal 0))
    own "encode" (defn "encode" value (.forallE `x (listT ``UInt8) (listT ``Char) .default)) ::
      own "bits" (defn "bits" (.const ``True []) (.sort .zero)) :: reached
  let pads :=
    (List.range pad).map fun i =>
      { defn "pad" with
        name := .str `Fvdep.Pad s!"p{i}", module := `Fvdep.Pad }
  let modules : List ModFacts :=
    ⟨typesM, [], some .empty⟩ ::
      versions.flatMap fun i =>
        [⟨entryOf i, [specOf i, typesM], some .empty⟩,
          ⟨specOf i, [`Init.Data.List.Basic], some .empty⟩]
  ({  decls := pads ++ versions.flatMap decls
      modules
      entryFiles := versions.map fun i => s!"Fvdep/Registry/Base64/Encode/{v i}.lean"
      abiType := []
      specDefeq := [] },
    lists
      (versions.map fun i =>
        { entry with
          module := entryOf i
          version := s!"{i}.0.0"
          spec := .str (specOf i) "encode"
          obligations := [.str (specOf i) "bits"] }))

/-- An obligation no declaration backs, in version `n` alone. -/
def lastWrong (n : Nat) (e : Entry) : Entry :=
  if e.version == s!"{n}.0.0" then { e with obligations := [`Foo.p] } else e

def ioCases : List (String × IO Bool) :=
  [("rules at growth scale: 1,000 entries × 20 reached constants among 10^5 declarations " ++
        "validate " ++
        "within 10 s; a fault in the last one is found",
      do
      let t0 ← IO.monoMsNow
      let clean ←
        IO.lazyPure fun _ =>
            let (F, l) := scaled 1000 20 78000;
            (F.decls.length, validate F l)
      let ms := (← IO.monoMsNow) - t0
      let bad ←
        IO.lazyPure fun _ =>
            let (F, l) := scaled 1000 20 78000
            validate F (lists (l.entries.map (lastWrong 1000)))
      return clean == (100000, none) && bad.isSome && ms ≤ 10000)]

end Rules
