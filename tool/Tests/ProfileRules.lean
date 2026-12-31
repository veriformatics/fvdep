import Tests.Rules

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
    declAt := .of _ _
    modAt := .of _ _
    profileFiles := files
    algebraFile := some algebraText.toUTF8 }

def withMod (F : Facts) (x : ModFacts) : Facts :=
  { F with
    modules := x :: F.modules, modAt := .of _ _ }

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
      got
        { facts with
          decls := (facts).decls.filter (·.name != exactName)
          declAt := .of _ _ }
        (lists [prof]) algebraSubject (.algebraUndeclared exactName)),
    ("profiles: P0 — an algebra constant's name declared in another module", fun _ =>
      got
        { facts with
          decls :=
            (facts).decls.map fun d =>
              if d.name == exactName then { d with module := `Fvdep.Other.V1_0_0 } else d
          declAt := .of _ _ }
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
