import FvdepCore.Admit.Discover
import Tests.Assemble
import Tests.Doc
import Tests.ProfileRules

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
  [("index replay: an answer that leaves out a safe declaration = refused naming the facts' " ++
        "first " ++
        "one; unsafe + partial ones may stay out (U4 C9)",
      fun _ =>
      let d (n : Name) (s : Safety) : Decl :=
        ⟨n, `Fvdep.A, .defn, none, .sort .zero, [], s, false, false, false⟩
      let answer (ns : List Name) : Option String :=
        FvdepCore.Index.Command.replayStage
          ⟨{ (ProfileRules.facts :
                Facts) with
              decls := [d `U .unsafe, d `P .partial, d `A .safe, d `B .safe, d `C .safe]
              declAt := .of _ _ },
            [], [], []⟩
          (.replay (.ok (.accepted ns)))
      answer [`A, `B, `C] == none && answer [`U, `C, `B, `A] == none &&
        answer [`A, `C] == some "Could not run the kernel replay: B was not checked." &&
        answer [] == some "Could not run the kernel replay: A was not checked."),
    ("profile statuses: a mapped theorem of the claim's type → proven, no warning", fun _ =>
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
