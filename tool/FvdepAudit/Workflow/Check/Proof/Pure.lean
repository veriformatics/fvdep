import FvdepAudit.Workflow.Check.Spec

/-! The check plan's pure helpers = their statements written apart
(`FvdepAudit.Workflow.Check.Spec`): Q's maps + messages, C1's membership, the capture's module
list, C3–C5's helpers, C6's attribution helpers. -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec
open FvdepCore.Project (Choice FileObs)
open FvdepCore.Oracle (Cause Snap)
open FvdepCore.Doc (PublicCode)

theorem plain_eq (c : PublicCode) (d : String) : Stop.plain c d = plainS c d := rfl

theorem infra_eq (c : PublicCode) (d : String) : Stop.infra c d = infraS c d := rfl

theorem irregular_eq (file : String) (k : FvdepCore.Phase.Kind) :
    irregular file k = irregularS file (k == .link) := by
  unfold irregular irregularS
  cases k <;> rfl

theorem projectDir_eq (c : Choice) : projectDir c = projectS c := by
  cases c with
  | none => rfl
  | project d => rfl
  | refuse r =>
    cases r with
    | notFound d => rfl
    | irregular d f =>
      simp only [projectDir, projectS, infra_eq, irregular_eq]
      cases f <;> rfl
    | fault d r => rfl

theorem manifestText_eq (dir : String) (o : FileObs) :
    manifestText dir o = manifestTextS dir o := by
  cases o with
  | bytes b =>
    simp only [manifestText, manifestTextS]
    cases FvdepCore.Manifest.textStage b <;> rfl
  | nonregular k => simp only [manifestText, manifestTextS, infra_eq, irregular_eq]
  | absent
  | tooLarge
  | fault _ => rfl

theorem manifestOf_eq (dir : String)
    (r : Except FvdepCore.Manifest.ParseError FvdepCore.Manifest.Tree) :
    manifestOf dir r = manifestOfS dir r := by
  cases r with
  | ok t =>
    simp only [manifestOf, manifestOfS]
    cases FvdepCore.Manifest.validate t <;> rfl
  | error e => cases e <;> rfl

theorem requested_eq (mf : FvdepCore.Manifest.ManifestFile) (ids : List ModuleId) :
    requested mf ids = requestedS mf ids := by
  unfold requested requestedS
  cases ids.find? fun m => !mf.modules.any (·.decl.module == m) with
  | some m => rfl
  | none => simp [List.isEmpty_iff]

theorem lockOf_eq (dir : String) (o : FileObs) : lockOf dir o = lockOfS dir o := by
  cases o with
  | bytes b =>
    simp only [lockOf, lockOfS]
    cases FvdepCore.Doc.decodeLock b <;> rfl
  | nonregular k => simp only [lockOf, lockOfS, infra_eq, irregular_eq]
  | absent
  | tooLarge
  | fault _ => rfl

/-- Q5: L's typed refusal = its stop as written apart. -/
theorem snapStop_eq (r : FvdepCore.Library.Refusal) : snapStop r = snapStopS r := by cases r <;> rfl

theorem libraryOf_eq (s : Snap) : libraryOf s = libraryOfS s := by
  unfold libraryOf toolchainOf indexOf libraryOfS
  cases
    FvdepCore.Library.toolchainRefusal s.commit (FvdepCore.Index.Command.textOfBytes s.toolchain)
      FvdepCore.Index.Command.toolchain with
  | some r => rfl
  | none =>
    simp only [Option.map_none]
    cases FvdepCore.Index.decodeIndex s.index <;> rfl

theorem lakeLine_eq (pin : String) (o : FileObs) : lakeLine pin o = lakeLineS pin o := by
  cases o with
  | bytes b =>
    simp only [lakeLine, lakeLineS]
    cases FvdepCore.Json.decode b with
    | error _ => rfl
    | ok v =>
      simp only
      cases lakeRev v with
      | none => rfl
      | some x =>
        simp only
        by_cases hx : x = pin
        · simp [hx]
        · simp [hx]
  | absent
  | nonregular _
  | tooLarge
  | fault _ => rfl

theorem captureMods_eq (es : List FvdepCore.Manifest.Entry) : captureMods es = captureModsS es := by
  unfold captureMods captureModsS isProof
  congr 1
  funext acc m
  simp only [List.contains_iff_mem]

theorem publicOf_eq : publicOf = publicS := by
  funext c
  cases c <;> rfl

theorem internalStop_eq (what : String) : internalStop what = internalS what := rfl

end FvdepAudit.Workflow.Check.Proof
