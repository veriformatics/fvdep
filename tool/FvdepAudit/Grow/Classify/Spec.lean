import FvdepAudit.Admit.Run.Spec
import FvdepCore.Grow.Classify

/-! R2 written apart (contract `docs/contracts/U13-growth.md` R2) over a judged result, the base
index (G2) + the staged archive's SHA-512 hex: (1) an infrastructure stop — a global failure, the
build's failure, else the first infrastructure outcome; (2) a refusal — the first global refusal
line, else the first refused outcome's line; (3) the key's new entries — a profile target of the
key whose (id, version) no profile row of either area + no removed profile record of the base lists,
each with its outcome by position (none past the outcomes); (4) `admitted` (≥ 1 new published
entry, each `admitted`), else `drafted` (a new preview entry with a `preview` outcome), else the
no-entry stop; (5) the first new entry (target order) whose artifact is not `sha512:<sha>` → the
artifact stop. Every text = A5's stop-line form (`TextS`). Shared: the presentation helpers
`cutDetail` (U6 T: `detail_bytes`) + `escapeControls` (interface §1: `escapeControls_clean`), the
admission spec's targets (`targetsS`), outcome classes (`infraS`, `refusedS`) + texts (`infraMsg`,
`refusedMsg`). -/

namespace FvdepAudit.Grow.Classify.Spec

open FvdepCore FvdepCore.Admit FvdepCore.Index FvdepCore.Index.Registry FvdepAudit.Admit.Run.Spec
open FvdepCore.Admit.Bridge FvdepCore.Grow.Classify

/-- A5's stop line: an empty line → the fallback; else §1-escaped, then cut to ≤ 1,024 bytes. -/
def TextS (l : String) : String :=
  if l = "" then "the admission printed no message"
  else FvdepCore.Profile.cutDetail (FvdepCore.Doc.escapeControls l)

/-- R2 (3): the base lists (id, version) as a profile — a row of either area, or a removed record of
the profile class. -/
def ListedS (base : IndexFile) (id ver : String) : Prop :=
  (∃ r ∈ base.profiles.getD [], r.id = id ∧ toString r.version = ver) ∨
    ∃ r ∈ base.removed, r.id = .profile id ∧ toString r.version = ver

/-- R2 (3): target `t` holds `pe`, a new entry of the key — published (`pub`) or a preview. -/
def NewS (key : String) (base : IndexFile) (t : Plan.Target) (pub : Bool) (pe : ProfileEntry) :
    Prop :=
  (t = .pub pe ∧ pub = true ∨ t = .pre pe ∧ pub = false) ∧
    pe.id = key ∧ ¬ListedS base pe.id pe.version

/-- Target i with outcome i (`loop`'s order), none past the outcomes. -/
def padS (ts : List Plan.Target) (rs : List (Admit.Outcome × List String)) :
    List (Plan.Target × Option Admit.Outcome) := ts.mapIdx fun i t => (t, rs[i]?.map (·.1))

/-- R2 (4): ≥ 1 new published entry of the key, each with an `admitted` outcome. -/
def AdmS (key : String) (base : IndexFile) (ps : List (Plan.Target × Option Admit.Outcome)) :
    Prop :=
  (∃ x ∈ ps, ∃ pe, NewS key base x.1 true pe) ∧
    ∀ x ∈ ps, ∀ pe, NewS key base x.1 true pe → ∃ s, x.2 = some (.admitted s)

/-- R2 (4): a new preview entry of the key with a `preview` outcome (`previewEmpty` never). -/
def DrfS (key : String) (base : IndexFile) (ps : List (Plan.Target × Option Admit.Outcome)) :
    Prop := ∃ x ∈ ps, ∃ pe, NewS key base x.1 false pe ∧ ∃ s n us, x.2 = some (.preview s n us)

/-- R2 (5): the first new entry of the key (target order) whose artifact is not `sha512:<sha>` →
the artifact stop; none → `v`. -/
def ArtS (key : String) (base : IndexFile) (sha : String)
    (ps : List (Plan.Target × Option Admit.Outcome)) (v cl : Class) : Prop :=
  (∃ pre x post pub pe,
      ps = pre ++ x :: post ∧
        NewS key base x.1 pub pe ∧
        pe.artifact ≠ "sha512:" ++ sha ∧
        (∀ y ∈ pre, ∀ pub' pe', NewS key base y.1 pub' pe' → pe'.artifact = "sha512:" ++ sha) ∧
        cl =
          .growth
            (TextS
              ("the profile measures " ++ pe.artifact ++ ", the staged package is sha512:" ++
                sha))) ∨
    (∀ x ∈ ps, ∀ pub pe, NewS key base x.1 pub pe → pe.artifact = "sha512:" ++ sha) ∧ cl = v

/-- R2 (4) + (5). -/
def KeyedS (key : String) (base : IndexFile) (sha : String)
    (ps : List (Plan.Target × Option Admit.Outcome)) (cl : Class) : Prop :=
  AdmS key base ps ∧ ArtS key base sha ps .admitted cl ∨
    ¬AdmS key base ps ∧ DrfS key base ps ∧ ArtS key base sha ps .drafted cl ∨
    ¬AdmS key base ps ∧
      ¬DrfS key base ps ∧ cl = .growth (TextS ("the draft adds no entry of " ++ key))

/-- R2 (1)–(5): the class of a judged result. -/
def ClassS (key : String) (base : IndexFile) (sha : String) : Judged → Class → Prop
  | .global (.fail st), cl => cl = .infra (TextS st.line)
  | .global (.refused []), cl => cl = .refused (TextS "")
  | .global (.refused (y :: _)), cl => cl = .refused (TextS (refusedMsg y.1 y.2))
  | .empty, cl => cl = .growth (TextS ("the draft adds no entry of " ++ key))
  | .build st, cl => cl = .infra (TextS st.line)
  | .results c _ rs, cl =>
    (∃ pre x post,
        rs = pre ++ x :: post ∧
          (∀ y ∈ pre, infraS y.1 = false) ∧
          ∃ s r ds,
            x.1 = .infra s r ds ∧ cl = .infra (TextS (infraMsg r.code (s ++ ": " ++ r.detail)))) ∨
      (∀ y ∈ rs, infraS y.1 = false) ∧
        ((∃ pre x post,
            rs = pre ++ x :: post ∧
              (∀ y ∈ pre, refusedS y.1 = false) ∧
              ∃ s why ds, x.1 = .refused s why ds ∧ cl = .refused (TextS (refusedMsg s why))) ∨
          (∀ y ∈ rs, refusedS y.1 = false) ∧ KeyedS key base sha (padS (targetsS c.lists) rs) cl)

end FvdepAudit.Grow.Classify.Spec
