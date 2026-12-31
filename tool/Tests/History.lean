import FvdepCore.Admit.Discover
import Tests.Doc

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
