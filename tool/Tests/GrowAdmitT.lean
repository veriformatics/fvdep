import FvdepCore.Grow.Classify
import Tests.AdmitT
import Tests.GrowSchedT

namespace GrowAdmitT

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Index FvdepCore.Index.Registry
open FvdepCore.Admit.Bridge FvdepCore.Grow.Classify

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
def prof (v : String) (ops : List ProfileOp) (pre : Bool) (a : String := art) (id : String := key) :
    ProfileEntry := { AdmitT.prof v ops pre with
    artifact := a, id := id }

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
    o == FvdepCore.Index.Command.lines j.text.1 && e == FvdepCore.Index.Command.lines j.text.2.1 &&
      x == some j.text.2.2

/-- An empty base index (schema 2). -/
def base0 : IndexFile := ⟨"t", [], [], [], some []⟩

/-- C2: an infrastructure stop ⇔ exit 2, a refusal ⇔ exit 1, the rest ⇔ exit 0. -/
def exitOk (base : IndexFile) (j : Judged) : Bool :=
  match classify key base art j with
  | .infra _ => j.text.2.2 == 2
  | .refused _ => j.text.2.2 == 1
  | _ => j.text.2.2 == 0

def cls (l : Lists) (a : Admit.Eff → Admit.Response) : Option Class :=
  (judged l a).map (classify key base0 art)

/-- A results value over these lists' targets with these outcomes (no warnings). -/
def res (l : Lists) (os : List Admit.Outcome) : Judged :=
  .results (ctxOf l) FvdepCore.Judge.verification.id (os.map (·, []))

def clsR (l : Lists) (os : List Admit.Outcome) (base : IndexFile := base0) (sha : String := art) :
    Class := classify key base sha (res l os)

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
        sameText l unexpected &&
        cls l2 unexpected == some noEntryC &&
        sameText l2 unexpected),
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
        match
          traceJ AdmitT.early 100 (judge AdmitT.sha {} FvdepCore.Judge.verification "/lib" rev) with
        | none => false
        | some j =>
          let (_, o, e, x) := AdmitT.run AdmitT.early rev
          o == FvdepCore.Index.Command.lines j.text.1 &&
            e == FvdepCore.Index.Command.lines j.text.2.1 &&
            x == some j.text.2.2
      let cl (rev : Option String) : Option Class :=
        (traceJ AdmitT.early 100 (judge AdmitT.sha {} FvdepCore.Judge.verification "/lib" rev)).map
          (classify key base0 hex)
      same none && same (some "main") &&
        cl none ==
          some (.refused "REFUSED library: Fvdep.X failed to build: Fvdep/X.lean:1:4: oops") &&
        cl (some "main") == some (.infra "--base main names no commit of /lib") &&
        classify key base0 hex (.global (.refused [("a", "x"), ("b", "y")])) ==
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
        clsR (lists [] [prof "2.0.0" [AdmitT.pop "op" `C.a] false] []) [.admitted "s"] (base :=
            GrowSchedT.idx [(.published, key)]) ==
          .admitted &&
        clsR (lists [] [] [prof "1.0.0" [AdmitT.pop "op" `C.a] true]) [.preview "t" 1 []] (base :=
            GrowSchedT.idx [(.preview, key)]) ==
          noEntryC &&
        clsR (lists [] [prof "2.0.0" [AdmitT.pop "op" `C.a] false] []) [.admitted "s"] (base :=
            GrowSchedT.idx [] [key]) ==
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
          .growth ("the profile measures " ++ bad ++ ", the staged package is " ++ art) &&
        clsR l2 [.admitted "s", .previewEmpty "t"] ==
          .growth ("the profile measures sha256:c, the staged package is " ++ art) &&
        clsR (lists [] [pub1, prof "1.0.0" [AdmitT.pop "op" `C.a] false bad "npm:y@1"] [])
            [.admitted "s", .admitted "t"] ==
          .admitted &&
        clsR (lists [] [pub1] []) [.admitted "s"] (sha := "sha256:bb") ==
          .growth ("the profile measures " ++ art ++ ", the staged package is sha256:bb") &&
        clsR (lists [] [] [prof "1.1.0" [AdmitT.pop "op2" `C.b] true (a := bad)])
            [.preview "t" 1 []] ==
          .growth ("the profile measures " ++ bad ++ ", the staged package is " ++ art) &&
        clsR
            (lists [] [prof "1.0.0" [AdmitT.pop "op" `C.a] false (a := bad)]
              [prof "1.1.0" [AdmitT.pop "op2" `C.b] true (a := "sha256:c")])
            [.admitted "s", .preview "t" 1 []] ==
          .growth ("the profile measures " ++ bad ++ ", the staged package is " ++ art)),
    ("grow admit: every text = A5's stop line — §1-escaped, cut to 1,024 bytes, an empty line " ++
        "= the fallback; each class's exit = the admission's (R2, A5, C2)",
      fun _ =>
      let why := "a\x07" ++ String.ofList (List.replicate 2000 'b')
      let long := "REFUSED x: " ++ why
      let io (l : String) : Workflow.Stop := .plain .io l
      let t := FvdepCore.Profile.cutDetail (FvdepCore.Doc.escapeControls long)
      let l := lists [] [pub1] [pre1]
      let js : List Judged :=
        [.global (.refused [("x", why)]), .global (.refused []), .global (.fail (io "infra io: x")),
          .empty, .build (io "infra io: y"), res l [.admitted "s", .preview "t" 1 []],
          res l [.refused "s" "r" []], res l [.infra "s" ⟨.io, "z"⟩ []], res l []]
      classify key base0 hex (.global (.refused [("x", why)])) == .refused t &&
        t.utf8ByteSize ≤ 1024 &&
        (t.splitOn "\\u0007").length == 2 &&
        classify key base0 hex (.global (.refused [])) ==
          .refused "the admission printed no message" &&
        classify key base0 hex (.build (io "")) == .infra "the admission printed no message" &&
        classify key base0 hex (.global (.fail (io "infra io: x"))) == .infra "infra io: x" &&
        js.all (exitOk base0))]

end GrowAdmitT
