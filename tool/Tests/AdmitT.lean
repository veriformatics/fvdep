import FvdepCore.Admit.Plan
import FvdepIO.Sha256
import Tests.Statuses

/-! `fvdep admit`'s plan over scripted observations (contract U7 Part B B1–B10; B-P1): the global
stage's stops + their texts, the effects' arguments (B2's projections), each entry's early stops,
the loop's infrastructure stop, B8's rendering + exit precedence, the synthetic key's
attribution. -/

namespace AdmitT

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
open FvdepCore.Index FvdepCore.Index.Registry

def sha : ByteArray → String := FvdepIO.Hash.sha256Hex

/-- A run's effect names + its stdout + stderr texts + its exit (fuel-bounded). -/
def trace (answer : Admit.Eff → Admit.Response) :
    Nat → Plan UInt32 → List String × String × String × Option UInt32
  | 0, _ => ([], "", "", none)
  | _ + 1, .pure a => ([], "", "", some a)
  | n + 1, .step e k =>
    let (name, r) : String × FvdepCore.Response :=
      match e with
      | .admit a =>
        (match a with
          | .dest _ => "dest"
          | .base .. => "base"
          | .tools => "tools"
          | .capture _ => "capture"
          | .barrier .. => "barrier"
          | .fill _ => "fill"
          | .roots .. => "roots"
          | .leanexport .. => "export"
          | .observe .. => "observe"
          | .compile .. => "compile"
          | .kernels .. => "kernels",
          .admit (answer a))
      | .out _ => ("out", .done)
      | .err _ => ("err", .done)
      | _ => ("other", .done)
    let (es, o, er, x) := trace answer n (k r)
    let o :=
      match e with
      | .out s => s ++ o
      | _ => o
    let er :=
      match e with
      | .err s => s ++ er
      | _ => er
    (name :: es, o, er, x)

def tc : ByteArray := (FvdepCore.Index.Command.toolchain ++ "\n").toUTF8

def files : List (String × ByteArray) :=
  [("Fvdep.lean", "import Fvdep.X\n".toUTF8), ("Fvdep/X.lean", "def x := 1\n".toUTF8),
    ("FvdepPreview.lean", "".toUTF8),
    ("FvdepProofs/Y.lean", "theorem y : True := trivial\n".toUTF8)]

def sigma : Sigma := ⟨tc, files⟩

def dest : Admit.Response := .dest (.ok ⟨"/lib", ["/cache/runs", "/cache/locks"]⟩)

/-- The barrier's request as the plan builds it from `sigma` + fingerprint `fp`. -/
def req (fp : String) : FvdepCore.Profile.Request :=
  FvdepCore.Profile.requestOf .library [] {}
    [("Fvdep", sha "import Fvdep.X\n".toUTF8), ("Fvdep.X", sha "def x := 1\n".toUTF8),
      ("FvdepPreview", sha "".toUTF8)]
    fp

/-- A P5b record for `req fp` with outcome `o`. -/
def record (fp : String) (o : FvdepCore.Profile.Outcome) : ByteArray :=
  let r := req fp
  FvdepCore.Json.print
    ({    modules := r.modules.map fun m => ⟨m.module, m.sha256, []⟩
          outcome := o
          profile := FvdepCore.Profile.profileId
          recipe := r.recipe
          request := sha (FvdepCore.Json.print r.toJson) } : FvdepCore.Profile.Record).toJson

/-- The global stage's answers up to the fills (`fill`), the registry roots (`regRoots`), e1a. -/
def early (fill : Admit.Response := .fill (.ok (.candidate "Fvdep.X" "Fvdep/X.lean:1:4: oops")))
    (regRoots : Admit.Response := .roots (.ok none))
    (exA : Admit.Response := .leanexport (.ok (.ok "junk".toUTF8))) : Admit.Eff → Admit.Response
  | .dest _ => dest
  | .base .. => .base (.error (.usage "--base main names no commit of /lib"))
  | .tools => .tools (.ok "fp")
  | .capture _ => .capture (.ok sigma)
  | .barrier .. => .barrier (.ok (record "fp" .accepted))
  | .fill _ => fill
  | .roots .. => regRoots
  | .leanexport .. => exA
  | _ => .tools (.error ⟨.io, "unexpected"⟩)

def run (a : Admit.Eff → Admit.Response) (rev : Option String := none) :
    List String × String × String × Option UInt32 :=
  trace a 100 (plan sha {} verification "/lib" rev)

/-- An entry record (`<id>@1.0.0`, spec `S.f`). -/
def ent (id : String) (obls : List Name) (compat : Option String := none) : Registry.Entry :=
  { module := s!"Fvdep.Registry.{id}.V1_0_0".toName
    id
    version := "1.0.0"
    spec := `S.f
    obligations := obls
    abi := none
    compat }

def ctx (es : List Registry.Entry) : Ctx :=
  { mods := []
    digest := String.ofList (List.replicate 64 'a')
    view := "view1"
    d1 := "d1"
    w1 := viewOf {}
    facts := ⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩
    lists := ⟨es, [], [], [], []⟩
    index := ⟨"", [], [], [], none⟩ }

def runE (es : List Registry.Entry) (a : Admit.Eff → Admit.Response) :
    List String × String × String × Option UInt32 :=
  trace a 100 (entries sha {} verification (ctx es))

/-- A profile operation (contract `trial.step@1.0.0`) with claim `c` + one deviation per witness
claim in `wc`. -/
def pop (n : String) (c : Name) (wc : List Name := []) : ProfileOp :=
  ⟨n, "api", "trial.step@1.0.0", `M.m, "m", `M.d, "d", `M.i, `M.o, "a", `M.s, c,
    wc.map fun w => ⟨"dev", "says", `M.g, `M.b, `M.w, w⟩⟩

/-- Profile `npm:x@1` at version `v` in the preview area (`pre`) or the published one. -/
def prof (v : String) (ops : List ProfileOp) (pre : Bool := true) : ProfileEntry :=
  ⟨((if pre then "FvdepPreview" else "Fvdep") ++ ".Registry.Profiles.Npm.X.V" ++
        v.replace "." "_").toName,
    "npm:x@1", v, "sha256:" ++ String.ofList (List.replicate 64 'a'), "python 3.14.0", [], [], ops,
    []⟩

/-- The entries' run over registry lists `l`. -/
def runL (l : Lists) (a : Admit.Eff → Admit.Response) :
    List String × String × String × Option UInt32 :=
  trace a 100 (entries sha {} verification { ctx [] with lists := l })

def regMod (id : String) : String := s!"FvdepProofs.Registry.{id}.V1_0_0"

def compiled (ms : List (String × ModResult)) : Admit.Response := .compile (.ok ⟨"view2", ms⟩)

def scope : String := scopeLine (String.ofList (List.replicate 64 'a')) verification.id ++ "\n"

def pfacts (v : Expr) : Facts :=
  { decls :=
      [{  name := `P.proofs
          module := .anonymous
          kind := .defn
          value := some v
          type := .sort .zero
          levelParams := []
          safety := .safe
          implementedBy := false
          isExtern := false
          isNoncomputable := false }]
    modules := []
    entryFiles := []
    abiType := []
    specDefeq := [] }

def mapped (v : Expr) (ss : List Stmt) : Except MapFail (List Name) :=
  (mapping 1000000 (pfacts v) `P.proofs ss).map (·.2)

def isOk (r : Except MapFail (List Name)) (xs : List Name) : Bool :=
  match r with
  | .ok ys => ys == xs
  | .error _ => false

def isErr (r : Except MapFail (List Name)) (m : MapFail) : Bool :=
  match r with
  | .error n => n == m
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("admit B10: a cache path inside the library or holding it stops before any other effect",
      fun _ =>
      inside "/a/b" "/a" && inside "/a" "/a" && !inside "/ab" "/a" && inside "/a" "/" &&
        overlap ⟨"/lib", ["/x", "/lib/.c"]⟩ == some "/lib/.c" &&
        overlap ⟨"/lib/sub", ["/lib"]⟩ == some "/lib" &&
        overlap ⟨"/lib", ["/libx", "/l"]⟩ == none &&
        run (fun _ => .dest (.ok ⟨"/lib", ["/lib/.cache/runs"]⟩)) ==
          (["dest", "err"], "", "the cache directory /lib/.cache/runs overlaps the library /lib\n",
            some 2)),
    ("admit B9: --base is read right after the destinations; a bad revision = exit 2 alone",
      fun _ =>
      run (early) (some "main") ==
        (["dest", "base", "err"], "", "--base main names no commit of /lib\n", some 2)),
    ("admit B9 + U10 I4: a base index neither schema decodes = infra io naming both schemas",
      fun _ =>
      let dflt : Admit.Eff → Admit.Response := early
      let r :=
        run
          (fun
            | .base .. => .base (.ok ("0123", some "{}".toUTF8))
            | e => dflt e)
          (some "main")
      r.1 == ["dest", "base", "err"] && r.2.1 == "" && r.2.2.2 == some 2 &&
        r.2.2.1.startsWith "infra io: the index.json of 0123 is outside schemas 1 and 2: "),
    ("admit T1 + K4: a tools failure = its infrastructure line, nothing captured", fun _ =>
      run
          (fun
            | .dest _ => dest
            | _ => .tools (.error ⟨.toolMissing, "bwrap is missing"⟩)) ==
        (["dest", "tools", "err"], "", "infra tool_missing: bwrap is missing\n", some 2)),
    ("admit B2: another toolchain = C9's text; a path outside the module grammar = infra io",
      fun _ =>
      run
            (fun
              | .dest _ => dest
              | .tools => .tools (.ok "fp")
              | _ => .capture (.ok ⟨"leanprover/lean4:v4.0.0\n".toUTF8, files⟩)) ==
          (["dest", "tools", "capture", "err"], "",
            FvdepCore.Index.Command.mismatch "leanprover/lean4:v4.0.0" ++ "\n", some 2) &&
        (run
              (fun
                | .dest _ => dest
                | .tools => .tools (.ok "fp")
                | _ => .capture (.ok ⟨tc, [("Fvdep/a-b.lean", .empty)]⟩))).2.2 ==
          ("infra io: Fvdep/a-b.lean is outside the library's module grammar\n", some 2) &&
        moduleOfPath "Fvdep/A/B.lean" == some "Fvdep.A.B" &&
        moduleOfPath ".lean" == none &&
        moduleOfPath "Fvdep/A.lea" == none &&
        moduleOfPath "Fvdep//A.lean" == none),
    ("admit B2 + B3: the barrier gets Σ's phase-1 projection + its request", fun _ =>
      let seen : List (ByteArray × List (String × ByteArray)) :=
        match plan sha {} verification "/lib" none with
        | .step _ k =>
          match k (.admit dest) with
          | .step _ k =>
            match k (.admit (.tools (.ok "fp"))) with
            | .step _ k =>
              match k (.admit (.capture (.ok sigma))) with
              | .step (.admit (.barrier rb fs)) _ => [(rb, fs)]
              | _ => []
            | _ => []
          | _ => []
        | _ => []
      (match seen with
      | [(rb, fs)] =>
        rb.data == (FvdepCore.Json.print (req "fp").toJson).data &&
          fs.map (·.1) == ["Fvdep", "Fvdep.X", "FvdepPreview"] &&
          fs.map (fun x => x.2.data) == [files[0]!.2.data, files[1]!.2.data, files[2]!.2.data]
      | _ => false)),
    ("admit B3: a profile refusal = REFUSED library at its location + cause, no build", fun _ =>
      let refused : FvdepCore.Profile.Refusal := ⟨"Fvdep.X", 3, 4, "atom", ["termKind", "!"]⟩
      let e0 : Admit.Eff → Admit.Response := early
      run
            (fun a =>
              if a matches .barrier .. then .barrier (.ok (record "fp" (.refused refused)))
              else e0 a) ==
          (["dest", "tools", "capture", "barrier", "out"],
            "REFUSED library: Fvdep.X 3:4 atom termKind !\n", "", some 1) &&
        let g := sha (FvdepCore.Json.print (req "gp").toJson)
        let e := sha (FvdepCore.Json.print (req "fp").toJson)
        (run
              (fun a =>
                if a matches .barrier .. then .barrier (.ok (record "gp" .accepted))
                else e0 a)).2.2 ==
          (s!"infra io: profile, the result record names request {g}, expected {e}\n", some 2)),
    ("admit B4: a candidate's build failure = REFUSED library; an absent registry constant = " ++
        "C2's " ++
        "form refusal before e1a",
      fun _ =>
      run early ==
          (["dest", "tools", "capture", "barrier", "fill", "out"],
            "REFUSED library: Fvdep.X failed to build: Fvdep/X.lean:1:4: oops\n", "", some 1) &&
        run (early (.fill (.ok (.ok "view1" []))) (.roots (.ok (some (some 4))))) ==
          (["dest", "tools", "capture", "barrier", "fill", "roots", "out"],
            "REFUSED library: the registry uses a form fvdep cannot read: Fvdep.Registry.modules\n",
            "", some 1) &&
        let r := run (early (.fill (.ok (.ok "view1" []))))
        r.1 == ["dest", "tools", "capture", "barrier", "fill", "roots", "export", "err"] &&
          r.2.1 == "" &&
          r.2.2.2 == some 2 &&
          r.2.2.1.startsWith "infra io: the registry export is unreadable: line 1: "),
    ("admit B4: the candidate roots keep the entry naming them; a non-plain name or the argv " ++
        "bound " ++
        "refuses that entry",
      fun _ =>
      let r : RawLists := ⟨[], [], none, [], []⟩
      candidateRoots r == [] &&
        firstBadName 0 [("a@1.0.0", `S.f), ("b@1.0.0", .num `S 3)] == some ("b@1.0.0", .num `S 3) &&
        firstBadName 0 [("a@1.0.0", `S.f), ("b@1.0.0", `T.g)] == none &&
        firstBadName 1048573 [("a@1.0.0", `S.f)] == some ("a@1.0.0", `S.f) &&
        firstBadName 1048572 [("a@1.0.0", `S.f)] == none &&
        FvdepCore.Package.Grammar.isPlainName (.str .anonymous "a.b") == false &&
        FvdepCore.Package.Grammar.isPlainName `«end».x),
    ("admit B5: the countdown counts every node of a tree (a shared subterm at each use)", fun _ =>
      let rec dbl : Nat → Expr
        | 0 => .const `c []
        | n + 1 =>
          let e := dbl n;
          .app e e
      withinTree 10 (.app (.const `f []) (.lam `x (.sort .zero) (.bvar 0) .default)) == some 5 &&
        withinTree 4 (.app (.const `f []) (.lam `x (.sort .zero) (.bvar 0) .default)) == none &&
        withinTree 1000000 (dbl 40) == none &&
        withinTree (2 ^ 11) (dbl 10) == some 1),
    ("admit B6: zero statements = REFUSED before any proof build; no entry = exit 0 + its line",
      fun _ =>
      runE [ent "a" []] (fun _ => .compile (.error ⟨.io, "x"⟩)) ==
          (["out", "err"], "REFUSED a@1.0.0: no statement to prove\n", scope, some 1) &&
        runE [] (fun _ => .compile (.error ⟨.io, "x"⟩)) ==
          (["err"], "", "no entry to admit\n", some 0)),
    ("admit B6: one build for every stating entry; an absent, failed or skipped registry module " ++
        "refuses its entry alone",
      fun _ =>
      let es := [ent "a" [], ent "b" [`S.p], ent "c" [`S.p], ent "d" [`S.p]]
      runE es
          (fun _ =>
            compiled
              [(regMod "c", .failed "FvdepProofs/C.lean:2: bad"),
                (regMod "d", .skipped "x:1: y")]) ==
        (["compile", "out", "err"],
          "REFUSED a@1.0.0: no statement to prove\nREFUSED b@1.0.0: no proof registry\n" ++
            "REFUSED c@1.0.0: proof build failed (FvdepProofs/C.lean:2: bad)\n" ++
            "REFUSED d@1.0.0: proof build failed (x:1: y)\n",
          scope, some 1)),
    ("admit B6: the registry's roots check + P_E's export failures; an entry's infrastructure " ++
        "ends " ++
        "the loop (its block + stderr's last line)",
      fun _ =>
      let es := [ent "a" [`S.p], ent "b" [`S.p], ent "c" [`S.p]]
      runE es
          (fun
            | .compile .. => compiled [(regMod "a", .ok), (regMod "b", .ok), (regMod "c", .ok)]
            | .roots _ _ rs =>
              if rs == ["FvdepProofs.Registry.a.V1_0_0.proofs"] then .roots (.ok (some none))
              else .roots (.ok none)
            | .leanexport _ is _ =>
              if is == [regMod "b"] then .leanexport (.ok (.error "exit 1"))
              else .leanexport (.error ⟨.io, "signal 9"⟩)
            | _ => .tools (.error ⟨.io, "unexpected"⟩)) ==
        (["compile", "roots", "roots", "export", "roots", "export", "out", "err"],
          "REFUSED a@1.0.0: no proof registry\n" ++
            "REFUSED b@1.0.0: the export of its proofs failed: exit 1\n" ++
            "infra io: c@1.0.0: signal 9\n",
          scope ++ "infra io: c@1.0.0: signal 9\n", some 2)),
    ("admit B6: the proof build's infrastructure = a global stop (no entry line)", fun _ =>
      runE [ent "a" [`S.p]] (fun _ => .compile (.error ⟨.sandboxSetup, "bwrap: setup"⟩)) ==
        (["compile", "err"], "", "infra sandbox_setup: bwrap: setup\n", some 2)),
    ("admit B6 (2): the map's checks in statement order; a compat theorem without a compat = " ++
        "C5's " ++
        "warning",
      fun _ =>
      let lit := Statuses.proofsLit [(`S.p, `T.p), (`S.q, `T.q), (`S.q, `T.q2)] (some `T.c)
      isOk (mapped lit [.prop `S.p]) [`T.p] &&
        isOk (mapped lit [.prop `S.p, .compat "x@1.0.0" `O.f]) [`T.p, `T.c] &&
        isErr (mapped lit [.prop `S.r]) (.unmapped `S.r) &&
        isErr (mapped lit [.prop `S.p, .prop `S.q]) (.twice `S.q) &&
        isErr (mapped (Statuses.proofsLit [(`S.p, `T.p)]) [.compat "x@1.0.0" `O.f]) .noCompat &&
        isErr (mapped (.const `Nat.zero []) [.prop `S.p]) .unreadable &&
        (mapping 3 (pfacts lit) `P.proofs [.prop `S.p]).toOption.isNone &&
        ignoredCompat "a@1.0.0" [.prop `S.p] ⟨[], some `T.c⟩ ==
          some "Warning: a@1.0.0: the compat theorem T.c is ignored: no compat is declared." &&
        ignoredCompat "a@1.0.0" [.compat "x@1.0.0" `O.f] ⟨[], some `T.c⟩ == none),
    ("admit B6 (2) + (4): one theorem mapped by two obligations = the later one's " ++
        "`mapped twice`",
      fun _ =>
      let shared := Statuses.proofsLit [(`S.p, `T.t), (`S.q, `T.t)] none
      isErr (mapped shared [.prop `S.p, .prop `S.q]) (.twice `S.q) &&
        isOk (mapped shared [.prop `S.p]) [`T.t]),
    ("admit U10 B2 (ii): a preview's map — an unmapped claim allowed, two pairs or a shared " ++
        "theorem = mapped twice, a pair naming no claim ignored",
      fun _ =>
      let lit := Statuses.proofsLit [(`S.p, `T.p), (`S.q, `T.q), (`S.q, `T.q2), (`X.x, `X.x)] none
      let pm (v : Expr) (cs : List Name) :=
        (previewMapping 1000000 (pfacts v) `P.proofs cs).map (·.2)
      (match pm lit [`S.p, `S.r] with
        | .ok ts => ts == [some `T.p, none]
        | .error _ => false) &&
        (match pm lit [`S.r] with
        | .ok ts => ts == [none]
        | .error _ => false) &&
        (match pm lit [`S.p, `S.q] with
        | .error m => m == .twice `S.q
        | .ok _ => false) &&
        (match pm (Statuses.proofsLit [(`S.p, `T.t), (`S.q, `T.t)] none) [`S.p, `S.q] with
        | .error m => m == .twice `S.q
        | .ok _ => false) &&
        (match pm (.const `Nat.zero []) [`S.p] with
        | .error m => m == .unreadable
        | .ok _ => false) &&
        (previewMapping 3 (pfacts lit) `P.proofs [`S.p]).toOption.isNone),
    ("admit U10 B2: each claim's result — unmapped `has no proof`, ADMITTED = proven, REFUSED = " ++
        "its reason, the first infrastructure (statement order) ends it; S's + G's recorded " ++
        "cause, A's verdict reason",
      fun _ =>
      let f : Option ChallengeKey × Pre → Admit.Outcome := fun x =>
        if x.2.kernels then .admitted "s"
        else if x.2.used == 1 then .infra "s" ⟨.io, "x"⟩ [] else .refused "s" "bad" []
      let pr (k : Bool) (w : Nat) : Option (Option ChallengeKey × Pre) :=
        some (none, ⟨[], [], k, w⟩)
      (match claimResults f [(`A, none), (`B, pr true 0), (`C, pr false 0)] with
        | .ok rs => rs == [(`A, some "has no proof"), (`B, none), (`C, some "bad")]
        | .error _ => false) &&
        (match claimResults f [(`A, pr false 0), (`B, pr false 1), (`C, pr false 1)] with
        | .error o => o == .infra "s" ⟨.io, "x"⟩ []
        | .ok _ => false) &&
        stageReason ⟨[.statement "d1" "d2" false], ["cause S"], false, 0⟩
            (.refused "s" "the proof does not prove the required statement" ["cause S"]) ==
          .refused "s" "cause S" ["cause S"] &&
        stageReason ⟨[.statement "d1" "d2" true, .graph "d1" "d2" false], ["cause G"], false, 0⟩
            (.refused "s" "the implementation changed between phases" ["cause G"]) ==
          .refused "s" "cause G" ["cause G"] &&
        stageReason
            ⟨[.statement "d1" "d2" true, .graph "d1" "d2" true, .axioms "d2" ["sorryAx"]],
              ["sorryAx"], false, 0⟩
            (.refused "s" "the proof depends on axiom sorryAx" ["sorryAx"]) ==
          .refused "s" "the proof depends on axiom sorryAx" ["sorryAx"] &&
        stageReason ⟨[], [], false, 0⟩ (.refused "s" "r" []) == .refused "s" "r" []),
    ("admit U10 B1 + B2: the carrier, a profile operation's roots, the publish warnings (the " ++
        "current preview alone, every claim of the operation proven), Σ's profile files",
      fun _ =>
      let a := prof "1.0.0" [pop "first" `C.a, pop "second" `C.b [`C.w]]
      let b := prof "2.0.0" [pop "third" `C.c]
      let c := carrier sha true a
      let o : Observed := ⟨⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩, [], [], []⟩
      let ms : List (String × String × ByteArray) :=
        [("Fvdep/Profile/V1_0_0.lean", "Fvdep.Profile.V1_0_0", "abc".toUTF8),
          ("Fvdep/Registry/Base64/Encode/V1_0_0.lean", "Fvdep.Registry.Base64.Encode.V1_0_0",
            .empty),
          ("Fvdep/Registry/Profiles/Npm/X/V1_0_0.lean", "Fvdep.Registry.Profiles.Npm.X.V1_0_0",
            .empty),
          ("FvdepPreview/Registry/Profiles/Npm/X/V1_0_0.lean",
            "FvdepPreview.Registry.Profiles.Npm.X.V1_0_0", .empty)]
      c.id == "profile.p" ++ sha "preview:npm:x@1@1.0.0".toUTF8 && c.version == "1.0.0" &&
        c.obligations == [`C.a, `C.b, `C.w] &&
        c.compat == none &&
        (FvdepCore.Ids.ModuleId.parse c.id).isSome &&
        (carrier sha false a).id != c.id &&
        opRoots ⟨[ent "trial.step" []], [], [], [], []⟩ (pop "first" `C.a [`C.w]) ==
          [`M.m, `M.d, `M.i, `M.o, `M.s, `C.a, `M.g, `M.b, `M.w, `C.w, `S.f] &&
        opRoots ⟨[], [], [], [], []⟩ (pop "first" `C.a) == [`M.m, `M.d, `M.i, `M.o, `M.s, `C.a] &&
        publishWarnings ⟨[], [], [a, b], [], []⟩ "npm:x@1@2.0.0" b [`C.c] ==
          ["Warning: npm:x@1@2.0.0: every claim of third is proven; publish it."] &&
        publishWarnings ⟨[], [], [a, b], [], []⟩ "npm:x@1@1.0.0" a [`C.a, `C.b, `C.w] == [] &&
        publishWarnings ⟨[], [], [a], [], []⟩ "npm:x@1@1.0.0" a [`C.a, `C.b] ==
          ["Warning: npm:x@1@1.0.0: every claim of first is proven; publish it."] &&
        (withFiles ms o).facts.profileFiles ==
          ["Fvdep/Registry/Profiles/Npm/X/V1_0_0.lean",
            "FvdepPreview/Registry/Profiles/Npm/X/V1_0_0.lean"] &&
        (withFiles ms o).facts.algebraFile.map (·.data) == some "abc".toUTF8.data &&
        (withFiles [] o).facts.algebraFile.map (·.size) == some 0 &&
        capText 1048577 == "the index would pass 1 MiB (1048577 bytes)"),
    ("admit U10 B1 + B2: targets in order (operations, published, previews); an emptied preview " ++
        "= its line with no registry read; no stating target = no proof build",
      fun _ =>
      runL ⟨[ent "a" []], [], [prof "2.0.0" []], [], []⟩ (fun _ => .tools (.error ⟨.io, "x"⟩)) ==
          (["out", "err"],
            "REFUSED a@1.0.0: no statement to prove
PREVIEW npm:x@1@2.0.0: no operations
",
            scope, some 1) &&
        runL
            ⟨[ent "a" [`S.p]], [prof "1.1.0" [pop "first" `C.a] false],
              [prof "2.0.0" [pop "second" `C.b]], [], []⟩
            (fun
              | .compile .. =>
                compiled
                  [(regMod "a", .ok),
                    ("FvdepProofs.Preview.Registry.Profiles.Npm.X.V2_0_0", .failed "F.lean:1: bad")]
              | .roots .. => .roots (.ok (some none))
              | _ => .tools (.error ⟨.io, "unexpected"⟩)) ==
          (["compile", "roots", "out", "err"],
            "REFUSED a@1.0.0: no proof registry
REFUSED npm:x@1@1.1.0: no proof registry
" ++
              "REFUSED npm:x@1@2.0.0: proof build failed (F.lean:1: bad)
",
            scope, some 1)),
    ("admit U10 B2 (iv): a mapped claim failed — a failed claim's S cause, an unmapped one's " ++
        "`has no proof`, a passing one `not judged`; an infrastructure keeps the failed claims' " ++
        "lines after its own (U2: a finding is never hidden)",
      fun _ =>
      match FvdepCore.Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
      | none => false
      | some lib =>
        let kb : KeyBase :=
          { specClosure := "s"
            implSources := "i"
            proofSources := "p"
            library := lib
            profile := verification.evidence }
        let e := ent "base64.encode" [`S.p]
        match keyOf sha kb e `T.p (templateOf e.spec `T.p (.prop `S.p)) with
        | none => false
        | some key =>
          let neg : Pre := ⟨[.statement "d1" "d2" false], ["cause S"], false, 0⟩
          let bad : Pre := ⟨[.infra .io "trusted fault"], [], false, 0⟩
          let pass : Pre :=
            ⟨[.statement "d1" "d2" true, .graph "d1" "d2" true, .axioms "d2" []], [], true, 0⟩
          let ps1 : List (Name × Option (Option ChallengeKey × Pre)) :=
            [(`C.a, some (some key, neg)), (`C.b, none), (`C.c, some (some key, pass))]
          let ps2 : List (Name × Option (Option ChallengeKey × Pre)) :=
            [(`C.a, some (some key, neg)), (`C.b, some (some key, bad)),
              (`C.c, some (some key, pass))]
          let j : Job :=
            ⟨sha, {}, verification, ctx [], ⟨"view2", []⟩, carrier sha true (prof "1.0.0" []), "s",
              "R", `R.proofs, "sc"⟩
          let out (x : Except Admit.Outcome (List (Name × Option String))) :
            Option (Admit.Outcome × List String) :=
            match previewOut j (prof "1.0.0" []) ["w"] x with
            | .pure v => some v
            | _ => none
          (match failedResults "s" "d1" "d2" `C.a ps1 with
            | .ok rs =>
              rs ==
                [(`C.a, some "cause S"), (`C.b, some "has no proof"),
                  (`C.c, some "not judged: C.a failed")]
            | .error _ => false) &&
            (match out (failedResults "s" "d1" "d2" `C.a ps2) with
            | some (.infra "s" _ ds, ["w"]) => ds == ["C.a: cause S"]
            | _ => false) &&
            out (.ok [(`C.a, some "bad")]) == some (.preview "s" 1 [("C.a", "bad")], ["w"]) &&
            (withNegs ["n"]
                (.error (.infra "s" ⟨.io, "x"⟩ ["d"]) : Except Admit.Outcome Unit) matches
              .error (.infra "s" ⟨.io, "x"⟩ ["d", "n"])) &&
            (withNegs ["n"] (.error (.refused "s" "r" []) : Except Admit.Outcome Unit) matches
              .error (.refused "s" "r" []))),
    ("admit U10 B2 + B8: a preview's lines; a preview never exits 1; the infrastructure " ++
        "precedence holds",
      fun _ =>
      render "dg" "v1"
            [(.preview "p@1" 2 [("M.c", "has no proof")], ["w"]), (.previewEmpty "q@1", []),
              (.preview "r@1" 1 [], [])] ==
          (["PREVIEW p@1: 1 of 2 claims unproven", "  detail: M.c: has no proof",
              "PREVIEW q@1: no operations", "PREVIEW r@1: every claim proven"],
            ["w", scopeLine "dg" "v1"], 0) &&
        (render "dg" "v1" [(.preview "p@1" 1 [], []), (.refused "b@1" "r" [], [])]).2.2 == 1 &&
        (render "dg" "v1" [(.preview "p@1" 1 [], []), (.infra "c@1" ⟨.io, "x"⟩ [], [])]).2.2 == 2),
    ("admit B5: the declaration countdown = every type + the definitions' values (a theorem's " ++
        "or an opaque's body is never walked)",
      fun _ =>
      let decl (k : Registry.DeclKind) (v : Expr) (ty : Expr := .sort .zero) : Registry.Decl :=
        { name := `Fvdep.t
          module := `Fvdep.M
          kind := k
          value := some v
          type := ty
          levelParams := []
          safety := .safe
          implementedBy := false
          isExtern := false
          isNoncomputable := false }
      let facts (d : Registry.Decl) : Facts :=
        { decls := [d]
          modules := []
          entryFiles := []
          abiType := []
          specDefeq := [] }
      let body : Expr := .app (.const `f []) (.const `g [])
      largeDecl 1 (facts (decl .thm body)) == none &&
        largeDecl 1 (facts (decl .opaque body)) == none &&
        largeDecl 1 (facts (decl .defn body)) == some `Fvdep.t &&
        largeDecl 1 (facts (decl .thm (.sort .zero) body)) == some `Fvdep.t),
    ("admit B7: the synthetic key's honest observations attribute + pass (E6's order)", fun _ =>
      match FvdepCore.Ids.Commit.parse (String.ofList (List.replicate 40 'a')) with
      | none => false
      | some lib =>
        let kb : KeyBase :=
          { specClosure := "s"
            implSources := "i"
            proofSources := "p"
            library := lib
            profile := verification.evidence }
        let e := ent "base64.encode" [`S.p]
        match keyOf sha kb e `T.p (templateOf e.spec `T.p (.prop `S.p)) with
        | none => false
        | some key =>
          let pre : Pre :=
            ⟨[.statement "d1" "d2" true, .graph "d1" "d2" true, .axioms "d2" []], [], true, 0⟩
          let ks : List (Kernel × KResult) :=
            [(.lean, .status .accept), (.conLeche, .status .accept), (.nanoda, .status .accept)]
          statementObs "d1" "d2" pre ks == passing "d1" "d2" [] &&
            result key ((statementObs "d1" "d2" pre ks).map (⟨key, ·⟩)) == .verdict .proven [] &&
            judged "s" "d1" "d2" [(some key, pre)] ks [] == .admitted "s" &&
            judged "s" "d1" "d2" [(some key, pre)]
                [(.lean, .status .reject), (.conLeche, .status .accept), (.nanoda, .status .accept)]
                ["lean: no"] ==
              .refused "s" "kernel lean rejected the proof" ["lean: no"] &&
            judged "s" "d1" "d2" [(none, pre)] ks [] ==
              .infra "s" ⟨.internal, "a statement's challenge key is outside its grammar"⟩ []),
    ("admit B8: the results' lines + exit precedence (2 > 1 > 0) + the scope line", fun _ =>
      render "dg" "v1" [(.admitted "a@1", []), (.admitted "b@1", ["w"])] ==
          (["ADMITTED a@1", "ADMITTED b@1"], ["w", scopeLine "dg" "v1"], 0) &&
        render "dg" "v1" [(.admitted "a@1", []), (.refused "b@1" "r" ["d"], [])] ==
          (["ADMITTED a@1", "REFUSED b@1: r", "  detail: d"], [scopeLine "dg" "v1"], 1) &&
        render "dg" "v1" [(.refused "b@1" "r" [], []), (.infra "c@1" ⟨.io, "x"⟩ ["n"], [])] ==
          (["REFUSED b@1: r", "infra io: c@1: x", "  detail: n"],
            [scopeLine "dg" "v1", "infra io: c@1: x"], 2))]

end AdmitT
