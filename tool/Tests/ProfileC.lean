import FvdepIO.Profile

namespace ProfileC

open FvdepCore.Profile

def ks (s : String) : List String := s.splitOn "."

def A (s : String) (l c : Nat) : Tree := .atom s (some ⟨l, c⟩)

def I (s : String) (l c : Nat) : Tree := .ident (s.splitOn ".") (some ⟨l, c⟩)

def N (s : String) (kids : List Tree) : Tree := .node (ks s) kids

def nul (kids : List Tree) : Tree := .node ["null"] kids

def con : Subject := ⟨.consumer, "Impl"⟩

def lib : Subject := ⟨.library, "Fvdep"⟩

/-- `def a := <v>` at line 1 (v at column 9). -/
def defA (v : Tree) : Tree :=
  N "Lean.Parser.Command.declaration"
    [N "Lean.Parser.Command.declModifiers" [nul [], nul [], nul [], nul [], nul [], nul [], nul []],
      N "Lean.Parser.Command.definition"
        [A "def" 1 0, N "Lean.Parser.Command.declId" [I "a" 1 4, nul []],
          N "Lean.Parser.Command.optDeclSig" [nul [], nul []],
          N "Lean.Parser.Command.declValSimple"
            [A ":=" 1 6, v, N "Lean.Parser.Termination.suffix" [nul [], nul []], nul []],
          nul []]]

def num (n : String) (l c : Nat) : Tree := N "num" [A n l c]

/-- A stage's event as its finding (`over` = none). -/
def found? : Option Event → Option Finding
  | some (.finding f) => some f
  | _ => none

def run1 (s : Subject) (t : Tree) : Option Finding := found? (body s [.tree t ⟨1, 0⟩])

def is (f : Option Finding) (l c : Nat) (rule : String) (d : List String) : Bool :=
  f == some ⟨⟨l, c⟩, rule, d⟩

def nsCmd (n : String) (l : Nat) : Tree :=
  N "Lean.Parser.Command.namespace" [A "namespace" l 0, I n l 10]

def endCmd (n : Option String) (l : Nat) : Tree :=
  N "Lean.Parser.Command.end"
    [A "end" l 0,
      nul
        (match n with
        | some x => [I x l 4, nul []]
        | none => [])]

def sectCmd (n : Option String) (l : Nat) : Tree :=
  N "Lean.Parser.Command.section"
    [N "Lean.Parser.Command.sectionHeader" [nul [], nul [], nul [], nul []], A "section" l 0,
      nul
        (match n with
        | some x => [I x l 8]
        | none => [])]

/-- A clean empty header (no `module`, `prelude` or import). -/
def hdr0 : Item := .tree (N "Lean.Parser.Module.header" [nul [], nul [], nul []]) ⟨1, 0⟩

def obsOf (m : String) (head : Option Item) (ev : Option Event) (ended : Bool) : Observed :=
  ⟨m, head, ⟨[], ev⟩, ended⟩

def reqAB : Request := requestOf .consumer [] {} [("B", ""), ("A", "")] ""

/-- P5c's result as text (`Except` has no `BEq`). -/
def dispText : Except (FvdepCore.Evidence.Infra × String) ByteArray → String
  | .error (c, d) => s!"{repr c} {d}"
  | .ok b => s!"ok {b.size}"

def outOf (c : FvdepCore.Phase.Child) (files : List (String × ByteArray)) (work : Bool := false) :
    FvdepCore.Step.Output := ⟨⟨c, work, false, 0⟩, files⟩

def cases : List (String × (Unit → Bool)) :=
  [("profile batch: `conclude` — the request's modules in order, every head observed, every body \
      ended clean; the first event in C1's order",
      fun _ =>
      let f : Finding := ⟨⟨2, 0⟩, "kind", ["k"]⟩
      let clean := [obsOf "A" (some hdr0) none true, obsOf "B" (some hdr0) none true]
      (conclude reqAB clean).map (·.1) == some .accepted &&
        (conclude reqAB clean).map (·.2) == some [["Init"], ["Init"]] &&
        conclude reqAB [obsOf "A" (some hdr0) none true, obsOf "B" (some hdr0) none false] ==
          none &&
        conclude reqAB [obsOf "A" (some hdr0) none true] == none &&
        conclude reqAB [obsOf "A" (some hdr0) none true, obsOf "B" none none true] == none &&
        conclude reqAB [obsOf "B" (some hdr0) none true, obsOf "A" (some hdr0) none true] == none &&
        (conclude reqAB
                [obsOf "A" (some hdr0) (some (.finding f)) false,
                  obsOf "B" (some hdr0) (some .over) false]).map
            (·.1) ==
          some (.refused ⟨"A", 2, 0, "kind", ["k"]⟩) &&
        conclude reqAB [obsOf "A" (some (.stop .over)) none false, obsOf "B" none none false] ==
          some (.over, [[], []]) &&
        (conclude reqAB
                [obsOf "A" (some hdr0) (some (.finding f)) false,
                  obsOf "B" (some (.stop (.finding f))) none false]).map
            (·.1) ==
          some (.refused ⟨"B", 2, 0, "kind", ["k"]⟩)),
    ("profile step: P5c's order + texts, exactly `results.json` = the record's bytes", fun _ =>
      let rec_ := "{}".toUTF8
      let d := fun r => dispText (disposition 120 64 r)
      d (.setup "e") == "FvdepCore.Evidence.Infra.sandboxSetup profile, e" &&
        d .timedOut ==
          "FvdepCore.Evidence.Infra.io profile, the parse step timed out after 120 s" &&
        d .overflow ==
          "FvdepCore.Evidence.Infra.io profile, the parse step's frame passed frameBytes 64" &&
        d .invalid == "FvdepCore.Evidence.Infra.io profile, the parse step's frame is invalid" &&
        d (.framed 0 (outOf (.signaled 9) [])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step's frame is invalid" &&
        d (.framed 137 (outOf (.signaled 9) [("results.json", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step died by signal 9" &&
        d (.framed 3 (outOf (.exited 3) [("results.json", rec_)] true)) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step exceeded a size cap" &&
        d (.framed 3 (outOf (.exited 3) [("results.json", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step exited with code 3" &&
        d (.framed 0 (outOf (.exited 0) [("z", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step wrote no result record" &&
        d (.framed 0 (outOf (.exited 0) [("results.json", rec_), ("z", rec_), ("b/a", rec_)])) ==
          "FvdepCore.Evidence.Infra.io profile, the parse step wrote b/a beside the result " ++
            "record" &&
        d (.framed 0 (outOf (.exited 0) [("results.json", rec_)])) == "ok 2"),
    ("profile walk: every `choice` arm is walked in order (a refused kind in the second arm)",
      fun _ =>
      is (run1 con (defA (N "choice" [num "1" 1 9, N "Lean.Parser.Term.sorry" [A "sorry" 1 9]]))) 1
          9 "kind" ["Lean.Parser.Term.sorry"] &&
        run1 con (defA (N "choice" [num "1" 1 9, num "1" 1 9])) == none),
    ("profile walk: doc + literal shapes (opener, payload, exact children)", fun _ =>
      let doc := fun (kids : List Tree) => run1 con (N "Lean.Parser.Command.moduleDoc" kids)
      let body := fun (kids : List Tree) => N "Lean.Parser.Command.commentBody" kids
      let text := body [A "any text" 1 4, A "-/" 1 13]
      doc [A "/-!" 1 0, text] == none &&
        is (doc [A "/--" 1 0, text]) 1 0 "shape" ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0]) 1 0 "shape" ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0, A "any text -/" 1 4]) 1 0 "shape" ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0, N "Lean.Parser.Command.versoCommentBody" [A "-/" 1 4]]) 1 0 "shape"
          ["Lean.Parser.Command.moduleDoc"] &&
        is (doc [A "/-!" 1 0, body [A "any text -/" 1 4]]) 1 4 "shape"
          ["Lean.Parser.Command.commentBody"] &&
        is (doc [A "/-!" 1 0, body [A "any text" 1 4, A "x" 1 13]]) 1 4 "shape"
          ["Lean.Parser.Command.commentBody"] &&
        is (run1 con (defA (N "num" []))) 1 6 "shape" ["num"] &&
        is (run1 con (defA (N "num" [A "1" 1 9, A "2" 1 10]))) 1 9 "shape" ["num"] &&
        is (run1 con (defA (N "Lean.Parser.Term.quotedName" []))) 1 6 "shape"
          ["Lean.Parser.Term.quotedName"] &&
        run1 con (defA (N "Lean.Parser.Term.quotedName" [N "name" [A "`x" 1 9]])) == none &&
        run1 con
            (defA (N "Lean.Parser.Term.doubleQuotedName" [A "`" 1 9, A "`" 1 10, I "Nat" 1 11])) ==
          none &&
        is (run1 con (defA (N "Lean.Parser.Term.doubleQuotedName" [A "`" 1 9, I "Nat" 1 10]))) 1 9
          "shape" ["Lean.Parser.Term.doubleQuotedName"]),
    ("profile walk: an atom inside `null` + `group` belongs to the nearest other ancestor", fun _ =>
      is (run1 con (defA (N "Lean.Parser.Term.paren" [nul [N "group" [A "deriving" 1 9]]]))) 1 9
        "atom" ["Lean.Parser.Term.paren", "deriving"]),
    ("profile walk: a leafless occurrence takes the nearest enclosing location, else the start",
      fun _ =>
      is (run1 con (defA (N "Lean.Parser.Term.unknown" []))) 1 6 "kind"
          ["Lean.Parser.Term.unknown"] &&
        is (found? (body con [.tree (N "Lean.Parser.Command.eval" []) ⟨7, 2⟩])) 7 2 "kind"
          ["Lean.Parser.Command.eval"]),
    ("profile walk: the scope stack across commands (namespace, section, end, never below empty)",
      fun _ =>
      body con [.tree (nsCmd "A" 1) ⟨1, 0⟩, .tree (nsCmd "List" 2) ⟨2, 0⟩] == none &&
        is (found? (body con [.tree (nsCmd "String" 1) ⟨1, 0⟩, .tree (nsCmd "Internal" 2) ⟨2, 0⟩]))
          2 0 "scope" ["namespace", "String.Internal"] &&
        body con
            [.tree (nsCmd "String" 1) ⟨1, 0⟩, .tree (endCmd (some "String") 2) ⟨2, 0⟩,
              .tree (nsCmd "Internal" 3) ⟨3, 0⟩] ==
          none &&
        (body con
            [.tree (nsCmd "String" 1) ⟨1, 0⟩, .tree (sectCmd none 2) ⟨2, 0⟩,
              .tree (nsCmd "Internal" 3) ⟨3, 0⟩]).isSome &&
        body con
            [.tree (endCmd none 1) ⟨1, 0⟩, .tree (endCmd (some "A.B") 2) ⟨2, 0⟩,
              .tree (nsCmd "Internal" 3) ⟨3, 0⟩] ==
          none),
    ("profile walk: `next` — `namespace A.B` pushes 2, `section A.B` 2 unnamed, `end A.B` pops 2",
      fun _ =>
      next [] (nsCmd "A.B" 1) == [["A"], ["B"]] &&
        next [["X"]] (sectCmd (some "A.B") 1) == [["X"], [], []] &&
        next [["X"], ["A"], ["B"]] (endCmd (some "A.B") 1) == [["X"]] &&
        next [] (endCmd none 1) == [] &&
        (next [["X"]] (nsCmd "A.B" 1)).flatten == ["X", "A", "B"]),
    ("profile walk: items in order — the first finding wins, a stop ends the body", fun _ =>
      let f : Finding := ⟨⟨3, 1⟩, "parse", ["x"]⟩
      body con [.stop (.finding f), .tree (N "Lean.Parser.Command.eval" []) ⟨1, 0⟩] ==
          some (.finding f) &&
        body con [.tree (defA (num "1" 1 9)) ⟨1, 0⟩, .stop .over] == some .over &&
        is
          (found?
            (body con
              [.tree (N "Lean.Parser.Command.eval" [A "#eval" 1 0]) ⟨1, 0⟩, .stop (.finding f)]))
          1 0 "kind" ["Lean.Parser.Command.eval"]),
    ("profile walk: T's detail cap (1,024 bytes kept, 1,025 → 1,021 + ..., a character boundary)",
      fun _ =>
      let a := String.ofList (List.replicate 1024 'a')
      let b := String.ofList (List.replicate 1025 'a')
      let e := String.ofList (List.replicate 1020 'a') ++ "éé"
      let f := String.ofList (List.replicate 1020 'a') ++ "éé" ++ "a"
      let g := String.ofList (List.replicate 1020 'a') ++ "é" ++ "aaaa"
      cutDetail a == a && cutDetail b == String.ofList (List.replicate 1021 'a') ++ "..." &&
        cutDetail e == e &&
        cutDetail f == String.ofList (List.replicate 1020 'a') ++ "..." &&
        cutDetail g == String.ofList (List.replicate 1020 'a') ++ "..." &&
        (cutDetail f).utf8ByteSize ≤ 1024),
    ("profile walk: reserved components (`_`-led everywhere, generated at slots, `main`)", fun _ =>
      generated "rec" && generated "eq_1" && generated "match_12" && generated "proof_3" &&
        !generated "eq_" &&
        !generated "eq_a" &&
        !generated "foo" &&
        reservedComponent false ["Foo", "_x", "rec"] == some "_x" &&
        reservedComponent true ["Foo", "rec", "_x"] == some "rec" &&
        reservedComponent false ["Foo", "rec"] == none &&
        identFinding [] .declName ["main"] ⟨1, 4⟩ == some ⟨⟨1, 4⟩, "reserved", ["main"]⟩ &&
        identFinding ["Foo"] .declName ["main"] ⟨1, 4⟩ == none &&
        identFinding [] .use ["Nat", "rec"] ⟨1, 4⟩ == none),
    ("profile walk: deriving names, open scope suffixes, namespace prefixes", fun _ =>
      identFinding [] .derivName ["Repr"] ⟨1, 0⟩ == none &&
        identFinding [] .derivName ["Lean", "Repr"] ⟨1, 0⟩ ==
          some ⟨⟨1, 0⟩, "name", ["deriving", "Lean.Repr"]⟩ &&
        identFinding [] .openName ["Do"] ⟨1, 5⟩ == some ⟨⟨1, 5⟩, "scope", ["open", "Do"]⟩ &&
        identFinding [] .openName ["Nat"] ⟨1, 5⟩ == none &&
        identFinding [] .openName ["_root_", "Nat"] ⟨1, 5⟩ ==
          some ⟨⟨1, 5⟩, "scope", ["open", "_root_.Nat"]⟩ &&
        namespaceScope [] ["Lean", "Order"] == some ["Lean"] &&
        namespaceScope ["A"] ["List"] == none &&
        namespaceScope ["String"] ["Internal"] == some ["String", "Internal"] &&
        namespaceScope [] ["_root_", "X"] == some ["_root_", "X"]),
    ("profile walk: ownership by role (consumer roots, library root, an anonymous root instance)",
      fun _ =>
      -- Lean 4.35's `instance` layout (`fvdep-dev profile tree`): attrKind, `instance`, priority,
      -- the optional name, the signature, the value (the exact shape `.instanceCmd`).
      let inst := fun (kids3 : List Tree) =>
        N "Lean.Parser.Command.declaration"
          [N "Lean.Parser.Command.declModifiers"
              [nul [], nul [], nul [], nul [], nul [], nul [], nul []],
            N "Lean.Parser.Command.instance"
              [N "Lean.Parser.Term.attrKind" [nul []], A "instance" 1 0, nul [], nul kids3,
                N "Lean.Parser.Command.declSig"
                  [nul [], N "Lean.Parser.Term.typeSpec" [A ":" 1 9, I "Inhabited" 1 11]],
                N "Lean.Parser.Command.declValSimple"
                  [A ":=" 1 21, I "x" 1 24, N "Lean.Parser.Termination.suffix" [nul [], nul []],
                    nul []]]]
      ownershipBroken con ["Fvdep", "x"] && ownershipBroken con ["FvdepX"] &&
        ownershipBroken con ["Lake"] &&
        !ownershipBroken con ["Impl", "x"] &&
        ownershipBroken lib ["Foo", "bar"] &&
        !ownershipBroken lib ["Fvdep", "x"] &&
        is (run1 lib (inst [])) 1 0 "ownership" ["instance"] &&
        run1 con (inst []) == none &&
        body lib [.tree (nsCmd "Fvdep" 1) ⟨1, 0⟩, .tree (inst []) ⟨2, 0⟩] == none),
    ("profile header: the module's name first, then `module`, `prelude`, each import's modifier " ++
        "+ name",
      fun _ =>
      let hdr := fun (m p : Bool) (imps : List Tree) =>
        N "Lean.Parser.Module.header"
          [nul (if m then [N "Lean.Parser.Module.moduleTk" [A "module" 1 0]] else []),
            nul (if p then [N "Lean.Parser.Module.prelude" [A "prelude" 1 0]] else []), nul imps]
      let md := fun (k : String) (mods : List String) (l : Nat) =>
        nul (if mods.contains k then [N ("Lean.Parser.Module." ++ k) [A k l 0]] else [])
      let imp := fun (mods : List String) (name : String) (l : Nat) =>
        N "Lean.Parser.Module.import"
          [md "public" mods l, md "meta" mods l, A "import" l 0, md "all" mods l, I name l 7,
            nul []]
      is (header .consumer [] [] "Fvdep.X" (hdr false true [])) 1 0 "header" ["name", "Fvdep.X"] &&
        is (header .consumer [] [] "Impl" (hdr true true [])) 1 0 "header" ["module"] &&
        is (header .consumer [] [] "Impl" (hdr false false [imp ["all"] "Std" 1])) 1 0 "header"
          ["modifier", "all"] &&
        is (header .consumer [] [] "Impl" (hdr false false [imp [] "Std" 1, imp [] "Lean" 2])) 2 0
          "header" ["import", "Lean"] &&
        is (header .consumer [] ["Impl", "Impl._y"] "Impl" (hdr false false [imp [] "Impl._y" 1])) 1
          7 "reserved" ["_y"] &&
        header .consumer [] [] "Impl" (hdr false false [imp [] "Init" 1, imp [] "Std.Time" 2]) ==
          none &&
        -- Fail closed: a layout outside Lean 4.35's = `shape` (a bare modifier atom, no tail, a
        -- non-empty tail, a header missing a slot).
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [A "public" 1 0], nul [], A "import" 1 7, nul [], I "Std" 1 14, nul []]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 1 0, nul [], I "Std" 1 7]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 1 0, nul [], I "Std" 1 7, nul [A "." 1 10]]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        is (header .consumer [] [] "Impl" (N "Lean.Parser.Module.header" [nul [], nul []])) 1 0
          "shape" ["Lean.Parser.Module.header"] &&
        -- A header keyword slot holds its own keyword node (reviewer-21 R15, round 2): a foreign
        -- payload in the `module` or `prelude` slot = `shape`.
        is
          (header .consumer [] [] "Impl"
            (N "Lean.Parser.Module.header" [nul [A "label" 1 0], nul [], nul []]))
          1 0 "shape" ["Lean.Parser.Module.header"] &&
        is
          (header .consumer [] [] "Impl"
            (N "Lean.Parser.Module.header" [nul [], nul [N "x" [A "prelude" 1 0]], nul []]))
          1 0 "shape" ["Lean.Parser.Module.header"] &&
        -- A modifier slot holds its own modifier kind + keyword (reviewer-21 R15).
        is
          (header .consumer [] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [N "x" [A "public" 1 0]], nul [], A "import" 1 7, nul [], I "Std" 1 14,
                    nul []]]))
          1 0 "shape" ["Lean.Parser.Module.import"] &&
        -- I1 by name components + another batch module alone (reviewer-21 R9): a one-component
        -- `«Fvdep.X»` names no library module; `Impl` importing itself is refused.
        is
          (header .consumer ["Fvdep.X"] [] "Impl"
            (hdr false false
              [N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 1 0, nul [], .ident ["Fvdep.X"] (some ⟨1, 7⟩),
                    nul []]]))
          1 0 "header" ["import", "Fvdep.X"] &&
        is (header .consumer [] ["Impl"] "Impl" (hdr false false [imp [] "Impl" 1])) 1 0 "header"
          ["import", "Impl"] &&
        -- A leafless import = its nearest positioned ancestor's location (C1; reviewer-21 R9).
        is
          (header .consumer [] [] "Impl"
            (hdr false false [imp [] "Std" 7, N "Lean.Parser.Module.import" []]))
          7 0 "shape" ["Lean.Parser.Module.import"] &&
        importsOf (hdr false false [imp [] "Init" 1, imp [] "Std.Time" 2]) ==
          ["Init", "Std.Time"] &&
        -- A library header's rows fail closed: a header or an import outside the layout = `none`.
        importsExact (hdr false false [imp [] "Init" 1, imp [] "Std.Time" 2]) ==
          some ["Init", "Std.Time"] &&
        importsExact (N "Lean.Parser.Module.header" [nul [], nul []]) == none &&
        importsExact
            (hdr false false
              [imp [] "Init" 1,
                N "Lean.Parser.Module.import"
                  [nul [], nul [], A "import" 2 0, nul [], I "Std" 2 7]]) ==
          none),
    ("profile walk: fail closed — `namespace`, `section` + `end` layouts, anchor slots", fun _ =>
      is (run1 con (N "Lean.Parser.Command.namespace" [A "namespace" 1 0])) 1 0 "shape"
          ["Lean.Parser.Command.namespace"] &&
        is (run1 con (N "Lean.Parser.Command.end" [A "end" 1 0, nul [I "A" 1 4]])) 1 0 "shape"
          ["Lean.Parser.Command.end"] &&
        is
          (run1 con
            (N "Lean.Parser.Command.section"
              [N "Lean.Parser.Command.sectionHeader" [nul [], nul [], nul [], nul []],
                A "section" 1 0, nul [I "A" 1 8, I "B" 1 10]]))
          1 0 "shape" ["Lean.Parser.Command.section"] &&
        is
          (run1 con
            (N "Lean.Parser.Command.definition"
              [A "def" 1 0, N "Lean.Parser.Command.declId" [A "x" 1 4, nul []],
                N "Lean.Parser.Command.optDeclSig" [nul [], nul []],
                N "Lean.Parser.Command.declValSimple"
                  [A ":=" 1 6, num "1" 1 9, N "Lean.Parser.Termination.suffix" [nul [], nul []],
                    nul []],
                nul []]))
          1 4 "shape" ["Lean.Parser.Command.declId"] &&
        -- An `extends` parent's layout is exact (K0'): a missing or foreign `toFoo :` container
        -- = `shape`, the empty `null` + a named slot pass.
        is (run1 con (N "Lean.Parser.Command.structParent" [])) 1 0 "shape"
          ["Lean.Parser.Command.structParent"] &&
        -- An anonymous instance's name slot is exact (reviewer-21 R3): a missing one = `shape`.
        is (run1 lib (N "Lean.Parser.Command.instance" [])) 1 0 "shape"
          ["Lean.Parser.Command.instance"] &&
        -- An anchor kind on another anchor's path = `shape` (reviewer-21 R5).
        is
          (run1 con
            (N "Lean.Parser.Command.structExplicitBinder"
              [nul [], nul [],
                N "Lean.Parser.Command.structSimpleBinder" [I "rec" 1 0, I "field" 1 4]]))
          1 0 "shape" ["Lean.Parser.Command.structExplicitBinder"] &&
        is (run1 con (N "Lean.Parser.Command.structParent" [N "x" [], I "Base" 1 0])) 1 0 "shape"
          ["Lean.Parser.Command.structParent"] &&
        run1 con (N "Lean.Parser.Command.structParent" [nul [], I "Base" 1 0]) == none &&
        run1 con
            (N "Lean.Parser.Command.structParent"
              [nul [I "toBase" 1 0, A ":" 1 7], I "Base" 1 9]) ==
          none &&
        anchorOk (ks "Lean.Parser.Command.structParent") [nul [], N "x" []] &&
        !anchorOk (ks "Lean.Parser.Command.structParent") [nul [A "toP" 1 0], N "x" []] &&
        anchorOk (ks "Lean.Parser.Command.structParent") [nul [I "toP" 1 0, A ":" 1 4], N "x" []] &&
        !anchorOk (ks "Lean.Parser.Command.openSimple") [nul []] &&
        !anchorOk (ks "Lean.Parser.Command.openSimple") [nul [I "A" 1 5, A "x" 1 7]] &&
        anchorOk (ks "Lean.Parser.Command.openSimple") [nul [I "A" 1 5, I "B" 1 7]] &&
        -- A `where` helper's name is required (Lean 4.35 elaborates each helper as a named
        -- `let rec`; witness corpus): an empty name slot = `shape`, a named helper passes.
        !anchorOk (ks "Lean.Parser.Term.letRecDecl") [nul [], nul [], N "x" [N "y" [N "z" []]]] &&
        anchorOk (ks "Lean.Parser.Term.letRecDecl")
          [nul [], nul [], N "x" [N "y" [N "z" [I "tweak" 3 2]]]]),
    ("profile header: I1's import sets + I2's names, per role", fun _ =>
      importOk .consumer [] [] "Impl" ["Init"] &&
        !importOk .consumer [] [] "Impl" ["Init", "Core"] &&
        importOk .consumer [] [] "Impl" ["Std"] &&
        importOk .consumer [] [] "Impl" ["Std", "Time"] &&
        !importOk .consumer [] [] "Impl" ["Lean"] &&
        importOk .consumer ["Fvdep.X"] [] "Impl" ["Fvdep", "X"] &&
        !importOk .consumer ["FvdepPreview"] [] "Impl" ["FvdepPreview"] &&
        !importOk .consumer [] [] "Impl" ["Fvdep", "X"] &&
        importOk .consumer [] ["Impl.B"] "Impl" ["Impl", "B"] &&
        importOk .library [] ["Fvdep.Y"] "Fvdep.X" ["Fvdep", "Y"] &&
        !importOk .library [] [] "Fvdep.X" ["Fvdep", "Y"] &&
        !importOk .library [] ["FvdepPreview.Y"] "Fvdep.X" ["FvdepPreview", "Y"] &&
        importOk .library [] ["FvdepPreview.Y"] "FvdepPreview.X" ["FvdepPreview", "Y"] &&
        -- Component identity, never the printed name; another batch module, never itself
        -- (reviewer-21 R9).
        !importOk .consumer ["Fvdep.X"] [] "Impl" ["Fvdep.X"] &&
        !importOk .consumer [] ["Impl", "Impl.B"] "Impl" ["Impl"] &&
        !importOk .library [] ["Fvdep.X"] "Fvdep.X" ["Fvdep", "X"] &&
        nameOk .consumer "Impl" &&
        !nameOk .consumer "Std.X" &&
        !nameOk .consumer "FvdepX" &&
        !nameOk .consumer "Impl._x" &&
        nameOk .library "Fvdep.X" &&
        nameOk .library "FvdepPreview" &&
        !nameOk .library "Other.X"),
    ("profile grammar: Init first, toolchain roots in depth-first order, each once", fun _ =>
      let g := fun (pairs : List (String × List String)) (m : String) =>
        grammar (fun x => (pairs.lookup x).getD []) 64 m
      g [("M", ["L", "Std.Time"]), ("L", ["Std.Data.HashMap"])] "M" ==
          ["Init", "Std.Data.HashMap", "Std.Time"] &&
        g [("M", ["Std.Time", "L"]), ("L", ["Std.Data.HashMap"])] "M" ==
          ["Init", "Std.Time", "Std.Data.HashMap"] &&
        g [("M", ["Init", "Std", "Std"])] "M" == ["Init", "Std"] &&
        g [("M", ["A"]), ("A", ["M", "Std"])] "M" == ["Init", "Std"] &&
        g [] "M" == ["Init"])]

/-- `fvdep-dev profile walk` over the modules `files` (module = the file's stem): its last output
line, else `<rc n>`. -/
def walkFiles (files : List (String × String)) (extra : List String := []) : IO String := do
  let d ← IO.FS.createTempDir
  try
    for (m, text) in files do
      IO.FS.writeFile (d / (m ++ ".lean")) text
    let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
    let o ←
      IO.Process.output
          { cmd := dev.toString,
            args :=
              #["profile", "walk"] ++ extra.toArray ++
                (files.map fun x => (d / (x.1 ++ ".lean")).toString).toArray }
    return ((o.stdout.splitOn "\n").filter (!·.isEmpty)).getLast?.getD s!"<rc {o.exitCode}>"
  finally
    IO.FS.removeDirAll d

/-- `walkFiles` over one module `Impl` holding `text`. -/
def walkLine (text : String) (extra : List String := []) : IO String :=
  walkFiles [("Impl", text)] extra

/-- R's expected findings on Lean's own trees (contract U6 R; tester-8's suite = the blind
grader). -/
def rCases : List (String × String) :=
  [("def a := 1\n#eval a\n", "refused Impl 2:0 kind Lean.Parser.Command.eval"),
    ("@[inline] def f := 1\n", "refused Impl 1:0 kind Lean.Parser.Term.attributes"),
    ("instance (priority := low) : Inhabited Nat := ⟨0⟩\n",
      "refused Impl 1:9 kind Lean.Parser.Command.namedPrio"),
    ("def T := Nat\nderiving Repr\n",
      "refused Impl 2:0 atom Lean.Parser.Command.definition deriving"),
    ("def x := let +nondep n := 1; n\n", "refused Impl 1:13 kind Lean.Parser.Term.letPosOpt"),
    ("def f (n : Nat) : Nat := f n\ndecreasing_by decide +native\n",
      "refused Impl 2:21 kind Lean.Parser.Tactic.configItem"),
    ("noncomputable section\nend\n",
      "refused Impl 1:0 atom Lean.Parser.Command.sectionHeader noncomputable"),
    ("structure S where\n  a : Nat\n  deriving @[expose] Repr\n",
      "refused Impl 3:11 atom Lean.Parser.Command.derivingClass @["),
    ("structure S where\n  a : Nat\n  deriving Repr, ToJson\n",
      "refused Impl 3:17 name deriving ToJson"),
    ("structure S where\n  a : Nat\n  deriving Repr (x := 1)\n",
      "refused Impl 3:11 shape Lean.Parser.Command.derivingClass"),
    ("namespace String\nnamespace Internal\nend Internal\nend String\n",
      "refused Impl 2:0 scope namespace String.Internal"),
    ("open Nat Array List\n", "refused Impl 1:9 scope open Array"),
    ("public import Std\n", "refused Impl 1:0 parse cannot use `public import` without `module`"),
    ("import Lean.Elab.Command\n", "refused Impl 1:0 header import Lean.Elab.Command"),
    ("def Std.foo := 1\n", "refused Impl 1:4 ownership Std.foo"),
    ("def f (_x : Nat) := 1\n", "refused Impl 1:7 reserved _x"),
    ("inductive T where\n  | rec\n", "refused Impl 2:4 reserved rec"),
    ("structure Parent where\n  a : Nat\nstructure Child extends rec : Parent\n",
      "refused Impl 3:24 reserved rec"),
    ("def main := 1\n", "refused Impl 1:4 reserved main"),
    ("def a := (1\n", "refused Impl 2:0 parse unexpected end of input; expected ')', ',' or ':'"),
    ("def a := 1\n#exit\ndef b := 2\n", "refused Impl 2:0 kind Lean.Parser.Command.exit"),
    ("def «é» := sorry\n", "refused Impl 1:11 kind Lean.Parser.Term.sorry"),
    ("def a := 1\r\ndef b := sorry\r\n", "refused Impl 2:9 kind Lean.Parser.Term.sorry"),
    ("namespace Foo\ndef main := 1\nend Foo\n", "accepted"),
    ("structure Parent where\n  a : Nat\nstructure Child extends toParent : Parent\n", "accepted"),
    ("def a : IO Nat := do\n  let mut s := 0\n  for x in [1, 2] do\n    s := s + x\n  return s\n",
      "accepted"),
    ("def f (n : Nat) : Nat := if h : n = 0 then 0 else f (n - 1)\ndecreasing_by omega\n",
      "accepted"),
    ("open Array (push)\n", "accepted")]

/-- U6-C's regressions on Lean's own trees: K's own tokens the probe corpus missed (each admitted
form accepted), `end A.B` popping one scope per component. -/
def cCases : List (String × String) :=
  [("def p : Prop := ∃ n : Nat, n = n\n", "accepted"),
    ("def p : Prop := ∃ (n : Nat), n = n\n", "accepted"),
    ("def a : IO Unit := do\n  if h : 1 = 1 then pure () else pure ()\n", "accepted"),
    ("def a : IO Unit := do\n  for h : x in [1, 2] do\n    pure ()\n", "accepted"),
    ("def a : IO Unit := do\n  for x in [1, 2], y in [3, 4] do\n    pure ()\n", "accepted"),
    ("def a (x y : Nat) : IO Unit := do\n  match x, y with\n  | _, _ => pure ()\n", "accepted"),
    ("structure Q where\n  p : Nat × Nat\ndef q (x : Q) : Q := { x with p.1 := 1 }\n", "accepted"),
    ("def f := g where\n  g := 1; h := 2\n", "accepted"),
    ("structure P where\n  a : Nat\n  b : Nat\ndef p : P where\n  a := 1; b := 2\n", "accepted"),
    ("def f.{u, v} (α : Sort u) (β : Sort v) := 1\n", "accepted"),
    ("structure P where\n  a : Nat\n  b : Nat\ndef p : P := { a := 1, b := 2 : P }\n", "accepted"),
    ("structure P where\n  a : Nat\ndef p (x y : P) : P := { x, y with a := 1 }\n", "accepted"),
    ("def f : Nat → Nat := (. + 1)\n", "accepted"), ("structure S :=\n  a : Nat\n", "accepted"),
    ("inductive T :=\n  | a\n", "accepted"),
    ("namespace Trial.Nested\nend Trial.Nested\nnamespace List\n",
      "refused Impl 3:0 scope namespace List"),
    ("namespace A.B\nend A.B\ndef Fvdep.foo := 1\n", "refused Impl 3:4 ownership Fvdep.foo")]

def ioCases : List (String × IO Bool) :=
  [(s!"profile walk: {rCases.length} of R's expected findings + twins on Lean's own trees",
      rCases.allM fun (text, want) => return (← walkLine text) == want),
    (s!"profile walk: {cCases.length} of U6-C's table + scope regressions", do
      let mut ok := true
      for (text, want) in cCases do
        let got ← walkLine text
        unless got == want do
          IO.eprintln s!"  {String.ofList (text.toList.take 60)}: got {got}, want {want}"
          ok := false
      return ok),
    ("profile walk: a 20,000-term left-nested chain stops at `cap depth 4096` on a 256 KiB stack",
      do
      -- The chain is as deep as its length; the converter's loop bounds the work at the cap. Lean
      -- runs `main` on its own thread (`lean_run_main`, 1 GiB by default): `LEAN_STACK_SIZE_KB`
      -- sizes it, `ulimit -s` binds only the initial thread. A recursive traversal of the chain
      -- crashes at 256 KiB (mutants M24, M25).
      let d ← IO.FS.createTempDir
      try
        IO.FS.writeFile (d / "Impl.lean")
            ("def a : List Nat := " ++ " ++ ".intercalate (List.replicate 20000 "[1]") ++ "\n")
        let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
        let o ←
          IO.Process.output
              { cmd := dev.toString
                args := #["profile", "walk", (d / "Impl.lean").toString]
                env := #[("LEAN_STACK_SIZE_KB", some "256")] }
        return o.stdout == "grammar Impl Init\nrefused Impl 1:20 cap depth 4096\n" &&
            o.exitCode == 1
      finally
        IO.FS.removeDirAll d),
    ("profile walk: a cap at a leafless occurrence = its nearest enclosing occurrence's location",
      do
      -- `def a := 1`: occurrence 29 = `declValSimple`'s empty last child ⇒ `:=` @ 1:6 (not `def`).
      return (← walkLine "def a := 1\n" ["--limit=nodes=28"]) == "refused Impl 1:6 cap nodes 28" &&
          (← walkLine "def a := 1\n" ["--limit=nodes=29"]) == "refused Impl 1:0 cap nodes 29" &&
          (← walkLine "def a := 1\n" ["--limit=nodes=30"]) == "accepted" &&
          (← walkLine "def a := 1\n" ["--limit=batchNodes=29"]) == "over"),
    ("profile walk: the named instance binder + ASCII strict-implicit spellings (reviewer-22 T4)",
      do
      return (← walkLine "def named [h : Inhabited Nat] : Nat := h.default\n") == "accepted" &&
          (← walkLine "def strict {{α : Type}} (x : α) : α := x\n") == "accepted"),
    ("profile walk: bytes that are not UTF-8 refuse at the module's header", do
      let d ← IO.FS.createTempDir
      try
        IO.FS.writeBinFile (d / "Impl.lean") ⟨#[100, 101, 102, 32, 255, 10]⟩
        let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
        let o ←
          IO.Process.output
              { cmd := dev.toString, args := #["profile", "walk", (d / "Impl.lean").toString] }
        return o.stdout == "refused Impl 1:0 parse the source is not UTF-8\n" && o.exitCode == 1
      finally
        IO.FS.removeDirAll d),
    ("profile walk: a toolchain import the toolchain lacks = I1's refusal at it, no load", do
      -- Before any grammar loads (P5): a failed `importModules` would end the child as
      -- infrastructure, while U5 K2 makes an absent import the consumer's own refusal. Order: a
      -- module's pure header rules over every import, then presence; module by module.
      return (← walkLine "import Std.NoSuch\ndef a := 1\n") ==
            "refused Impl 1:0 header import Std.NoSuch" &&
          (← walkLine "import Std.Time\nimport Std.NoSuch\ndef a := 1\n") ==
            "refused Impl 2:0 header import Std.NoSuch" &&
          (← walkLine "import Std.NoSuch\nimport Lean.Elab.Command\ndef a := 1\n") ==
            "refused Impl 2:0 header import Lean.Elab.Command" &&
          (←
              walkFiles
                  [("A", "import Std.NoSuch\ndef a := 1\n"),
                    ("B", "import Lean.Elab.Command\ndef b := 1\n")]) ==
            "refused A 1:0 header import Std.NoSuch" &&
          (← walkLine "import Std.Data.HashMap\ndef a := 1\n") == "accepted"),
    ("profile step: a source name that is no module writes nothing (`.tmp.x` = `/tmp/x.lean`)", do
      -- Lean's `/` returns an absolute right side whole: an unguarded write of `.tmp.<n>`'s
      -- `modulePath` lands at `/tmp/<n>.lean`, outside the run directory.
      let d ← IO.FS.createTempDir
      let stray : System.FilePath := "/tmp/fvdepRunStepProbe.lean"
      try
        let r ←
          tryCatch
              (FvdepIO.Profile.runStep "/nonexistent/bwrap" (d / "sys") (d / "run") "{}".toUTF8
                [(".tmp.fvdepRunStepProbe", "x".toUTF8)] {})
              fun _ => pure (.setup "threw")
        let named :=
          match r with
          | .setup why => why == "the batch names .tmp.fvdepRunStepProbe, not a module name"
          | _ => false
        return named && !(← stray.pathExists)
      finally
        try
          IO.FS.removeFile stray
        catch _ =>
          pure ()
        IO.FS.removeDirAll d),
    ("profile walk: a `--limit` value that is no whole number = a usage error", do
      return (← walkLine "def a := 1\n" ["--limit=nodes=x"]) == "<rc 2>"),
    ("profile walk: the library role refuses a declaration outside the module's root", do
      let d ← IO.FS.createTempDir
      try
        IO.FS.writeFile (d / "Fvdep.X.lean") "def Foo.bar := 1\n"
        let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
        let o ←
          IO.Process.output
              { cmd := dev.toString,
                args := #["profile", "walk", "--library", (d / "Fvdep.X.lean").toString] }
        return o.stdout == "grammar Fvdep.X Init\nrefused Fvdep.X 1:4 ownership Foo.bar\n" &&
            o.exitCode == 1
      finally
        IO.FS.removeDirAll d)]

end ProfileC
