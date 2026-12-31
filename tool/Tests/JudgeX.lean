import FvdepIO.Judge
import Tests.ExportR

namespace JudgeX

open FvdepCore.Export FvdepCore.Judge ExportR

/-- The final tables of a hand-made export (`hdr` + `ls`), `none` when refused. -/
def tbl (ls : List String) : Option Tables :=
  match
    readTables Lean.githash Lean.versionString ("\n".intercalate (hdr :: ls) ++ "\n").toUTF8 with
  | .ok t => some t
  | .error _ => none

/-- `every` with line `i` edited (`none` when the edit changes nothing: no vacuous variant). -/
def vary (i : Nat) (old new : String) : Option (List String) :=
  let l := every[i]!
  if l.replace old new == l then none else some (every.set i (l.replace old new))

/-- `eqExpr` on expression `i` of `a` vs expression `j` of `b`, a fresh memo. -/
def cmp (a b : Option (List String)) (i j : Nat) (fuel : Nat := 1000) : Option Cmp := do
  let t1 ← tbl (← a)
  let t2 ← tbl (← b)
  return (eqExpr t1 i t2 j fuel {}).1

/-- `declEq` on constant `k` of `a` vs constant `k'` of `b` (record order), a fresh memo. -/
def cmpDecl (a b : Option (List String)) (k : Nat) (k' : Nat := k) (fuel : Nat := 1000) :
    Option Cmp := do
  let t1 ← tbl (← a)
  let t2 ← tbl (← b)
  let e1 ← (t1.rawDecls.toList.flatMap entries)[k]?
  let e2 ← (t2.rawDecls.toList.flatMap entries)[k']?
  return (declEq t1 e1 t2 e2 fuel {}).1

/-- Name `a` + the chain `e₀ = leaf`, `eₖ₊₁ = eₖ eₖ`: a tree of `2 ^ depth` leaves over
`depth + 1` records. -/
def chain (depth : Nat) (leaf : String := "{\"ie\":0,\"sort\":1}") : List String :=
  ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}", "{\"il\":1,\"succ\":0}", leaf] ++
    (List.range depth).map fun k =>
      "{\"app\":{\"arg\":" ++ toString k ++ ",\"fn\":" ++ toString k ++ "},\"ie\":" ++
        toString (k + 1) ++
        "}"

def cases : List (String × (Unit → Bool)) :=
  [("judge: readTables keeps every record beside its denotation (U7 X6)", fun _ =>
      match tbl every with
      | some t =>
        t.rawNames.size == t.names.size && t.rawLevels.size == t.levels.size &&
          t.rawExprs.size == t.exprs.size &&
          t.rawNames[0]? == some none &&
          t.rawLevels[0]? == some none &&
          t.rawDecls.size == 6 &&
          (t.rawDecls.toList.flatMap entries).length == t.decls.size
      | none => false),
    ("judge: every expression of an export equals itself; a memo hit costs one unit", fun _ =>
      match tbl every with
      | some t =>
        (List.range t.exprs.size).all (fun i => (eqExpr t i t i 1000 {}).1 == .equal) &&
          (eqExpr t 2 t 2 10 {}).2.1 == 9 &&
          let r := eqExpr t 6 t 6 1000 {}
          (eqExpr t 6 t 6 1000 r.2.2).2.1 == 999
      | none => false),
    ("judge: binder names, binder info + nondep are not compared (U4's alpha-equivalence)", fun _ =>
      cmp (some every) (vary 18 "\"binderInfo\":\"implicit\"" "\"binderInfo\":\"default\"") 4 4 ==
          some .equal &&
        cmp (some every) (vary 18 "\"name\":2" "\"name\":1") 4 4 == some .equal &&
        cmp (some every) (vary 20 "\"nondep\":true" "\"nondep\":false") 6 6 == some .equal),
    ("judge: a different constant, level, literal, bound variable, head, level-argument count " ++
        "or projection index differs",
      fun _ =>
      cmp (some every) (vary 15 "\"name\":1" "\"name\":2") 1 1 == some .differ &&
        cmp (some every) (vary 14 "\"sort\":1" "\"sort\":2") 0 0 == some .differ &&
        cmp (some every) (vary 22 "\"42\"" "\"43\"") 8 8 == some .differ &&
        cmp (some every) (vary 23 "\"s\"" "\"t\"") 9 9 == some .differ &&
        cmp (some every) (vary 16 "\"bvar\":0" "\"bvar\":1") 2 2 == some .differ &&
        cmp (some every) (some every) 4 5 == some .differ &&
        cmp (some every) (vary 15 "[2,3]" "[2]") 1 1 == some .differ &&
        cmp (some every) (vary 21 "\"idx\":0" "\"idx\":1") 7 7 == some .differ &&
        cmp (some every) (vary 11 "\"param\":4" "\"param\":1") 10 10 == some .differ &&
        cmp (some every) (vary 11 "\"param\":4" "\"param\":1") 1 1 == some .differ),
    ("judge: each child of an application, binder, let + projection is compared", fun _ =>
      cmp (some every) (vary 16 "\"bvar\":0" "\"bvar\":1") 5 5 == some .differ &&
        cmp (some every) (vary 19 "\"arg\":2" "\"arg\":0") 5 5 == some .differ &&
        cmp (some every) (vary 18 "\"body\":2" "\"body\":0") 5 5 == some .differ &&
        cmp (some every) (vary 18 "\"body\":2" "\"body\":0") 4 4 == some .differ &&
        cmp (some every) (vary 17 "\"type\":0" "\"type\":2") 3 3 == some .differ &&
        cmp (some every) (vary 20 "\"value\":0" "\"value\":2") 6 6 == some .differ &&
        cmp (some every) (vary 21 "\"typeName\":5" "\"typeName\":1") 7 7 == some .differ),
    ("judge: names compare by what they denote, not by index", fun _ =>
      let a :=
        ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
          "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}",
          "{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}"]
      let b :=
        ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"b\"}}",
          "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}",
          "{\"const\":{\"name\":2,\"us\":[]},\"ie\":0}",
          "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}"]
      cmp (some a) (some b) 0 0 == some .equal && cmp (some a) (some b) 0 1 == some .differ),
    ("judge: the budget — a 64-deep shared DAG (2^64 tree leaves) compares within 2 × depth + 4 " ++
        "units, fewer = exhausted, a differing leaf found",
      fun _ =>
      cmp (some (chain 64)) (some (chain 64)) 64 64 (2 * 64 + 4) == some .equal &&
        cmp (some (chain 64)) (some (chain 64)) 64 64 64 == some .exhausted &&
        cmp (some (chain 64)) (some (chain 64 "{\"ie\":0,\"sort\":0}")) 64 64 200 == some .differ),
    ("judge: an unbound index differs, never a pass", fun _ =>
      cmp (some every) (some every) 999 999 == some .differ &&
        cmp (some every) (some every) 0 999 == some .differ),
    ("judge: declEq — every constant equals itself; binder info in a value is not compared",
      fun _ =>
      (List.range 8).all (fun k => cmpDecl (some every) (some every) k == some .equal) &&
        cmpDecl (some every) (vary 18 "\"binderInfo\":\"implicit\"" "\"binderInfo\":\"default\"")
            1 ==
          some .equal),
    ("judge: declEq — a flag, hint, safety, quotient kind, number, list length, " ++
        "level parameter, type or recursor rule differing → differ",
      fun _ =>
      cmpDecl (some every) (vary 25 "\"isUnsafe\":false" "\"isUnsafe\":true") 0 == some .differ &&
        cmpDecl (some every) (vary 25 "\"levelParams\":[4]" "\"levelParams\":[1]") 0 ==
          some .differ &&
        cmpDecl (some every) (vary 26 "{\"regular\":3}" "\"abbrev\"") 1 == some .differ &&
        cmpDecl (some every) (vary 26 "\"partial\"" "\"safe\"") 1 == some .differ &&
        cmpDecl (some every) (vary 27 "\"all\":[10]" "\"all\":[10,1]") 2 == some .differ &&
        cmpDecl (some every) (vary 28 "\"type\":1" "\"type\":0") 3 == some .differ &&
        cmpDecl (some every) (vary 29 "\"lift\"" "\"ind\"") 4 == some .differ &&
        cmpDecl (some every) (vary 30 "\"isRec\":false" "\"isRec\":true") 5 == some .differ &&
        cmpDecl (some every) (vary 30 "\"numFields\":0" "\"numFields\":1") 6 == some .differ &&
        cmpDecl (some every) (vary 30 "\"k\":true" "\"k\":false") 7 == some .differ &&
        cmpDecl (some every) (vary 30 "\"nfields\":0" "\"nfields\":1") 7 == some .differ &&
        cmpDecl (some every) (vary 30 "\"rhs\":2" "\"rhs\":0") 7 == some .differ &&
        cmpDecl (some every) (vary 30 "\"cidx\":0" "\"cidx\":1") 6 == some .differ &&
        cmpDecl (some every) (some every) 0 1 == some .differ &&
        cmpDecl (some every) (vary 25 "\"type\":8" "\"type\":9") 0 == some .differ &&
        cmpDecl (some every) (vary 2 "\"i\":7" "\"i\":8") 2 == some .differ &&
        cmpDecl (some every) (vary 30 "\"levelParams\":[4]" "\"levelParams\":[1]") 7 ==
          some .differ &&
        cmpDecl (some every) (vary 28 "\"value\":7" "\"value\":2") 3 == some .differ)]

/-! ## S (statement) fixtures: name 1 = Eq, 2 = T, 3 = spec, 4 = impl, 5 = proof, 6 = shape,
7 = v; level 1 = succ 0; expr 0 = Sort 1, 1 = T, 2 = bvar 0, 3 = T → T, 4–9 = the template. -/

def sNames : List String :=
  ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Eq\"}}", "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"T\"}}",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"spec\"}}",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"impl\"}}",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"proof\"}}",
    "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"shape\"}}",
    "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"v\"}}", "{\"il\":1,\"succ\":0}",
    "{\"ie\":0,\"sort\":1}", "{\"const\":{\"name\":2,\"us\":[]},\"ie\":1}", "{\"bvar\":0,\"ie\":2}",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":7,\"type\":1},\"ie\":3}"]

/-- `@Eq.{1} T impl rhs`: exprs 4–7, then `rhs`'s records (from 8), then the type at `final`. -/
def sTemplate (rhs : List String) (r final : Nat) : List String :=
  ["{\"const\":{\"name\":1,\"us\":[1]},\"ie\":4}", "{\"app\":{\"arg\":1,\"fn\":4},\"ie\":5}",
      "{\"const\":{\"name\":4,\"us\":[]},\"ie\":6}", "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}"] ++
    rhs ++
    ["{\"app\":{\"arg\":" ++ toString r ++ ",\"fn\":7},\"ie\":" ++ toString final ++ "}"]

def sDef (name type : Nat) (safety : String := "safe") (lps : String := "[]") : String :=
  "{\"def\":{\"all\":[" ++ toString name ++ "],\"hints\":\"abbrev\",\"levelParams\":" ++ lps ++
    ",\"name\":" ++
    toString name ++
    ",\"safety\":\"" ++
    safety ++
    "\",\"type\":" ++
    toString type ++
    ",\"value\":1}}"

def sAxiom (name type : Nat) : String :=
  "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++ toString name ++ ",\"type\":" ++
    toString type ++
    "}}"

def sThm (name type : Nat) (lps : String := "[]") : String :=
  "{\"thm\":{\"all\":[" ++ toString name ++ "],\"levelParams\":" ++ lps ++ ",\"name\":" ++
    toString name ++
    ",\"type\":" ++
    toString type ++
    ",\"value\":1}}"

/-- fn: `@Eq T impl spec` (rhs = expr 8 = `spec`, the type at 9). -/
def sFnRhs : List String := ["{\"const\":{\"name\":3,\"us\":[]},\"ie\":8}"]

def e1Fn : List String := sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 1, sDef 4 1]

def e2Fn : List String := e1Fn ++ [sThm 5 9]

/-- abi: `@Eq T impl (shape spec)` (8 = shape, 9 = spec, 10 = `shape spec`, the type at 11); the
shape's type = expr 3 = `T → T`. -/
def sAbiRhs : List String :=
  ["{\"const\":{\"name\":6,\"us\":[]},\"ie\":8}", "{\"const\":{\"name\":3,\"us\":[]},\"ie\":9}",
    "{\"app\":{\"arg\":9,\"fn\":8},\"ie\":10}"]

def e1Abi : List String :=
  sNames ++ sTemplate sAbiRhs 10 11 ++ [sAxiom 2 0, sDef 3 1, sDef 4 1, sDef 6 3]

def e2Abi : List String := e1Abi ++ [sThm 5 11]

/-- abi with a shape type `(∀ x : Sort 1, x) → T` (expr 12 + 13: a binder inside A, closed). -/
def e1AbiNested : List String :=
  sNames ++ sTemplate sAbiRhs 10 11 ++
    ["{\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":7,\"type\":0},\"ie\":12}",
      "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":7,\"type\":12},\"ie\":13}"] ++
    [sAxiom 2 0, sDef 3 1, sDef 4 1, sDef 6 13]

/-- abi with a shape type `x → T`, A = a loose bound variable (expr 12). -/
def e1AbiLoose : List String :=
  sNames ++ sTemplate sAbiRhs 10 11 ++
    ["{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":7,\"type\":2},\"ie\":12}"] ++
    [sAxiom 2 0, sDef 3 1, sDef 4 1, sDef 6 12]

def reqFn : FvdepCore.Judge.Request :=
  { impl := `impl, spec := `spec, proof := `proof, abi := none }

def reqAbi : FvdepCore.Judge.Request := { reqFn with abi := some `shape }

/-- Part B `prop`: the obligation `spec` a safe definition of type `Prop` (expr 4 = `Sort 0`);
expr 5 = `spec`, the theorem's type; `impl` (name 4) undeclared — `prop` never reads it. -/
def e1Prop : List String :=
  sNames ++ ["{\"ie\":4,\"sort\":0}", "{\"const\":{\"name\":3,\"us\":[]},\"ie\":5}"] ++
    [sAxiom 2 0, sDef 3 4]

def e2Prop : List String := e1Prop ++ [sThm 5 5]

def reqProp : FvdepCore.Judge.Request := { reqFn with kind := .prop }

/-- Part B `compat`: `impl` = the new spec, `spec` = the old (`@Eq T new old` = `sTemplate`). -/
def reqCompat : FvdepCore.Judge.Request := { reqFn with kind := .compat }

/-- compat where only the new spec has type `T` (the old: `T → T`, expr 3). -/
def e1CompatT : List String := sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 3, sDef 4 1]

/-- S over two hand-made exports (`none` = one refused by the reader). -/
def stmt (a b : List String) (r : FvdepCore.Judge.Request := reqFn) (fuel : Nat := 1000) :
    Option FvdepCore.Judge.Outcome := do
  let t1 ← tbl a
  let t2 ← tbl b
  return (FvdepCore.Judge.statement (FvdepCore.Judge.viewOf t1) (FvdepCore.Judge.viewOf t2) r fuel
        {}).1

def edit (ls : List String) (i : Nat) (old new : String) : List String :=
  ls.set i ((ls[i]!).replace old new)

def isInfra : Option FvdepCore.Judge.Outcome → Bool
  | some (.infra _) => true
  | _ => false

def isMismatch (why : String) : Option FvdepCore.Judge.Outcome → Bool
  | some (.mismatch w) => w == why
  | _ => false

def sCases : List (String × (Unit → Bool)) :=
  [("judge S: an fn proof of `@Eq T impl spec` + an abi proof of `@Eq T impl (shape spec)` match",
      fun _ =>
      stmt e1Fn e2Fn == some .matched && stmt e1Abi e2Abi reqAbi == some .matched &&
        isMismatch "the proof does not prove the required statement" (stmt e1Abi e2Abi)),
    ("judge S: a closed binder inside the shape's domain is fine; abi's rhs = `shape spec` exactly",
      fun _ =>
      stmt e1AbiNested (e1AbiNested ++ [sThm 5 11]) reqAbi == some .matched &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Abi (edit e2Abi 16 "\"name\":6" "\"name\":2") reqAbi) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Abi (edit e2Abi 17 "\"name\":3" "\"name\":4") reqAbi)),
    ("judge S: an ABI shape whose domain is not closed → infrastructure", fun _ =>
      isInfra (stmt e1AbiLoose (e1AbiLoose ++ [sThm 5 11]) reqAbi)),
    ("judge S: an ABI shape missing, not an arrow or a dependent arrow → infrastructure", fun _ =>
      isInfra (stmt e1Fn e2Fn reqAbi) &&
        isInfra (stmt (e1Abi.dropLast ++ [sDef 6 1]) e2Abi reqAbi) &&
        isInfra
          (stmt (edit e1Abi 11 "\"body\":1" "\"body\":2") (edit e2Abi 11 "\"body\":1" "\"body\":2")
            reqAbi)),
    ("judge S: the trusted side breaks first — spec missing, unsafe, polymorphic → infrastructure",
      fun _ =>
      isInfra (stmt (e1Fn.take (e1Fn.length - 2) ++ [sDef 4 1]) e2Fn) &&
        isInfra
          (stmt (sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 1 "partial", sDef 4 1])
            e2Fn) &&
        isInfra
          (stmt (sNames ++ sTemplate sFnRhs 8 9 ++ [sAxiom 2 0, sDef 3 1 "safe" "[7]", sDef 4 1])
            e2Fn)),
    ("judge S: the implementation missing or unsafe, the proof missing, not a theorem, " ++
        "polymorphic or named like a trusted constant → mismatch",
      fun _ =>
      isMismatch "the implementation impl is missing" (stmt (e1Fn.dropLast) e2Fn) &&
        isMismatch "the implementation impl is not a safe definition without level parameters"
          (stmt (e1Fn.dropLast ++ [sDef 4 1 "partial"]) e2Fn) &&
        isMismatch "the solution lacks proof" (stmt e1Fn e1Fn) &&
        isMismatch "the proof proof is not a theorem" (stmt e1Fn (e1Fn ++ [sDef 5 9])) &&
        isMismatch "the proof proof has level parameters" (stmt e1Fn (e1Fn ++ [sThm 5 9 "[7]"])) &&
        isMismatch "the proof's name proof is a trusted constant" (stmt e2Fn e2Fn)),
    ("judge S: a type that is not `@Eq.{u} _ _ _`, the wrong impl or spec, another T → mismatch",
      fun _ =>
      isMismatch "the proof's type is not an equation" (stmt e1Fn (e1Fn ++ [sThm 5 1])) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 14 "\"name\":4" "\"name\":3")) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 16 "\"name\":3" "\"name\":4")) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 13 "\"arg\":1" "\"arg\":0")) &&
        isMismatch "the proof's type is not an equation"
          (stmt e1Fn (edit e2Fn 12 "\"us\":[1]" "\"us\":[]")) &&
        isMismatch "the proof's type is not an equation"
          (stmt e1Fn (edit e2Fn 12 "\"name\":1" "\"name\":2")) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit e2Fn 14 "\"us\":[]" "\"us\":[1]"))),
    ("judge S prop: a theorem of the obligation constant itself matches (`impl` unread); " ++
        "another type, a level on it, a missing or trusted-named proof → mismatch",
      fun _ =>
      stmt e1Prop e2Prop reqProp == some .matched &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Prop (e1Prop ++ [sThm 5 1]) reqProp) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Prop (edit e2Prop 13 "\"us\":[]" "\"us\":[1]") reqProp) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Prop (e1Prop ++ [sThm 5 4]) reqProp) &&
        isMismatch "the solution lacks proof" (stmt e1Prop e1Prop reqProp) &&
        isMismatch "the proof's name proof is a trusted constant" (stmt e2Prop e2Prop reqProp)),
    ("judge S prop: the obligation absent → infrastructure; present but not of type `Prop`, " ++
        "unsafe or polymorphic → mismatch (B7: the candidate's own construction)",
      fun _ =>
      let notProp :=
        "the obligation spec is not a safe definition of type Prop without level " ++ "parameters"
      isInfra (stmt (e1Prop.dropLast) e2Prop reqProp) &&
        isMismatch notProp (stmt (e1Prop.dropLast ++ [sDef 3 1]) e2Prop reqProp) &&
        isMismatch notProp (stmt (e1Prop.dropLast ++ [sDef 3 4 "partial"]) e2Prop reqProp) &&
        isMismatch notProp (stmt (e1Prop.dropLast ++ [sDef 3 4 "safe" "[7]"]) e2Prop reqProp) &&
        isInfra (stmt (e1Prop.dropLast) e2Prop reqFn)),
    ("judge S compat: `@Eq T new old` matches, T = the new spec's type, the ABI shape unread; " ++
        "the reversed equation → mismatch",
      fun _ =>
      stmt e1Fn e2Fn reqCompat == some .matched &&
        stmt e1Fn e2Fn { reqCompat with abi := some `shape } == some .matched &&
        stmt e1CompatT (e1CompatT ++ [sThm 5 9]) reqCompat == some .matched &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1CompatT (e1CompatT ++ [sThm 5 9])) &&
        isMismatch "the proof does not prove the required statement"
          (stmt e1Fn (edit (edit e2Fn 14 "\"name\":4" "\"name\":3") 16 "\"name\":3" "\"name\":4")
            reqCompat)),
    ("judge S compat: a spec absent → infrastructure; present but unsafe or polymorphic → mismatch",
      fun _ =>
      isInfra (stmt (e1Fn.dropLast) e2Fn reqCompat) &&
        isInfra (stmt (e1Fn.take (e1Fn.length - 2) ++ [sDef 4 1]) e2Fn reqCompat) &&
        isMismatch "the spec impl is not a safe definition without level parameters"
          (stmt (e1Fn.dropLast ++ [sDef 4 1 "partial"]) e2Fn reqCompat) &&
        isMismatch "the spec spec is not a safe definition without level parameters"
          (stmt (e1Fn.take (e1Fn.length - 2) ++ [sDef 3 1 "safe" "[7]", sDef 4 1]) e2Fn reqCompat)),
    ("judge G1: the roots per kind — prop = the obligation, compat = `Eq` + new + old (no " ++
        "shape), eq = part A's",
      fun _ =>
      FvdepCore.Judge.graphRoots reqProp == `spec :: FvdepCore.Judge.mandatory &&
        FvdepCore.Judge.graphRoots { reqCompat with abi := some `shape } ==
          [`Eq, `impl, `spec] ++ FvdepCore.Judge.mandatory &&
        FvdepCore.Judge.graphRoots reqAbi ==
          [`Eq, `impl, `spec, `shape] ++ FvdepCore.Judge.mandatory),
    ("judge S: a budget too small for the template's type = exhausted (no verdict), never a pass",
      fun _ =>
      stmt e1Fn e2Fn reqFn 0 == some .exhausted && stmt e1Fn e2Fn reqFn 3 == some .matched),
    ("judge S0: the template's bytes = the canonical J text over the names as written; distinct " ++
        "requests → distinct bytes",
      fun _ =>
      let x : FvdepCore.Judge.Template :=
        { shape := .fn, impl := "impl", spec := "spec", proof := "proof", abi := none }
      let y :=
        { x with
          shape := .abi, abi := some "Fvdep.Abi.V1_0_0.encoder" }
      String.fromUTF8? (FvdepCore.Judge.templateBytes x) ==
          some
            ("{\"abi\":null,\"form\":\"fvdep/statement/1\",\"impl\":\"impl\",\"proof\":" ++
              "\"proof\",\"shape\":\"fn\",\"spec\":\"spec\"}") &&
        FvdepCore.Judge.templateBytes x != FvdepCore.Judge.templateBytes y &&
        FvdepCore.Judge.templateBytes x != FvdepCore.Judge.templateBytes { x with shape := .abi } &&
        FvdepCore.Judge.templateBytes x !=
          FvdepCore.Judge.templateBytes { x with impl := "impl2" }),
    ("judge S0: each kind's form tag + a compat's target are framed; no two kinds share bytes",
      fun _ =>
      let x : FvdepCore.Judge.Template :=
        { shape := .fn, impl := "new", spec := "old", proof := "P.p", abi := none }
      let p :=
        { x with
          kind := .prop, impl := "" }
      let c :=
        { x with
          kind := .compat, target := some "base64.encode@1.0.0" }
      String.fromUTF8? (FvdepCore.Judge.templateBytes p) ==
          some
            ("{\"abi\":null,\"form\":\"fvdep/statement/prop/1\",\"impl\":\"\",\"proof\":" ++
              "\"P.p\",\"shape\":\"fn\",\"spec\":\"old\"}") &&
        String.fromUTF8? (FvdepCore.Judge.templateBytes c) ==
          some
            ("{\"abi\":null,\"form\":\"fvdep/statement/compat/1\",\"impl\":\"new\"," ++
              "\"proof\":\"P.p\",\"shape\":\"fn\",\"spec\":\"old\",\"target\":" ++
              "\"base64.encode@1.0.0\"}") &&
        FvdepCore.Judge.templateBytes x != FvdepCore.Judge.templateBytes { x with kind := .prop } &&
        FvdepCore.Judge.templateBytes x !=
          FvdepCore.Judge.templateBytes { x with kind := .compat } &&
        FvdepCore.Judge.templateBytes { x with kind := .prop } !=
          FvdepCore.Judge.templateBytes { x with kind := .compat } &&
        FvdepCore.Judge.templateBytes { x with kind := .compat } !=
          FvdepCore.Judge.templateBytes c)]

/-! ## G (graph) fixtures: names = the mandatory inventory + `gExtra` (prefixes first, from 1);
level 1 = succ 0; exprs 0 = Sort 1, 1 = T, 2 = aux, 3 = op, 4 = ax, 5–10 = `@Eq.{1} T impl spec`,
11 = shape, 12–71 = per k < 20 two `const d_k` records + their application, 72 = `d_20`, 73–112 =
`T T` doubled 39 times (2^40 leaves), 113–116 = `Box`, `aux2`, `Box.rec`, `Box.mk`, 117–125 =
`∀ _ : C5, fun _ : C1 => let _ : C2 := C3; (C4).S.0`; every name `axiom _ : Sort 1` unless a case
says otherwise. -/

def gDepth : Nat := 20

/-- `d_k` (`d_0` = `T`). -/
def dName (k : Nat) : Lean.Name := if k == 0 then `T else .str .anonymous ("d" ++ toString k)

def gExtra : List Lean.Name :=
  [`Eq, `T, `spec, `impl, `proof, `aux, `op, `ax, `shape, `Box, `Box.mk, `Box.rec, `aux2, `C1, `C2,
      `C3, `C4, `C5, `S] ++
    (List.range gDepth).map fun k => dName (k + 1)

/-- Name records for `ns` + their prefixes (parents first, from index 1), each name's index. -/
def nameRecs (ns : List Lean.Name) : List String × List (Lean.Name × Nat) :=
  ns.foldl (fun acc n => go n acc) ([], [])
where go : Lean.Name → List String × List (Lean.Name × Nat) → List String × List (Lean.Name × Nat)
    | .str p s, acc =>
      if acc.2.any (·.1 == .str p s) then acc
      else
        let acc := go p acc
        let pre := ((acc.2.find? (·.1 == p)).map (·.2)).getD 0
        let k := acc.2.length + 1
        (acc.1 ++
            ["{\"in\":" ++ toString k ++ ",\"str\":{\"pre\":" ++ toString pre ++ ",\"str\":\"" ++
                s ++
                "\"}}"],
          acc.2 ++ [(.str p s, k)])
    | _, acc => acc

def gIdx (n : Lean.Name) : String :=
  toString
    ((((nameRecs (FvdepCore.Judge.mandatory ++ gExtra)).2.find? (·.1 == n)).map (·.2)).getD 0)

def gConst (k : Nat) (n : Lean.Name) (us : String := "[]") : String :=
  "{\"const\":{\"name\":" ++ gIdx n ++ ",\"us\":" ++ us ++ "},\"ie\":" ++ toString k ++ "}"

def gApp (k f a : Nat) : String :=
  "{\"app\":{\"arg\":" ++ toString a ++ ",\"fn\":" ++ toString f ++ "},\"ie\":" ++ toString k ++ "}"

def gAxiom (n : Lean.Name) (ty : Nat := 0) : String :=
  "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++ gIdx n ++ ",\"type\":" ++
    toString ty ++
    "}}"

def gDef (n : Lean.Name) (ty v : Nat) : String :=
  "{\"def\":{\"all\":[" ++ gIdx n ++ "],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":" ++
    gIdx n ++
    ",\"safety\":\"safe\",\"type\":" ++
    toString ty ++
    ",\"value\":" ++
    toString v ++
    "}}"

def gOpaque (n : Lean.Name) (ty v : Nat) : String :=
  "{\"opaque\":{\"all\":[" ++ gIdx n ++ "],\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++
    gIdx n ++
    ",\"type\":" ++
    toString ty ++
    ",\"value\":" ++
    toString v ++
    "}}"

def gThm (n : Lean.Name) (ty v : Nat) : String :=
  "{\"thm\":{\"all\":[" ++ gIdx n ++ "],\"levelParams\":[],\"name\":" ++ gIdx n ++ ",\"type\":" ++
    toString ty ++
    ",\"value\":" ++
    toString v ++
    "}}"

/-- e1: the mandatory inventory, `Eq` + `T` as axioms, `spec := aux`, `aux` (`:= T` unless given),
`impl := T`, `shape := T`. -/
def gBase (aux : List String := [gDef `aux 1 1]) : List String :=
  (nameRecs (FvdepCore.Judge.mandatory ++ gExtra)).1 ++
    ["{\"il\":1,\"succ\":0}", "{\"ie\":0,\"sort\":1}", gConst 1 `T, gConst 2 `aux, gConst 3 `op,
      gConst 4 `ax, gConst 5 `Eq "[1]", gApp 6 5 1, gConst 7 `impl, gApp 8 6 7, gConst 9 `spec,
      gApp 10 8 9, gConst 11 `shape] ++
    ((List.range gDepth).flatMap fun k =>
      [gConst (12 + 3 * k) (dName k), gConst (13 + 3 * k) (dName k),
        gApp (14 + 3 * k) (12 + 3 * k) (13 + 3 * k)]) ++
    [gConst 72 (dName gDepth), gApp 73 1 1] ++
    ((List.range 39).map fun k => gApp (74 + k) (73 + k) (73 + k)) ++
    [gConst 113 `Box, gConst 114 `aux2, gConst 115 `Box.rec, gConst 116 `Box.mk, gConst 117 `C4,
      "{\"ie\":118,\"proj\":{\"idx\":0,\"struct\":117,\"typeName\":" ++ gIdx `S ++ "}}",
      gConst 119 `C2, gConst 120 `C3,
      "{\"ie\":121,\"letE\":{\"body\":118,\"name\":" ++ gIdx `T ++
        ",\"nondep\":false,\"type\":119,\"value\":120}}",
      gConst 122 `C1,
      "{\"ie\":123,\"lam\":{\"binderInfo\":\"default\",\"body\":121,\"name\":" ++ gIdx `T ++
        ",\"type\":122}}",
      gConst 124 `C5,
      "{\"forallE\":{\"binderInfo\":\"default\",\"body\":123,\"name\":" ++ gIdx `T ++
        ",\"type\":124},\"ie\":125}"] ++
    (FvdepCore.Judge.mandatory ++ [`Eq, `T]).map (gAxiom ·) ++
    [gDef `spec 1 2] ++
    aux ++
    [gDef `impl 1 1, gDef `shape 1 1]

/-- e2 = `base` + the proof `proof : @Eq.{1} T impl spec := v`. -/
def gProof (base : List String := gBase) (v : Nat := 1) : List String := base ++ [gThm `proof 10 v]

def gSwap (ls : List String) (old new : String) : List String :=
  ls.map fun l => if l == old then new else l

/-- `d_(k+1) := d_k d_k` over two records of `d_k`. -/
def gChain : List String := (List.range gDepth).map fun k => gDef (dName (k + 1)) 1 (14 + 3 * k)

/-- The block `Box : Sort 1`, `Box.mk : e_ctorTy` (`fields` fields), `Box.rec : Box` with one rule
(`Box.mk`, right side `aux2`); `Box` listing itself in `all`. -/
def gBlock (ctorTy : Nat := 113) (fields : Nat := 0) (isRec : Bool := false) : String :=
  "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":" ++ gIdx `Box ++
    ",\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++
    gIdx `Box.mk ++
    ",\"numFields\":" ++
    toString fields ++
    ",\"numParams\":0,\"type\":" ++
    toString ctorTy ++
    "}],\"recs\":[{\"all\":[" ++
    gIdx `Box ++
    "],\"isUnsafe\":false,\"k\":true,\"levelParams\":[],\"name\":" ++
    gIdx `Box.rec ++
    ",\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":" ++
    gIdx `Box.mk ++
    ",\"nfields\":0,\"rhs\":114}],\"type\":113}],\"types\":[{\"all\":[" ++
    gIdx `Box ++
    "],\"ctors\":[" ++
    gIdx `Box.mk ++
    "],\"isRec\":" ++
    toString isRec ++
    ",\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":" ++
    gIdx `Box ++
    ",\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}"

/-- `gBase` with `spec := e_v`, the block + `aux2 := T` declared. -/
def gInd (v : Nat) (block : String := gBlock) (aux2 : String := gDef `aux2 1 1) : List String :=
  gSwap gBase (gDef `spec 1 2) (gDef `spec 1 v) ++ [block, aux2]

/-- `gBase` with `spec := e_125` (every expression form) + `C1`…`C5`, `S` declared. -/
def gForms : List String :=
  gSwap gBase (gDef `spec 1 2) (gDef `spec 1 125) ++ [`C1, `C2, `C3, `C4, `C5, `S].map (gAxiom ·)

/-- G over two hand-made exports (`none` = one refused by the reader): the outcome + the axioms. -/
def gRun (a b : List String) (r : FvdepCore.Judge.Request := reqFn) (opaques : List Lean.Name := [])
    (fuel : Nat := 100000) : Option (FvdepCore.Judge.Outcome × List Lean.Name) := do
  let t1 ← tbl a
  let t2 ← tbl b
  let o :=
    FvdepCore.Judge.graph (FvdepCore.Judge.viewOf t1) (FvdepCore.Judge.viewOf t2) r opaques fuel {}
  return (o.1, o.2.1)

def gIs (o : FvdepCore.Judge.Outcome) : Option (FvdepCore.Judge.Outcome × List Lean.Name) → Bool
  | some (x, _) => x == o
  | none => false

def gOpaqueCause : String :=
  "the checked declaration graph reaches aux, an opaque definition outside this profile's " ++
    "exceptions"

def gCases : List (String × (Unit → Bool)) :=
  [("judge G: e1's closure declared alike in e2 → matched; the axioms = the proof's, in the " ++
        "walk's first-reach order",
      fun _ =>
      gRun gBase gProof == some (.matched, [`T, `Eq]) &&
        gRun gBase (gProof (gBase ++ [gAxiom `ax]) 4) == some (.matched, [`ax, `T, `Eq]) &&
        gRun gBase gProof reqAbi == some (.matched, [`T, `Eq])),
    ("judge G3: a name e1's closure reaches that e1 lacks → infrastructure naming it", fun _ =>
      gIs (.infra "the trusted export lacks aux") (gRun (gBase []) (gProof (gBase [])))),
    ("judge G3: a reached name e2 lacks or redefines (another value, another kind) → mismatch " ++
        "naming it",
      fun _ =>
      gIs (.mismatch "the solution lacks aux") (gRun gBase (gProof (gBase []))) &&
        gIs (.mismatch "the solution redefines aux")
          (gRun gBase (gProof (gBase [gDef `aux 1 2]))) &&
        gIs (.mismatch "the solution redefines aux")
          (gRun gBase (gProof (gBase [gOpaque `aux 1 1])))),
    ("judge G1: every root compared whatever the proof uses — Eq, impl, spec, the ABI shape " ++
        "(abi alone) + each mandatory name, declared with another type in e2 → mismatch naming it",
      fun _ =>
      gIs (.mismatch "the solution redefines Eq")
          (gRun gBase (gSwap gProof (gAxiom `Eq) (gAxiom `Eq 1))) &&
        gIs (.mismatch "the solution redefines impl")
          (gRun gBase (gSwap gProof (gDef `impl 1 1) (gDef `impl 1 2))) &&
        gIs (.mismatch "the solution redefines spec")
          (gRun gBase (gSwap gProof (gDef `spec 1 2) (gDef `spec 1 1))) &&
        gIs (.mismatch "the solution redefines shape")
          (gRun gBase (gSwap gProof (gDef `shape 1 1) (gDef `shape 1 2)) reqAbi) &&
        gIs .matched (gRun gBase (gSwap gProof (gDef `shape 1 1) (gDef `shape 1 2))) &&
        FvdepCore.Judge.mandatory.length == 33 &&
        FvdepCore.Judge.mandatory.all fun n =>
          gIs (.mismatch ("the solution redefines " ++ toString n))
            (gRun gBase (gSwap gProof (gAxiom n) (gAxiom n 1)))),
    ("judge G5: an opaque the implementation reaches → mismatch naming it, unless the reviewed " ++
        "list holds it",
      fun _ =>
      let a := gBase [gOpaque `aux 1 1]
      gIs (.mismatch gOpaqueCause) (gRun a (gProof a)) &&
        gRun a (gProof a) reqFn [`aux] == some (.matched, [`T, `Eq]) &&
        gIs (.mismatch gOpaqueCause) (gRun a (gProof a) reqFn [`op])),
    ("judge G6: a name the proof reaches that e2 lacks → mismatch naming it", fun _ =>
      gIs (.mismatch "the solution lacks op") (gRun gBase (gProof gBase 3))),
    ("judge G: G3's failure is named before G5's, G5's before G6's", fun _ =>
      let a := gBase [gOpaque `aux 1 1]
      gIs (.mismatch "the solution redefines impl")
          (gRun a (gSwap (gProof a) (gDef `impl 1 1) (gDef `impl 1 2))) &&
        gIs (.mismatch gOpaqueCause) (gRun a (gProof a 3))),
    ("judge G2: a shared expression is scanned once per export (2^40 leaves within a " ++
        "100,000-unit budget)",
      fun _ =>
      let a := gBase [gDef `aux 1 112]
      gIs .matched (gRun a (gProof a))),
    ("judge G3 + G6: a name reached twice is checked once (2^20 paths within the budget)", fun _ =>
      let a := gSwap gBase (gDef `spec 1 2) (gDef `spec 1 72) ++ gChain
      gIs .matched (gRun a (gProof a))),
    ("judge G2: an inductive's constructors + `all`, a constructor's inductive, a recursor's " ++
        "rules are uses — each name checked once (a self-listing block within the budget); a " ++
        "redefinition reached only through each → mismatch naming it",
      fun _ =>
      gIs .matched (gRun (gInd 115) (gProof (gInd 115))) &&
        gIs (.mismatch "the solution redefines Box.mk")
          (gRun (gInd 113) (gProof (gInd 113 (gBlock 113 1)))) &&
        gIs (.mismatch "the solution redefines aux2")
          (gRun (gInd 115) (gProof (gInd 115 gBlock (gDef `aux2 1 2)))) &&
        gIs (.mismatch "the solution redefines Box")
          (gRun (gInd 116 (gBlock 0)) (gProof (gInd 116 (gBlock 0 0 true))))),
    ("judge G2: an expression's constants = each `const` + each `proj`'s structure name, " ++
        "through binder types, `let` types, values + bodies (a redefinition reached only " ++
        "through each → mismatch naming it)",
      fun _ =>
      gIs .matched (gRun gForms (gProof gForms)) &&
        [`C1, `C2, `C3, `C4, `C5, `S].all fun n =>
          gIs (.mismatch ("the solution redefines " ++ toString n))
            (gRun gForms (gProof (gSwap gForms (gAxiom n) (gAxiom n 1))))),
    ("judge G2: an opaque's value is scanned (the reviewed list admits the opaque, not its uses)",
      fun _ =>
      gIs (.mismatch "the solution redefines aux2")
        (gRun (gBase [gOpaque `aux 1 114, gDef `aux2 1 1])
          (gProof (gBase [gOpaque `aux 1 114, gDef `aux2 1 2])) reqFn [`aux])),
    ("judge G3: a name e1's closure reaches but the proof never does, missing in e2 → mismatch " ++
        "(G3, not G6, names it)",
      fun _ =>
      gIs (.mismatch "the solution lacks Nat.gcd")
        (gRun gBase (gProof (gBase.filter (· != gAxiom `Nat.gcd))))),
    ("judge G3: the walk out of budget = exhausted (no verdict), never a pass", fun _ =>
      match tbl gBase with
      | some t =>
        let v := FvdepCore.Judge.viewOf t
        (FvdepCore.Judge.graphWalk v v 1 (FvdepCore.Judge.walkStart reqFn 0 {})).1 == .exhausted &&
          (FvdepCore.Judge.graphWalk v v 0 (FvdepCore.Judge.walkStart reqFn 5 {})).1 == .exhausted
      | none => false),
    ("judge G: a budget too small = exhausted (no verdict), never a pass", fun _ =>
      gIs .exhausted (gRun gBase gProof reqFn [] 0) &&
        gIs .exhausted (gRun gBase gProof reqFn [] 40) &&
        gIs .matched (gRun gBase gProof reqFn [] 100000)),
    ("judge A2: an allowlisted axiom → its plain name; any other → `«…»` over its escaped " ++
        "components, at most 255 characters inside",
      fun _ =>
      FvdepCore.Index.Statuses.std.map FvdepCore.Judge.axiomText ==
          ["propext", "Classical.choice", "Quot.sound"] &&
        FvdepCore.Judge.axiomText `sorryAx == "«sorryAx»" &&
        FvdepCore.Judge.axiomText (.str .anonymous "Classical.choice") == "«Classical\\.choice»" &&
        FvdepCore.Judge.axiomText (.str (.str .anonymous "a«") "\\»") == "«a\\«.\\\\\\»»" &&
        FvdepCore.Judge.axiomText (.num `x 3) == "«x.3»" &&
        FvdepCore.Judge.axiomText (.str .anonymous (String.ofList (List.replicate 300 'z'))) ==
          "«" ++ String.ofList (List.replicate 255 'z') ++ "»")]

/-! ### K + V (contract U7 K1–K3, V1–V2, D3): the kernel step's layout, status table + config; the
profile's persisted form. Each expected text = K2's measured kernel output. -/

def kText (s : String) : ByteArray := s.toUTF8

/-- One kernel step: bwrap's exit = the frame's child status, no data file, no full tmpfs. -/
def kExit (c : Nat) (out err : String) (whole : Bool := true) : KernelRun :=
  ⟨.exited c, .ok (.exited c) 0 false, kText out, kText err, whole, 600⟩

/-- One step's result as its caller reads it. -/
def kStatus (k : FvdepCore.Evidence.Kernel) (r : KernelRun) : KResult :=
  kernelStatus k r.deadline (observationOf k r 5 9)

def kShape (k : FvdepCore.Evidence.Kernel) (r : KernelRun) : KShape := (kStatus k r).shape

/-- D3: a stub kernel (a shell script) in `dir`. -/
def kStub (dir : System.FilePath) (name body : String) : IO System.FilePath := do
  let p := dir / name
  IO.FS.writeFile p ("#!/bin/sh\n" ++ body ++ "\n")
  return p

/-- `fvdep-dev judge <args>`: its exit code + stdout's lines but Q1's measures (`peak …`: stage
`verification-canaries` checks them). -/
def kSeam (args : Array String) : IO (UInt32 × List String) := do
  let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
  let o ← IO.Process.output { cmd := dev.toString, args := #["judge"] ++ args }
  return (o.exitCode, (o.stdout.splitOn "\n").filter fun l => l != "" && !l.startsWith "peak ")

def leanAcc : String := "Lean default kernel accepts the solution\n"

/-- A kernel phase without a toolchain: three fixture binaries under `sys` + a profile pinning
them (fingerprint `fp`), a helper + bwrap for the package's launcher, two exports. -/
structure KFixture where
  dir : System.FilePath
  profile : VProfile
  tools : FvaRecheck.Tools

def KFixture.export (_ : KFixture) (which : String) : String := "{\"" ++ which ++ "\":1}\n"

def kFixture : IO KFixture := do
  let dir ← IO.FS.createTempDir
  IO.FS.createDirAll (dir / "sys" / "bin")
  IO.FS.createDirAll (dir / "step")
  let write (path : System.FilePath) (text : String) : IO String := do
    IO.FS.writeFile path text
    return FvdepCore.Hash.hex (FvdepIO.Hash.sha256 text.toUTF8)
  let pin (k : FvdepCore.Evidence.Kernel) : IO String :=
    write (dir / "sys" / "bin" / kernelBin k) (kernelBin k)
  let a ← pin .lean
  let b ← pin .conLeche
  let c ← pin .nanoda
  discard <| write (dir / "step" / "fvdep-step") "helper"
  discard <| write (dir / "bwrap") "bwrap"
  let v := verification
  return {
      dir
      profile :=
        { v with
          fingerprint := "fp"
          lean := { v.lean with sha256 := a }
          conLeche := { v.conLeche with sha256 := b }
          nanoda := { v.nanoda with sha256 := c } }
      tools := ← FvdepIO.Judge.toolsOf (dir / "bwrap").toString (dir / "step") }

/-- One kernel phase over export `which`, its private directory = `work`. -/
def KFixture.phase (f : KFixture) (step : FvdepIO.Judge.StepRunner) (work which : String)
    (memo : IO.Ref FvdepCore.Judge.Memo) (store : Option FvdepIO.Judge.Store := none) :
    IO (Except (FvdepCore.Evidence.Infra × String) (List FvdepIO.Judge.KernelOut)) := do
  let e2 := f.dir / s!"{which}.ndjson"
  IO.FS.writeFile e2 (f.export which)
  IO.FS.createDirAll (f.dir / work)
  FvdepIO.Judge.runWith step f.tools (f.dir / "sys") (f.dir / "step") (f.dir / work) "fp" f.profile
      e2 (FvdepCore.Hash.hex (FvdepIO.Hash.sha256 (f.export which).toUTF8)) [] memo store

/-- A step's observation: exit 0 + `out`. -/
def kObserved (out : String) : FvdepIO.Sandbox.Observation :=
  { outcome := .exited 0
    stdout := { head := kText out, total := (kText out).size }
    stderr := {}
    frame := .ok ⟨⟨.exited 0, false, false, 7⟩, []⟩ }

def kCases : List (String × (Unit → Bool)) :=
  [("judge K2: each kernel's exact accept → accept (leanchecker's line, con-leche's count line, " ++
        "NanoDa silent; stderr empty)",
      fun _ =>
      kShape .lean (kExit 0 leanAcc "") == .accept &&
        kShape .conLeche (kExit 0 "con-leche: accepted 3509 declarations (--verified)\n" "") ==
          .accept &&
        kShape .conLeche (kExit 0 "con-leche: accepted 0 declarations (--verified)\n" "") ==
          .accept &&
        kShape .nanoda (kExit 0 "" "") == .accept),
    ("judge K2: an accept needs the exact text, exit 0, stderr empty + both streams whole " ++
        "(else crash)",
      fun _ =>
      kShape .lean (kExit 0 (leanAcc ++ "Quotient post-check rejects the solution: e\n") "") ==
          .crash &&
        kShape .lean (kExit 0 "Lean default kernel accepts the solution" "") == .crash &&
        kShape .lean (kExit 0 leanAcc "warning\n") == .crash &&
        kShape .lean (kExit 0 leanAcc "" false) == .crash &&
        kShape .lean (kExit 1 leanAcc "") == .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted  declarations (--verified)\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted -3 declarations (--verified)\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 12a declarations (--verified)\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 7 declarations (--verified)\nx\n" "") ==
          .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 7 declarations\n" "") == .crash &&
        kShape .conLeche (kExit 0 "con-leche: accepted 7 declarations (--verified)\n" "" false) ==
          .crash &&
        kShape .nanoda (kExit 0 "x" "") == .crash &&
        kShape .nanoda (kExit 0 "" "x") == .crash &&
        kShape .nanoda (kExit 0 "" "" false) == .crash &&
        kShape .lean (kExit 0 "" "") == .crash),
    ("judge K2: rejects — leanchecker's multi-line rejection or its post-check's on stdout, " ++
        "con-leche's + NanoDa's on stderr, each at exit 1; a truncated stream still rejects",
      fun _ =>
      let forged :=
        "Lean default kernel rejects the solution: while replaying declaration " ++
          "'KernelProbe.forged':\n(kernel) declaration type mismatch, 'KernelProbe.forged' has " ++
          "type\n  True\nbut it is expected to have type\n  False\n"
      kShape .lean (kExit 1 forged "") == .reject &&
        kShape .lean (kExit 1 forged "" false) == .reject &&
        kShape .lean (kExit 1 forged "trailing\n") == .reject &&
        kShape .lean (kExit 1 (leanAcc ++ "Quotient post-check rejects the solution: e\nf\n") "") ==
          .reject &&
        kShape .lean (kExit 1 "" "uncaught exception: bad export\n") == .crash &&
        kShape .lean (kExit 0 forged "") == .crash &&
        kShape .lean (kExit 1 "Quotient post-check rejects the solution: e\n" "") == .crash &&
        kShape .conLeche (kExit 1 "" "con-leche: invalid: type mismatch t=0.0s\n") == .reject &&
        kShape .conLeche (kExit 1 "" "") == .crash &&
        kShape .conLeche (kExit 1 "con-leche: invalid: x\n" "") == .crash &&
        kShape .nanoda (kExit 1 "" "Error: export file declares unpermitted axiom \"sorryAx\"\n") ==
          .reject &&
        kShape .nanoda (kExit 1 "" "Error: something else\n") == .crash &&
        kShape .nanoda (kExit 101 "" "thread 'main' panicked\n") == .crash),
    ("judge K2: con-leche's decline (exit 2) → decline, its first stderr line without the run " ++
        "time; other exits + kernels → crash",
      fun _ =>
      let d1 := kExit 2 "" "con-leche: not implemented yet: nested inductives t=0.1s\nmore\n"
      let d2 := kExit 2 "" "con-leche: not implemented yet: nested inductives t=2.7s\n"
      let head := "con-leche: not implemented yet: "
      let decl (e : String) : KernelRun := kExit 2 "" (head ++ e)
      let says (e : String) : KResult := .status (.decline (head ++ e))
      kStatus .conLeche d1 ==
          .status (.decline "con-leche: not implemented yet: nested inductives") &&
        kStatus .conLeche d1 == kStatus .conLeche d2 &&
        kStatus .conLeche (kExit 2 "" "con-leche: not implemented yet: a t=1 b t=2\n") ==
          .status (.decline "con-leche: not implemented yet: a t=1 b") &&
        kStatus .conLeche (decl "x\nmore\n") == says "x" &&
        kStatus .conLeche
            ⟨.exited 2, .ok (.exited 2) 0 false, .empty,
              ((kText (head ++ "π t=0.1s\n")).push 0xff).push 0x0a, true, 600⟩ ==
          says "π" &&
        kStatus .conLeche (decl "x t=1s\nsecond t=2s\n") == says "x" &&
        kStatus .conLeche (decl (String.ofList (List.replicate 2000 'y'))) ==
          says (String.ofList (List.replicate 989 'y') ++ "...") &&
        kShape .conLeche (kExit 2 "" "") == .crash &&
        kShape .lean (kExit 2 "" "con-leche: not implemented yet: x\n") == .crash &&
        kShape .conLeche (kExit 3 "" "con-leche: fuel exhausted\n") == .crash &&
        kShape .conLeche (kExit 3 "" "con-leche: not implemented yet: x\n") == .crash &&
        kShape .conLeche (kExit 1 "" "con-leche: not implemented yet: x\n") == .crash &&
        kShape .conLeche (kExit 2 "con-leche: not implemented yet: x\n" "") == .crash),
    ("judge K2: con-leche's statistics lines ahead of its verdict's line — an accept over them " ++
        "alone, its reject + decline after them (the detail = its own line); another line, an " ++
        "unended one or another kernel's → crash",
      fun _ =>
      let stats :=
        "con-leche: stats: phases: parse 0.0s (index 0.0s), check 0.0s\n" ++
          "con-leche: stats: check (one worker): 0.001s wall, 1 worker, 12 records, busy 0.001s " ++
          "(81.4%)\ncon-leche: stats: peak RSS 0.02 GiB\n"
      let line := "con-leche: accepted 15 declarations (--verified)\n"
      let bad := "con-leche: invalid: type mismatch in definition d (--verified) t=0.0s\n"
      let part := "con-leche: not implemented yet: non-standard axiom (C.x) (--verified) t=0.0s\n"
      kShape .conLeche (kExit 0 line stats) == .accept &&
        kShape .conLeche (kExit 0 line (stats ++ "warning\n")) == .crash &&
        kShape .conLeche (kExit 0 line ("warning\n" ++ stats)) == .crash &&
        kShape .conLeche (kExit 0 line (stats ++ "\n")) == .crash &&
        kShape .conLeche (kExit 0 line (stats ++ "con-leche: stats: peak")) == .crash &&
        kShape .conLeche (kExit 0 line (stats ++ bad)) == .crash &&
        kShape .conLeche (kExit 0 line stats false) == .crash &&
        kShape .conLeche (kExit 0 "" stats) == .crash &&
        kShape .conLeche (kExit 1 "" (stats ++ bad)) == .reject &&
        kShape .conLeche (kExit 1 "" stats) == .crash &&
        kShape .conLeche (kExit 1 "" (stats ++ "x\n" ++ bad)) == .crash &&
        kStatus .conLeche (kExit 2 "" (stats ++ part)) ==
          .status
            (.decline
              "con-leche: not implemented yet: non-standard axiom (C.x) (--verified)") &&
        kShape .conLeche (kExit 2 "" (stats ++ "x\n" ++ part)) == .crash &&
        kShape .conLeche (kExit 3 "" (stats ++ "con-leche: internal error: x\n")) == .crash &&
        kShape .lean (kExit 0 leanAcc stats) == .crash &&
        kShape .nanoda (kExit 0 "" stats) == .crash),
    ("judge K2: con-leche's receipt (the records moved ahead of the pinned Nat operations) = a " ++
        "note like its statistics; a line short of its exact text = crash; its read-time decline",
      fun _ =>
      let receipt (n : String) :=
        "con-leche: " ++ n ++ " declarations hoisted ahead of the pinned Nat operations they " ++
          "ground: Nat.mul._f, Nat.mul\n"
      let stats := "con-leche: stats: peak RSS 0.02 GiB\n"
      let line := "con-leche: accepted 15 declarations (--verified)\n"
      let bad := "con-leche: invalid: type mismatch in definition d (--verified) t=0.0s\n"
      let part := "con-leche: declined: a mutual block of 3 types (--verified)\n"
      kShape .conLeche (kExit 0 line (receipt "2" ++ stats)) == .accept &&
        kShape .conLeche (kExit 0 line (receipt "120")) == .accept &&
        kShape .conLeche (kExit 0 line (receipt "")) == .crash &&
        kShape .conLeche (kExit 0 line (receipt "2x")) == .crash &&
        kShape .conLeche (kExit 0 line "con-leche: 2 declarations hoisted\n") == .crash &&
        kShape .conLeche (kExit 0 line ((receipt "2").dropEnd 1).copy) == .crash &&
        kShape .conLeche (kExit 1 "" (receipt "2" ++ stats ++ bad)) == .reject &&
        kShape .conLeche (kExit 1 "" (receipt "2")) == .crash &&
        kStatus .conLeche (kExit 2 "" (receipt "2" ++ part)) ==
          .status (.decline "con-leche: declined: a mutual block of 3 types (--verified)") &&
        kShape .conLeche (kExit 0 line part) == .crash),
    ("judge K2/D3: the step's observation first — setup, protocol, a bad or over-cap frame, a " ++
        "contradicting status, a data file, a full tmpfs, a child never started → " ++
        "infrastructure; the deadline → timeout; a signal → crash",
      fun _ =>
      let run (o : FvdepCore.Sandbox.Outcome) (f : KFrame) : KernelRun :=
        ⟨o, f, kText leanAcc, kText "", true, 600⟩
      let ok (c : FvdepCore.Phase.Child) (files : Nat) (full : Bool) : KFrame := .ok c files full
      kShape .lean (run (.setupFailed "bwrap: x") (ok (.exited 0) 0 false)) ==
          .infra .sandboxSetup &&
        kShape .lean (run .protocol (ok (.exited 0) 0 false)) == .infra .sandboxSetup &&
        kStatus .nanoda (run .timedOut .invalid) == .status (.timeout 600) &&
        kShape .lean (run (.exited 0) .invalid) == .infra .io &&
        kShape .lean (run (.exited 0) .overflow) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 1) 0 false)) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 0) 1 false)) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 0) 0 true)) == .infra .io &&
        kStatus .lean (run (.exited 127) (ok (.notStarted "exec failed") 0 false)) ==
          .infra .io "the step did not start: exec failed" &&
        kShape .lean (run (.exited 137) (ok (.signaled 9) 0 false)) == .crash &&
        kShape .lean (run (.exited 0) (ok (.signaled 9) 0 false)) == .infra .io &&
        kShape .lean (run (.exited 0) (ok (.exited 0) 0 false)) == .accept),
    ("judge J1: the stages' stops — a trusted export unread or unreadable = infrastructure, the " ++
        "solution's unreadable export = a statement mismatch with its line; past A the kernel " ++
        "observations in K's order, none when a stage stopped",
      fun _ =>
      let r : Request := { impl := `I.impl, spec := `S.spec, proof := `P.proof, abi := none }
      let go (e1 e2 : Read) : Pre := stages verification "g" "v" r "d1" "d2" e1 e2
      let junk : Read := .ok (kText "x")
      (match (go (.error "gone") junk).obs with
        | [.infra .io d] => d == "the trusted export could not be read: gone"
        | _ => false) &&
        (match (go junk junk).obs with
          | [.infra .io d] => d.startsWith "the trusted export is unreadable: line 1: "
          | _ => false) &&
        !(go junk junk).kernels &&
        (let hdr : Read :=
          .ok
            (kText
              ("{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}," ++
                "\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"g\"," ++
                "\"version\":\"v\"}}}\n"))
        let pre := go hdr junk
        pre.obs == [.statement "d1" "d2" false] &&
          (pre.details.head?.getD "").startsWith "the solution export is unreadable: line 1: ") &&
        (go (.error "gone") junk).details.isEmpty &&
        judgeObs ⟨[.statement "a" "b" false], ["c"], false, 0⟩ "b" [(.lean, .status .accept)] ==
          [.statement "a" "b" false] &&
        judgeObs ⟨[.axioms "b" []], [], true, 0⟩ "b"
            [(.lean, .status .accept), (.conLeche, .infra .io "x"), (.nanoda, .status .reject)] ==
          [.axioms "b" [], .kernel "b" .lean .accept, .infra .io "x", .kernel "b" .nanoda .reject]),
    ("judge K5: the memo answers a key with its first completed answer — one hit + two misses, " ++
        "a distinct invocation (another deadline or identity) misses, a timeout + " ++
        "infrastructure " ++
        "are never kept (the retry runs), a later answer for a kept key changes nothing",
      fun _ =>
      let spec : FvdepCore.Sandbox.Spec := ⟨[], [], 1, 1, []⟩
      let inv (d : Nat) (id : String) : Invocation :=
        ⟨"v/1", "fp", "pin", spec, { deadline := d }, "", id⟩
      let key (d : Nat) (k : FvdepCore.Evidence.Kernel) (e : String) (id : String := "i") :
        ReuseKey := ⟨inv d id, k, e⟩
      let seen (text : String) : FvaRecheck.Observation :=
        observationOf .lean (kExit 0 text "") 1 1
      let acc : Answer := (.status .accept, seen "ok")
      let rej : Answer := (.status .reject, seen "no")
      let read (m : Memo) (k : ReuseKey) : Option (KResult × String) :=
        (m.lookup k).map fun a => (a.1, String.fromUTF8! a.2.out.bytes)
      let m := Memo.ofEvents [(key 60 .lean "e", acc), (key 60 .lean "e", rej)]
      read m (key 60 .lean "e") == some (.status .accept, "ok") &&
        read m (key 60 .nanoda "e") == none &&
        read m (key 60 .lean "f") == none &&
        read m (key 61 .lean "e") == none &&
        read m (key 60 .lean "e" "j") == none &&
        let timedOut : Answer := (.status (.timeout 60), seen "t")
        read (Memo.ofEvents [(key 60 .lean "e", timedOut)]) (key 60 .lean "e") == none &&
        read
            (Memo.ofEvents
              [(key 60 .lean "e", (.infra .io "x", seen "x")), (key 60 .lean "e", acc)])
            (key 60 .lean "e") ==
          some (.status .accept, "ok")),
    ("judge K5b: a kept file answers its own key alone — another deadline, kernel, e2, " ++
        "identity, " ++
        "bind, cap or profile, a cut file, the key respelled, a foreign tag + a stdout that is " ++
        "no " ++
        "accept answer nothing; no file for a reject or a crash",
      fun _ =>
      let spec : FvdepCore.Sandbox.Spec := ⟨[("/t", .sysroot)], [("A", "1")], 1, 1, ["x"]⟩
      let key (d : Nat := 60) (k : FvdepCore.Evidence.Kernel := .lean) (e : String := "e")
        (id : String := "i") (s : FvdepCore.Sandbox.Spec := spec) (cap : Option Nat := none)
        (p : String := "v/1") :
        ReuseKey := ⟨⟨p, "fp", "pin", s, { deadline := d, fileBytes := cap }, "", id⟩, k, e⟩
      let seen (code : Nat) (text : String) : FvaRecheck.Observation :=
        observationOf .lean (kExit code text "") 1 1
      let file (out : String) (tag : String := "fvdep/verdict/1") : ByteArray :=
        FvdepCore.Hash.frame tag [("key", (key).bytes), ("out", out.toUTF8)]
      let respelled :=
        FvdepCore.Hash.frame "fvdep/verdict/1"
          [("key", " ".toUTF8 ++ (key).bytes), ("out", leanAcc.toUTF8)]
      let read (k : ReuseKey) (b : ByteArray) : Option KResult := (keptRead k b).map k.judge
      let good := file leanAcc
      keptWrite key (seen 0 leanAcc) == some good &&
        keptWrite key (seen 1 "Lean default kernel rejects the solution: x\n") == none &&
        keptWrite key (seen 0 "x") == none &&
        read key good == some (.status .accept) &&
        read (key 61) good == none &&
        read (key 60 .conLeche) good == none &&
        read (key 60 .lean "f") good == none &&
        read (key 60 .lean "e" "j") good == none &&
        read (key 60 .lean "e" "i" { spec with ro := [("/u", .sysroot)] }) good == none &&
        read (key 60 .lean "e" "i" { spec with ro := [("/t", .step)] }) good == none &&
        read (key 60 .lean "e" "i" { spec with env := [("A", "2")] }) good == none &&
        read (key 60 .lean "e" "i" spec (some 5)) good == none &&
        read (key 60 .lean "e" "i" spec none "v/2") good == none &&
        read key respelled == none &&
        read key (good.extract 0 (good.size - 1)) == none &&
        read key (file leanAcc "fvdep/step/1") == none &&
        read key (file "x") == none &&
        read key .empty == none),
    ("judge J4: a kernel's own line = the first nonblank line of stderr, else of stdout, cut in " ++
        "bytes before decoding (a later invalid byte never re-decodes it), capped",
      fun _ =>
      let line (out err : String) : String := kernelLine (kText out) (kText err)
      let notes := "con-leche: stats: a\ncon-leche: stats: b\n"
      line "out line\n" "" == "out line" &&
        line "o\n" "\n  \nerr line\nmore" == "err line" &&
        line "" "" == "(no output)" &&
        line "" (notes ++ "con-leche: invalid: c\n") == "con-leche: invalid: c" &&
        line "o\n" "con-leche: stats: a\n" == "o" &&
        kernelLine .empty ((kText "e π\n").push 0xff) == "e π" &&
        kernelLine ((kText "o π\n").push 0xff) .empty == "o π" &&
        line "" (String.ofList (List.replicate 2000 'z')) ==
          String.ofList (List.replicate 1021 'z') ++ "..."),
    ("judge K1: each kernel's argv + the step's layout (toolchain, helper, staged e2 + config; " ++
        "`LEAN_ABORT_ON_PANIC=1` alone; the helper's per-file cap)",
      fun _ =>
      let e2 := "/fvaRecheck/src/export"
      kernelArgv 2 .lean == ["/fvdep/sysroot/bin/leanchecker", "--from-export", e2] &&
        kernelArgv 3 .conLeche == ["/fvdep/sysroot/bin/con-leche", "--verified", "--jobs=3", e2] &&
        kernelArgv 2 .nanoda ==
          ["/fvdep/sysroot/bin/nanoda_bin", "/fvaRecheck/src/nanoda.config"] &&
        kernelSpec "/t" "/h" "/x" {} 1 .lean ==
          { ro := [("/t", .sysroot), ("/h", .step), ("/x", .src), ("/x", .recheck)]
            env := [("LEAN_ABORT_ON_PANIC", "1")]
            workBytes := 1073741824
            tmpBytes := 268435456
            argv :=
              ["--file-bytes", "134217728", "--", "/fvdep/sysroot/bin/leanchecker", "--from-export",
                e2] }),
    ("judge K3: NanoDa's config = canonical J: the staged export, the allowlist, strict axioms, " ++
        "the threads, both extensions, no stdin",
      fun _ =>
      String.fromUTF8! (nanodaConfig ["propext", "Classical.choice", "Quot.sound"] 2) ==
        "{\"export_file_path\":\"/fvaRecheck/src/export\",\"nat_extension\":true," ++
          "\"num_threads\":2,\"permitted_axioms\":[\"propext\",\"Classical.choice\"," ++
          "\"Quot.sound\"],\"string_extension\":true,\"unpermitted_axiom_hard_error\":true," ++
          "\"use_stdin\":false}"),
    ("judge V1: the profile's kernels in U2's order, each step under its own deadline; " ++
        "its text = canonical J (decode then print = the same bytes)",
      fun _ =>
      let p :=
        { verification with
          step :=
            { verification.step with
              deadline := 5, workBytes := 77 } }
      FvdepCore.Evidence.kernels.map (fun k => (verification.kernel k).threads) == [1, 2, 2] &&
        (p.limits .conLeche).deadline == (p.kernel .conLeche).deadline &&
        (p.limits .nanoda).workBytes == 77 &&
        match FvdepCore.Json.decode (FvdepCore.Json.print verification.toJson) with
        | .ok v => (FvdepCore.Json.print v).data == (FvdepCore.Json.print verification.toJson).data
        | .error _ => false),
    ("judge K4: the pins — T1's fingerprint first, then each kernel binary in U2's order; a " ++
        "stub's own pin skipped (D3), never the fingerprint",
      fun _ =>
      let p := verification
      let pin (k : FvdepCore.Evidence.Kernel) : Option String := some (p.kernel k).sha256
      let lc := "437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0"
      pinCheck p p.fingerprint pin == none &&
        pinCheck p "ab" pin ==
          some
            ("the toolchain fingerprint is ab; the verification profile pins " ++ p.fingerprint) &&
        pinCheck p p.fingerprint (fun k => if k == .conLeche then some "cd" else pin k) ==
          some
            ("the kernel binary bin/con-leche has SHA-256 cd; the verification profile pins " ++
              "4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06") &&
        pinCheck p p.fingerprint (fun k => if k == .conLeche then pin k else some "ef") ==
          some
            ("the kernel binary bin/leanchecker has SHA-256 ef; the verification profile pins " ++
              lc) &&
        pinCheck p p.fingerprint (fun k => if k == .lean then none else pin k) == none &&
        pinCheck p p.fingerprint (fun _ => none) == none &&
        (pinCheck p "ab" fun _ => none).isSome &&
        p.fingerprint == "d6ee3fd1c7c12ed735596ce837f62b5ef982ddf6f4512c7bf7978c9d9dd90bbd"),
    ("judge K1/K2: U5's frame → K2's view (the child, the files it carried, either tmpfs full); " ++
        "both streams whole exactly when no byte was dropped",
      fun _ =>
      let st (c : FvdepCore.Phase.Child) (w t : Bool) : FvdepCore.Step.Status := ⟨c, w, t, 0⟩
      let o (r : FvdepIO.Sandbox.Received) (out : FvdepIO.Sandbox.Retained) :
        FvdepIO.Sandbox.Observation :=
        { outcome := .exited 0, stdout := out, stderr := {}, frame := r }
      let whole : FvdepIO.Sandbox.Retained := { head := kText "ab", total := 2 }
      let cut : FvdepIO.Sandbox.Retained := { head := kText "a", tail := kText "b", total := 3 }
      FvdepIO.Judge.kframeOf (.ok ⟨st (.exited 0) false false, []⟩) == .ok (.exited 0) 0 false &&
        FvdepIO.Judge.kframeOf (.ok ⟨st (.signaled 9) false true, [("x", .empty)]⟩) ==
          .ok (.signaled 9) 1 true &&
        FvdepIO.Judge.kframeOf (.ok ⟨st (.exited 1) true false, []⟩) == .ok (.exited 1) 0 true &&
        FvdepIO.Judge.kframeOf .overflow == .overflow &&
        FvdepIO.Judge.kframeOf .invalid == .invalid &&
        (FvdepIO.Judge.kernelRunOf 7 (o .invalid whole)).whole &&
        !(FvdepIO.Judge.kernelRunOf 7 (o .invalid cut)).whole &&
        (FvdepIO.Judge.kernelRunOf 7 (o .invalid cut)).stdout.data == (kText "ab").data &&
        (FvdepIO.Judge.kernelRunOf 7 (o .invalid cut)).deadline == 7 &&
        !(FvdepIO.Judge.kernelRunOf 7 { o .invalid whole with stderr := cut }).whole)]

/-- `n` constants + an axiom, each constant's value = a use of the next inside two expression
records of its own: a walk over it scans `2 * n + 1` expressions, two new ones a constant. -/
def gLine (n : Nat) : FvdepCore.Judge.View :=
  let name (i : Nat) : String := s!"c{i}"
  let link (i : Nat) : List ExprF := [.const (i + 2) [], .app (1 + 2 * i) 0]
  let decl (i : Nat) : DeclF := .defn [] .abbrev [] (i + 1) .safe 0 (2 + 2 * i)
  FvdepCore.Judge.viewOf
    { names := (.anonymous :: (List.range (n + 1)).map fun i => .str .anonymous (name i)).toArray
      rawNames := (none :: (List.range (n + 1)).map fun i => some (.str 0 (name i))).toArray
      rawExprs := (.sort 0 :: (List.range n).flatMap link).toArray
      rawDecls := ((List.range n).map decl ++ [DeclF.axiom false [] (n + 1) 0]).toArray }

def ioCases : List (String × IO Bool) :=
  [("judge G at growth scale: a closure of 100,000 constants, each with expressions of its own, " ++
        "is " ++
        "walked (G3) + its proof side read (G6) within 10 s (a copy of the scanned set at each " ++
        "constant takes minutes)",
      do
      let n := 100000
      let v ← IO.lazyPure fun _ => gLine n
      let t0 ← IO.monoMsNow
      let g ←
        IO.lazyPure fun _ =>
            let (o, w) :=
              FvdepCore.Judge.graphWalk v v (101 * n)
                { todo := [`c0], checked := {}, order := [], seen := {}, fuel := 100 * n,
                  memo := {} }
            (o == .matched, w.order.length, w.seen.size)
      let p ←
        IO.lazyPure fun _ =>
            let (o, w) :=
              FvdepCore.Judge.proofWalk v (101 * n)
                { todo := [`c0], checked := {}, axioms := [], seen := {}, fuel := 100 * n }
            (o == .matched, w.axioms, w.seen.size)
      let ms := (← IO.monoMsNow) - t0
      return g == (true, n + 1, 2 * n + 1) && p == (true, [`c100000], 2 * n + 1) && ms ≤ 10000),
    ("sandbox: an invalid step limit refuses before any spawn (the run names the limit, never " ++
        "bwrap)",
      do
      match ← FvdepIO.Sandbox.run "/nonexistent/bwrap" ⟨[], [], 1, 1, []⟩ { deadline := 0 } with
      | .error e =>
        return e == "the step limits are invalid: the step deadline is 0 s"
      | .ok _ =>
        return false),
    ("judge: fvdep's reader = Lean's own reader (`LeanExport.parseStream`) on every accepted " ++
        "export-decode corpus input, every field (U7 X9)",
      do
      let dev := (← IO.currentDir) / ".lake" / "build" / "bin" / "fvdep-dev"
      let dir : System.FilePath := ".." / "tests" / "fuzz" / "export-decode"
      let paths := ((← dir.readDir).map (·.path.toString)).qsort (· < ·)
      let o ← IO.Process.output { cmd := dev.toString, args := #["export", "compare"] ++ paths }
      let lines := o.stdout.splitOn "\n"
      return o.exitCode == 0 && (lines.filter (·.startsWith "same ")).length ≥ 10 &&
          (lines.filter (·.startsWith "differ ")).isEmpty),
    ("judge V2: `docs/verification-profile.json` = the profile's persisted form; it pins the " ++
        "implementation profile's recorded freeze (`docs/profile-freeze.txt`)",
      do
      let file ← IO.FS.readBinFile (".." / "docs" / "verification-profile.json")
      let freeze ← IO.FS.readFile (".." / "docs" / "profile-freeze.txt")
      return file.data == verification.text.data &&
          freeze ==
            FvdepCore.Profile.profileId ++ " " ++ verification.implementationFreeze ++ "\n"),
    ("judge V1: the profile's `fvaRecheck` = the package this binary holds (its sources' key) + " ++
        "the manifest's entry (tag + commit)",
      do
      let manifest ← IO.FS.readFile "lake-manifest.json"
      let r := verification.recheck
      let has (s : String) : Bool := (manifest.splitOn s).length == 2
      return r.sources == FvaRecheck.sourceKey && has s!"\"rev\": \"{r.commit}\"" &&
          has s!"\"inputRev\": \"{r.tag}\""),
    ("judge K1: a kernel step's exception = that kernel's infrastructure; the next kernels " ++
        "still run (an injected runner: the first step throws, the others accept)",
      do
      let calls ← IO.mkRef 0
      let step : FvdepIO.Judge.StepRunner := fun spec _ => do
        calls.modify (· + 1)
        if (← calls.get) == 1 then
          throw (IO.userError "poll: injected")
        if spec.argv.any (·.endsWith "con-leche") then
          return .ok (kObserved "con-leche: accepted 1 declarations (--verified)\n")
        return .ok (kObserved "")
      let f ← kFixture
      let rs ← tryCatch (some <$> (f.phase step "w" "a" (← IO.mkRef []))) fun _ => pure none
      IO.FS.removeDirAll f.dir
      return (← calls.get) == 3 &&
          match rs with
          | some (.ok [a, b, c]) =>
            a.kernel == .lean && a.result.shape == .infra .io && b.kernel == .conLeche &&
              b.result == .status .accept &&
              b.peakKiB == 7 &&
              c.kernel == .nanoda &&
              c.result == .status .accept
          | _ => false),
    ("judge K5: one command's memo — a second phase on the same e2 (other host directories) " ++
        "starts no step for a recorded answer + reruns the unrecorded timeout; another e2 or " ++
        "another deadline misses",
      do
      let calls ← IO.mkRef 0
      let step : FvdepIO.Judge.StepRunner := fun spec _ => do
        calls.modify (· + 1)
        if spec.argv.any (·.endsWith "con-leche") then
          return .ok (kObserved "con-leche: accepted 1 declarations (--verified)\n")
        if spec.argv.any (·.endsWith "nanoda_bin") then
          return .ok { kObserved "" with outcome := .timedOut }
        return .ok (kObserved FvdepCore.Judge.leanAccept)
      let f ← kFixture
      let memo ← IO.mkRef []
      let go (g : KFixture) (work which : String) :
        IO
          (Except (FvdepCore.Evidence.Infra × String) (List FvdepIO.Judge.KernelOut) × Nat × Nat) :=
        do
        let r ← g.phase step work which memo
        return (r, ← calls.get, (← memo.get).length)
      let (a, n1, m1) ← go f "w" "a"
      let (b, n2, m2) ← go f "w2" "a"
      let (_, n3, m3) ← go f "w" "b"
      let sooner := { f.profile with lean := { f.profile.lean with deadline := 61 } }
      let (_, n4, m4) ← go { f with profile := sooner } "w" "a"
      IO.FS.removeDirAll f.dir
      let shape (r : Except (FvdepCore.Evidence.Infra × String) (List FvdepIO.Judge.KernelOut)) :
        Bool :=
        match r with
        | .ok xs =>
          xs.map (·.kernel) == FvdepCore.Evidence.kernels &&
            xs.map (·.result.shape) == [.accept, .accept, .timeout f.profile.nanoda.deadline]
        | .error _ => false
      return (n1, m1) == (3, 2) && (n2, m2) == (4, 2) && (n3, m3) == (7, 4) && (n4, m4) == (9, 5) &&
          shape a &&
          shape b),
    ("judge K5b: a second command (its own memo) over the same e2 starts no step; another e2 or " ++
        "deadline runs; a stale file under the key's name + a cut one run every kernel again; a " ++
        "crash is never kept",
      do
      let calls ← IO.mkRef 0
      let told ← IO.mkRef false
      let lean ← IO.mkRef FvdepCore.Judge.leanAccept
      let step : FvdepIO.Judge.StepRunner := fun spec _ => do
        calls.modify (· + 1)
        if spec.argv.any (·.endsWith "con-leche") then
          return .ok (kObserved "con-leche: accepted 1 declarations (--verified)\n")
        if spec.argv.any (·.endsWith "nanoda_bin") then
          return .ok (kObserved "")
        return .ok (kObserved (← lean.get))
      let f ← kFixture
      let store : FvdepIO.Judge.Store := ⟨f.dir / "verdict" / "v1", told⟩
      let files : IO (Array System.FilePath) := do
        match ← store.dir.readDir.toBaseIO with
        | .ok es =>
          return es.map (·.path)
        | .error _ =>
          return #[]
      let go (g : KFixture) (which : String) : IO (Nat × Bool × Nat × Option (List KShape)) := do
        calls.set 0
        told.set false
        let r ← g.phase step "w" which (← IO.mkRef []) (some store)
        return (← calls.get, ← told.get, (← files).size, r.toOption.map (·.map (·.result.shape)))
      let accepts := some [KShape.accept, .accept, .accept]
      let first ← go f "a"
      let ofA ← files
      let again ← go f "a"
      let other ← go f "b"
      let some ofB := (← files).find? (!ofA.contains ·) | return false
      let sooner := { f.profile with lean := { f.profile.lean with deadline := 61 } }
      let late ← go { f with profile := sooner } "a"
      for p in ofA do
        IO.FS.writeBinFile p (← IO.FS.readBinFile ofB)
      let stale ← go f "a"
      for p in ofA do
        let b ← IO.FS.readBinFile p
        IO.FS.writeBinFile p (b.extract 0 (b.size - 1))
      let cut ← go f "a"
      lean.set "x"
      let crash ← go f "c"
      let crash2 ← go f "c"
      IO.FS.removeDirAll f.dir
      let crashed := some [KShape.crash, .accept, .accept]
      return first == (3, false, 3, accepts) && again == (0, true, 3, accepts) &&
          other == (3, false, 6, accepts) &&
          late == (1, true, 7, accepts) &&
          stale == (3, false, 7, accepts) &&
          cut == (3, false, 7, accepts) &&
          crash == (3, false, 9, crashed) &&
          crash2 == (1, true, 9, crashed)),
    ("judge K4: the pins in K4's order while acquired — T1's fingerprint first, then each " ++
        "kernel binary hashed + compared in turn (a mismatch named before a later missing binary)",
      do
      let dir ← IO.FS.createTempDir
      IO.FS.createDirAll (dir / "bin")
      IO.FS.writeFile (dir / "bin" / "leanchecker") "a"
      IO.FS.writeFile (dir / "bin" / "nanoda_bin") "c"
      let ha := FvdepCore.Hash.hex (FvdepIO.Hash.sha256 "a".toUTF8)
      let p :=
        { verification with
          fingerprint := "fp", lean := { verification.lean with sha256 := "00" } }
      let never : FvdepIO.Judge.StepRunner := fun _ _ => throw (IO.userError "no step")
      let e2 := dir / "e2"
      IO.FS.writeFile e2 "{}"
      let f ← kFixture
      let go (fp : String) :
        IO (Except (FvdepCore.Evidence.Infra × String) (List FvdepIO.Judge.KernelOut)) := do
        FvdepIO.Judge.runWith never f.tools dir (dir / "h") (dir / "src") fp p e2 "" []
            (← IO.mkRef [])
      let r1 ← go "fp"
      let r2 ← go "other"
      IO.FS.removeDirAll f.dir
      IO.FS.removeDirAll dir
      let want1 :=
        "the kernel binary bin/leanchecker has SHA-256 " ++ ha ++
          "; the verification profile pins 00"
      return (match r1 with
          | .error (.toolMissing, d) => d == want1
          | _ => false) &&
          match r2 with
          | .error (.toolMissing, d) => d.startsWith "the toolchain fingerprint is other"
          | _ => false),
    ("judge J1: an export read against its phase's digest — the recorded digest = its bytes', " ++
        "else the read fails naming both; J3's trusted roots = phase 1's but the implementation",
      do
      let dir ← IO.FS.createTempDir
      IO.FS.writeFile (dir / "e.ndjson") "{}\n"
      let h := FvdepCore.Hash.hex (FvdepIO.Hash.sha256 "{}\n".toUTF8)
      let good ← FvdepIO.Judge.readExport (dir / "e.ndjson") h
      let bad ← FvdepIO.Judge.readExport (dir / "e.ndjson") "00"
      let gone ← FvdepIO.Judge.readExport (dir / "none.ndjson") h
      IO.FS.removeDirAll dir
      let r : Request :=
        { impl := `I.impl
          spec := `S.spec
          proof := `P.proof
          abi := some `A.shape }
      return (match good with
          | .ok b => b.data == "{}\n".toUTF8.data
          | .error _ => false) &&
          (match bad with
          | .error d => d == s!"e.ndjson has SHA-256 {h}; its phase recorded 00"
          | .ok _ => false) &&
          (match gone with
          | .error _ => true
          | .ok _ => false) &&
          exportRoots1 r ==
            [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq, `I.impl, `S.spec, `A.shape] ++
              mandatory.drop 4 &&
          exportRoots2 r ==
            [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `P.proof] ++ mandatory.drop 4 &&
          trustedRoots r == (exportRoots1 r).filter (· != `I.impl) &&
          !(trustedRoots r).contains `I.impl &&
          (trustedRoots r).contains `A.shape),
    ("judge J1: an export read stops at its cap — `cap` bytes read whole, a `cap + 1`-th byte " ++
        "= over the cap, no size looked up first (what is read is what is judged)",
      do
      let dir ← IO.FS.createTempDir
      IO.FS.writeFile (dir / "e.ndjson") "12345"
      let h := FvdepCore.Hash.hex (FvdepIO.Hash.sha256 "12345".toUTF8)
      let fits ← FvdepIO.Judge.readCapped (dir / "e.ndjson") 5
      let over ← FvdepIO.Judge.readCapped (dir / "e.ndjson") 4
      let read ← FvdepIO.Judge.readExport (dir / "e.ndjson") h 4
      let whole ← FvdepIO.Judge.readExport (dir / "e.ndjson") h 5
      IO.FS.removeDirAll dir
      return (match fits with
          | .ok b => b.data == "12345".toUTF8.data
          | .error _ => false) &&
          (match over with
          | .error d => d == "e.ndjson passes the export cap of 4 bytes"
          | .ok _ => false) &&
          (match read with
          | .error d => d == "e.ndjson passes the export cap of 4 bytes"
          | .ok _ => false) &&
          match whole with
          | .ok b => b.size == 5
          | .error _ => false),
    ("judge C1: the profile's canary digest = the SHA-256 of `tests/canaries/MANIFEST.tsv` " ++
        "(the raw controls' pins + their expected vectors)",
      do
      let b ← IO.FS.readBinFile (".." / "tests" / "canaries" / "MANIFEST.tsv")
      return FvdepCore.Hash.hex (FvdepIO.Hash.sha256 b) == verification.canaries),
    ("judge K4: fvdep's toolchain = the profile's pins " ++
        "(the three kernel binaries + T1's fingerprint; on every host the gate runs: vflab + CI)",
      do
      let (rc, ls) ← kSeam #["pins"]
      return rc == 0 && ls == ["pins hold"]),
    ("judge D3: stub kernels through U5's runner — exact accepts → accept ×3 under " ++
        "SIMULATION; a signal, a rejection, the deadline, a decline, extra output each judged; " ++
        "every kernel runs",
      do
      let dir ← IO.FS.createTempDir
      let e2 := dir / "e2.ndjson"
      IO.FS.writeFile e2 "{}\n"
      let lc ← kStub dir "lc" "printf 'Lean default kernel accepts the solution\\n'"
      let cl ←
        kStub dir "cl"
            ("echo 'con-leche: stats: peak RSS 0.02 GiB' >&2; " ++
              "printf 'con-leche: accepted 3 declarations (--verified)\\n'")
      let nd ← kStub dir "nd" "exit 0"
      let stubs (a b c : System.FilePath) : Array String :=
        #["--kernel-binary", s!"lean={a}", "--kernel-binary", s!"con-leche={b}", "--kernel-binary",
          s!"nanoda={c}"]
      let (rc1, ls1) ← kSeam (#["kernels", e2.toString] ++ stubs lc cl nd)
      let sig ← kStub dir "sig" "kill -9 $$"
      let rej ← kStub dir "rej" "echo 'con-leche: invalid: type mismatch t=0.0s' >&2; exit 1"
      let slow ← kStub dir "slow" "sleep 300"
      let (rc2, ls2) ←
        kSeam
            (#["kernels", e2.toString] ++ stubs sig rej slow ++
              #["--limit", "kernel.nanoda.deadline=5"])
      let extra ← kStub dir "extra" "printf 'Lean default kernel accepts the solution\\nx\\n'"
      let dec ← kStub dir "dec" "echo 'con-leche: not implemented yet: nested t=0.1s' >&2; exit 2"
      let err ← kStub dir "err" "echo note >&2; exit 0"
      let (rc3, ls3) ← kSeam (#["kernels", e2.toString] ++ stubs extra dec err)
      IO.FS.removeDirAll dir
      let sim :=
        "SIMULATION (overrides: --kernel-binary lean, --kernel-binary con-leche, " ++
          "--kernel-binary nanoda"
      return rc1 == 0 &&
          ls1 ==
            [sim ++ ")", "kernel lean accept", "kernel con-leche accept", "kernel nanoda accept"] &&
          rc2 == 1 &&
          ls2 ==
            [sim ++ ", --limit kernel.nanoda.deadline)", "kernel lean crash",
              "kernel con-leche reject", "kernel nanoda timeout 5"] &&
          rc3 == 1 &&
          ls3 ==
            [sim ++ ")", "kernel lean crash",
              "kernel con-leche decline con-leche: not implemented yet: nested",
              "kernel nanoda crash"]),
    ("judge D3: a stub that never starts, one writing a data file → infrastructure (exit 2), " ++
        "the other kernel still runs; a staged copy is the bytes given; K4 inside the phase: " ++
        "a real binary off its pin → infrastructure before any step, a stub's own pin skipped",
      do
      let dir ← IO.FS.createTempDir
      let e2 := dir / "e2.ndjson"
      IO.FS.writeFile e2 "{}\n"
      let bad ← kStub dir "bad" "exit 0"
      IO.FS.writeFile bad "#!/nonexistent/sh\nexit 0\n"
      let file ←
        kStub dir "file"
            ("mkdir -p /fvdep/work/out && printf x > /fvdep/work/out/x; " ++
              "printf 'con-leche: accepted 1 declarations (--verified)\\n'")
      let nd ← kStub dir "nd" "test \"$(cat /fvaRecheck/src/export)\" = '{}' || exit 9"
      let (rc, ls) ←
        kSeam
            #["kernels", e2.toString, "--kernel-binary", s!"lean={bad}", "--kernel-binary",
              s!"con-leche={file}", "--kernel-binary", s!"nanoda={nd}"]
      let (rc2, ls2) ←
        kSeam
            #["kernels", e2.toString, "--kernel-binary", s!"nanoda={nd}", "--e2-digest",
              String.ofList (List.replicate 64 '0')]
      let (rc4, ls4) ←
        kSeam #["kernels", e2.toString, "--kernel-binary", s!"nanoda={nd}", "--pin", "con-leche=00"]
      let lc ← kStub dir "lc" "printf 'Lean default kernel accepts the solution\\n'"
      let cl ← kStub dir "cl" "printf 'con-leche: accepted 3 declarations (--verified)\\n'"
      let (rc5, ls5) ←
        kSeam
            #["kernels", e2.toString, "--kernel-binary", s!"lean={lc}", "--kernel-binary",
              s!"con-leche={cl}", "--kernel-binary", s!"nanoda={nd}", "--pin", "lean=00"]
      IO.FS.removeDirAll dir
      return rc4 == 2 &&
          ls4 ==
            ["SIMULATION (overrides: --kernel-binary nanoda, --pin con-leche)",
              "infra tool_missing: the kernel binary bin/con-leche has SHA-256 " ++
                (verification.kernel .conLeche).sha256 ++
                "; the verification profile pins 00"] &&
          rc5 == 0 &&
          ls5.getLast? == some "kernel nanoda accept" &&
          ls5.length == 4 &&
          rc2 == 2 &&
          ls2 ==
            ["SIMULATION (overrides: --kernel-binary nanoda)",
              "infra io: the export could not be staged: the staged copy is off its sha256"] &&
          rc == 2 &&
          ls.length == 4 &&
          (ls.getD 1 "").startsWith "kernel lean infra io the step did not start: " &&
          ls.getD 2 "" == "kernel con-leche infra io the kernel step wrote a file" &&
          ls.getD 3 "" == "kernel nanoda accept")]

end JudgeX
