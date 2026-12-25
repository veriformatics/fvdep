import FvdepCore.Admit.Wire
import FvdepIO.CompiledCode
import Lean

/-! U7 Part B B4a's observation driver, its environment queries (residue `observe-driver`: the
toolchain's `importModules`, `Kernel.check`, `Kernel.isDefEq` + environment lookups inside the
step): the answers to a request over an environment — the queries `FvdepIO.Index.observe` runs in
process for `fvdep index` (kinds, safety, marks, V5's type, V6's defeq, C2's certificate + record
fields), here inside the observation step. The driver embeds this text; `run` = its `main`. -/

namespace FvdepIO.Observe

open Lean FvdepCore.Admit FvdepCore.Index.Rules

def kindOf : ConstantInfo → DKind
  | .defnInfo _ => .defn
  | .thmInfo _ => .thm
  | .axiomInfo _ => .axiom
  | .opaqueInfo _ => .opaque
  | .quotInfo _ => .quot
  | .inductInfo _ => .induct
  | .ctorInfo _ => .ctor
  | .recInfo _ => .recursor

def safetyOf (ci : ConstantInfo) : DSafety :=
  if ci.isUnsafe then .unsafe else if ci.isPartial then .partial else .safe

/-- A constant's module of origin (`.anonymous` when the environment names none);
`header.moduleNames` = a map over every module, computed at each use. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind fun i => env.header.modules[i.toNat]?.map (·.module)).getD
    .anonymous

/-- (a): a name's answer (`none` = absent; `reach` = `CompiledCode.csimpReach env`). -/
def nameAnswer (env : Environment) (reach : NameMap Name) (n : Name) : Option NameAnswer :=
  (env.find? n).map fun ci =>
    { module := moduleOf env n
      kind := kindOf ci
      safety := safetyOf ci
      implementedBy := !(CompiledCode.swaps env reach n).isEmpty
      isExtern := isExtern env n
      isNoncomputable := isNoncomputable env n
      companion :=
        (env.find? (.str n "_unsafe_rec")).map fun c =>
          (moduleOf env c.name, kindOf c, safetyOf c) }

/-- (b): V5's class of `shape spec`'s kernel type (`none` = ill-typed). -/
def abiAnswer (env : Environment) (p : Name × Name) : AbiType :=
  AbiType.classOf <|
    match Kernel.check env {} (.app (.const p.1 []) (.const p.2 [])) with
    | .ok t => some t
    | .error _ => none

/-- (c): V6, the two specs' types kernel-defeq (`none` = a spec absent). -/
def compatAnswer (env : Environment) (p : Name × Name) : Option Bool :=
  match env.find? p.1, env.find? p.2 with
  | some x, some y =>
    some <|
      match Kernel.isDefEq env {} x.type y.type with
      | .ok r => r
      | .error _ => false
  | _, _ => none

/-- (d): C2's certificate of list constant `c`: the literal its table denotes type-checks at `c`'s
type + is defeq to `c` (synchronous kernel API: Lean 4.35's `addDecl` logs a rejection, it never
throws). -/
def certAnswer (env : Environment) (x : Name × List Node) : Bool :=
  match literal x.2 with
  | none => false
  | some lit =>
    match env.find? x.1, Kernel.check env {} lit with
    | some ci, .ok ty =>
      (match Kernel.isDefEq env {} ty ci.type with
        | .ok true => true
        | _ => false) &&
        match Kernel.isDefEq env {} lit (.const x.1 []) with
        | .ok true => true
        | _ => false
    | _, _ => false

/-- (e): a record type's fields as the environment declares them (`none` = not a structure). -/
def recordAnswer (env : Environment) (t : Name) : Option (List String) :=
  if isStructure env t then some ((getStructureFields env t).toList.map toString) else none

/-- Every answer to `q` over `env`, under request digest `d`. -/
def answers (env : Environment) (q : Questions) (d : String) : Answers :=
  { request := d
    names := q.names.map (nameAnswer env (CompiledCode.csimpReach env))
    abi := q.abi.map (abiAnswer env)
    compat := q.compat.map (compatAnswer env)
    certificate := q.certificate.map (certAnswer env)
    records := q.records.map (recordAnswer env) }

/-- The driver's `main`: `request.json` (cwd) read back exactly, the library imported at run time
(the step's `LEAN_PATH` = the frozen view; no initializer runs: `withImporting` cleared the flag
after the frontend's own import), the answers printed as canonical J to `out`. -/
def run (d : String) (out : System.FilePath) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile "request.json"
  let some q := readQuestions bytes
    |
    do
      IO.eprintln "observe: request.json is not a canonical fvdep/observe-request/1 document"
      return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Fvdep }, { module := `FvdepPreview }] {}
  IO.FS.writeBinFile out (FvdepCore.Json.print (answers env q d).toJson)
  return 0

end FvdepIO.Observe
