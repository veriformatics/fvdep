import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.LCNF.Util

/-! Whether a constant's compiled code can be other than its term's (residues `lean-env` +
`observe-driver`: the mark `implementedBy` of U4 C2's facts + U7 B4a's answers; the ledger's L5):
`@[implemented_by]`, `@[init]`, `@[csimp]`. The readers add `@[extern]`, the safety + kind marks +
a hand-written `_unsafe_rec`. The observation step embeds this text. -/

namespace FvdepIO.CompiledCode

open Lean

/-- `c`'s value at run time is what an IO action returns (`@[init act]`), or `c` itself runs at
startup (`@[init]`); `builtin_init` alike. -/
def initialized (env : Environment) (c : Name) : Bool := hasInitAttr env c || isIOUnitInitFn env c

/-- Lean's own implementation of a constructor index: from 4.36 on it declares, for an inductive
type `T`, `T.ctorIdx` (each constructor to its position) with `T.ctorIdx._impl`, which reads the
object's tag. The pair stands for every inductive type, as `T.casesOn`'s code does: trusted with the
compiler. Never the names alone: every part of the generator's (`mkCtorIdx`) terms that decides
their value, under its own conditions — two or more constructors + no built-in runtime type (a tag
says nothing of the others), one binder per parameter + index + the value, the value itself the
major premise + each constructor's position its alternative; the motive, parameters + indices given
to `T.casesOn` stay unread (the alternatives are literals). `T.ctorIdx._impl` compiled from its own
term (no mark of its own; the compiler reads a hand-written `T.ctorIdx._impl._unsafe_rec` in its
place). -/
def ctorIdxPair (env : Environment) (c impl : Name) : Bool :=
  match c with
  | .str t "ctorIdx" =>
    match env.find? t, env.find? c, env.find? impl with
    | some (.inductInfo T), some (.defnInfo d), some (.defnInfo i) =>
      let binders := T.numParams + T.numIndices + 1
      let major := T.numParams + 1 + T.numIndices
      let body := d.value.getLambdaBody
      let args := body.getAppArgs
      let readsTag :=
        match i.value.getLambdaBody with
        | .app (.app (.const ``getObjTagNat _) _) (.bvar 0) => true
        | _ => false
      impl == c.str "_impl" && i.type == d.type && 1 < T.ctors.length &&
        !Compiler.LCNF.isRuntimeBuiltinType t &&
        (Compiler.getImplementedBy? env impl).isNone &&
        !isExtern env impl &&
        !initialized env impl &&
        (env.find? (impl.str "_unsafe_rec")).isNone &&
        i.value.getNumHeadLambdas == binders &&
        readsTag &&
        d.value.getNumHeadLambdas == binders &&
        body.getAppFn.isConstOf (t.str "casesOn") &&
        args.size == major + 1 + T.ctors.length &&
        args[major]? == some (.bvar 0) &&
        (args.toList.drop (major + 1)).map (·.getLambdaBody) ==
          (List.range T.ctors.length).map mkRawNatLit
    | _, _, _ => false
  | _ => false

/-- `c` carries `@[implemented_by]` + the constant it names is not Lean's own constructor index of
`c`. -/
def replaced (env : Environment) (c : Name) : Bool :=
  (Compiler.getImplementedBy? env c).any fun impl => !ctorIdxPair env c impl

/-- The toolchain's modules: trusted with the compiler. -/
def ofToolchain (m : Name) : Bool := [`Init, `Std, `Lean, `Lake].contains m.getRoot

/-- The modules whose code a `@[csimp]` theorem from outside the toolchain can change, each with one
such theorem: the module declares it, or imports, through any modules, one that does (the compiler
puts the theorem's right side for its left in every definition compiled after it, whatever constant
the left side is; the right side's own marks go unread). Read from each module's entries, `scoped`
ones included; a `local` one leaves none: the gate's source rule (`FvdepLedger.Source`) + U6's
barrier refuse it. -/
def csimpReach (env : Environment) : NameMap Name :=
  env.header.moduleNames.zipIdx.foldl (init := {}) fun reach (m, i) =>
    if ofToolchain m then reach
    else
      let own :=
        (Compiler.CSimp.ext.ext.getModuleEntries env i)[0]?.map fun
          | .global e | .scoped _ e => e.thmName
      let imported :=
        env.header.moduleData[i]?.bind fun d => d.imports.findSome? fun x => reach.find? x.module
      match own <|> imported with
      | some t => reach.insert m t
      | none => reach

/-- Why `c`'s compiled code can be other than its term's (`reach` = `csimpReach env`); none = it is
the term's. -/
def swaps (env : Environment) (reach : NameMap Name) (c : Name) : List String :=
  let theoremOf :=
    (env.getModuleIdxFor? c).bind fun i =>
      env.header.modules[i.toNat]?.bind fun m => reach.find? m.module
  (if replaced env c then ["@[implemented_by]"] else []) ++
    (if initialized env c then ["@[init]"] else []) ++
    theoremOf.toList.map fun t => s!"in reach of @[csimp] {t}"

end FvdepIO.CompiledCode
