import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.LCNF.Util

/-! Whether a constant's compiled code is another constant's (residues `lean-env` +
`observe-driver`: the mark `implemented_by` of U4 C2's facts + U7 B4a's answers; the ledger's L5).
The observation step embeds this text. -/

namespace FvdepIO.CompiledCode

open Lean

/-- Lean's own implementation of a constructor index: from 4.36 on it declares, for an inductive
type `T`, `T.ctorIdx` (each constructor to its position) with `T.ctorIdx._impl`, which reads the
object's tag. The pair stands for every inductive type, as `T.casesOn`'s code does: trusted with the
compiler. Never the names alone: every part of the generator's (`mkCtorIdx`) terms that decides
their value, under its own conditions — two or more constructors + no built-in runtime type (a tag
says nothing of the others), one binder per parameter + index + the value, the value itself the
major premise + each constructor's position its alternative; the motive, parameters + indices given
to `T.casesOn` stay unread (the alternatives are literals). `T.ctorIdx._impl` compiled from its own
term (the compiler reads a hand-written `T.ctorIdx._impl._unsafe_rec` in its place). -/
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

end FvdepIO.CompiledCode
