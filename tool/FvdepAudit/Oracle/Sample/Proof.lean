import FvdepAudit.Oracle.Wire.Proof
import FvdepCore.Oracle.Sample

/-! Proofs: the sample step's typed emission (contract `docs/contracts/U10-profiles.md` C6,
`SampleClaims`) with its dictionaries supplied — `Args`'s instances `oneArg` + `pairArgs`,
`emit`. Which dictionaries + which constants the generated driver supplies = residue
`oracle-driver`. -/

namespace FvdepAudit.Oracle.Sample.Proof

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Wire.Spec

/-- C6 `oneArg`: a unary model's input = its one value. -/
theorem args_one {α : Type} [Wire.Native α] (x : α) :
    Sample.Args.vals x = [Wire.Native.toVal x] := rfl

/-- C6 `pairArgs`: a binary model's input = its pair's two components, in order. -/
theorem args_pair {α β : Type} [Wire.Native α] [Wire.Native β] (x : α × β) :
    Sample.Args.vals x = [Wire.Native.toVal x.1, Wire.Native.toVal x.2] := rfl

/-- C6 `emit`: the canonical decimal of the sample count + LF, then per input of `xs ++ ws` in
order its W1 arguments line + LF + the served call's line (`malformed` where it gives none) + LF. -/
theorem emit_exact {X F : Type} [Sample.Args X] [Wire.Serve F] (f : F) (xs ws : List X) :
    Sample.emit f xs ws =
      String.ofList (dec xs.length) ++ "\n" ++
        String.join
          ((xs ++ ws).map fun x =>
            argsLayout (Sample.Args.vals x) ++ "\n" ++
              (Wire.Serve.call f (Sample.Args.vals x)).getD "malformed" ++
              "\n") := by
  unfold Sample.emit Sample.record
  simp only [FvdepAudit.Oracle.Wire.Proof.encodeArgs_eq, FvdepAudit.Oracle.Wire.Proof.decimal_eq]
  rfl

end FvdepAudit.Oracle.Sample.Proof
