import FvdepCore.Oracle.Wire

/-! The sample step's emission (contract `docs/contracts/U10-profiles.md` C6): the step compiles
this very text after its import lines (beside `Protocol/Types.lean` + `Wire.lean`), so the records
it writes are these functions' — the sample count, then per input (the samples in list order, then
the witnesses in record order) its arguments' W1 line + the model's W2 result line. Pure +
self-contained (Init + the protocol types + W). -/

namespace FvdepCore.Oracle.Sample

open FvdepCore.Protocol FvdepCore.Oracle.Wire

/-- C6: an input's protocol arguments — one value, or a pair's two components (A2's X = X₁ |
X₁ × X₂; instance search picks by X's shape). -/
class Args (α : Type) where
  vals : α → List Val

/-- C6: a unary model's input = its one value. -/
instance oneArg {α : Type} [Native α] : Args α where
  vals x := [Native.toVal x]

/-- C6: a binary model's input = a pair, its two components in order. -/
instance pairArgs {α β : Type} [Native α] [Native β] : Args (α × β) where
  vals x := [Native.toVal x.1, Native.toVal x.2]

/-- C6: one input's record — its arguments' W1 line + LF, then the model's served reply (W2's result
line; none = `malformed`, which no reader accepts) + LF. -/
def record {X F : Type} [Args X] [Serve F] (f : F) (x : X) : String :=
  encodeArgs (Args.vals x) ++ "\n" ++ (Serve.call f (Args.vals x)).getD "malformed" ++ "\n"

/-- C6: the sample step's output — the canonical decimal of the sample count + LF, then each
sample's record, then each witness's. -/
def emit {X F : Type} [Args X] [Serve F] (f : F) (samples witnesses : List X) : String :=
  String.ofList (decimal samples.length) ++ "\n" ++
    String.join ((samples ++ witnesses).map (record f))

end FvdepCore.Oracle.Sample
