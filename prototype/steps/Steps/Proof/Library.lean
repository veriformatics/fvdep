import Fvdep.Semver.Compare.V1_0_0
import Steps.Proof.Compare.S1
import Steps.Proof.Decode.S1
import Steps.Proof.Encode.S1

/-! Step 1 of each operation = the specification that the library publishes today. -/

namespace Steps.Proof.Library

open Steps.Semver.Compare.S1 (lists ident pre number)

theorem encode : Steps.Base64.Encode.S1.encode = Fvdep.Base64.Encode.V1_0_0.encode :=
  correctEncoder_iff.mp Encode.S1.correct

theorem decode : Steps.Base64.Decode.S1.decode = Fvdep.Base64.Decode.V1_0_0.decode :=
  correctDecoder_iff.mp Decode.S1.correct

theorem chars_eq : ∀ p q : List Char, lists (fun x y : Char => number x.toNat y.toNat) p q =
    Fvdep.Semver.Compare.V1_0_0.chars p q
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | x :: p, y :: q => by
    rw [lists, Fvdep.Semver.Compare.V1_0_0.chars, chars_eq p q]
    rfl

theorem ident_eq (x y : Fvdep.Semver.Version.V1_0_0.Ident) :
    ident x y = Fvdep.Semver.Compare.V1_0_0.ident x y := by
  cases x <;> cases y <;> first | rfl | exact chars_eq _ _

theorem idents_eq : ∀ p q : List Fvdep.Semver.Version.V1_0_0.Ident,
    lists ident p q = Fvdep.Semver.Compare.V1_0_0.idents p q
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | x :: p, y :: q => by
    rw [lists, Fvdep.Semver.Compare.V1_0_0.idents, idents_eq p q, ident_eq]

theorem compare :
    Steps.Semver.Compare.S1.compare = Fvdep.Semver.Compare.V1_0_0.compare := by
  funext a b
  have h : pre a.pre b.pre = Fvdep.Semver.Compare.V1_0_0.pre a.pre b.pre := by
    cases a.pre <;> cases b.pre <;> first | rfl | exact idents_eq _ _
  rw [Steps.Semver.Compare.S1.compare, Fvdep.Semver.Compare.V1_0_0.compare, h]
  rfl

end Steps.Proof.Library
