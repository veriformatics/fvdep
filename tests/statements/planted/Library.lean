import Fvdep.Registry.Types.V1

/-! Contract versions that break the form (contract U14 F), a fault or two in each: probe
`statements` puts this module into a copy of the library as `Fvdep/Planted.lean`, and the check
names each one. No heading "The simplest program" stands here, so each version lacks that too. -/

namespace Fvdep.Planted

namespace NoStatement

def f : Nat → Nat := id

end NoStatement

/-! `Correct` says nothing about a program. -/

namespace NoPredicate

def f : Nat → Nat := id

def Correct : Prop := True

end NoPredicate

/-! `Correct` is about numbers, and the program is a function. -/

namespace AnotherType

def f : Nat → Nat := id

def Correct (n : Nat) : Prop := n = 0

end AnotherType

namespace NoObligation

def f : Nat → Nat := id

def Correct (g : Nat → Nat) : Prop := ∀ n, g n = n

end NoObligation

/-! The statement uses the program that it should judge, and a form over bytes has no ABI shape. The
needs of its two parts: `Needs.lean` beside this file. -/

namespace UsesProgram

def f : Nat → Nat := id

def Correct (g : Nat → Nat) : Prop := g 0 < 1 ∧ ∀ n, f n ≤ g n

def CorrectBytes (_ : ByteArray → ByteArray) : Prop := True

def oneResult : Prop := ∀ g, Correct g ↔ g = f

end UsesProgram

def entry (id : String) (spec : Lean.Name) (obligations : List Lean.Name) :
    Fvdep.Registry.Types.V1.Module where
  id := "planted." ++ id
  version := "1.0.0"
  spec := spec
  obligations := obligations
  abi := none
  compat := none

def entries : List Fvdep.Registry.Types.V1.Module :=
  [entry "no-statement" ``NoStatement.f [], entry "no-predicate" ``NoPredicate.f [],
    entry "another-type" ``AnotherType.f [], entry "no-obligation" ``NoObligation.f [],
    entry "uses-program" ``UsesProgram.f [``UsesProgram.oneResult]]

end Fvdep.Planted
