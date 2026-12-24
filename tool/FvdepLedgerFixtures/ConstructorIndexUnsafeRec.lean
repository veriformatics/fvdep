import FvdepLedger.Types

/-! Contract-only fixture: ConstructorIndexUnsafeRec. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.ConstructorIndexUnsafeRec

set_option genCtorIdx false in
inductive Shade where
  | light
  | dark

noncomputable unsafe def Shade.ctorIdx._impl._unsafe_rec (s : Shade) : Nat := 1 - getObjTagNat s

unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s

@[implemented_by Shade.ctorIdx._impl]
def Shade.ctorIdx (s : Shade) : Nat :=
  Shade.casesOn (motive := fun _ => Nat) s (nat_lit 0) (nat_lit 1)

def shade (n : Nat) : Shade := if n = 0 then .light else .dark

def plan (args : List String) : Nat := (shade args.length).ctorIdx

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx

theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.main
    interpreter := `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.interpret
    plan := `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.plan
    libs := [`FvdepLedgerFixtures.ConstructorIndexUnsafeRec]
    rows :=
      [{  component := `FvdepLedgerFixtures.ConstructorIndexUnsafeRec
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.ConstructorIndexUnsafeRec.statement,
                `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.proof)]
          subject := `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.plan
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexUnsafeRec.main,
              `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.ConstructorIndexUnsafeRec
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.interpret
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexUnsafeRec.main,
              `FvdepLedgerFixtures.ConstructorIndexUnsafeRec.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.ConstructorIndexUnsafeRec
