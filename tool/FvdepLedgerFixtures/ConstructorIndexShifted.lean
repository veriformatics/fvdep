import FvdepLedger.Types

/-! Contract-only fixture: ConstructorIndexShifted. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.ConstructorIndexShifted

set_option genCtorIdx false in
inductive Shade where
  | light
  | dark

unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s

@[implemented_by Shade.ctorIdx._impl]
def Shade.ctorIdx (s : Shade) : Nat :=
  Shade.casesOn (motive := fun _ => Nat → Nat) s (fun _ => nat_lit 7) (fun _ => nat_lit 0)
    (nat_lit 1)

def shade (n : Nat) : Shade := if n = 0 then .light else .dark

def plan (args : List String) : Nat := (shade args.length).ctorIdx

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx

theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.ConstructorIndexShifted.main
    interpreter := `FvdepLedgerFixtures.ConstructorIndexShifted.interpret
    plan := `FvdepLedgerFixtures.ConstructorIndexShifted.plan
    libs := [`FvdepLedgerFixtures.ConstructorIndexShifted]
    rows :=
      [{  component := `FvdepLedgerFixtures.ConstructorIndexShifted
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.ConstructorIndexShifted.statement,
                `FvdepLedgerFixtures.ConstructorIndexShifted.proof)]
          subject := `FvdepLedgerFixtures.ConstructorIndexShifted.plan
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexShifted.main,
              `FvdepLedgerFixtures.ConstructorIndexShifted.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.ConstructorIndexShifted
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.ConstructorIndexShifted.interpret
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexShifted.main,
              `FvdepLedgerFixtures.ConstructorIndexShifted.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.ConstructorIndexShifted
