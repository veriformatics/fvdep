import FvdepLedger.Types

/-! Contract-only fixture: ConstructorIndexInit. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.ConstructorIndexInit

set_option genCtorIdx false in
inductive Shade where
  | light
  | dark

def other : IO (Shade → Nat) := pure fun _ => 7

@[init other]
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
  { main := `FvdepLedgerFixtures.ConstructorIndexInit.main
    interpreter := `FvdepLedgerFixtures.ConstructorIndexInit.interpret
    plan := `FvdepLedgerFixtures.ConstructorIndexInit.plan
    libs := [`FvdepLedgerFixtures.ConstructorIndexInit]
    rows :=
      [{  component := `FvdepLedgerFixtures.ConstructorIndexInit
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.ConstructorIndexInit.statement,
                `FvdepLedgerFixtures.ConstructorIndexInit.proof)]
          subject := `FvdepLedgerFixtures.ConstructorIndexInit.plan
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexInit.main,
              `FvdepLedgerFixtures.ConstructorIndexInit.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.ConstructorIndexInit
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.ConstructorIndexInit.interpret
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexInit.main,
              `FvdepLedgerFixtures.ConstructorIndexInit.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.ConstructorIndexInit
