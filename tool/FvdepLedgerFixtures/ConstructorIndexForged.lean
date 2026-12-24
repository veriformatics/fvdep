import FvdepLedger.Types

/-! Contract-only fixture: ConstructorIndexForged. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.ConstructorIndexForged

set_option genCtorIdx false in
inductive Shade where
  | light
  | dark

unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := 1 - getObjTagNat s

@[implemented_by Shade.ctorIdx._impl]
def Shade.ctorIdx (s : Shade) :
    Nat := match s with
  | .light => 0
  | .dark => 1

def shade (n : Nat) : Shade := if n = 0 then .light else .dark

def plan (args : List String) : Nat := (shade args.length).ctorIdx

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx

theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.ConstructorIndexForged.main
    interpreter := `FvdepLedgerFixtures.ConstructorIndexForged.interpret
    plan := `FvdepLedgerFixtures.ConstructorIndexForged.plan
    libs := [`FvdepLedgerFixtures.ConstructorIndexForged]
    rows :=
      [{  component := `FvdepLedgerFixtures.ConstructorIndexForged
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.ConstructorIndexForged.statement,
                `FvdepLedgerFixtures.ConstructorIndexForged.proof)]
          subject := `FvdepLedgerFixtures.ConstructorIndexForged.plan
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexForged.main,
              `FvdepLedgerFixtures.ConstructorIndexForged.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.ConstructorIndexForged
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.ConstructorIndexForged.interpret
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexForged.main,
              `FvdepLedgerFixtures.ConstructorIndexForged.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.ConstructorIndexForged
