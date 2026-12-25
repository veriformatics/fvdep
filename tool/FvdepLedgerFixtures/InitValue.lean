import FvdepLedger.Types

/-! Contract-only fixture: InitValue. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.InitValue

def act : IO Nat := pure 41

@[init act]
def offset : Nat := 3

def plan (args : List String) : Nat := args.length + offset

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + 3

theorem proof : ∀ args : List String, plan args = args.length + 3 := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.InitValue.main
    interpreter := `FvdepLedgerFixtures.InitValue.interpret
    plan := `FvdepLedgerFixtures.InitValue.plan
    libs := [`FvdepLedgerFixtures.InitValue]
    rows :=
      [{  component := `FvdepLedgerFixtures.InitValue
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.InitValue.statement, `FvdepLedgerFixtures.InitValue.proof)]
          subject := `FvdepLedgerFixtures.InitValue.plan
          path := [`FvdepLedgerFixtures.InitValue.main, `FvdepLedgerFixtures.InitValue.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.InitValue
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.InitValue.interpret
          path := [`FvdepLedgerFixtures.InitValue.main, `FvdepLedgerFixtures.InitValue.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.InitValue
