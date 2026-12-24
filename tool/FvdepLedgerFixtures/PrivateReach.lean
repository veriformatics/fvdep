import FvdepLedger.Types
import FvdepLedgerFixtures.PrivateStep

/-! Contract-only fixture: PrivateReach. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.PrivateReach

def plan (args : List String) : Nat := args.length

def interpret (value : Nat) : Nat :=
  match (FvdepLedgerFixtures.PrivateStep.Kind.mk) with
  | .mk v => value + v

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length

theorem proof : ∀ args : List String, plan args = args.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.PrivateReach.main
    interpreter := `FvdepLedgerFixtures.PrivateReach.interpret
    plan := `FvdepLedgerFixtures.PrivateReach.plan
    libs := [`FvdepLedgerFixtures.PrivateReach]
    rows :=
      [{  component := `FvdepLedgerFixtures.PrivateReach
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.PrivateReach.statement, `FvdepLedgerFixtures.PrivateReach.proof)]
          subject := `FvdepLedgerFixtures.PrivateReach.plan
          path := [`FvdepLedgerFixtures.PrivateReach.main, `FvdepLedgerFixtures.PrivateReach.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.PrivateReach
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.PrivateReach.interpret
          path :=
            [`FvdepLedgerFixtures.PrivateReach.main, `FvdepLedgerFixtures.PrivateReach.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.PrivateReach
