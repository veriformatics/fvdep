import FvdepLedger.Types
import FvdepLedgerFixtures.MissingModuleImport

/-! Contract-only fixture: PartialReach. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.PartialReach

partial def loop (value : Nat) : Nat :=
  if value = 0 then FvdepLedgerFixtures.MissingModuleImport.step value else loop (value - 1)

def plan (args : List String) : Nat := args.length

def interpret (value : Nat) : Nat := loop value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length

theorem proof : ∀ args : List String, plan args = args.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.PartialReach.main
    interpreter := `FvdepLedgerFixtures.PartialReach.interpret
    plan := `FvdepLedgerFixtures.PartialReach.plan
    libs := [`FvdepLedgerFixtures.PartialReach]
    rows :=
      [{  component := `FvdepLedgerFixtures.PartialReach
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.PartialReach.statement, `FvdepLedgerFixtures.PartialReach.proof)]
          subject := `FvdepLedgerFixtures.PartialReach.plan
          path := [`FvdepLedgerFixtures.PartialReach.main, `FvdepLedgerFixtures.PartialReach.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.PartialReach
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.PartialReach.interpret
          path :=
            [`FvdepLedgerFixtures.PartialReach.main, `FvdepLedgerFixtures.PartialReach.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.PartialReach
