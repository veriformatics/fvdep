import FvdepLedger.Types
import FvdepLedgerFixtures.CsimpOwned

/-! Contract-only fixture: CsimpImported. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CsimpImported

def plan (args : List String) : Nat := args.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length

theorem proof : ∀ args : List String, plan args = args.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CsimpImported.main
    interpreter := `FvdepLedgerFixtures.CsimpImported.interpret
    plan := `FvdepLedgerFixtures.CsimpImported.plan
    libs := [`FvdepLedgerFixtures.CsimpImported]
    rows :=
      [{  component := `FvdepLedgerFixtures.CsimpImported
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CsimpImported.statement,
                `FvdepLedgerFixtures.CsimpImported.proof)]
          subject := `FvdepLedgerFixtures.CsimpImported.plan
          path := [`FvdepLedgerFixtures.CsimpImported.main, `FvdepLedgerFixtures.CsimpImported.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CsimpImported
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CsimpImported.interpret
          path :=
            [`FvdepLedgerFixtures.CsimpImported.main, `FvdepLedgerFixtures.CsimpImported.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.CsimpImported
