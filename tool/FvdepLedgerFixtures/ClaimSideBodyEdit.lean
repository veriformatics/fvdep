import FvdepLedger.Types

/-! Contract-only fixture: ClaimSideBodyEdit. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.ClaimSide

def size (args : List String) : Nat := args.length

def Spec (args : List String) (n : Nat) : Prop := n = size args

def plan (args : List String) : Nat := args.length + 0

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, Spec args (plan args)

theorem proof : ∀ args : List String, Spec args (plan args) := by
  intro args
  exact rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.ClaimSide.main
    interpreter := `FvdepLedgerFixtures.ClaimSide.interpret
    plan := `FvdepLedgerFixtures.ClaimSide.plan
    libs := [`FvdepLedgerFixtures.ClaimSideBodyEdit]
    rows :=
      [{  component := `FvdepLedgerFixtures.ClaimSideBodyEdit
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.ClaimSide.statement, `FvdepLedgerFixtures.ClaimSide.proof)]
          subject := `FvdepLedgerFixtures.ClaimSide.plan
          path := [`FvdepLedgerFixtures.ClaimSide.main, `FvdepLedgerFixtures.ClaimSide.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.ClaimSideBodyEdit
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.ClaimSide.interpret
          path := [`FvdepLedgerFixtures.ClaimSide.main, `FvdepLedgerFixtures.ClaimSide.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.ClaimSide
