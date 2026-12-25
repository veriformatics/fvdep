import FvdepLedger.Types

/-! Contract-only fixture: CsimpOwned. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CsimpOwned

def slow (n : Nat) : Nat := n

def other (n : Nat) : Nat := 0 + n

@[csimp]
theorem slow_eq : @slow = @other := by
  funext n
  exact (Nat.zero_add n).symm

def plan (args : List String) : Nat := slow args.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length

theorem proof : ∀ args : List String, plan args = args.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CsimpOwned.main
    interpreter := `FvdepLedgerFixtures.CsimpOwned.interpret
    plan := `FvdepLedgerFixtures.CsimpOwned.plan
    libs := [`FvdepLedgerFixtures.CsimpOwned]
    rows :=
      [{  component := `FvdepLedgerFixtures.CsimpOwned
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CsimpOwned.statement, `FvdepLedgerFixtures.CsimpOwned.proof)]
          subject := `FvdepLedgerFixtures.CsimpOwned.plan
          path := [`FvdepLedgerFixtures.CsimpOwned.main, `FvdepLedgerFixtures.CsimpOwned.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CsimpOwned
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CsimpOwned.interpret
          path := [`FvdepLedgerFixtures.CsimpOwned.main, `FvdepLedgerFixtures.CsimpOwned.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.CsimpOwned
