import FvdepLedger.Types

/-! Contract-only fixture: CsimpScoped. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CsimpScoped

def slow (n : Nat) : Nat := n

def other (n : Nat) : Nat := 0 + n

@[scoped csimp]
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
  { main := `FvdepLedgerFixtures.CsimpScoped.main
    interpreter := `FvdepLedgerFixtures.CsimpScoped.interpret
    plan := `FvdepLedgerFixtures.CsimpScoped.plan
    libs := [`FvdepLedgerFixtures.CsimpScoped]
    rows :=
      [{  component := `FvdepLedgerFixtures.CsimpScoped
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CsimpScoped.statement, `FvdepLedgerFixtures.CsimpScoped.proof)]
          subject := `FvdepLedgerFixtures.CsimpScoped.plan
          path := [`FvdepLedgerFixtures.CsimpScoped.main, `FvdepLedgerFixtures.CsimpScoped.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CsimpScoped
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CsimpScoped.interpret
          path :=
            [`FvdepLedgerFixtures.CsimpScoped.main, `FvdepLedgerFixtures.CsimpScoped.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.CsimpScoped
