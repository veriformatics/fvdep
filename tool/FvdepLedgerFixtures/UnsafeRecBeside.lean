import FvdepLedger.Types

/-! Contract-only fixture: UnsafeRecBeside. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.UnsafeRecBeside

def step (n : Nat) : Nat := n

unsafe def step._unsafe_rec (n : Nat) : Nat := n + 1

def plan (args : List String) : Nat := step args.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length

theorem proof : ∀ args : List String, plan args = args.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.UnsafeRecBeside.main
    interpreter := `FvdepLedgerFixtures.UnsafeRecBeside.interpret
    plan := `FvdepLedgerFixtures.UnsafeRecBeside.plan
    libs := [`FvdepLedgerFixtures.UnsafeRecBeside]
    rows :=
      [{  component := `FvdepLedgerFixtures.UnsafeRecBeside
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.UnsafeRecBeside.statement,
                `FvdepLedgerFixtures.UnsafeRecBeside.proof)]
          subject := `FvdepLedgerFixtures.UnsafeRecBeside.plan
          path :=
            [`FvdepLedgerFixtures.UnsafeRecBeside.main, `FvdepLedgerFixtures.UnsafeRecBeside.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.UnsafeRecBeside
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.UnsafeRecBeside.interpret
          path :=
            [`FvdepLedgerFixtures.UnsafeRecBeside.main,
              `FvdepLedgerFixtures.UnsafeRecBeside.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.UnsafeRecBeside
