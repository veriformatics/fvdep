import FvdepLedger.Types

/-! Contract-only fixture: CompiledStale. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledStale

def inner (n : Nat) : Nat := n + 1

def innerStatement : Prop := ∀ n : Nat, inner n = n + 1

theorem innerProof : ∀ n : Nat, inner n = n + 1 := by
  intro n
  rfl

def outer (n : Nat) : Nat := inner (inner n)

def outerStatement : Prop := ∀ n : Nat, outer n = n + 2

theorem outerProof : ∀ n : Nat, outer n = n + 2 := by
  intro n
  rfl

def text : String := "/* Entries: inner outer. */"

def plan (args : List String) : Nat := outer (args.length + text.length)

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = outer (args.length + text.length)

theorem proof : ∀ args : List String, plan args = outer (args.length + text.length) := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledStale.main
    interpreter := `FvdepLedgerFixtures.CompiledStale.interpret
    plan := `FvdepLedgerFixtures.CompiledStale.plan
    libs := [`FvdepLedgerFixtures.CompiledStale]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledStale
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledStale.statement,
                `FvdepLedgerFixtures.CompiledStale.proof)]
          subject := `FvdepLedgerFixtures.CompiledStale.plan
          path := [`FvdepLedgerFixtures.CompiledStale.main, `FvdepLedgerFixtures.CompiledStale.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledStale
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledStale.innerStatement,
                `FvdepLedgerFixtures.CompiledStale.innerProof),
              (`FvdepLedgerFixtures.CompiledStale.outerStatement,
                `FvdepLedgerFixtures.CompiledStale.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledStale.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledStale
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledStale.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledStale.main, `FvdepLedgerFixtures.CompiledStale.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }]
    compiled :=
      [{ text := `FvdepLedgerFixtures.CompiledStale.text,
         module := `FvdepLedgerFixtures.CompiledStale }] }

end FvdepLedgerFixtures.CompiledStale
