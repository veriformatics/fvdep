import FvdepLedger.Types

/-! Contract-only fixture: CompiledDetached. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledDetached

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

def plan (args : List String) : Nat := args.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length

theorem proof : ∀ args : List String, plan args = args.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledDetached.main
    interpreter := `FvdepLedgerFixtures.CompiledDetached.interpret
    plan := `FvdepLedgerFixtures.CompiledDetached.plan
    libs := [`FvdepLedgerFixtures.CompiledDetached]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledDetached
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledDetached.statement,
                `FvdepLedgerFixtures.CompiledDetached.proof)]
          subject := `FvdepLedgerFixtures.CompiledDetached.plan
          path :=
            [`FvdepLedgerFixtures.CompiledDetached.main, `FvdepLedgerFixtures.CompiledDetached.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledDetached
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledDetached.innerStatement,
                `FvdepLedgerFixtures.CompiledDetached.innerProof),
              (`FvdepLedgerFixtures.CompiledDetached.outerStatement,
                `FvdepLedgerFixtures.CompiledDetached.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledDetached.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledDetached
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledDetached.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledDetached.main,
              `FvdepLedgerFixtures.CompiledDetached.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledDetached.text,
         module := `FvdepLedgerFixtures.CompiledDetached }] }

end FvdepLedgerFixtures.CompiledDetached
