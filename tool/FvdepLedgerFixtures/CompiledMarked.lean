import FvdepLedger.Types

/-! Contract-only fixture: CompiledMarked. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledMarked

def replacement (n : Nat) : Nat := n + 2

@[implemented_by replacement]
def inner (n : Nat) : Nat := n + 1

def innerStatement : Prop := ∀ n : Nat, inner n = n + 1

theorem innerProof : ∀ n : Nat, inner n = n + 1 := by
  intro n
  rfl

def outer (n : Nat) : Nat := n + 2

def outerStatement : Prop := ∀ n : Nat, outer n = n + 2

theorem outerProof : ∀ n : Nat, outer n = n + 2 := by
  intro n
  rfl

def text : String := "/* Entries: inner outer. */"

def plan (args : List String) : Nat := args.length + text.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + text.length

theorem proof : ∀ args : List String, plan args = args.length + text.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledMarked.main
    interpreter := `FvdepLedgerFixtures.CompiledMarked.interpret
    plan := `FvdepLedgerFixtures.CompiledMarked.plan
    libs := [`FvdepLedgerFixtures.CompiledMarked]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledMarked
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledMarked.statement,
                `FvdepLedgerFixtures.CompiledMarked.proof)]
          subject := `FvdepLedgerFixtures.CompiledMarked.plan
          path :=
            [`FvdepLedgerFixtures.CompiledMarked.main, `FvdepLedgerFixtures.CompiledMarked.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledMarked
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledMarked.innerStatement,
                `FvdepLedgerFixtures.CompiledMarked.innerProof),
              (`FvdepLedgerFixtures.CompiledMarked.outerStatement,
                `FvdepLedgerFixtures.CompiledMarked.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledMarked.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledMarked
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledMarked.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledMarked.main,
              `FvdepLedgerFixtures.CompiledMarked.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledMarked.text,
         module := `FvdepLedgerFixtures.CompiledMarked }] }

end FvdepLedgerFixtures.CompiledMarked
