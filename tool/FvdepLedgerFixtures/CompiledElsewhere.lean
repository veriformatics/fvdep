import FvdepLedger.Types

/-! Contract-only fixture: CompiledElsewhere. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledElsewhere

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
  { main := `FvdepLedgerFixtures.CompiledElsewhere.main
    interpreter := `FvdepLedgerFixtures.CompiledElsewhere.interpret
    plan := `FvdepLedgerFixtures.CompiledElsewhere.plan
    libs := [`FvdepLedgerFixtures.CompiledElsewhere]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledElsewhere
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledElsewhere.statement,
                `FvdepLedgerFixtures.CompiledElsewhere.proof),
              (`FvdepLedgerFixtures.CompiledElsewhere.innerStatement,
                `FvdepLedgerFixtures.CompiledElsewhere.innerProof)]
          subject := `FvdepLedgerFixtures.CompiledElsewhere.plan
          path :=
            [`FvdepLedgerFixtures.CompiledElsewhere.main,
              `FvdepLedgerFixtures.CompiledElsewhere.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledElsewhere
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledElsewhere.outerStatement,
                `FvdepLedgerFixtures.CompiledElsewhere.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledElsewhere.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledElsewhere
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledElsewhere.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledElsewhere.main,
              `FvdepLedgerFixtures.CompiledElsewhere.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledElsewhere.text,
         module := `FvdepLedgerFixtures.CompiledElsewhere }] }

end FvdepLedgerFixtures.CompiledElsewhere
