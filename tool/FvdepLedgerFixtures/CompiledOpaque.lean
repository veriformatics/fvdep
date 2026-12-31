import FvdepLedger.Types

/-! Contract-only fixture: CompiledOpaque. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledOpaque

opaque hidden (n : Nat) : Nat := n

def hiddenStatement : Prop := ∀ n : Nat, hidden n = hidden n

theorem hiddenProof : ∀ n : Nat, hidden n = hidden n := by
  intro n
  rfl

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

def text : String := "/* Entries: inner outer hidden. */"

def plan (args : List String) : Nat := args.length + text.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + text.length

theorem proof : ∀ args : List String, plan args = args.length + text.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledOpaque.main
    interpreter := `FvdepLedgerFixtures.CompiledOpaque.interpret
    plan := `FvdepLedgerFixtures.CompiledOpaque.plan
    libs := [`FvdepLedgerFixtures.CompiledOpaque]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledOpaque
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledOpaque.statement,
                `FvdepLedgerFixtures.CompiledOpaque.proof)]
          subject := `FvdepLedgerFixtures.CompiledOpaque.plan
          path :=
            [`FvdepLedgerFixtures.CompiledOpaque.main, `FvdepLedgerFixtures.CompiledOpaque.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledOpaque
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledOpaque.innerStatement,
                `FvdepLedgerFixtures.CompiledOpaque.innerProof),
              (`FvdepLedgerFixtures.CompiledOpaque.outerStatement,
                `FvdepLedgerFixtures.CompiledOpaque.outerProof),
              (`FvdepLedgerFixtures.CompiledOpaque.hiddenStatement,
                `FvdepLedgerFixtures.CompiledOpaque.hiddenProof)]
          subject := `FvdepLedgerFixtures.CompiledOpaque.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledOpaque
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledOpaque.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledOpaque.main,
              `FvdepLedgerFixtures.CompiledOpaque.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledOpaque.text,
         module := `FvdepLedgerFixtures.CompiledOpaque }] }

end FvdepLedgerFixtures.CompiledOpaque
