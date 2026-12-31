import FvdepLedger.Types

/-! Contract-only fixture: CompiledPending. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledPending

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

def text : String := "/* Entries: outer. */"

def plan (args : List String) : Nat := args.length + text.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + text.length

theorem proof : ∀ args : List String, plan args = args.length + text.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledPending.main
    interpreter := `FvdepLedgerFixtures.CompiledPending.interpret
    plan := `FvdepLedgerFixtures.CompiledPending.plan
    libs := [`FvdepLedgerFixtures.CompiledPending]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledPending
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledPending.statement,
                `FvdepLedgerFixtures.CompiledPending.proof)]
          subject := `FvdepLedgerFixtures.CompiledPending.plan
          path :=
            [`FvdepLedgerFixtures.CompiledPending.main, `FvdepLedgerFixtures.CompiledPending.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledPending
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledPending.outerStatement,
                `FvdepLedgerFixtures.CompiledPending.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledPending.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledPending
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledPending.innerStatement,
                `FvdepLedgerFixtures.CompiledPending.innerProof)]
          subject := `FvdepLedgerFixtures.CompiledPending.inner
          path := []
          noCaller := "U8"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledPending
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledPending.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledPending.main,
              `FvdepLedgerFixtures.CompiledPending.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledPending.text,
         module := `FvdepLedgerFixtures.CompiledPending }] }

end FvdepLedgerFixtures.CompiledPending
