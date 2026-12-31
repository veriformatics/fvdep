import FvdepLedger.Types

/-! Contract-only fixture: CompiledUnproved. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledUnproved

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

def plan (args : List String) : Nat := args.length + text.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + text.length

theorem proof : ∀ args : List String, plan args = args.length + text.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledUnproved.main
    interpreter := `FvdepLedgerFixtures.CompiledUnproved.interpret
    plan := `FvdepLedgerFixtures.CompiledUnproved.plan
    libs := [`FvdepLedgerFixtures.CompiledUnproved]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledUnproved
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledUnproved.statement,
                `FvdepLedgerFixtures.CompiledUnproved.proof)]
          subject := `FvdepLedgerFixtures.CompiledUnproved.plan
          path :=
            [`FvdepLedgerFixtures.CompiledUnproved.main, `FvdepLedgerFixtures.CompiledUnproved.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledUnproved
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledUnproved.outerStatement,
                `FvdepLedgerFixtures.CompiledUnproved.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledUnproved.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledUnproved
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledUnproved.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledUnproved.main,
              `FvdepLedgerFixtures.CompiledUnproved.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledUnproved.text,
         module := `FvdepLedgerFixtures.CompiledUnproved }] }

end FvdepLedgerFixtures.CompiledUnproved
