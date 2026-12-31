import FvdepLedger.Types

/-! Contract-only fixture: CompiledOutside. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledOutside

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

def text : String := "/* Entries: inner. */"

def plan (args : List String) : Nat := args.length + text.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + text.length

theorem proof : ∀ args : List String, plan args = args.length + text.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledOutside.main
    interpreter := `FvdepLedgerFixtures.CompiledOutside.interpret
    plan := `FvdepLedgerFixtures.CompiledOutside.plan
    libs := [`FvdepLedgerFixtures.CompiledOutside]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledOutside
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledOutside.statement,
                `FvdepLedgerFixtures.CompiledOutside.proof)]
          subject := `FvdepLedgerFixtures.CompiledOutside.plan
          path :=
            [`FvdepLedgerFixtures.CompiledOutside.main, `FvdepLedgerFixtures.CompiledOutside.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledOutside
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledOutside.innerStatement,
                `FvdepLedgerFixtures.CompiledOutside.innerProof),
              (`FvdepLedgerFixtures.CompiledOutside.outerStatement,
                `FvdepLedgerFixtures.CompiledOutside.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledOutside.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledOutside
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledOutside.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledOutside.main,
              `FvdepLedgerFixtures.CompiledOutside.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledOutside.text,
         module := `FvdepLedgerFixtures.CompiledOutside }] }

end FvdepLedgerFixtures.CompiledOutside
