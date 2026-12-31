import FvdepLedger.Types
import FvdepLedgerFixtures.MissingModuleImport

/-! Contract-only fixture: CompiledHidden. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledHidden

def inner (n : Nat) : Nat := FvdepLedgerFixtures.MissingModuleImport.step n

def innerStatement : Prop := ∀ n : Nat, inner n = n

theorem innerProof : ∀ n : Nat, inner n = n := by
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
  { main := `FvdepLedgerFixtures.CompiledHidden.main
    interpreter := `FvdepLedgerFixtures.CompiledHidden.interpret
    plan := `FvdepLedgerFixtures.CompiledHidden.plan
    libs := [`FvdepLedgerFixtures.CompiledHidden]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledHidden
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledHidden.statement,
                `FvdepLedgerFixtures.CompiledHidden.proof)]
          subject := `FvdepLedgerFixtures.CompiledHidden.plan
          path :=
            [`FvdepLedgerFixtures.CompiledHidden.main, `FvdepLedgerFixtures.CompiledHidden.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledHidden
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledHidden.innerStatement,
                `FvdepLedgerFixtures.CompiledHidden.innerProof),
              (`FvdepLedgerFixtures.CompiledHidden.outerStatement,
                `FvdepLedgerFixtures.CompiledHidden.outerProof)]
          subject := `FvdepLedgerFixtures.CompiledHidden.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledHidden
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledHidden.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledHidden.main,
              `FvdepLedgerFixtures.CompiledHidden.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledHidden.text,
         module := `FvdepLedgerFixtures.CompiledHidden }] }

end FvdepLedgerFixtures.CompiledHidden
