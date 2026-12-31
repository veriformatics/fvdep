import FvdepLedger.Types
import Lean.Expr

/-! Contract-only fixture: CompiledUnowned. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledUnowned

def isAppStatement : Prop := ∀ f a : Lean.Expr, Lean.Expr.isApp (.app f a) = true

theorem isAppProof : ∀ f a : Lean.Expr, Lean.Expr.isApp (.app f a) = true := by
  intro f a
  rfl

def text : String := "/* Entries: isApp. */"

def plan (args : List String) : Nat := args.length + text.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + text.length

theorem proof : ∀ args : List String, plan args = args.length + text.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledUnowned.main
    interpreter := `FvdepLedgerFixtures.CompiledUnowned.interpret
    plan := `FvdepLedgerFixtures.CompiledUnowned.plan
    libs := [`FvdepLedgerFixtures.CompiledUnowned]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledUnowned
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledUnowned.statement,
                `FvdepLedgerFixtures.CompiledUnowned.proof)]
          subject := `FvdepLedgerFixtures.CompiledUnowned.plan
          path :=
            [`FvdepLedgerFixtures.CompiledUnowned.main, `FvdepLedgerFixtures.CompiledUnowned.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `Lean.Expr
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledUnowned.isAppStatement,
                `FvdepLedgerFixtures.CompiledUnowned.isAppProof)]
          subject := `Lean.Expr.isApp
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledUnowned
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledUnowned.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledUnowned.main,
              `FvdepLedgerFixtures.CompiledUnowned.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }]
    compiled := [{ text := `FvdepLedgerFixtures.CompiledUnowned.text, module := `Lean.Expr }] }

end FvdepLedgerFixtures.CompiledUnowned
