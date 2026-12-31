import FvdepLedger.Types

/-! Contract-only fixture: Compiled. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.Compiled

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
  { main := `FvdepLedgerFixtures.Compiled.main
    interpreter := `FvdepLedgerFixtures.Compiled.interpret
    plan := `FvdepLedgerFixtures.Compiled.plan
    libs := [`FvdepLedgerFixtures.Compiled]
    rows :=
      [{  component := `FvdepLedgerFixtures.Compiled
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := [(`FvdepLedgerFixtures.Compiled.statement, `FvdepLedgerFixtures.Compiled.proof)]
          subject := `FvdepLedgerFixtures.Compiled.plan
          path := [`FvdepLedgerFixtures.Compiled.main, `FvdepLedgerFixtures.Compiled.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.Compiled
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.Compiled.innerStatement,
                `FvdepLedgerFixtures.Compiled.innerProof),
              (`FvdepLedgerFixtures.Compiled.outerStatement,
                `FvdepLedgerFixtures.Compiled.outerProof)]
          subject := `FvdepLedgerFixtures.Compiled.outer
          path := []
          noCaller := "compiled"
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.Compiled
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.Compiled.interpret
          path := [`FvdepLedgerFixtures.Compiled.main, `FvdepLedgerFixtures.Compiled.interpret]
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
      [{ text := `FvdepLedgerFixtures.Compiled.text, module := `FvdepLedgerFixtures.Compiled }] }

end FvdepLedgerFixtures.Compiled
