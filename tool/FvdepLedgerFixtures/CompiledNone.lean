import FvdepLedger.Types

/-! Contract-only fixture: CompiledNone. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.CompiledNone

def text : String := "/* Entries: . */"

def plan (args : List String) : Nat := args.length + text.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = args.length + text.length

theorem proof : ∀ args : List String, plan args = args.length + text.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.CompiledNone.main
    interpreter := `FvdepLedgerFixtures.CompiledNone.interpret
    plan := `FvdepLedgerFixtures.CompiledNone.plan
    libs := [`FvdepLedgerFixtures.CompiledNone]
    rows :=
      [{  component := `FvdepLedgerFixtures.CompiledNone
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.CompiledNone.statement, `FvdepLedgerFixtures.CompiledNone.proof)]
          subject := `FvdepLedgerFixtures.CompiledNone.plan
          path := [`FvdepLedgerFixtures.CompiledNone.main, `FvdepLedgerFixtures.CompiledNone.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.CompiledNone
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.CompiledNone.interpret
          path :=
            [`FvdepLedgerFixtures.CompiledNone.main, `FvdepLedgerFixtures.CompiledNone.interpret]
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
      [{ text := `FvdepLedgerFixtures.CompiledNone.text,
         module := `FvdepLedgerFixtures.CompiledNone }] }

end FvdepLedgerFixtures.CompiledNone
