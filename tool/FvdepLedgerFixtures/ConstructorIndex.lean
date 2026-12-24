import FvdepLedger.Types

/-! Contract-only fixture: ConstructorIndex. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.ConstructorIndex

inductive Shade where
  | light
  | mid (n : Nat)
  | dark

def shade (n : Nat) : Shade := if n = 0 then .light else .mid n

/- One type parameter + one index. -/
inductive Row (α : Type) : Nat → Type where
  | empty : Row α 0
  | more {n : Nat} (x : α) (r : Row α n) : Row α (n + 1)

def row : (n : Nat) → Row String n
  | 0 => .empty
  | n + 1 => .more "" (row n)

/- Constructors without a field alone. -/
inductive Side where
  | left
  | right

def side (n : Nat) : Side := if n = 0 then .left else .right

def places (n : Nat) : Nat := (shade n).ctorIdx + (row n).ctorIdx + (side n).ctorIdx

def plan (args : List String) : Nat := places args.length

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = places args.length

theorem proof : ∀ args : List String, plan args = places args.length := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.ConstructorIndex.main
    interpreter := `FvdepLedgerFixtures.ConstructorIndex.interpret
    plan := `FvdepLedgerFixtures.ConstructorIndex.plan
    libs := [`FvdepLedgerFixtures.ConstructorIndex]
    rows :=
      [{  component := `FvdepLedgerFixtures.ConstructorIndex
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.ConstructorIndex.statement,
                `FvdepLedgerFixtures.ConstructorIndex.proof)]
          subject := `FvdepLedgerFixtures.ConstructorIndex.plan
          path :=
            [`FvdepLedgerFixtures.ConstructorIndex.main, `FvdepLedgerFixtures.ConstructorIndex.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.ConstructorIndex
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.ConstructorIndex.interpret
          path :=
            [`FvdepLedgerFixtures.ConstructorIndex.main,
              `FvdepLedgerFixtures.ConstructorIndex.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.ConstructorIndex
