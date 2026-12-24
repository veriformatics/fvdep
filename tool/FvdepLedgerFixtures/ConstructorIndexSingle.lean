import FvdepLedger.Types

/-! Contract-only fixture: ConstructorIndexSingle. Each checker invocation loads this module alone. -/

namespace FvdepLedgerFixtures.ConstructorIndexSingle

set_option genCtorIdx false in
inductive Shade where
  | tone (n : Nat)

unsafe def Shade.ctorIdx._impl (s : Shade) : Nat := getObjTagNat s

@[implemented_by Shade.ctorIdx._impl]
def Shade.ctorIdx (s : Shade) : Nat := Shade.casesOn (motive := fun _ => Nat) s (fun _ => nat_lit 0)

def shade (n : Nat) : Shade := .tone n

def plan (args : List String) : Nat := (shade args.length).ctorIdx

def interpret (value : Nat) : Nat := value

def main (args : List String) : Nat := interpret (plan args)

def statement : Prop := ∀ args : List String, plan args = (shade args.length).ctorIdx

theorem proof : ∀ args : List String, plan args = (shade args.length).ctorIdx := by
  intro args
  rfl

def ledger : FvdepLedger.Ledger :=
  { main := `FvdepLedgerFixtures.ConstructorIndexSingle.main
    interpreter := `FvdepLedgerFixtures.ConstructorIndexSingle.interpret
    plan := `FvdepLedgerFixtures.ConstructorIndexSingle.plan
    libs := [`FvdepLedgerFixtures.ConstructorIndexSingle]
    rows :=
      [{  component := `FvdepLedgerFixtures.ConstructorIndexSingle
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims :=
            [(`FvdepLedgerFixtures.ConstructorIndexSingle.statement,
                `FvdepLedgerFixtures.ConstructorIndexSingle.proof)]
          subject := `FvdepLedgerFixtures.ConstructorIndexSingle.plan
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexSingle.main,
              `FvdepLedgerFixtures.ConstructorIndexSingle.plan]
          noCaller := ""
          residue := []
          unproven := [] },
        { component := `FvdepLedgerFixtures.ConstructorIndexSingle
          contract := "docs/contracts/U2-core.md L1–L9"
          claim := "The named statement holds for the executed subject."
          claims := []
          subject := `FvdepLedgerFixtures.ConstructorIndexSingle.interpret
          path :=
            [`FvdepLedgerFixtures.ConstructorIndexSingle.main,
              `FvdepLedgerFixtures.ConstructorIndexSingle.interpret]
          noCaller := ""
          residue := []
          unproven := ["runtime"] }]
    residue :=
      [{  id := "runtime"
          what := "Fixture interpreter and optional primitive boundary."
          reason := "The effect-to-primitive mapping is tested residue."
          ruling := "Fixture interpreter mapping is trusted."
          boundary := [] }] }

end FvdepLedgerFixtures.ConstructorIndexSingle
