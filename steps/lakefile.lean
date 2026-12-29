import Lake

open Lake DSL

/-- For each contract version the programs from the simplest one to the last one (`Steps`, in the
order of `series/`), a proof of each (`StepsProof`), the proofs that each statement needs all its
parts (`Statements`), and the program that measures the steps (`bench`). Nothing here is a library
entry: the library never imports it. -/
package steps where
  -- The options of the library's own lakefile.
  leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.dupNamespace, true⟩, ⟨`linter.extra.unnecessarySeqFocus, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.extra.unusedDecidableInType, true⟩,
    ⟨`linter.redundantVisibility, true⟩]

require fvdep from ".."

@[default_target] lean_lib Steps where globs := #[.submodules `Steps]

@[default_target] lean_lib StepsProof where globs := #[.submodules `StepsProof]

@[default_target] lean_lib Statements where globs := #[.andSubmodules `Statements]

/-- `statements check | export`: the form of each contract version, and the data of its page. -/
@[default_target] lean_exe statements where
  root := `StatementsMain
  supportInterpreter := true

/-- The table of the programs that `bench` holds. -/
@[default_target] lean_lib BenchArms where globs := #[.submodules `Bench]

/-- One process of a measurement: `measure.py` starts them. -/
@[default_target] lean_exe bench where root := `Bench
