import Lake

open Lake DSL

/-- The proofs that each statement of a contract needs all its parts (`Statements`), and the check
of the contract form. Nothing here is a library entry: the library never imports it. -/
package steps where
  -- The options of the library's own lakefile.
  leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`linter.extra.dupNamespace, true⟩, ⟨`linter.extra.unnecessarySeqFocus, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.extra.unusedDecidableInType, true⟩,
    ⟨`linter.redundantVisibility, true⟩]

require fvdep from ".."

@[default_target] lean_lib Statements where globs := #[.andSubmodules `Statements]

/-- `statements check | export`: the form of each contract version, and the data of its page. -/
@[default_target] lean_exe statements where
  root := `StatementsMain
  supportInterpreter := true
