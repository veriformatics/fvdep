---
paths:
  - "tool/FvdepCore/Workflow/**"
  - "tool/FvdepCore/Workflow.lean"
  - "tool/FvdepIO/Workflow.lean"
  - "tool/FvdepIO/Run.lean"
  - "tool/FvdepAudit/Workflow/**"
---

# Project workflow commands (contract `docs/contracts/U8-workflow.md`)

- A command = a pure plan (`FvdepCore.Workflow.*`) + its effects run by `FvdepIO.Workflow` (residue `workflow-io`) under `FvdepIO.Run`; its claims (`*Order`, `*Prefix`, `*Allowed`/`*NoWrite`, `*Lines`, `*Results`, `cli*`) state the plan's trace against a spec written apart (`FvdepAudit.Workflow.<Cmd>.Spec`: `*Run` relations over the observation answers) ⇒ a new effect or stage = the relation + the trace proofs + the `Allowed` set in the same commit.
- Project files (`fvdep.toml`, `fvdep.lock`, sources, an adapter's named files) = Q2's `file` effect or S1's capture alone (`openat` + `O_NOFOLLOW` + `fstat`: a link or special file = a refusal, never followed); U2's generic `read` answers an error for them.
- The writer lock = the effect `guard dir`, a scope the interpreter holds over the plan's rest (outputs included); `replace` writes `fvdep.toml`/`fvdep.lock` in the guarded directory alone (U3 F2); `check` + `status` take none.
- Each module's effects use their own run namespace `<run>/m<i>/`; a step's own fault = U5's classes (`stepCode`: a refused start = `sandbox_setup`, an invalid helper frame = `io`), whatever the step runs.
- `--json`: stderr first, the envelope last in one write; its layout check fails closed (`internal`, exit 2).
- `Cli.run` dispatches by command word (`lineCommand`): a new command = its own arm + its `cli<Cmd>*` claims (one `if` chain over every command took `FvdepCore.Cli` past lean-fmt's 600 s bound).
