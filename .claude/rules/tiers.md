---
paths:
  - "docs/contracts/**"
  - "docs/rulings/**"
  - ".agent/review.md"
---

# Assurance tiers (`.agent/law/late.md` `Assurance tier`, as applied here)

- kernel = judgment-bearing code + specs (verdicts, statements, policy, exit mappings, gate predicates, lock transitions, readers the classifier trusts) → `consultant` on the contract before code, `tester` suite from it, full adversarial battery; a proof-only part (closed theorems about the shipped function) → an independent statement-faithfulness review (astra lane) of each definition + theorem before credit.
- data = producers a downstream check re-verifies (metadata revalidated by digests or `lake build`, presentation) → one structural validator + a live spot-check; defects fix forward.
- Each unit's contract (`docs/contracts/U<n>-*.md`) declares the tier of every part; a judgment-bearing part inside glue (an exit-code mapping, a gate verdict) is kernel.
- `docs/rulings/U<n>.md` = the unit's rulings, amendments to its contract + measurements (they bind as `.agent/spec.md` `Decisions`) → read both before a change to the unit's area; a ruling made or changed = an edit there in the same commit.
