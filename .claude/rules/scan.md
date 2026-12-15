---
paths:
  - "tools/scan-qual.*"
  - "docs/contracts/U12-scan.md"
---

# Scan (contract `docs/contracts/U12-scan.md`)

- `tools/scan-qual.py` = the contract's Y, M, J, F1–F5 + L transliterated (Q0): the contract's executable reading over real writers' files, never the shipped reader (Lean: U12-M, U12-Y, U12-F). A change to those sections → the same change in the script + `uv run --no-project --with pyyaml==6.0.3 -- python3 -I tools/scan-qual.py --fetch <new empty dir> --trees` → `scan-qual: 0 failed`, + `… tools/scan-qual.py --controls --trees` → `scan-qual controls: 0 failed` (`controls()`: MAIN's synthetic inputs, a positive + a negative per clause the corpus leaves unexercised — a changed clause → its pair updated); a verdict the change moves → re-pinned in `tools/scan-qual.tsv` with its reason in the commit body.
- A corpus file → a `tools/scan-qual.tsv` row: id, format, a raw URL at a tag or commit, the fetched bytes' SHA-256, the pinned verdict. Third-party bytes stay out of the repo: `--fetch` writes each file into its own directory, read as data alone.
