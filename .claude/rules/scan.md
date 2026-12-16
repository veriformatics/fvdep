---
paths:
  - "tools/scan-qual.*"
  - "docs/contracts/U12-scan.md"
  - "tool/FvdepCore/Scan/**"
  - "tool/FvdepAudit/Scan/**"
---

# Scan (contract `docs/contracts/U12-scan.md`)

- `tools/scan-qual.py` = the contract's Y, M, J, F1–F5 + L transliterated (Q0): the contract's executable reading over real writers' files, never the shipped reader (Lean: U12-M, U12-Y, U12-F). A change to those sections → the same change in the script + `uv run --no-project --with pyyaml==6.0.3 -- python3 -I tools/scan-qual.py --fetch <new empty dir> --trees` → `scan-qual: 0 failed`, + `… tools/scan-qual.py --controls --trees` → `scan-qual controls: 0 failed` (`controls()`: MAIN's synthetic inputs, a positive + a negative per clause the corpus leaves unexercised — a changed clause → its pair updated); a verdict the change moves → re-pinned in `tools/scan-qual.tsv` with its reason in the commit body.
- A corpus file → a `tools/scan-qual.tsv` row: id, format, a raw URL at a tag or commit, the fetched bytes' SHA-256, the pinned verdict. Third-party bytes stay out of the repo: `--fetch` writes each file into its own directory, read as data alone.
- M's reader `tool/FvdepCore/Scan/Toml.lean` = proven against `FvdepAudit/Scan/Toml/Spec.lean` (`Proof/`: claims `decodeExact`, `tomlExact`, `tomlBound`) ⇒ an edit → `tools/vflab-run bash -c 'cd tool && lake build FvdepAudit.Scan.Toml.Proof.Bound'` (a broken proof = the edit moved acceptance or a tree) + `FVDEP_TEST_ONLY='scan toml' lake test` (a refusal's location + cause = tested presentation); differential evidence = `fvdep-dev scan toml [--summary] <file>…` against `tools/scan-qual.py`'s M + tomllib. A tree's depth reaches 127 (an array of tables = two levels, one of B2's): code recursing over it budgets 127.
- Y's reader `tool/FvdepCore/Scan/Yaml.lean` + its matcher `Regex.lean` = proven against `FvdepAudit/Scan/Yaml/Spec.lean` (`Proof/`: claims `fullMatchExact`, `yamlExact`, `yamlBound`) ⇒ an edit → `tools/vflab-run bash -c 'cd tool && lake build FvdepAudit.Scan.Yaml.Proof.Bound'` + `FVDEP_TEST_ONLY='scan yaml' lake test`; differential evidence = `fvdep-dev scan yaml [--summary] <file>…` against `tools/scan-qual.py`'s Y + PyYAML. The fuel bounds count reader calls per line (`doc`: 5·|lines| + 5 = a compact mapping in a sequence takes five calls per line) ⇒ a new call on a line's path → its bound re-derived + re-proved (`Proof/Complete.lean`'s fuel arguments fail first). A document's depth ≤ 64 (each collection counts once).
