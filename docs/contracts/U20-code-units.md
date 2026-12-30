# U20 Strings of code units — contract (agent-read; V version, B byte form, S steps + page, G gate)

Sources: `.agent/spec.md` Decisions (JavaScript strings, Contract form, Contract sources, C ABI, Steps, Speed + memory), contracts U14 (F, N, S), U15 (S), U16 (C, M), U17 (P, V); ECMA-262, 17th edition: §22.2.5.1, §22.2.5.1.1, §22.2.1, §22.2.1.7, §11.1.1–11.1.5, §6.1.4, §12.2, §12.3, §12.7, §12.9.3, §25.5.4.4; Unicode 18.0 (`DerivedGeneralCategory.txt`: `Zs`).

Tiers: kernel = `Fvdep.Regexp.Escape.V2_0_0` + `Fvdep.Abi.V1_1_0` (a wrong word stays for good). data = the sentences, the series, the records, the harness, the page's data (checked by the gate, remade at will). docs = the rest.

## V `regexp.escape@2.0.0`

- V1 `escape : List UInt16 → List UInt16` = `RegExp.escape` on every JavaScript string, lone surrogates included; the contract's own choices, named in its module doc: white space of Unicode 18.0 (the standard: the latest version), the byte form B. Outside: the `TypeError` for a value that is no string, the length limit of a string (2^53 − 1).
- V2 Form = U14 F: `Correct` (2 parts), `CorrectBytes` (3 parts), obligations `oneResult` + `oneResultBytes`, a need per part (`steps/Statements/Regexp.lean`, namespace `Units`), sentences for `Correct`, `CorrectBytes`, `characters`, `written`, `code`.
- V3 Another type than 1.1.0's → `compat` none (`upgrade` 1.x → 2.0.0 = "prove again"). On every text both give the same result: `FvdepProofs.Regexp.Escape.V2_0_0.onText`, through `Fvdep.Profile.V1_0_0.utf16`.
- V4 1.0.0 + 1.1.0 stay as they are: the contract for programs over texts (Unicode scalar values).

## B Byte form `Fvdep.Abi.V1_1_0.utf16le`

- B1 `utf16le : (List UInt16 → List UInt16) → ByteArray → Option ByteArray`: two bytes per code unit, the low byte first; an odd length = `none`; every even length = one string (`stringOf_bytesOf`, `bytesOf_stringOf`, `stringOf_odd`); no byte order mark, no end mark, no replacement of a lone surrogate.
- B2 `fvdep check`, `lock`, `oracle`, `admit`, `index` take the shape as they are (shapes are generic over `Fvdep.Abi.V<x>_<y>_<z>`: U4 C). `build-lib` knows the two shapes of V1_0_0 by name (U9 Q4, frozen) → refuses this one (`.agent/deferred.md`); `build-wasm` takes it (U21).

## S Steps, measurement + page for two versions of one operation

- S1 Example form `utf16` = a text, given as its code units (U15 S8); a string that is no text = `args`.
- S2 A measured *kind* = an operation, or `<operation>@<major>` where the programs of that major version take other values (`steps/measure.py` `kind`, `KINDS`): cases, program type, memory case, page labels + picture go by kind. `regexp.escape@2` = the characters of `regexp.escape`'s cases in UTF-16, the low byte first, + `japanese-3000` (characters past ASCII that stay as they are); its list programs run behind `utf16le` (the page says that the numbers hold the conversion).
- S3 The page shows a string by its text; a code unit without its partner stands in it as its number in a dashed frame ("one half of a character").

## G Gate

- G1 Stages `statements`, `steps`, `page`, `index`, `index-history`, `admit`, `lean-style`, `library-suite`, `statements-suite`, `unchanged` (a project at 1.0.0 sees no other byte).
- G2 Review before the first commit (the identity freezes there): two readers standard ↔ statement at least, one more over the final texts + the sentences; the program against an engine's `RegExp.escape` (evidence: `docs/rulings/U20.md`).
