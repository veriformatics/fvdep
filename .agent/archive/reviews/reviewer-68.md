# reviewer-68 verdicts — U13 close statement faithfulness @ 157acd6b

Lane astra; brief sha256 1441ec943338a519; 9 rows.

## verdicts.md (sha256 b89f340cf84f3323; revisions named in its head: 157acd6b, 157acd6beefd74034d0ec12191e25ca36706af00)

### reviewer-68 verdicts — U13 close statement faithfulness @ 157acd6b

| row | verdict | lenses failed | one-line finding |
|---|---|---|---|
| R1 | faithful | — | I1, Q1 + S4 match, including scoped names, optional parts and byte caps. The spec names its shared spelling. |
| R2 | faithful | — | The authority split and six Gregorian successors are exact. I read D2’s four digits as 0000–9999, with no POSIX floor on S6 dates. |
| R3 | faithful | — | All S4 keys, kinds, optionals, bounds and enumerations match. The two whole-member rules cover end and both input shapes. |
| R4 | wrong | F | R4a: The three array-limit refusals put an integer length at a pointer to the array, contrary to D5. |
| R5 | gap | F, W | R5a: The absent tag is exact, but the claim never fixes the state used for it. R4a also propagates to encoding and byte errors. |
| R6 | wrong | F, W | R6a: /entries gets a synthetic count under D5. R6b: The snapshot read cap is not pinned independently. |
| R7 | gap | F, W | R7a–c: Missing-file defaults and the 64 KiB cap are shared; typed I/O versus config refusals are not distinguished. |
| R8 | inconsistent | T, W | R8a: The rendered row still says five commands refuse. R8b: The decimal spelling helper is shared transitively without naming that dependency. |
| R9 | wrong | F, T, W | R9a: refsReadExact requires accepting descending and repeated names. R9b–c: Stale SHA caller copy and the R8 decimal dependency. |
