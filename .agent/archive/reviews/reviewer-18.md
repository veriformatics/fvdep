# reviewer-18 — U5b-W statement faithfulness (snapshot `wip/u5bw-review` @ 33579fe)

Lane astra; brief sha256 not kept as a file; 22 rows.

## verdicts.md (sha256 297fe838876c4bce; revisions named in its head: 33579fe)

### reviewer-18 — U5b-W statement faithfulness (snapshot `wip/u5bw-review` @ 33579fe)

| row | subject | verdict | one-line reason |
|---|---|---|---|
| R1 | `WireClaims.argsExact` vs W1 + W4 | faithful | `Rows.lean:1719–1720`: for all types, lines and value lists, decoding gives exactly `xs` iff its ordered types match and the line is its independent W1 layout. |
| R2 | `WireClaims.encodeArgsLayout` vs W1 + W4 | faithful | `Rows.lean:1723–1724`: `Wire.encodeArgs` equals that layout for every list, including zero arguments and arbitrary `Version` values. |
| R3 | `WireClaims.resultExact` vs W2 + W4 | faithful | `Rows.lean:1728–1729`: both directions range over all result types, strings and replies; `Typed` rules out a refused request, a mistyped value and a plain `err`. |
| R4 | `WireClaims.printResultLayout` + `printNoneLayout` vs W2 | faithful | `Rows.lean:1732–1737`: the value printer equals the `ok` layout for every value; the no-value printer equals `err`. R3, not the constant printer, enforces optionality. |
| R5 | `WireClaims.native*` (8) vs W3 + W4 `nativeExact` | faithful | `Rows.lean:1740–1769`: exactly eight concrete inverse-image iffs, including both byte representations; `v := toVal x` witnesses the reverse direction at every `x`. |
| R6 | `WireClaims.nativeTys` vs W4 ("`toVal x` has the instance's `Ty`") | faithful | `Rows.lean:1772–1773`: eight universal conjuncts compare the encoded value's `Val.ty` with that same representation's `Native.ty`; no type or value is excluded. |
| R7 | `OracleClaims.trace` vs V4 + V5 | faithful | `Rows.lean:1784–1785`: V5's exact successful-result iff on the executed `merge`, for every `rt`, request list, byte stream and candidate output. A malformed stream cannot succeed; the iff does not specify its error number (G1). |
| R8 | `OracleClaims.wireLink` vs V5's conditional link | faithful | `Rows.lean:1789–1790`: every encoded list decodes under its ordered types to that very list. For each admitted reply, `resultLine` reduces to the actual `printResult` or `printNone`, and `parseResult` returns the same reply. |
| S1 | spec hex (`hexChar`, `hexOf`, `hexBytes`) = W1's lowercase hex, 2 digits per byte, 4 per UTF-16 unit | faithful | `Wire/Spec.lean:17–24,64`: descending powers, each digit modulo 16 into `0…9a…f`; widths 2 and 4 cover the complete `UInt8` and `UInt16` domains, with leading hex zeroes retained. |
| S2 | spec decimals (`dec` = `FvdepCore.Ids.decimal`) = W1's canonical decimal (no leading zero) | faithful | `Wire/Spec.lean:27`; `Ids.lean:306,314–316`: one ASCII digit for 0–9, else digits of the positive quotient followed by the remainder. Only zero itself starts with `0`. |
| S3 | spec UTF-8 (`utf8Bytes` = core `List.utf8Encode`) = W1's "hex of UTF-8" | faithful | `Wire/Spec.lean:29–30,40,43,63`: core encodes the scalar sequence to bytes; layout hexifies those bytes in order. UTF-16 code units take their own path, not this scalar conversion. |
| S4 | spec `joined` = W1's separator rule (empty list = empty; one piece = itself) | faithful | `Wire/Spec.lean:33–35`: the first piece is unchanged; exactly one separator prefixes each subsequent piece, including empty ones. |
| S5 | spec `identLayout` + `buildLayout` + `versionLayout` = W1's version grammar (empty identifier keeps its tag) | faithful | `Wire/Spec.lean:38–50`: two core dots, two slashes, dot-joined tagged lists. At `0.0.0`, empty lists give `0.0.0//`; one empty alphanumeric and one empty build name give `0.0.0/a/x`. |
| S6 | spec `intLayout` = W1's int (`-` when negative, no `-0`) | faithful | `Wire/Spec.lean:53`: the sign occurs exactly for `i < 0`, whose `natAbs` is positive. Zero prints one unsigned digit. |
| S7 | spec `tokenLayout` tags + `orderingLayout` = W1 | faithful | `Wire/Spec.lean:55–68`: all seven `Val` constructors have distinct `b:`, `t:`, `u:`, `n:`, `i:`, `o:`, `v:` prefixes; the three ordering payloads are precisely `lt`, `eq`, `gt`. |
| S8 | spec `argsLayout` = W1's request line (space-separated, argument order) | faithful | `Wire/Spec.lean:70–71`: list `map` preserves the token order, `joined ' '` inserts single ASCII spaces, and `String.ofList` adds no newline. |
| S9 | spec `resultLayout` + `Typed` = W2 (`ok <token>`; `err` for an optional result alone; `invalid` never a result line) | faithful | `Wire/Spec.lean:74–84`: a matching `ok` is legal for either result type, `err` only for optional. `resultLayout`'s empty placeholder for `invalid` is unreachable under `Typed`, even at the empty input line. |
| S10 | spec `framed` + `Merged` = V4's lines + V5's pairing (counts, order, ranks) | faithful | `Oracle/Spec.lean:14,20,25–30`: terminal lists must all be empty; `invalid` copies the reason without consuming a line; `valid` consumes precisely the next typed reply's UTF-8 line. One output per request, one LF per valid rank (LF-free interiors by R7). |
| S11 | each claim is about the shipped function the contract names (not a helper the shipped path skips) | faithful | Pure path matches: `answer → decodeArgs → encodeArgs`; `argServe` uses `ofVal`; `Answer.line` uses `toVal`/`printResult` or `printNone`; `merge → parseLine → parseResult`. All five rows explicitly defer the executable caller to U5b-O per N (G3). |
| S12 | the specs are written apart from the implementation (no implementation function inside a layout or `Typed`/`Merged`, beyond the ones a clause itself names) | faithful | Both spec modules use the shared data types, W0/W4's `Val.ty`/U2 decimal, core UTF-8 and list primitives. Neither calls W's printers, readers, `admits`, `merge` or the offset scanner to define the expected outcome. |

### Round 2 (snapshot `wip/u5bw-review` @ b9c9835): reviewer-18's credit boundary on the native bridge

| row | subject | verdict | one-line reason |
|---|---|---|---|
| R9 | `WireClaims.nativeValues` vs W3 + W4 (each instance's `toVal` = its protocol value, in order; with `nativeExact`, `ofVal` pinned too) | faithful | `tool/FvdepLedger/Rows.lean:1789–1797`: eight unconditional equations fix the actual `Native.toVal` against the named `Val` constructors. Both byte representations carry the identical ordered list; substitution into each existing inverse iff fixes exactly when `ofVal` returns each `x`. |
| R10 | contract W4's `nativeValues` sentence + V4's rank sentence (`trace` claims the refusal, not k) = what the claims + tests carry | faithful | `docs/contracts/U5b-oracle.md:64,72`: W4's payload claim follows from R9, including ordering and the whole version. V5 excludes success on malformed replies without naming `k` (`Rows.lean:1808–1812`); `tool/Tests.lean:2698–2711` compares the actual error rank to expected numbers, including missing, extra and interleaved cases. |
