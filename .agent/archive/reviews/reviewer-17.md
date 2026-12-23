# reviewer-17 verdicts (U5b-L1 library snapshots, pure parts: spec + claims faithfulness)

Lane astra; brief sha256 not kept as a file; 21 rows.

## verdicts.md (sha256 88be2556e41e6388; revisions named in its head: 4b8415a411781317318afb7439cec2d612292d9c)

### reviewer-17 verdicts (U5b-L1 library snapshots, pure parts: spec + claims faithfulness)

| id | target | verdict | evidence (file:line) | finding / fix |
|---|---|---|---|---|
| R1 | `ascii`, `decimalBytes`, `kindName`, `sizeColumn`, `recordLayout`, `listing` vs L4's record form + git's `ls-tree -z -l` output | faithful | Spec:16–42; Ids:306–316; HashSpec:21; L4:31, L10:36. All 82 records of the supplied fixture re-encode byte-for-byte (§Evidence). | — |
| R2 | `EntryWF` vs L4's "parsed exactly" field forms | faithful | Spec:23–26,46–51; Lib:95–109; L4:31, L10:36. Six octal bytes, forty lowercase hex, size iff blob; a nonempty, NUL-free UTF-8 path. This is field syntax, not a test that Git actually owns the object or that the mode is allowed. | — |
| R3 | `replyLayout`, `batchLayout` vs L4's `cat-file --batch -Z` replies | faithful | Spec:19,55–60; Lib:201–205; L4:31, L10:36; G3:33. Exact unpadded decimal header and both NULs, raw content, input order. Rows:1702–1705 supplies both length constraints on the zip. | — |
| R4 | `components`, `PathOk` vs L4's path rules + caps | faithful | Spec:64–72; Step:55–56; Lib:103–109,244–250; L4:31. Nonempty components exclude absolute, doubled and trailing separators; the leading-dot rule also excludes `.` and `..`; byte count and component count bounded inclusively. | — |
| R5 | `IsDir`, `IsFile`, `rootDirsSpec`, `rootFilesSpec`, `requiredSpec`, `Placed` vs L4's root kinds + modes | faithful | Spec:75–96,108; L4:31. All nine permitted roots and five required files match. Descendants branch only under the three root directories; a root-file name cannot be a directory. File permissions on disk belong to L4's writer. | — |
| R6 | `blobSize`, `Policy`, `blobsOf` vs L4's caps + plan | faithful | Spec:99–112; Lib:244–250; L4:31, L10:36. All six cap dimensions, counts over **all** paths, five required **blob** paths, stable projection. A parsed blob has `some size` (Spec:51), so `getD 0` is its listed size. | — |
| R7 | `headLayout`, `headBytes`, `HeadWF` vs L5's `head.json` | wrong | Spec:117–127; DocSpec:45–60; Ids:793–798,808–824; L5:32; U3:J4:18. | F1: L5 says canonical J text; `headBytes` mandates one more byte, LF. The fields and their domains agree. |
| R8 | `Pick`, `pick`, `ProjectSpec` vs P1–P3 | faithful | Spec:132–158; Project:9–28; P1–P3:22–24. On the observed list the absence-only prefix uniquely locates the first deciding candidate; all-absent includes the empty list. The explicit choice ignores ancestors. Manifest read/validation is P2, not a `Pick`. | — |
| R9 | `StartSpec`, `Verdict`, `verdict`, `PinSpec`, `HeadSpec` vs L6 | faithful | Spec:162–193; Lib:344–377; L3:30, L5–L6:32–33, L10:36. The sole fallback is a transport failure with a valid head, retaining the commit and presence of a notice. A pin's success is **after** L3's ref check. | — |
| R10 | claims `treeExact`, `batchExact` (Rows `LibraryClaims`) vs L4 + L10 | faithful | Rows:1695–1705,3168–3175,3192–3199; Spec:37–60; L4:31, L10:36. Two-way equality of the **entire** byte list; every parsed entry is well formed; equal reply counts and per-pair sizes close `zip`'s truncation. | — |
| R11 | claim `planTreeExact` vs L4 + L10 | faithful | Rows:1689–1691,3180–3187; Spec:68–112; L4:31, L10:36. Both directions bind the actual output to the filtered list; refusal follows by exclusion of every successful list. This is the policy after field parsing, not a second field parser. | — |
| R12 | claims `startExact`, `pinExact`, `headSelectExact` vs L6 + L10 | faithful | Rows:1660–1671,3216–3247; Spec:162–193; L6:33, L10:36. Universal iff for each table's decision on supplied observations; exact fetch/ref attribution and actually emitting the notice are separate (§R15). | — |
| R13 | claims `headExact`, `sourceKeyExact`, `toolchainExact`, `selectProjectExact` vs L1, L5, L7, P3 + L10 | wrong | Rows:1655–1656,1673–1685,3142–3163,3204–3211,3252–3259; Spec:117–158; Lib:41,75–81; Assemble:61–62; P3:24, L1:28, L5:32, L7:34, L10:36. | F1 inherited by `headExact`. Project and trimmed-toolchain iff faithful; source-key iff faithful **as L10's conditional**, not a result for concrete SHA-256 (F2). |
| R14 | contract P3/L1/L4/L6/L10/Q4/N + Commits/Tier amendments: consistent with each other + with L2–L9, interface §1, U3 T, U4 B3/C1 | inconsistent | Commits:16, Tier:18, P:22–24, L:28–37, O2:79, Q4:88, N:92; Interface:8–15; U3:18,56,61,71; U4:31,38,43. | F1 file delimiter; F2 concrete hash vs impossible premise; F3 TOML effect's result type; F4 Q4's short vs long Git output; F5 failure after the head-record rename. |
| R15 | register: contract promises of P + L left outside the claims (name each + say whether the contract assigns it elsewhere, or `none`) | P1–P3 actual paths/manifest → project IO, U3 T, O; L1 source/default/anchoring/redaction/real digest → tests + residue; L2 store/lock/recovery, L3 fetch/config/ref checks, L4 actual reads/writes and staging order, L5 durable publication/head provenance, L6 fetch attribution and its one execution, L7 actual toolchain/output → git/store + O; L8 no eviction → store/deferred; L9 explicit limits, not promises; L10 diagnoses/output → tests. | P:20–24; L:26–37; Tier:18; O:78–81; Q:85–88; N:92; Rows:3142–3261. Per-promise assignments and the two important premise boundaries below. | See R15. These are not ten end-to-end proofs. |

### Round 2

| id | verdict | anchor (frozen round 2) | why |
|---|---|---|---|
| F1 | closed | L5:32; Spec:122; Rows:1686; U3 J4:18 | L5 now requires canonical J4 bytes **plus one LF**. The 174-byte witness is the specified file; its 173-byte no-LF prefix is not. |
| F2 | closed | L1:28, L10:36; Rows:1676–1678; `tool/FvdepAudit/Library/Proof/Tables.lean:241–242` | Claim and theorem header now fix `h s.toUTF8` for **every** `h` and separate unequal spellings’ input bytes. A shared SHA-256 output on two such inputs is a collision; no claim assumes collisions impossible. |
| F3 | closed | P2:23, O2:79; U3 T1:61; `tool/FvdepIO/Toml.lean:49–55` | `parse (text)` runs Lake and `ofLake`, returning `Except ParseError Tree`; the plan owns `textStage` and `validate`. U3 now names U5b as first wiring and U8 as reuse. |
| F4 | closed | Q4:88; L4:31 | Q4 now names `ls-tree -l -z`; unlike `-z` alone, that mode emits the size column the reader requires. |
| F5 | closed | L5:32; U3 F2:71 | Failures before replacement keep the old head. Replacement failures follow F2: the previous rename-success/directory-sync-failure witness leaves the **new** head visible while the command exits 2. |
| R14-notes | closed | Interface:10; L1:28, L3:30, L6:33 | The source is a remote URL or local path, not a configured remote name; every non-SSH source uses the private `HOME`; the old head is read only after transport failure, so damage does not veto a successful refetch. |
