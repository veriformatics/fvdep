# fvdep library API v1 (contract; agent-read)

Binding source = `.agent/spec.md` `Decisions` (Spec modularity, Domains + deviation algebra, C ABI, Launch set, Library layout + identity, Profile shape). Names + types below = public + immutable once published; definitions (bodies) + obligations = unit U4. Every version starts at 1.0.0.

## Naming

- Module id `<dep>.<op>`: `<dep>` = `[a-z][a-z0-9]*`; `<op>` = one or more `_`-joined segments, each `[a-z][a-z0-9]*` (a segment starts with a letter, so the Lean module name below determines the id); entry version `x.y.z` = three decimal numbers without leading zeros (no pre-release or build part), ordered numerically by field.
- Lean module `Fvdep.<Dep>.<Op>.V<x>_<y>_<z>` (UpperCamelCase of each part: `encode_url` → `EncodeUrl`); spec constant = `<Lean module>.<fn>`.
- Shared definitions = their own versioned modules (immutable once a published entry imports them).
- Reserved consumer module names: the first name component is `Init`, `Std`, `Lean` or `Lake`, or starts with `Fvdep` (fvdep's libraries + tool: `Fvdep`, `FvdepPreview`, `FvdepProofs`, `FvdepCore`, `FvdepIO`, …).

## Operations (shape `fn` statement: `@<impl> = @<spec constant>`)

| id@version | Lean module | spec constant : type | semantics source |
|---|---|---|---|
| `base64.encode@1.0.0` | `Fvdep.Base64.Encode.V1_0_0` | `encode : List UInt8 → List Char` | RFC 4648 §4 alphabet, `=` padding |
| `base64.decode@1.0.0` | `Fvdep.Base64.Decode.V1_0_0` | `decode : List Char → Option (List UInt8)` | RFC 4648 §4 strict: alphabet only, mandatory padding, unused bits zero (§3.5 canonical) ⇒ exact inverse of `base64.encode@1.0.0` |
| `base64.encode_url@1.0.0` | `Fvdep.Base64.EncodeUrl.V1_0_0` | `encodeUrl : List UInt8 → List Char` | RFC 4648 §5 alphabet, `=` padding |
| `base64.decode_url@1.0.0` | `Fvdep.Base64.DecodeUrl.V1_0_0` | `decodeUrl : List Char → Option (List UInt8)` | RFC 4648 §5, strict as `base64.decode` |
| `semver.parse@1.0.0` | `Fvdep.Semver.Parse.V1_0_0` | `parse : List Char → Option Fvdep.Semver.Version.V1_0_0.Version` | SemVer 2.0.0 §2, §9, §10 grammar; no `v` prefix, no whitespace |
| `semver.compare@1.0.0` | `Fvdep.Semver.Compare.V1_0_0` | `compare : Version → Version → Ordering` | SemVer 2.0.0 §11 precedence, extended to the whole type (below) |
| `regexp.escape@1.0.0` | `Fvdep.Regexp.Escape.V1_0_0` | `escape : List Char → List Char` | ECMA-262 §22.2.5.1 `RegExp.escape` over text (no lone surrogate) |
| `regexp.escape@2.0.0` | `Fvdep.Regexp.Escape.V2_0_0` | `escape : List UInt16 → List UInt16` | the same over every JavaScript string = 16-bit code units (a lone surrogate = its code `\uHHHH`); white space of Unicode 18.0 |

1.1.0 of each operation = the same function, type + ABI shape (`compat` 1.0.0 proven) in the contract form below: module `…V1_1_0`, same constant name; statement:

| id@version | `Correct` says | the word it uses |
|---|---|---|
| `base64.encode@1.1.0`, `base64.encode_url@1.1.0` | the result is the base64 text of the bytes, for every list of bytes | `IsBase64` (shared module `Fvdep.Base64.Rfc4648.V1_1_0`) |
| `base64.decode@1.1.0`, `base64.decode_url@1.1.0` | a list of bytes comes back exactly when the text is its base64 text | `IsBase64` |
| `semver.parse@1.1.0` | a version comes back exactly when the text is that version's text | `IsVersion` |
| `semver.compare@1.1.0` | `.lt` ↔ the first version comes before the second, `.gt` ↔ the second before the first | `Precedes` |
| `regexp.escape@1.1.0` | the empty text stays empty; else the first character by its own rule, each other one by `written` | `written` |
| `regexp.escape@2.0.0` | the empty string stays empty; else a letter or digit at the start as its code, each other character by `written` | `characters`, `written` |

Obligations of 1.1.0 = `oneResult` (+ `oneResultBytes` with an ABI shape) alone: 1.0.0's laws hold of the same function (`fvdep show <id>@1.0.0`). `regexp.escape@2.0.0` = another type → `compat` none; on every text its result = 1.1.0's (`FvdepProofs.Regexp.Escape.V2_0_0.onText`). A project over texts keeps 1.x; one over JavaScript strings pins 2.0.0.

Shared type module `Fvdep.Semver.Version.V1_0_0`: `inductive Ident | num (n : Nat) | alnum (s : List Char)`; `structure Version where major minor patch : Nat; pre : List Ident; build : List (List Char)` (deriving `DecidableEq`, `Repr`).

- `parse` returns only valid values: `num n` for an identifier of digits alone (no leading zero unless `0`), `alnum s` for one holding a non-digit (`[0-9A-Za-z-]+`), build identifiers nonempty over `[0-9A-Za-z-]`.
- `compare` is total over the whole type, valid or not: `major`, `minor`, `patch` numerically, in that order; then `pre`: empty > nonempty; two nonempty lists element by element (`num` vs `num` numerically, `alnum` vs `alnum` lexicographically by code point, `num` < `alnum`), a list that is a proper prefix of the other is lower; `build` ignored. Obligations: `compare a b = (compare b a).swap`; transitivity; `compare a b = .eq ↔ {a with build := []} = {b with build := []}` (a total preorder; versions differing in build metadata alone compare `.eq`); `compare a b = .lt ↔ Precedes a b`, `Precedes` = §11 written apart as a first-difference relation (pins the direction: a reversed comparator meets the three laws).

## Contract form (every version but the seven 1.0.0 ones above; contract U14 F; gate stage `statements`)

One spec module, in this order:

1. Module doc: `<id>@<version>`, the standard with sections + edition, which definition is the statement, each choice the contract makes where the standard leaves one open.
2. The words the statement uses (shared ones = their own versioned module), each with a docstring in plain words.
3. `def Correct : <type of the spec constant> → Prop` = when a program is correct, in the fewest words a person can check; with an ABI shape also `def CorrectBytes : <type of the ABI form> → Prop` = the same relation over byte arrays.
4. Heading `/-! ## The simplest program -/`, its helpers, the spec constant = the most direct program that follows the statement (speed plays no part).
5. `def oneResult : Prop := ∀ f, Correct f ↔ f = <spec constant>` (+ `def oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = <shape> <spec constant>`): a correct program exists, + each one gives this one result, refusals included. Both = obligations of the entry.

Beside the library, in package `steps/` (no entry's identity covers it):

- `steps/Statements/<Dep>.lean`: for each part of each statement a theorem that the statement needs it (`changed% <change> <part> <definition> <arguments>`: the statement with that part weaker, cut or free disagrees with the statement at these arguments); `steps/Statements.lean` imports the file. A definition that joins nothing with ∧ or ∨ has no part to leave out: no theorem.
- `steps/sentences/<Lean module>.toml`: the Lean text of each Prop-valued definition in pieces, each with the sentence that says the same; the pieces together = the whole definition.
- `steps/series/<operation>/<version>.toml`: the sheet's title, short line, standard + link, its examples (accepted + refused) + the steps in order; the first step = the contract's own program, slug `contract`: enough to publish.
- `steps/page/data.js` = the page of all these files: `python3 -I steps/page.py --write`.
- Check: `(cd steps && lake build Statements statements) && python3 -I steps/sentences.py` (its record `steps/records/statements.json`: `bash tools/update-steps.sh statements`), `python3 -I steps/series.py` (the steps' proofs + the examples' answers: `bash tools/update-steps.sh <operation>@<version>/contract`), `python3 -I steps/page.py --check`.

## C ABI shapes (shape `abi` statement: `@<impl> = <the entry's shape, Fvdep.Abi.V<x>_<y>_<z>.<shape>> @<spec constant>`)

Module `Fvdep.Abi.V1_0_0`; whole domain, lossless (Decisions C ABI):
- `encoder : (List UInt8 → List Char) → ByteArray → ByteArray` = `fun f b => (String.ofList (f b.toList)).toUTF8` (base64 encode ops).
- `decoder : (List Char → Option (List UInt8)) → ByteArray → Option ByteArray` = `fun f b => (String.fromUTF8? b).bind fun s => (f s.toList).map fun l => ⟨l.toArray⟩` (base64 decode ops; bytes that are not UTF-8 = rejected, inside the statement).
- C side = bytes in, bytes out: (pointer, length) buffers, no other conversion outside the statement. Launch C library = base64 (encode + decode at least) with Rust, Python + Node bindings.

Module `Fvdep.Abi.V1_1_0` (strings of 16-bit code units; `build-wasm` takes it, `build-lib` does not yet):
- `utf16le : (List UInt16 → List UInt16) → ByteArray → Option ByteArray` = `fun f b => (stringOf b.data.toList).map fun string => bytesOf (f string)` (`regexp.escape@2.0.0`): two bytes per code unit, the low byte first; an odd number of bytes = rejected; a lone surrogate, 0 + 0xFEFF = code units like all others (no byte order mark, no end mark).

## Registry (how the library declares entries; fixture libraries follow it)

Phase-aware: everything an entry's identity covers builds in phase 1 under the implementation profile; proofs are phase 2 (any Lean) and never part of the identity.

- Registry types module `Fvdep.Registry.Types.V1` = `Module`, `Proofs`, `Notice`, `Kind`, `Removed` (versioned; immutable once a published entry imports it; a change = `V2` beside it). The profile record = `Fvdep.Registry.ProfileTypes.V1.Profile` (imported by the root registry alone, so in no entry identity; fields = U10's).
- Spec module `Fvdep/<Dep>/<Op>/V<x>_<y>_<z>.lean` (phase 1): imports Init/Std + versioned library modules only (shared modules, older operation specs it is defined or stated against); defines the spec constant + each obligation as a named proposition `def <name> : Prop := …`, in the contract form above.
- Entry module `Fvdep/Registry/<Dep>/<Op>/V<x>_<y>_<z>.lean` (phase 1): imports its spec module + `Fvdep.Registry.Types.V1`; `def entry : Fvdep.Registry.Types.V1.Module := { id := "base64.encode", version := "1.0.0", spec := ``Fvdep.Base64.Encode.V1_0_0.encode, obligations := [``…], abi := some ``Fvdep.Abi.V1_0_0.encoder, compat := none }`; `compat := some "1.0.0"` declares the new spec equal to that older version (fvdep builds the statement `new spec = old spec`). Double-backtick names fail the library build when they dangle; typed validation checks role + type + unique id@version.
- Proof registry module `FvdepProofs/Registry/<Dep>/<Op>/V<x>_<y>_<z>.lean` (phase 2, lean_lib `FvdepProofs`: imports Init, Std, Lean, Lake + the library, never an outside package; never imported by `Fvdep` or `FvdepPreview`): `def proofs : Fvdep.Registry.Types.V1.Proofs := { obligations := [(``<obligation>, ``<theorem>)…], compat := none | some ``<theorem> }`; each theorem's type must equal the statement fvdep builds (the obligation constant itself; for compat `new spec = old spec`), judged under the verification profile. Obligation status = derived from the judged proofs (`#print axioms`), never written.
- Identity of a published entry = SHA-256 of the framed source closure of its entry module inside the library (entry module + spec module + shared versioned modules + registry types), proofs + proof registry excluded. Adding an unrelated entry changes no identity; changing any byte in the closure does.
- Notices: `Fvdep/Registry/Notices.lean`: `def notices : List Fvdep.Registry.Types.V1.Notice := [{ id := "<id>", version := "<ver>", reason := "<text>", replacement := some "<ver>" }]` (append-only); `id` names an operation or a profile (its profile id; `version` = an entry version of either area), `replacement` another version of the same id (contract U11 B). A version that an npm package names (`packages/*/proof/fvdep.toml`) → that package needs a new version too (`.claude/rules/packages.md` `Release`); the notice does not wait for it.
- Removed entries: `Fvdep/Registry/Removed.lean`: `def removed : List Fvdep.Registry.Types.V1.Removed := [{ id, version, kind, digest, toolchain, lastCommit }]` (append-only; `kind` = `operation` or `profile`, matching the id; an entry leaves the tree only through a toolchain bump it fails, with a notice — an entry depending on it (a compat target, a profile's contract) leaves with its own notice + record; `lastCommit` = the last commit holding it, on `main`'s own line (the commits a project can pin: contract U5b L3 → a removal is committed on `main`, never inside a branch merged into it); its full metadata = the index at `lastCommit`).
- Forms `fvdep index` reads (U4 C2): each `modules` element = an entry module's `entry` constant (`<M>.entry`), never an inline record; helper constants (a renamed `++` chunk) live in `Fvdep/Registry.lean` alone; names = double-backtick literals, text = string literals; `let`/`have` + type ascriptions are fine.
- Root `Fvdep/Registry.lean` (namespace `Fvdep.Registry`, like `notices` + `removed`): `def modules : List Fvdep.Registry.Types.V1.Module` + `def profiles : List Fvdep.Registry.ProfileTypes.V1.Profile` listing every entry once (gate: each entry module listed exactly once). Profiles: same pattern under `Fvdep/Registry/Profiles/…` + `FvdepProofs/Registry/Profiles/…` (fields: profile id, entry version, identity facts (artifact, runtime, options), operations each with package operation name + contract id@version + model + domain + adapters + ordered deviations (name, guard, behaviour, witness), uncovered package API names) — field-level schema = U10 contract.
- `index.json` = a pure function of the library tree (registry + notices + removed): per entry id, version, kind (operation | profile), area (published | preview; profiles), digest, toolchain, obligations + status, compat edges, notices; a removed entry = id, version, kind, digest, toolchain, `lastCommit` alone. Gate: the committed bytes = regenerated; every identity listed by the index at HEAD and at each of HEAD's parents stays listed with an equal digest (a shallow clone fails the check).
- Lifecycle feed `lifecycle-v1.json` (library root, committed, written by `fvdep index` beside `index.json`; contract U11 A) = the index's versions, compat edges (each with its proof status + the theorem proving it when that name is plain: the locator `upgrade` uses to carry a proof), notices, profile areas + removed records, toolchain; schema 1 frozen; kept forever, ≤ 1 MiB at every commit (older clients read it under that cap); a later schema = an added `lifecycle-v<N>.json`. Clients record every notice a fetch observes (an observed retraction never disappears locally); a pinned commit's own notices count whenever that pin is judged.
- Tests of `upgrade`, `outdated`, `diff` + retraction build a fixture library: a git copy of the library, reduced to the first version of each operation (`tests/baseline.py` `first_versions`), with added versions/notices per this section, served through `FVDEP_LIBRARY_URL`.

## Profiles

- Profile id = `<eco>:<pkg>@<pkgver>[#<variant>]`: the package's own version string (exact match, never ordered; `#` appears in no supported ecosystem's versions) + an optional variant `[a-z0-9-]+` naming one configuration where a package version needs several; `<pkg>` holds `@` only as its first character (an npm scope), `<pkgver>` + `<variant>` hold none (contract U10 P2). Entry versions `x.y.z` per profile id, one version line shared by both areas: `<profile>@<ver>` names one entry (a revision = a new entry version, never an edit).
- Identity = typed entry fields: `artifact` (the measured artifact's SHA-256 or SHA-512), `runtime` (the runtime measured), `options` (configuration in the identity) + human `notes`; per-call options (e.g. Python `validate=True`) = distinct operations. Each entry lists its operations + the package API items it does not cover (`uncovered`): together its inventory.
- Statements: per operation its exact relation + one witness per deviation, each a `Prop` definition the author writes and fvdep compares with the statement it builds from the entry record over the algebra `Fvdep.Profile.V1_0_0` (pinned: fvdep embeds its exact bytes; contract U10 A, P0, P8).
- Area: the published profile (`Fvdep`) lists its proven operations alone, each `published`; unproven operations of the same profile id sit in a preview entry (`FvdepPreview`), each `preview`; at the latest versions an operation sits in one area alone; both latest entries list the same inventory; promotion = a new published version adding the operation + a new preview version without it (a preview version listing no operation empties the area: it stays in the history, current views skip it); `list` + `show` print the area + each operation's status.
- Modules: `<P>` = `<Eco>.<Name>…` (>= 2 components, `<Eco>` = the ecosystem with its first letter upper-cased); published entry `Fvdep.Registry.Profiles.<P>.V<x>_<y>_<z>` listed in `Fvdep.Registry.profiles`; preview entry `FvdepPreview.Registry.Profiles.<P>.V<x>_<y>_<z>` listed in `FvdepPreview.Registry.profiles`; models under `Fvdep.Profiles.<P>` (a preview's may sit under `FvdepPreview.Profiles.<P>`); a further version of a profiled package = another id → its own `<P>`: the first version's + one component `At<version>` with each dot as `x`, where that names a module (`Npm.Semver.At7x8x6`; a version with other characters → another distinct component), its entry reusing the earlier models + claims where the measured code is the same; proof registries `FvdepProofs.Registry.Profiles.<P>.V…` | `FvdepProofs.Preview.Registry.Profiles.<P>.V…` (contract U10 R3).
- Deviation witness: inside the declared domain, inside its own guard, outside every earlier guard, behaviour ≠ contract there (kernel-checked).

| profile | entries | operations → contract | notes |
|---|---|---|---|
| `cpython:base64@3.14` (CPython stdlib module `base64`) | 1.0.0 published | `b64encode` → `base64.encode`, `urlsafe_b64encode` → `base64.encode_url`, `b64decode_validate` (`validate=True`) → `base64.decode` (`unused-bits-ignored`) | runtime `cpython 3.14.10` (python-build-standalone); the lax decoders uncovered |
| `npm:base64-js@1.5.1` | 1.0.0 + 1.2.0 published (previews 1.1.0, then 1.3.0 = empty) | `fromByteArray` → `base64.encode`; since 1.2.0 `toByteArray` → `base64.decode`, six deviations | JS strings = UTF-16 code units (adapter in the statement) |
| `crates:base64@0.22.1` | 1.0.0 published | `STANDARD.encode`/`decode` → `base64.encode`/`decode`, `URL_SAFE.encode`/`decode` → `base64.encode_url`/`decode_url` | engine = the operation name; byte inputs read through `latin1` |
| `npm:semver@7.7.3` | 1.0.0 published | `parse` (4 deviations) + `valid` (5) → `semver.parse`, `compare` (`numeric-ids-rounded`) → `semver.compare` | numbers > 2^53−1, `trim`, a leading `v`, length > 256 = deviations; `valid`'s dropped build metadata = a deviation; loose mode uncovered |
| `npm:semver@7.8.6` | 1.0.0 published | as `npm:semver@7.7.3` | the same models + claims (the code these operations run is unchanged); more samples, from its own fixtures |
| `npm:escape-string-regexp@5.0.0` | 1.0.0 published | `escapeStringRegexp` → `regexp.escape` (`lone-surrogate-kept`, `fewer-escapes`) | the package escapes the syntax characters and `-` alone; the standard also a leading ASCII letter or digit, `/`, the other ASCII punctuation but `_`, white space, line terminators and lone surrogates (these the contract leaves out) |
| `pypi:pyjwt@2.15.1` | 1.0.0 published | `base64url_encode` → `base64.encode_url` (`no-padding`), `base64url_decode` → `base64.decode_url` (`padding-completed`, `unused-bits-ignored`, `lax-alphabet`) | these two functions of `jwt.utils` alone; the encoder writes no padding, the decoder completes it, then CPython 3.14.10's lax decoder ignores filling bits, reads `+` `/` like `-` `_` and skips other bytes outside the alphabet and excess `=` signs: many spellings of one input decode alike; `PyJWS` + `PyJWT` (which validate a token's segments around these calls) are uncovered |
| `crates:semver@1.0.28` | 1.0.0 published | `Version.parse` → `semver.parse` (`core-above-u64`), `Version.cmp_precedence` → `semver.compare`, `Version.cmp` → `semver.compare` (`build-ordered`) | core numbers = `u64`; `Ord` (`<`, `max`, `sort`) orders versions of equal precedence by their build metadata; `VersionReq` is uncovered |

Exact operation names, domains, deviation lists + the typed exact relations (models, domains, guards, behaviours, adapters) = each entry's record + the U10 contract's L (algebra in Decisions); `fvdep profile <p>@<v> --check -- <adapter>` samples each model against its package (stage `profile-check`: the harnesses under `profiles/`).
