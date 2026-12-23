import Fvdep.Profiles.Npm.Semver.V1_0_0

/-! Profile `npm:semver@7.8.6` 1.0.0: its samples + the locators of its models. The models, domains,
adapters, deviations + claims are `Fvdep.Profiles.Npm.Semver.V1_0_0`'s, written for 7.7.3: the
source that `parse`, `valid` + `compare` run in 7.8.6 is 7.7.3's (the files they load differ in
two comments, one added constant + the method `inc` with a helper of its own).

Locators: node-semver at commit `b37b033b585ad5e575afeccadb426ea41bc6cea4` (the registry's
`gitHead`; the published files equal that commit's), SemVer 2.0.0 by item, ECMA-262 by section.

- `maxSafe`: `internal/constants.js:8-9`; `parse`'s 256: `internal/constants.js:7`.
- `jsSpace`, `trim`: `classes/semver.js:53`; ECMA-262 §22.1.3.33 `String.prototype.trim` with
  §22.1.3.33.1 `TrimString`, §12.2 White Space, §12.3 Line Terminators.
- `dropV`, `full`: `internal/re.js:121-125` (its parts `:59`, `:66`, `:71-73`, `:84-85`,
  `:94-95`, `:103`, `:109-110`; the bounded form `:27-40`); SemVer 2.0.0 items 2, 9, 10.
- `unsafeCore`: `classes/semver.js:62-76`.
- `parse`: `functions/parse.js:4-16`, `classes/semver.js:26-95`.
- `versionText`, `valid`: `classes/semver.js:97-103`, `functions/valid.js:4-7`.
- `toDouble`, `compareIdent`: `internal/identifiers.js:3-22`, `classes/semver.js:78-91`.
- `preLoop`, `comparePre`: `classes/semver.js:151-182`.
- `compare`: `functions/compare.js:4-5`, `classes/semver.js:109-149`. -/

namespace Fvdep.Profiles.Npm.Semver.At7x8x6.V1_0_0

open Fvdep.Profiles.Npm.Semver.V1_0_0 (unitsOf versionOf)
open Fvdep.Semver.Version.V1_0_0 (Version)

/-- The model module's texts, then the texts of 7.8.6's `test/fixtures/valid-versions.js`,
`test/fixtures/invalid-versions.js`, `test/functions/parse.js` + `test/functions/valid.js` that
they leave out (`4.2.0foo`: valid in loose mode alone). -/
def textSamples : List (List UInt16) :=
  Fvdep.Profiles.Npm.Semver.V1_0_0.textSamples ++
    (["1.0.0", "2.1.0", "3.2.1", "1.2.3-123", "1.2.3-1.2.3", "1.2.3-1a", "1.2.3-a1", "1.2.3-alpha",
          "1.2.3-alpha-1", "1.2.3-alpha-.-beta", "1.2.3+456", "1.2.3+new-build", "1.2.3+build.1",
          "1.2.3+build.1a", "1.2.3+build.a1", "1.2.3+build.alpha", "1.2.3+build.alpha.beta",
          "1.2.3-alpha+build", "90071992547409910.0.0", "0.90071992547409910.0",
          "0.0.90071992547409910", "hello, world", "bad", "4.2.0foo",
          "1.1.1-928490632884417731e7af463c92b034d6a78268fc993bcb88a57944",
          "9007199254740991.9007199254740991.9007199254740991\
        -928490632884417731e7af463c92b034d6a78268fc993bcb88a57944"].map
      unitsOf) ++
    [List.replicate 255 49 ++ unitsOf ".0.0"]

/-- The model module's pairs, then the strict equal pairs of 7.8.6's `test/fixtures/equality.js` +
two versions against themselves (`test/functions/compare.js`). -/
def compareSamples : List (Version × Version) :=
  Fvdep.Profiles.Npm.Semver.V1_0_0.compareSamples ++
    ([("1.2.3-beta+build", "1.2.3-beta+otherbuild"), ("1.2.3+build", "1.2.3+otherbuild"),
          ("1.2.3", "1.2.3"), ("1.2.3-a.b.c.10.d.5", "1.2.3-a.b.c.10.d.5")].map
      fun p => (versionOf p.1, versionOf p.2))

end Fvdep.Profiles.Npm.Semver.At7x8x6.V1_0_0
