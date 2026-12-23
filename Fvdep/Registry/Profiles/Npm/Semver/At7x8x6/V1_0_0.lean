import Fvdep.Profiles.Npm.Semver.At7x8x6.V1_0_0
import Fvdep.Profiles.Npm.Semver.V1_0_0
import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `npm:semver@7.8.6` 1.0.0 (published): the models + claims of 7.7.3's entry
(contract `docs/contracts/U10-profiles.md` L4), which hold for 7.8.6 as they stand; its samples +
locators = `Fvdep.Profiles.Npm.Semver.At7x8x6.V1_0_0`. -/

namespace Fvdep.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "npm:semver@7.8.6"
  version := "1.0.0"
  artifact :=
    "sha512:f65a52494e0c972de6aedaeec0bb3578b2bafa0cdbcea78117044d8c\
      88c4fbd2ee0e959d61cb6b4254377a3d489608bb8249e9b134673e82cff03a421ea1c827"
  runtime := "node 26.14.0"
  options := ["loose=false"]
  notes :=
    ["Measured: the npm tarball under Node 26.14.0 linux-x64 (the nodejs.org archive, sha256 \
        9d71dc178e15eb59247e7acfc863b1ad501d0c8feffbec81ff775d43cfb0e8f1); V8 converts decimal \
        text to the nearest double, ties to even.",
      "Default options: strict mode (loose=false), includePrerelease=false, throwErrors=false; \
        string arguments only (a SemVer instance argument is not covered).",
      "Source: node-semver at commit b37b033b585ad5e575afeccadb426ea41bc6cea4 (the registry's \
        gitHead); the code that these operations run is unchanged since 7.7.3.",
      "Host premise: stable, unmodified built-ins and an allocation that succeeds.",
      "The models read FULL as SemVer 2.0.0's grammar (semver.parse@1.0.0): FULL is ^v? followed \
        by that grammar, and safeRe's bounds exclude no valid text within the 256-unit cap."]
  operations :=
    [{  name := "parse"
        api := "semver.parse(version)"
        contract := "semver.parse@1.0.0"
        model := ``Fvdep.Profiles.Npm.Semver.V1_0_0.parse
        modelSays :=
          "7.8.6's steps: null past 256 code units, String.prototype.trim, FULL (one \
         optional v, then SemVer 2.0.0's grammar), null for a core number above \
         MAX_SAFE_INTEGER; build metadata kept."
        domain := ``Fvdep.Profiles.Npm.Semver.V1_0_0.textDomain
        domainSays := "Every JavaScript string of V8 x64 (at most 536,870,888 code units)."
        input := ``Fvdep.Profiles.Npm.Semver.V1_0_0.scalarsIn
        output := ``Fvdep.Profiles.Npm.Semver.V1_0_0.versionOut
        adapterSays :=
          "The code units as scalar values (a lone surrogate as U+FFFD) for the \
         contract; out, the parsed SemVer's five fields (major, minor, patch, prerelease + \
         build identifiers; a numeric prerelease identifier as its exact integer), never its \
         raw text, options or methods."
        samples := ``Fvdep.Profiles.Npm.Semver.At7x8x6.V1_0_0.textSamples
        claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.parseExact
        deviations :=
          [{  name := "too-long"
              says :=
                "A text longer than 256 code units is rejected, valid or not; the \
              contract has no length limit."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongClaim },
            { name := "unsafe-core"
              says :=
                "A version whose major, minor or patch number passes 9007199254740991 \
              (2^53 - 1) is rejected."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreClaim },
            { name := "whitespace-trimmed"
              says :=
                "JavaScript whitespace around the text is removed before parsing (one \
              leading v accepted there too); where the trimmed text does not parse, \
              both reject."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedClaim },
            { name := "leading-v"
              says :=
                "One leading v is accepted and dropped (v1.2.3 parses as 1.2.3); where \
              the rest does not parse, both reject."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVClaim }] },
      { name := "valid"
        api := "semver.valid(version)"
        contract := "semver.parse@1.0.0"
        model := ``Fvdep.Profiles.Npm.Semver.V1_0_0.valid
        modelSays := "parse(version), then its .version: the render without build metadata."
        domain := ``Fvdep.Profiles.Npm.Semver.V1_0_0.textDomain
        domainSays := "Every JavaScript string of V8 x64 (at most 536,870,888 code units)."
        input := ``Fvdep.Profiles.Npm.Semver.V1_0_0.scalarsIn
        output := ``Fvdep.Profiles.Npm.Semver.V1_0_0.renderOut
        adapterSays :=
          "The code units as scalar values for the contract; its version rendered \
          (build metadata kept) as code units."
        samples := ``Fvdep.Profiles.Npm.Semver.At7x8x6.V1_0_0.textSamples
        claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.validExact
        deviations :=
          [{  name := "too-long"
              says :=
                "A text longer than 256 code units is rejected, valid or not; the \
               contract has no length limit."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongValidBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongValidClaim },
            { name := "unsafe-core"
              says :=
                "A version whose major, minor or patch number passes 9007199254740991 \
               (2^53 - 1) is rejected."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreValidBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreValidClaim },
            { name := "whitespace-trimmed"
              says :=
                "JavaScript whitespace around the text is removed before parsing (one \
               leading v accepted there too); where the trimmed text does not parse, \
               both reject."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedValidBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedValidClaim },
            { name := "leading-v"
              says :=
                "One leading v is accepted and dropped (v1.2.3 parses as 1.2.3); where \
               the rest does not parse, both reject."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVValidBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVValidClaim },
            { name := "build-dropped"
              says :=
                "A version with build metadata is returned without it (.version omits \
               the build)."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.buildGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.buildBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.buildWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.buildClaim }] },
      { name := "compare"
        api := "semver.compare(v1, v2)"
        contract := "semver.compare@1.0.0"
        model := ``Fvdep.Profiles.Npm.Semver.V1_0_0.compare
        modelSays :=
          "compareMain (the core numbers), then comparePre: a release above its \
          pre-releases, equal identifiers skipped, the first unequal pair decided by \
          compareIdentifiers at once, numeric identifiers as V8 doubles."
        domain := ``Fvdep.Profiles.Npm.Semver.V1_0_0.compareDomain
        domainSays :=
          "Two valid versions, each with core numbers at most 9007199254740991 and a \
          render of at most 256 code units (the texts the adapter passes)."
        input := ``Fvdep.Profiles.Npm.Semver.V1_0_0.pairIn
        output := ``Fvdep.Profiles.Npm.Semver.V1_0_0.orderOut
        adapterSays :=
          "Both versions in and the order out, unchanged; the adapter passes each \
          version as its render."
        samples := ``Fvdep.Profiles.Npm.Semver.At7x8x6.V1_0_0.compareSamples
        claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.compareExact
        deviations :=
          [{  name := "numeric-ids-rounded"
              says :=
                "With equal cores, when the first unequal pre-release identifiers are \
               both numeric and equal as doubles, the versions compare equal \
               (1.0.0-9007199254740992 and 1.0.0-9007199254740993)."
              guard := ``Fvdep.Profiles.Npm.Semver.V1_0_0.roundedGuard
              behaviour := ``Fvdep.Profiles.Npm.Semver.V1_0_0.roundedBehaviour
              witness := ``Fvdep.Profiles.Npm.Semver.V1_0_0.roundedWitness
              claim := ``Fvdep.Profiles.Npm.Semver.V1_0_0.roundedClaim }] }]
  uncovered :=
    ["clean", "inc", "diff", "major", "minor", "patch", "prerelease", "rcompare", "compareLoose",
      "compareBuild", "sort", "rsort", "gt", "lt", "eq", "neq", "gte", "lte", "cmp", "coerce",
      "truncate", "Comparator", "Range", "satisfies", "toComparators", "maxSatisfying",
      "minSatisfying", "minVersion", "validRange", "outside", "gtr", "ltr", "intersects",
      "simplifyRange", "subset", "SemVer", "re", "src", "tokens", "SEMVER_SPEC_VERSION",
      "RELEASE_TYPES", "compareIdentifiers", "rcompareIdentifiers", "parse with loose",
      "valid with loose", "compare with loose", "parse with throwErrors",
      "parse with a SemVer argument", "valid with a SemVer argument",
      "compare with SemVer arguments"]

end Fvdep.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0
