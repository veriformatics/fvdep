import Fvdep.Profiles.Crates.Semver.V1_0_0
import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `crates:semver@1.0.28` 1.0.0 (published). -/

namespace Fvdep.Registry.Profiles.Crates.Semver.V1_0_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "crates:semver@1.0.28"
  version := "1.0.0"
  artifact := "sha256:8a7852d02fc848982e0c167ef163aaff9cd91dc640ba85e263cb1ce46fae51cd"
  runtime := "rustc 1.100.1"
  options := ["features=default"]
  notes :=
    ["Measured: the crates.io .crate compiled by rustc 1.100.1 for x86_64-unknown-linux-gnu \
        (the rustc + rust-std archives, sha256 \
        e8e8f0a79da23a7526aea34f2da59e96ea8f51e4ef5e5a3831f71f41e63a495e + \
        27c6ff8ce7d6a968dc98c74e0c214a92a1e7b61d7c2b027189040bc649a4bdc1) as an rlib with its \
        default feature (std). The model follows src/ of that archive, upstream commit \
        7625c7aa3f0e8ba21e099d1765bcebcb72aa8816.",
      "A Version of the crate holds its pre-release and build parts as text; here they are the \
        identifiers between the dots, a pre-release identifier of digits alone as its number.",
      "The error of a rejected text is not covered.",
      "A pre-release or build part of 2^56 bytes or more makes the crate panic before it allocates \
        (src/identifier.rs): outside the domains.",
      "Host premise: an allocation that succeeds."]
  operations :=
    [{  name := "Version.parse"
        api := "semver::Version::parse(text)"
        contract := "semver.parse@1.0.0"
        model := ``Fvdep.Profiles.Crates.Semver.V1_0_0.parse
        modelSays :=
          "The crate's cursor over the text: three numbers read into u64, two dots, the \
          pre-release part after -, the build part after +, nothing after them."
        domain := ``Fvdep.Profiles.Crates.Semver.V1_0_0.textDomain
        domainSays := "Every &str of at most 2^56 − 1 bytes of UTF-8."
        input := ``Fvdep.Profiles.Crates.Semver.V1_0_0.textIn
        output := ``Fvdep.Profiles.Crates.Semver.V1_0_0.versionOut
        adapterSays := "Text in unchanged; the parsed version unchanged, an error as no version."
        samples := ``Fvdep.Profiles.Crates.Semver.V1_0_0.parseSamples
        claim := ``Fvdep.Profiles.Crates.Semver.V1_0_0.parseExact
        deviations :=
          [{  name := "core-above-u64"
              says :=
                "A major, minor or patch number above u64::MAX (18446744073709551615) is \
                rejected; the contract has no bound."
              guard := ``Fvdep.Profiles.Crates.Semver.V1_0_0.aboveGuard
              behaviour := ``Fvdep.Profiles.Crates.Semver.V1_0_0.aboveBehaviour
              witness := ``Fvdep.Profiles.Crates.Semver.V1_0_0.aboveWitness
              claim := ``Fvdep.Profiles.Crates.Semver.V1_0_0.aboveClaim }] },
      { name := "Version.cmp_precedence"
        api := "semver::Version::cmp_precedence(&self, other)"
        contract := "semver.compare@1.0.0"
        model := ``Fvdep.Profiles.Crates.Semver.V1_0_0.cmpPrecedence
        modelSays :=
          "Major, minor and patch as u64, then the pre-release parts identifier by identifier: \
          two numbers by the length of their text, then by that text."
        domain := ``Fvdep.Profiles.Crates.Semver.V1_0_0.pairDomain
        domainSays :=
          "Every pair of versions the crate can hold: valid identifiers, u64 core numbers, each \
          part's text at most 2^56 − 1 bytes."
        input := ``Fvdep.Profiles.Crates.Semver.V1_0_0.pairIn
        output := ``Fvdep.Profiles.Crates.Semver.V1_0_0.orderOut
        adapterSays := "Both versions in unchanged; the order out unchanged."
        samples := ``Fvdep.Profiles.Crates.Semver.V1_0_0.pairSamples
        claim := ``Fvdep.Profiles.Crates.Semver.V1_0_0.cmpPrecedenceExact
        deviations := [] },
      { name := "Version.cmp"
        api := "Ord::cmp(&Version, &Version) (also <, max, sort)"
        contract := "semver.compare@1.0.0"
        model := ``Fvdep.Profiles.Crates.Semver.V1_0_0.cmp
        modelSays := "cmp_precedence's order, then the build metadata's."
        domain := ``Fvdep.Profiles.Crates.Semver.V1_0_0.pairDomain
        domainSays :=
          "Every pair of versions the crate can hold: valid identifiers, u64 core numbers, each \
          part's text at most 2^56 − 1 bytes."
        input := ``Fvdep.Profiles.Crates.Semver.V1_0_0.pairIn
        output := ``Fvdep.Profiles.Crates.Semver.V1_0_0.orderOut
        adapterSays := "Both versions in unchanged; the order out unchanged."
        samples := ``Fvdep.Profiles.Crates.Semver.V1_0_0.pairSamples
        claim := ``Fvdep.Profiles.Crates.Semver.V1_0_0.cmpExact
        deviations :=
          [{  name := "build-ordered"
              says :=
                "Two versions of equal precedence with different build metadata are ordered by it \
                (1.0.0 below 1.0.0+0); the contract ignores build metadata."
              guard := ``Fvdep.Profiles.Crates.Semver.V1_0_0.buildGuard
              behaviour := ``Fvdep.Profiles.Crates.Semver.V1_0_0.buildBehaviour
              witness := ``Fvdep.Profiles.Crates.Semver.V1_0_0.buildWitness
              claim := ``Fvdep.Profiles.Crates.Semver.V1_0_0.buildClaim }] }]
  uncovered :=
    ["Version::new", "Version::from_str", "Version::fmt", "Version::eq", "Version::hash",
      "VersionReq", "VersionReq::parse", "VersionReq::matches", "VersionReq::STAR", "Comparator",
      "Comparator::parse", "Comparator::matches", "Op", "Prerelease", "Prerelease::new",
      "Prerelease::cmp", "BuildMetadata", "BuildMetadata::new", "BuildMetadata::cmp", "Error",
      "feature serde"]

end Fvdep.Registry.Profiles.Crates.Semver.V1_0_0
