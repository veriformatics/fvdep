import Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0
import Fvdep.Registry.ProfileTypes.V1

/-! Registry entry `npm:escape-string-regexp@5.0.0` 1.0.0 (published). -/

namespace Fvdep.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0

def entry : Fvdep.Registry.ProfileTypes.V1.Profile where
  id := "npm:escape-string-regexp@5.0.0"
  version := "1.0.0"
  artifact :=
    "sha512:fef798ef925b30ae23d728efb94c6e56c892fe1affe221ecf454d3e9\
      c8137b1c5d1342f2fe095c7010249681ff0e87e48d16d95376e7a23dfc98e9a1919d251f"
  runtime := "node 26.14.0"
  options := []
  notes :=
    ["Measured: the npm tarball's ES module index.js under Node 26.14.0 linux-x64 (the nodejs.org \
        archive, sha256 9d71dc178e15eb59247e7acfc863b1ad501d0c8feffbec81ff775d43cfb0e8f1).",
      "Source: sindresorhus/escape-string-regexp at commit \
        ba9a4473850cb367936417e97f1f2191b7cc67dd (the registry's gitHead).",
      "Host premise: stable, unmodified built-ins and an allocation that succeeds."]
  operations :=
    [{  name := "escapeStringRegexp"
        api := "escapeStringRegexp(string)"
        contract := "regexp.escape@1.0.0"
        model := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.escapeStringRegexp
        modelSays :=
          "The two global replacements of index.js in order: a backslash before each of \
          | \\ { } ( ) [ ] ^ $ + * ? . and then each - as \\x2d, code unit by code unit."
        domain := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.textDomain
        domainSays :=
          "Every JavaScript string whose result has at most 536,870,888 code units, V8 x64's \
          longest string; a longer result makes the call throw."
        input := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.scalarsIn
        output := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.unitsOut
        adapterSays :=
          "The code units as scalar values (an unpaired surrogate as U+FFFD) for the contract; \
          its text out as UTF-16 code units."
        samples := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.samples
        claim := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.escapeExact
        deviations :=
          [{  name := "lone-surrogate-kept"
              says :=
                "In a text with an unpaired surrogate, that surrogate stays as it is, and only \
                the syntax characters and - are escaped. The contract reads text, which holds \
                no such surrogate; the standard's own function writes one as \\uHHHH."
              guard := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.loneSurrogateGuard
              behaviour := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.syntaxOnly
              witness := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.loneSurrogateWitness
              claim := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.loneSurrogateClaim },
            { name := "fewer-escapes"
              says :=
                "Only the syntax characters and - are escaped. A leading ASCII letter or digit, \
                /, the punctuators , = < > # & ! % : ; @ ~ ' ` \", white space and line breaks \
                stay as they are; the contract escapes them (a as \\x61, / as \\/)."
              guard := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.fewerEscapesGuard
              behaviour := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.syntaxOnly
              witness := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.fewerEscapesWitness
              claim := ``Fvdep.Profiles.Npm.EscapeStringRegexp.V1_0_0.fewerEscapesClaim }] }]
  uncovered := ["escapeStringRegexp with a non-string argument"]

end Fvdep.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0
