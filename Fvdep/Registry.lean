import Fvdep.Registry.Base64.Decode.V1_0_0
import Fvdep.Registry.Base64.Decode.V1_1_0
import Fvdep.Registry.Base64.DecodeUrl.V1_0_0
import Fvdep.Registry.Base64.DecodeUrl.V1_1_0
import Fvdep.Registry.Base64.Encode.V1_0_0
import Fvdep.Registry.Base64.Encode.V1_1_0
import Fvdep.Registry.Base64.EncodeUrl.V1_0_0
import Fvdep.Registry.Base64.EncodeUrl.V1_1_0
import Fvdep.Registry.ProfileTypes.V1
import Fvdep.Registry.Profiles.Cpython.Base64.V1_0_0
import Fvdep.Registry.Profiles.Crates.Base64.V1_0_0
import Fvdep.Registry.Profiles.Crates.Semver.V1_0_0
import Fvdep.Registry.Profiles.Npm.Base64Js.V1_0_0
import Fvdep.Registry.Profiles.Npm.Base64Js.V1_2_0
import Fvdep.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0
import Fvdep.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0
import Fvdep.Registry.Profiles.Npm.Semver.V1_0_0
import Fvdep.Registry.Profiles.Pypi.Pyjwt.V1_0_0
import Fvdep.Registry.Regexp.Escape.V1_0_0
import Fvdep.Registry.Regexp.Escape.V1_1_0
import Fvdep.Registry.Regexp.Escape.V2_0_0
import Fvdep.Registry.Semver.Compare.V1_0_0
import Fvdep.Registry.Semver.Compare.V1_1_0
import Fvdep.Registry.Semver.Parse.V1_0_0
import Fvdep.Registry.Semver.Parse.V1_1_0

/-! The library's root registry (`docs/library.md` Registry): every operation entry once, then
every profile entry once. `fvdep index` reads both lists. -/

namespace Fvdep.Registry

def modules : List Fvdep.Registry.Types.V1.Module :=
  [Fvdep.Registry.Base64.Encode.V1_0_0.entry, Fvdep.Registry.Base64.Decode.V1_0_0.entry,
    Fvdep.Registry.Base64.EncodeUrl.V1_0_0.entry, Fvdep.Registry.Base64.DecodeUrl.V1_0_0.entry,
    Fvdep.Registry.Semver.Parse.V1_0_0.entry, Fvdep.Registry.Semver.Compare.V1_0_0.entry,
    Fvdep.Registry.Regexp.Escape.V1_0_0.entry, Fvdep.Registry.Base64.Encode.V1_1_0.entry,
    Fvdep.Registry.Base64.Decode.V1_1_0.entry, Fvdep.Registry.Base64.EncodeUrl.V1_1_0.entry,
    Fvdep.Registry.Base64.DecodeUrl.V1_1_0.entry, Fvdep.Registry.Semver.Parse.V1_1_0.entry,
    Fvdep.Registry.Semver.Compare.V1_1_0.entry, Fvdep.Registry.Regexp.Escape.V1_1_0.entry,
    Fvdep.Registry.Regexp.Escape.V2_0_0.entry]

def profiles : List Fvdep.Registry.ProfileTypes.V1.Profile :=
  [Fvdep.Registry.Profiles.Crates.Base64.V1_0_0.entry,
    Fvdep.Registry.Profiles.Cpython.Base64.V1_0_0.entry,
    Fvdep.Registry.Profiles.Npm.Base64Js.V1_0_0.entry,
    Fvdep.Registry.Profiles.Npm.Base64Js.V1_2_0.entry,
    Fvdep.Registry.Profiles.Npm.Semver.V1_0_0.entry,
    Fvdep.Registry.Profiles.Npm.Semver.At7x8x6.V1_0_0.entry,
    Fvdep.Registry.Profiles.Npm.EscapeStringRegexp.V1_0_0.entry,
    Fvdep.Registry.Profiles.Pypi.Pyjwt.V1_0_0.entry,
    Fvdep.Registry.Profiles.Crates.Semver.V1_0_0.entry]

end Fvdep.Registry
