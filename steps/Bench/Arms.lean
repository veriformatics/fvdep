import Fvdep.Abi.V1_0_0
import Fvdep.Abi.V1_1_0
import Fvdep.Base64.Decode.V1_1_0
import Fvdep.Base64.Encode.V1_1_0
import Fvdep.Regexp.Escape.V1_1_0
import Fvdep.Regexp.Escape.V2_0_0
import Fvdep.Semver.Compare.V1_1_0
import Fvdep.Semver.Parse.V1_1_0
import Steps.Base64.Decode.Arrays
import Steps.Base64.Decode.Groups
import Steps.Base64.Decode.InPlace
import Steps.Base64.Decode.Reserve
import Steps.Base64.Decode.Table
import Steps.Base64.Decode.Tasks
import Steps.Base64.Decode.Unchecked
import Steps.Base64.Decode.Words
import Steps.Base64.Encode.Arrays
import Steps.Base64.Encode.Groups
import Steps.Base64.Encode.InPlace
import Steps.Base64.Encode.Reserve
import Steps.Base64.Encode.Table
import Steps.Base64.Encode.Tasks
import Steps.Base64.Encode.Words
import Steps.Regexp.Escape.Common
import Steps.Regexp.Escape.OnePass
import Steps.Regexp.Escape.Table
import Steps.Regexp.Escape.V2_0_0.Arrays
import Steps.Regexp.Escape.V2_0_0.Reserve
import Steps.Regexp.Escape.V2_0_0.Runs
import Steps.Regexp.Escape.V2_0_0.Table
import Steps.Semver.Compare.Fields
import Steps.Semver.Parse.Fused
import Steps.Semver.Parse.OnePass
import Steps.Semver.Parse.Rules

/-! The programs that the measuring program holds, by their keys. This file comes from the series
files: `python3 -I steps/measure.py arms --write`. -/

namespace Bench.Arms

open Fvdep.Semver.Version.V1_0_0

def encode : List (String × (ByteArray → ByteArray)) :=
  [("base64.encode@1.1.0/arrays", Steps.Base64.Encode.Arrays.encode),
    ("base64.encode@1.1.0/contract", Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode),
    ("base64.encode@1.1.0/groups", Fvdep.Abi.V1_0_0.encoder Steps.Base64.Encode.Groups.encode),
    ("base64.encode@1.1.0/inplace", Steps.Base64.Encode.InPlace.encode),
    ("base64.encode@1.1.0/reserve", Steps.Base64.Encode.Reserve.encode),
    ("base64.encode@1.1.0/table", Steps.Base64.Encode.Table.encode),
    ("base64.encode@1.1.0/tasks", Steps.Base64.Encode.Tasks.encode),
    ("base64.encode@1.1.0/words", Steps.Base64.Encode.Words.encode)]

def decode : List (String × (ByteArray → Option ByteArray)) :=
  [("base64.decode@1.1.0/arrays", Steps.Base64.Decode.Arrays.decode),
    ("base64.decode@1.1.0/contract", Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode),
    ("base64.decode@1.1.0/groups", Fvdep.Abi.V1_0_0.decoder Steps.Base64.Decode.Groups.decode),
    ("base64.decode@1.1.0/inplace", Steps.Base64.Decode.InPlace.decode),
    ("base64.decode@1.1.0/reserve", Steps.Base64.Decode.Reserve.decode),
    ("base64.decode@1.1.0/table", Fvdep.Abi.V1_0_0.decoder Steps.Base64.Decode.Table.decode),
    ("base64.decode@1.1.0/tasks", Steps.Base64.Decode.Tasks.decode),
    ("base64.decode@1.1.0/unchecked", Steps.Base64.Decode.Unchecked.decode),
    ("base64.decode@1.1.0/words", Steps.Base64.Decode.Words.decode)]

def parse : List (String × (List Char → Option Version)) :=
  [("semver.parse@1.1.0/contract", Fvdep.Semver.Parse.V1_1_0.parse),
    ("semver.parse@1.1.0/fused", Steps.Semver.Parse.Fused.parse),
    ("semver.parse@1.1.0/onepass", Steps.Semver.Parse.OnePass.parse),
    ("semver.parse@1.1.0/rules", Steps.Semver.Parse.Rules.parse)]

def compare : List (String × (Version × Version → Ordering)) :=
  [("semver.compare@1.1.0/contract", fun pair => Fvdep.Semver.Compare.V1_1_0.compare pair.1 pair.2),
    ("semver.compare@1.1.0/fields", fun pair => Steps.Semver.Compare.Fields.compare pair.1 pair.2)]

def escape : List (String × (List Char → List Char)) :=
  [("regexp.escape@1.1.0/common", Steps.Regexp.Escape.Common.escape),
    ("regexp.escape@1.1.0/contract", Fvdep.Regexp.Escape.V1_1_0.escape),
    ("regexp.escape@1.1.0/onepass", Steps.Regexp.Escape.OnePass.escape),
    ("regexp.escape@1.1.0/table", Steps.Regexp.Escape.Table.escape)]

def escapeUnits : List (String × (ByteArray → Option ByteArray)) :=
  [("regexp.escape@2.0.0/arrays", Steps.Regexp.Escape.V2_0_0.Arrays.escape),
    ("regexp.escape@2.0.0/contract", Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape),
    ("regexp.escape@2.0.0/reserve", Steps.Regexp.Escape.V2_0_0.Reserve.escape),
    ("regexp.escape@2.0.0/runs", Steps.Regexp.Escape.V2_0_0.Runs.escape),
    ("regexp.escape@2.0.0/table", Steps.Regexp.Escape.V2_0_0.Table.escape)]

end Bench.Arms
