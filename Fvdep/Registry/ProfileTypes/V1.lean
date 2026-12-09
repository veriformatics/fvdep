/-! Profile registry types v1 (`docs/library.md` Profiles; contract `docs/contracts/U10-profiles.md`
R1): what a package-profile entry module declares. Every profile entry's identity covers this module
⇒ it never changes once an entry importing it is indexed; a change = `V2` beside it. -/

namespace Fvdep.Registry.ProfileTypes.V1

/-- A deviation of one operation from its contract, tried in record order: `name` + `says` state
it; `guard` + `behaviour` name its model-side functions, `witness` an input showing it, `claim`
its witness statement (a `Prop` definition fvdep compares with the statement it builds). -/
structure Deviation where
  name : String
  says : String
  guard : Lean.Name
  behaviour : Lean.Name
  witness : Lean.Name
  claim : Lean.Name

/-- One package call: `name` = the package's name for it, `api` = the call as a caller writes
it, `contract` = `<id>@<version>` of the operation entry it is compared with; `model` = its Lean
model, `domain` = the inputs the claim covers, `input` + `output` = the adapters between the
model's types and the contract's, `samples` = the inputs `fvdep profile --check` runs besides the
witnesses, `claim` = its exact relation (a `Prop` definition); each `…Says` states its field in
words. -/
structure Operation where
  name : String
  api : String
  contract : String
  model : Lean.Name
  modelSays : String
  domain : Lean.Name
  domainSays : String
  input : Lean.Name
  output : Lean.Name
  adapterSays : String
  samples : Lean.Name
  claim : Lean.Name
  deviations : List Deviation

/-- A package profile entry: `id` = `<eco>:<pkg>@<pkgver>[#<variant>]`, `version` = its entry
version; `artifact`, `runtime` + `options` = the measured package identity, `notes` = human
context; `operations` = the calls it covers, `uncovered` = the package's other API items. -/
structure Profile where
  id : String
  version : String
  artifact : String
  runtime : String
  options : List String
  notes : List String
  operations : List Operation
  uncovered : List String

end Fvdep.Registry.ProfileTypes.V1
