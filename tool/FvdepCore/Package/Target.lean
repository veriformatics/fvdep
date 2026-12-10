import FvdepCore.Package.Grammar

/-! U10 C1's target grammar (contract `docs/contracts/U10-profiles.md` C1): `<profile>[@<x.y.z>]` =
P2's id, then optionally `@` + a canonical entry version (U2's). P2's alphabets make the reading
unique: `<pkgver>` + `<variant>` hold no `@`, so a text that is no id splits at its last `@`.
`parse` = U2's canonical pattern (`canon`): the rough reading, kept only when printing it gives
back the text (claim `targetExact`). Shared by `show`, `oracle` + `profile --check`. -/

namespace FvdepCore.Package

open FvdepCore.Ids FvdepCore.Package.Grammar

/-- A profile target: a profile id (P2) + an optional entry version. -/
structure ProfileRef where
  id : String
  version : Option EntryVersion
  deriving DecidableEq, Repr

def ProfileRef.chars (r : ProfileRef) : List Char :=
  match r.version with
  | none => r.id.toList
  | some v => r.id.toList ++ '@' :: v.chars

/-- The whole text as an id, else the text before its last `@` as an id + the rest as an entry
version. -/
def ProfileRef.rough (cs : List Char) : Option ProfileRef :=
  if isPackageId (String.ofList cs) then some ⟨String.ofList cs, none⟩
  else
    match brk '@' cs.reverse with
    | (post, some pre) =>
      if isPackageId (String.ofList pre.reverse) then
        (EntryVersion.parseChars post.reverse).map fun v => ⟨String.ofList pre.reverse, some v⟩
      else none
    | (_, none) => none

def ProfileRef.parse (s : String) : Option ProfileRef :=
  canon ProfileRef.chars s.toList (ProfileRef.rough s.toList)

instance : ToString ProfileRef where
  toString r := String.ofList r.chars

end FvdepCore.Package
