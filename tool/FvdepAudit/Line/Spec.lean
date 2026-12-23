import FvdepAudit.Doc.Spec

/-! The text rules of a printed line, spelled apart from the shipped functions: interface §1's line
rule (`FvdepCore.Doc.escapeControls`) + the cut of a recorded cause (`FvdepCore.Profile.cutDetail`:
contracts U6 T, U7 J4). Shared with D1's clip: `Doc.Spec.longestPrefix`. -/

namespace FvdepAudit.Line.Spec

/-- The uppercase hexadecimal digits, by value. -/
def digits : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F']

/-- §1: one character's spelling: TAB, LF + CR = a backslash + `t`, `n`, `r`; every other Unicode
`Cc` character (U+0000–U+001F, U+007F–U+009F) = `\u00` + its two hexadecimal digits; any other =
itself. -/
def spelled (c : Char) : List Char :=
  if c = '\t' then ['\\', 't']
  else
    if c = '\n' then ['\\', 'n']
    else
      if c = '\r' then ['\\', 'r']
      else
        if c.toNat ≤ 0x1F ∨ 0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F then
          ['\\', 'u', '0', '0'] ++ digits[c.toNat / 16]?.toList ++ digits[c.toNat % 16]?.toList
        else [c]

/-- §1: a message's text = its characters' spellings, in order. -/
def escape (s : String) : String := String.ofList (s.toList.flatMap spelled)

/-- J4: a text within 1,024 UTF-8 bytes whole, else its longest prefix within 1,021 bytes (whole
characters) + `...`. -/
def cut (s : String) : String :=
  if s.utf8ByteSize ≤ 1024 then s
  else String.ofList (FvdepAudit.Doc.Spec.longestPrefix 1021 s.toList) ++ "..."

end FvdepAudit.Line.Spec
