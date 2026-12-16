/-! Lock-file text shared by the TOML (M) + YAML (Y) readers (`docs/contracts/U12-scan.md` M1, Y1,
Y6): strict UTF-8 + a refusal's location. -/

namespace FvdepCore.Scan

/-- A reader's refusal: 1-based line + column (Unicode scalar values; a tab counts 1, CR LF = one
line end) + its cause; line 0 + column 0 = the end of the file (Y6's `end of file`). -/
structure Refusal where
  line : Nat
  col : Nat
  cause : String
  deriving Repr, DecidableEq, Inhabited

/-- The characters `b` encodes, when `b` is UTF-8 (`ByteArray.utf8Decode?`: strict — no
overlong form, surrogate or code point past U+10FFFF). -/
def decode (b : ByteArray) : Option (List Char) := b.utf8Decode?.map (·.toList)

/-- Line + column after the characters `cs` (a loop). -/
def locateGo : List Char → Nat → Nat → Nat × Nat
  | [], l, c => (l, c)
  | '\r' :: '\n' :: r, l, _ => locateGo r (l + 1) 1
  | '\n' :: r, l, _ => locateGo r (l + 1) 1
  | _ :: r, l, c => locateGo r l (c + 1)

/-- The location of the character `rem` characters before the end of `cs` (the end itself at
`rem = 0`). -/
def locate (cs : List Char) (rem : Nat) : Nat × Nat := locateGo (cs.take (cs.length - rem)) 1 1

/-- The refusal at `rem` characters before the end of `cs`. -/
def refusal (cs : List Char) (rem : Nat) (cause : String) : Refusal :=
  let (l, c) := locate cs rem
  ⟨l, c, cause⟩

end FvdepCore.Scan
