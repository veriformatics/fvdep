/-! `regexp.escape@1.0.0`: ECMA-262's `RegExp.escape` (§22.2.5.1) over text: from a text, the
regular expression pattern text that stands for it, character by character. A syntax character or
`/` gets a backslash in front. A control character of Table 63 becomes its escape there (a line
feed: `\n`). Each of the 16 `otherPunctuators` (every other ASCII punctuation character except `_`)
and each remaining white space character or line terminator becomes `\xHH` or `\uHHHH`, with
lowercase hexadecimal digits. An ASCII letter or digit in first place becomes `\xHH`. Any other
character stays as it is. A text holds no lone surrogate: the standard writes one as `\uHHHH`, and
this contract leaves it out.

The obligations say what the result means. A reader of literal pattern terms (`literal`) reads the
result as the text, also when a further sequence of such terms follows it (`readsBack`). The result
holds none of the `otherPunctuators`, no white space and no line terminator, not even after a
backslash (`noOtherPunctuator`). It never starts with an ASCII letter or digit (`headSafe`). -/

namespace Fvdep.Regexp.Escape.V1_0_0

/-- §22.2.1 SyntaxCharacter. -/
def syntaxCharacter (c : Char) : Bool :=
  ['^', '$', '\\', '.', '*', '+', '?', '(', ')', '[', ']', '{', '}', '|'].contains c

/-- Table 63 (§22.2.1.7): each ControlEscape letter and the character it stands for. -/
def controls : List (Char × Char) :=
  [('t', '\x09'), ('n', '\x0a'), ('v', '\x0b'), ('f', '\x0c'), ('r', '\x0d')]

/-- §22.2.5.1.1 step 3: `otherPunctuators`. -/
def otherPunctuator (c : Char) : Bool :=
  [',', '-', '=', '<', '>', '#', '&', '!', '%', ':', ';', '@', '~', '\'', '`', '"'].contains c

/-- §12.2 WhiteSpace (Table 31; the Space_Separator characters U+0020, U+00A0, U+1680,
U+2000–U+200A, U+202F, U+205F, U+3000) and §12.3 LineTerminator (Table 32). -/
def whiteSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n = 32 || n = 160 || n = 5760 || (8192 ≤ n && n ≤ 8202) || n = 8232 ||
    n = 8233 ||
    n = 8239 ||
    n = 8287 ||
    n = 12288 ||
    n = 65279

/-- §12.9.3 DecimalDigit or §12.7 AsciiLetter. -/
def digitOrLetter (c : Char) : Bool := c.isDigit || c.isAlpha

/-- The lowercase hex digit of `d` < 16. -/
def hexDigit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- `\xHH` of a code point up to 0xFF. -/
def hexEscape (n : Nat) : List Char := ['\\', 'x', hexDigit (n / 16), hexDigit (n % 16)]

/-- `\uHHHH` of a code unit (§25.5.4.4 UnicodeEscape). -/
def unicodeEscape (n : Nat) : List Char :=
  ['\\', 'u', hexDigit (n / 4096), hexDigit (n / 256 % 16), hexDigit (n / 16 % 16),
    hexDigit (n % 16)]

/-- §22.2.5.1.1 EncodeForRegExpEscape. Every character that its step 5 escapes lies below U+10000,
so it is one code unit. -/
def encode (c : Char) : List Char :=
  if syntaxCharacter c || c = '/' then ['\\', c]
  else
    match controls.find? fun p => p.2 = c with
    | some p => ['\\', p.1]
    | none =>
      if otherPunctuator c || whiteSpace c then
        if c.toNat ≤ 255 then hexEscape c.toNat else unicodeEscape c.toNat
      else [c]

/-- §22.2.5.1 `RegExp.escape`: a leading digit or ASCII letter as `\xHH` (step 4.a), every other
character through `encode` (step 4.b). -/
def escape : List Char → List Char
  | [] => []
  | c :: cs => (if digitOrLetter c then hexEscape c.toNat else encode c) ++ cs.flatMap encode

/-! ## Pattern text made of literal characters, read by the grammar -/

/-- A HexDigit's value (§12.9.3). -/
def hexValue (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87) else if 65 ≤ n && n ≤ 70 then some (n - 55) else none

/-- Where the reader stands: between two terms, after a backslash, or inside a hex escape with
`left + 1` digits to come after those of value `v`. -/
inductive Pending where
  | term
  | escape
  | hex (left v : Nat)

/-- `literal` from a state of the reader. -/
def literalFrom : Pending → List Char → Option (List Char)
  | .term, [] => some []
  | .escape, [] => none
  | .hex _ _, [] => none
  | .term, c :: cs =>
    if c = '\\' then literalFrom .escape cs
    else if syntaxCharacter c || c = '/' then none else (literalFrom .term cs).map fun t => c :: t
  | .escape, c :: cs =>
    if c = 'x' then literalFrom (.hex 1 0) cs
    else
      if c = 'u' then literalFrom (.hex 3 0) cs
      else
        match controls.find? fun p => p.1 = c with
        | some p => (literalFrom .term cs).map fun t => p.2 :: t
        | none =>
          if syntaxCharacter c || c = '/' then (literalFrom .term cs).map fun t => c :: t else none
  | .hex left v, c :: cs =>
    match hexValue c with
    | none => none
    | some d =>
      match left with
      | k + 1 => literalFrom (.hex k (16 * v + d)) cs
      | 0 =>
        if 16 * v + d < 55296 || 57343 < 16 * v + d then
          (literalFrom .term cs).map fun t => Char.ofNat (16 * v + d) :: t
        else none

/-- The characters that pattern text matches, in order, where every term is one literal character:
a PatternCharacter other than `/`, or `\` followed by a ControlEscape, a HexEscapeSequence, four
hexadecimal digits after `u` that name no surrogate, a SyntaxCharacter or `/` (§22.2.1 Atom,
AtomEscape and CharacterEscape with `[+UnicodeMode]`; the values: §22.2.1.7 CharacterValue). `none`
for any other text. Without Unicode mode a raw character above U+FFFF is two terms, one for each
code unit (§22.2.3.3 steps 12–14); the terms match the same text. The reader refuses a bare `/`
because it ends a regular expression literal (§12.9.5). -/
def literal (p : List Char) : Option (List Char) := literalFrom .term p

/-- From §22.2.5.1 steps 3–5 and the literal terms of §22.2.1 (their values: §22.2.1.7). Where
`literal` reads `p` as a text `t`, it reads the escape of `s` followed by `p` as `s` followed by
`t`; where it refuses `p`, it refuses the two together. With `p` empty: the escape of `s` reads
back as `s`. -/
def readsBack : Prop := ∀ s p : List Char, literal (escape s ++ p) = (literal p).map fun t => s ++ t

/-- From §22.2.5.1.1 steps 2–5: the result holds none of the `otherPunctuators`, no white space and
no line terminator, not even after a backslash. -/
def noOtherPunctuator : Prop :=
  ∀ (s : List Char) (c : Char), c ∈ escape s → (otherPunctuator c || whiteSpace c) = false

/-- From §22.2.5.1 step 4.a: the result never starts with an ASCII letter or digit. This rules out
the extensions of a preceding `\0`, `\1` or `\c` that the note in step 4.a.i describes. -/
def headSafe : Prop :=
  ∀ (s : List Char) (c : Char) (cs : List Char), escape s = c :: cs → digitOrLetter c = false

end Fvdep.Regexp.Escape.V1_0_0
