/-! `regexp.escape@1.1.0`: ECMA-262 §22.2.5.1, `RegExp.escape` (17th edition, June 2026). The result
is a copy of the text in which equivalent escape sequences replace the characters that can be
special in a regular expression. `Correct` is the statement. The definitions above it are the words
that it uses.

The standard gives this operation as a procedure, so the program below is the statement read as a
program. A text holds no lone surrogate: the standard writes one as `\uHHHH`, and this contract
leaves it out. -/

namespace Fvdep.Regexp.Escape.V1_1_0

/-- §22.2.1, SyntaxCharacter, and the slash. -/
def syntaxSigns : List Char := "^$\\.*+?()[]{}|/".toList

/-- §22.2.1.7, "ControlEscape Code Point Values": the control characters that have a letter. -/
def controls : List (Char × Char) :=
  [('\t', 't'), ('\n', 'n'), ('\x0b', 'v'), ('\x0c', 'f'), ('\r', 'r')]

/-- §22.2.5.1.1, otherPunctuators: the other punctuation of ASCII, all but `_`. -/
def otherSigns : List Char := ",-=<>#&!%:;@~'`\"".toList

/-- §12.2, §12.3: the other white space and line ends, by their code points. -/
def spaces : List Nat :=
  [0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,
    0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF]

/-- The code of a character: `\x` for a code point below 256, else `\u`, then the code point in
lowercase hexadecimal digits. The characters that this contract writes as codes have two digits
after `\x` and four after `\u`. -/
def code (c : Char) : List Char :=
  (if c.toNat < 256 then "\\x" else "\\u").toList ++ Nat.toDigits 16 c.toNat

/-- §22.2.5.1.1: how a character is written. The first rule that fits decides. -/
def written (c : Char) : List Char :=
  if syntaxSigns.contains c then ['\\', c]
  else
    match controls.lookup c with
    | some letter => ['\\', letter]
    | none => if otherSigns.contains c || spaces.contains c.toNat then code c else [c]

/-- A correct program gives the empty text for the empty text. For any other text, it writes the
characters in their order. It writes an ASCII letter or an ASCII digit at the start as its code. It
writes every other character as `written` says. -/
def Correct (escape : List Char → List Char) : Prop :=
  escape [] = [] ∧
    ∀ first rest,
      escape (first :: rest) =
        (if first.isAlphanum then code first else written first) ++ rest.flatMap written

/-! ## The simplest program -/

def escape : List Char → List Char
  | [] => []
  | first :: rest =>
    (if first.isAlphanum then code first else written first) ++ rest.flatMap written

/-- A program is correct exactly when it gives the same result as `escape` for every input. -/
def oneResult : Prop := ∀ f, Correct f ↔ f = escape

end Fvdep.Regexp.Escape.V1_1_0
