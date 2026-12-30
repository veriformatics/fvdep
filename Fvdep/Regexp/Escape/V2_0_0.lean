import Fvdep.Abi.V1_1_0

/-! `regexp.escape@2.0.0`: ECMA-262 §22.2.5.1, `RegExp.escape` (17th edition, June 2026), for every
JavaScript string. The result is a copy of the string in which equivalent escape sequences replace
the characters that can be special in a regular expression. `Correct` is the statement, and
`CorrectBytes` is the same statement for a program over byte arrays. The definitions above them, and
`bytesOf` of `Fvdep.Abi.V1_1_0`, are the words that they use.

A JavaScript string is a list of 16-bit code units (§6.1.4). A character (the standard says code
point) above U+FFFF is two code units, a leading surrogate and a trailing surrogate after it. A
surrogate without its partner is a character by itself, and the standard writes it as its code.

The standard gives this operation as a procedure, so the program below is the statement read as a
program. This contract differs from the standard in these points. The standard takes white space
from the latest Unicode Standard (§2): this contract takes it from Unicode 18.0. The standard says
nothing about bytes: here, a byte array holds a string as two bytes for each code unit, the low byte
first. The standard's error for a value that is not a string and its limit for the length of a
string are not part of this contract.

Version 1.1.0 is the same operation for texts. A text has no surrogate without its partner. For
every text, both versions give the same result. -/

namespace Fvdep.Regexp.Escape.V2_0_0

/-- ASCII characters as code units. -/
def ascii (text : List Char) : List UInt16 := text.map fun c => c.toNat.toUInt16

/-- §22.2.1, SyntaxCharacter, and the slash. -/
def syntaxSigns : List UInt16 := ascii "^$\\.*+?()[]{}|/".toList

/-- §22.2.1.7, "ControlEscape Code Point Values": the control characters that have a letter. -/
def controls : List (UInt16 × Char) :=
  [(0x09, 't'), (0x0A, 'n'), (0x0B, 'v'), (0x0C, 'f'), (0x0D, 'r')]

/-- §22.2.5.1.1, otherPunctuators: the other punctuation of ASCII, all but `_`. -/
def otherSigns : List UInt16 := ascii ",-=<>#&!%:;@~'`\"".toList

/-- §12.2, §12.3: the white space and the line ends that have no letter in `controls`. They are
U+FEFF, U+2028, U+2029 and the category Space_Separator of Unicode 18.0. -/
def spaces : List UInt16 :=
  [0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,
    0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF]

/-- §6.1.4: a leading surrogate. A character above U+FFFF starts with one. -/
def isLeading (unit : UInt16) : Bool := 0xD800 ≤ unit && unit ≤ 0xDBFF

/-- §6.1.4: a trailing surrogate. A character above U+FFFF ends with one. -/
def isTrailing (unit : UInt16) : Bool := 0xDC00 ≤ unit && unit ≤ 0xDFFF

/-- A leading surrogate or a trailing surrogate. -/
def isSurrogate (unit : UInt16) : Bool := isLeading unit || isTrailing unit

/-- §12.7, §12.9.3: an ASCII letter or an ASCII digit. -/
def isAsciiLetterOrDigit (unit : UInt16) : Bool :=
  (0x30 ≤ unit && unit ≤ 0x39) || (0x41 ≤ unit && unit ≤ 0x5A) || (0x61 ≤ unit && unit ≤ 0x7A)

/-- §11.1.4, §11.1.5, StringToCodePoints: the characters of a string, each one as its code units. A
leading surrogate and a trailing surrogate right after it are one character. Every other code unit
is a character by itself. -/
def characters : List UInt16 → List (List UInt16)
  | first :: second :: rest =>
    if isLeading first && isTrailing second then [first, second] :: characters rest
    else [first] :: characters (second :: rest)
  | [last] => [[last]]
  | [] => []

/-- §22.2.5.1, §22.2.5.1.1, §25.5.4.4: the code of a code unit. It is `\x` for a value below 256,
else `\u`, then the value in lowercase hexadecimal digits. The standard adds zeros before them, up
to two digits after `\x` and four after `\u`. No zeros are needed here: each code unit that this
contract writes as its code has two digits after `\x` or four after `\u`. -/
def code (unit : UInt16) : List UInt16 :=
  ascii ((if unit < 256 then "\\x" else "\\u").toList ++ Nat.toDigits 16 unit.toNat)

/-- §22.2.5.1.1, EncodeForRegExpEscape: how a character is written. The first rule that fits
decides. No rule fits a character of two code units, so it stays as it is: every sign is an ASCII
character, and no white space of Unicode 18.0 is above U+FFFF. -/
def written : List UInt16 → List UInt16
  | [unit] =>
    if syntaxSigns.contains unit then ascii ['\\'] ++ [unit]
    else
      match controls.lookup unit with
      | some letter => ascii ['\\', letter]
      | none =>
        if otherSigns.contains unit || spaces.contains unit || isSurrogate unit then code unit
        else [unit]
  | pair => pair

/-- A correct program gives the empty string for the empty string. For any other string, it writes
the characters in their order. It writes an ASCII letter or an ASCII digit at the start as its
`code`. It writes every other character as `written` says. -/
def Correct (escape : List UInt16 → List UInt16) : Prop :=
  escape [] = [] ∧
    ∀ first rest,
      escape (first :: rest) =
        if isAsciiLetterOrDigit first then code first ++ (characters rest).flatMap written
        else (characters (first :: rest)).flatMap written

/-- The same statement for a program over byte arrays: for the bytes of a string it gives the bytes
of the string that a correct program gives. It refuses an odd number of bytes. -/
def CorrectBytes (escape : ByteArray → Option ByteArray) : Prop :=
  (∃ program,
      Correct program ∧
        ∀ string,
          escape (Fvdep.Abi.V1_1_0.bytesOf string) =
            some (Fvdep.Abi.V1_1_0.bytesOf (program string))) ∧
    ∀ input, input.size % 2 = 1 → escape input = none

/-! ## The simplest program -/

def escape : List UInt16 → List UInt16
  | [] => []
  | first :: rest =>
    if isAsciiLetterOrDigit first then code first ++ (characters rest).flatMap written
    else (characters (first :: rest)).flatMap written

/-- A program is correct exactly when it gives the same result as `escape` for every input. -/
def oneResult : Prop := ∀ f, Correct f ↔ f = escape

/-- A program over byte arrays is correct exactly when it gives the same result as
`Fvdep.Abi.V1_1_0.utf16le escape` for every input. For the bytes of a string, it gives the bytes of
the result of `escape`. It refuses an odd number of bytes. -/
def oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_1_0.utf16le escape

end Fvdep.Regexp.Escape.V2_0_0
