import FvdepCore.Scan.Yaml

/-! The YAML subset Y of the U12 scan contract (Y1–Y5, B2): which bytes denote which documents.
Characters → lines (Y1) → the stream's documents (Y2) → each document's block structure over its
lines (Y3), with one-line values (Y4) + the key rules (Y4, Y5). A line relation `P … ls x rest`
reads `x` from the front of the lines `ls` (blank lines skipped first), leaving the lines `rest`; a
character relation `P cs x rest` reads `x` from the front of `cs`, leaving `rest`. Written from the
contract + YAML 1.2.2, restricted as Y states; never imported by shipped code. -/

namespace FvdepAudit.Scan.Yaml.Spec

open FvdepCore.Scan.Yaml (Line Node Style)

/-! ## Characters + lines (Y1) -/

/-- Y1: YAML's printable set inside a line: tab, U+0020–U+007E, U+0085, U+00A0–U+D7FF,
U+E000–U+FFFD, U+10000–U+10FFFF (a line feed or carriage return ends a line, never sits in one). -/
def Printable (c : Char) : Prop :=
  c = '\t' ∨
    (0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7E) ∨
    c.toNat = 0x85 ∨
    (0xA0 ≤ c.toNat ∧ c.toNat ≤ 0xD7FF) ∨ (0xE000 ≤ c.toNat ∧ c.toNat ≤ 0xFFFD) ∨ 0x10000 ≤ c.toNat

/-- Y1: the text's lines numbered from `k`: printable characters each, ended by LF or CR LF, the
last one by the text's end (the final line end optional: nothing after a final line end makes no
line); a line's `brk` = a line end follows it. -/
inductive LinesP : Nat → List Char → List Line → Prop
  | nil {k : Nat} : LinesP k [] []
  | last {k : Nat} {l : List Char} : l ≠ [] → (∀ c ∈ l, Printable c) → LinesP k l [⟨k, l, false⟩]
  |
  lf {k : Nat} {l rest : List Char} {ls : List Line} :
    (∀ c ∈ l, Printable c) →
      LinesP (k + 1) rest ls → LinesP k (l ++ '\n' :: rest) (⟨k, l, true⟩ :: ls)
  |
  crlf {k : Nat} {l rest : List Char} {ls : List Line} :
    (∀ c ∈ l, Printable c) →
      LinesP (k + 1) rest ls → LinesP k (l ++ '\r' :: '\n' :: rest) (⟨k, l, true⟩ :: ls)

/-- Y3: a line of spaces alone (or empty): blank, anywhere. -/
def blank (l : Line) : Bool := l.chars.all (· == ' ')

/-! ## The stream (Y2) -/

/-- Y2: the document marker: `---` alone on its line from column 1. -/
def Marker (l : Line) : Prop := l.chars = ['-', '-', '-']

/-- Y2: a refused marker line: `---` + a space or tab (content after the marker), or the document
end `...` alone or + a space or tab. -/
def BadMarker (l : Line) : Prop :=
  (∃ c r, l.chars = '-' :: '-' :: '-' :: c :: r ∧ (c = ' ' ∨ c = '\t')) ∨
    l.chars = ['.', '.', '.'] ∨ ∃ c r, l.chars = '.' :: '.' :: '.' :: c :: r ∧ (c = ' ' ∨ c = '\t')

/-- Y2: a document's lines hold no marker line of either kind. -/
def NoMarker (ls : List Line) : Prop := ∀ l ∈ ls, ¬Marker l ∧ ¬BadMarker l

/-- Y2: the lines' documents: one; one after a marker line that blank lines alone precede; two
separated by a marker line, the first holding a line that is not blank; or two, the first opened by
a marker line after blank lines alone. A third document (a further marker line) has no rule. -/
inductive StreamP : List Line → List (List Line) → Prop
  | one {d : List Line} : NoMarker d → StreamP d [d]
  |
  lead {b d : List Line} {m : Line} :
    (∀ l ∈ b, blank l = true) → Marker m → NoMarker d → StreamP (b ++ m :: d) [b ++ d]
  |
  two {d1 d2 : List Line} {m : Line} :
    NoMarker d1 →
      (∃ l ∈ d1, blank l = false) → Marker m → NoMarker d2 → StreamP (d1 ++ m :: d2) [d1, d2]
  |
  leadTwo {b d1 d2 : List Line} {m m' : Line} :
    (∀ l ∈ b, blank l = true) →
      Marker m →
      NoMarker d1 → Marker m' → NoMarker d2 → StreamP (b ++ m :: (d1 ++ m' :: d2)) [b ++ d1, d2]

/-! ## A document's lines (Y3) -/

/-- A line's indentation: its leading spaces. -/
def indent (l : Line) : Nat := (l.chars.takeWhile (· == ' ')).length

/-- The lines from the first that is not blank (Y3: blank lines sit anywhere). -/
def skipB (ls : List Line) : List Line := ls.dropWhile blank

/-- Y1 + Y3: `l` is a structural line at column `n` holding `st`: `n` spaces, then `st`, whose first
character is no space, no tab (a tab in indentation) + no `#` (a comment); the line ends in neither
a space nor a tab. -/
def Struct (l : Line) (n : Nat) (st : List Char) : Prop :=
  l.chars = List.replicate n ' ' ++ st ∧
    (∃ c r, st = c :: r ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '#') ∧
    l.chars.getLast? ≠ some ' ' ∧ l.chars.getLast? ≠ some '\t'

/-- A block collection at column `n` ends before `ls`: only blank lines are left, or the next line
that is not blank sits left of `n`. -/
def Ends (n : Nat) (ls : List Line) : Prop := ∀ l ∈ (skipB ls).head?, indent l < n

/-! ## Scalars (Y4, B2) -/

/-- B2: a decoded key or scalar holds at most 65,536 bytes of UTF-8. -/
def Fits (d : List Char) : Prop := (String.ofList d).utf8ByteSize ≤ 65536

/-- Y4: the indicators no plain scalar starts with: `-?:,[]{}#&*!|>'"%@` + the backtick. -/
def Indicator (c : Char) : Prop :=
  c ∈
    ['-', '?', ':', ',', '[', ']', '{', '}', '#', '&', '*', '!', '|', '>', '\'', '"', '%', '@', '`']

/-- Y4: a plain scalar's text, on one line: no leading indicator; no `: `, ` #` or tab inside; no
trailing `:` or space; in flow context (`flow`) none of `,[]{}`; within B2's cap. -/
def PlainP (flow : Bool) (p : List Char) : Prop :=
  (∃ c r, p = c :: r ∧ ¬Indicator c) ∧
    ¬[':', ' '] <:+: p ∧
    ¬[' ', '#'] <:+: p ∧
    '\t' ∉ p ∧
    p.getLast? ≠ some ':' ∧
    p.getLast? ≠ some ' ' ∧ (flow = true → ∀ c ∈ p, c ∉ [',', '[', ']', '{', '}']) ∧ Fits p

/-- Y4: a single-quoted scalar's body (`''` stands for `'`) and its text. -/
inductive SingleP : List Char → List Char → Prop
  | nil : SingleP [] []
  | char {c : Char} {cs s : List Char} : c ≠ '\'' → SingleP cs s → SingleP (c :: cs) (c :: s)
  | quote {cs s : List Char} : SingleP cs s → SingleP ('\'' :: '\'' :: cs) ('\'' :: s)

/-- Y4: a double-quoted scalar's one-character escapes `\0 \a \b \t \n \v \f \r \e \" \/ \\ \N \_ \L
\P` and the character each denotes. -/
inductive EscP : Char → Char → Prop
  | nul : EscP '0' '\x00'
  | bel : EscP 'a' '\x07'
  | bs : EscP 'b' '\x08'
  | tab : EscP 't' '\t'
  | lf : EscP 'n' '\n'
  | vt : EscP 'v' '\x0b'
  | ff : EscP 'f' '\x0c'
  | cr : EscP 'r' '\r'
  | esc : EscP 'e' '\x1b'
  | dquote : EscP '"' '"'
  | slash : EscP '/' '/'
  | backslash : EscP '\\' '\\'
  | nel : EscP 'N' '\u0085'
  | nbsp : EscP '_' '\u00A0'
  | lsep : EscP 'L' '\u2028'
  | psep : EscP 'P' '\u2029'

/-- A hex digit's value, either case. -/
def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else
    if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

/-- The number hex digits `hs` spell, most significant first, when each is a hex digit. -/
def hexNumber (hs : List Char) : Option Nat :=
  hs.foldlM (fun n c => (hexValue c).map fun v => 16 * n + v) 0

/-- Y4: `\xXX`, `\uXXXX`, `\UXXXXXXXX` (2, 4, 8 hex digits, either case) denote the character whose
code is their value — Lean's `Char` holds exactly the Unicode scalar values, so a surrogate or a
value past U+10FFFF denotes none. -/
inductive HexEscP : Char → List Char → Char → Prop
  |
  mk {w d : Char} {hs : List Char} {n : Nat} :
    (w = 'x' ∧ hs.length = 2 ∨ w = 'u' ∧ hs.length = 4 ∨ w = 'U' ∧ hs.length = 8) →
      hexNumber hs = some n → d.toNat = n → HexEscP w hs d

/-- Y4: a double-quoted scalar's body + its text: characters but `"` + `\`, and escapes. -/
inductive DoubleP : List Char → List Char → Prop
  | nil : DoubleP [] []
  |
  char {c : Char} {cs s : List Char} :
    c ≠ '"' → c ≠ '\\' → DoubleP cs s → DoubleP (c :: cs) (c :: s)
  |
  esc {e d : Char} {cs s : List Char} : EscP e d → DoubleP cs s → DoubleP ('\\' :: e :: cs) (d :: s)
  |
  hex {w d : Char} {hs cs s : List Char} :
    HexEscP w hs d → DoubleP cs s → DoubleP ('\\' :: w :: (hs ++ cs)) (d :: s)

/-- Y4: a whole quoted scalar on one line (its quotes included) + its text, within B2's cap. -/
inductive QuotedP : List Char → List Char → Prop
  | single {body s : List Char} : SingleP body s → Fits s → QuotedP ('\'' :: (body ++ ['\''])) s
  | double {body s : List Char} : DoubleP body s → Fits s → QuotedP ('"' :: (body ++ ['"'])) s

/-! ## Typing (Y5) -/

/-- A character class: inclusive ranges. -/
abbrev Cls := List (Char × Char)

/-- The regular expressions Y5's token tables use. -/
inductive RE where
  | eps
  | chr (k : Cls)
  | many (k : Cls)
  | seq (a b : RE)
  | alt (a b : RE)

/-- `c` lies in class `k`. -/
def InCls (k : Cls) (c : Char) : Prop := ∃ r ∈ k, r.1 ≤ c ∧ c ≤ r.2

/-- The texts an expression matches whole: `chr k` one character of `k`, `many k` a run of them. -/
inductive Matches : RE → List Char → Prop
  | eps : Matches .eps []
  | chr {k : Cls} {c : Char} : InCls k c → Matches (.chr k) [c]
  | many {k : Cls} {cs : List Char} : (∀ c ∈ cs, InCls k c) → Matches (.many k) cs
  | seq {a b : RE} {p q : List Char} : Matches a p → Matches b q → Matches (.seq a b) (p ++ q)
  | altL {a b : RE} {p : List Char} : Matches a p → Matches (.alt a b) p
  | altR {a b : RE} {p : List Char} : Matches b p → Matches (.alt a b) p

/-- One character. -/
def one (c : Char) : Cls := [(c, c)]

/-- Optional. -/
def opt (r : RE) : RE := .alt .eps r

/-- The characters in order. -/
def lit : List Char → RE
  | [] => .eps
  | c :: cs => .seq (.chr (one c)) (lit cs)

/-- In sequence. -/
def seqs : List RE → RE
  | [] => .eps
  | r :: rs => .seq r (seqs rs)

/-- Any one of (none: the empty class, which matches nothing). -/
def alts : List RE → RE
  | [] => .chr []
  | r :: rs => .alt r (alts rs)

/-- One or more characters of `k`. -/
def plus (k : Cls) : RE := .seq (.chr k) (.many k)

/-- Exactly `n` characters of `k`. -/
def times : Nat → Cls → RE
  | 0, _ => .eps
  | n + 1, k => .seq (.chr k) (times n k)

/-- `[0-9]`. -/
def digit : Cls := [('0', '9')]

/-- `[-+]`. -/
def sign : Cls := [('+', '+'), ('-', '-')]

/-- `[0-9a-fA-F]`. -/
def hexd : Cls := [('0', '9'), ('a', 'f'), ('A', 'F')]

/-- `[eE][-+]?[0-9]+`. -/
def exponent : RE := seqs [.chr [('e', 'e'), ('E', 'E')], opt (.chr sign), plus digit]

/-- `(inf|Inf|INF)`. -/
def infs : RE := alts [lit ['i', 'n', 'f'], lit ['I', 'n', 'f'], lit ['I', 'N', 'F']]

/-- `(nan|NaN|NAN)`. -/
def nans : RE := alts [lit ['n', 'a', 'n'], lit ['N', 'a', 'N'], lit ['N', 'A', 'N']]

/-- YAML 1.2.2 §10.3.2's int: `[-+]?[0-9]+` | `0o[0-7]+` | `0x[0-9a-fA-F]+`. -/
def coreInt : RE :=
  alts
    [seqs [opt (.chr sign), plus digit], seqs [lit ['0', 'o'], plus [('0', '7')]],
      seqs [lit ['0', 'x'], plus hexd]]

/-- YAML 1.2.2 §10.3.2's float: `[-+]?(\.[0-9]+|[0-9]+(\.[0-9]*)?)([eE][-+]?[0-9]+)?` |
`[-+]?\.(inf|Inf|INF)` | `\.(nan|NaN|NAN)`. -/
def coreFloat : RE :=
  alts
    [seqs
        [opt (.chr sign),
          alts
            [seqs [.chr (one '.'), plus digit],
              seqs [plus digit, opt (seqs [.chr (one '.'), .many digit])]],
          opt exponent],
      seqs [opt (.chr sign), .chr (one '.'), infs], seqs [.chr (one '.'), nans]]

/-- js-yaml 4's `resolveYamlInteger` (pnpm 9–10's `@zkochan/js-yaml` 0.0.7): an optional sign, then
`0` alone, or `0b`/`0x`/`0o` + digits of that base with `_` anywhere but last, or decimal digits
with `_` neither first nor last, a leading `0` followed by a digit — `[-+]?`, then one of `0`,
`0b[01_]*[01]`,
`0x[0-9a-fA-F_]*[0-9a-fA-F]`, `0o[0-7_]*[0-7]`, `0[0-9]([0-9_]*[0-9])?`, `[1-9]([0-9_]*[0-9])?`. -/
def jsInt : RE :=
  seqs
    [opt (.chr sign),
      alts
        [lit ['0'], seqs [lit ['0', 'b'], .many [('_', '_'), ('0', '1')], .chr [('0', '1')]],
          seqs [lit ['0', 'x'], .many (('_', '_') :: hexd), .chr hexd],
          seqs [lit ['0', 'o'], .many [('_', '_'), ('0', '7')], .chr [('0', '7')]],
          seqs [lit ['0'], .chr digit, opt (seqs [.many (('_', '_') :: digit), .chr digit])],
          seqs [.chr [('1', '9')], opt (seqs [.many (('_', '_') :: digit), .chr digit])]]]

/-- js-yaml 4's float (its trailing-`_` rule apart, in `Typed`):
`[-+]?[0-9][0-9_]*(\.[0-9_]*)?([eE][-+]?[0-9]+)?` | `\.[0-9_]+([eE][-+]?[0-9]+)?` |
`[-+]?\.(inf|Inf|INF)` | `\.(nan|NaN|NAN)`. -/
def jsFloat : RE :=
  alts
    [seqs
        [opt (.chr sign), .chr digit, .many (('_', '_') :: digit),
          opt (seqs [.chr (one '.'), .many (('_', '_') :: digit)]), opt exponent],
      seqs [.chr (one '.'), plus (('_', '_') :: digit), opt exponent],
      seqs [opt (.chr sign), .chr (one '.'), infs], seqs [.chr (one '.'), nans]]

/-- `[0-9]{1,2}`. -/
def digits12 : RE := seqs [.chr digit, opt (.chr digit)]

/-- `[ \t]`. -/
def blankC : Cls := [(' ', ' '), ('\t', '\t')]

/-- js-yaml 4's timestamp, date form: `[0-9]{4}-[0-9]{2}-[0-9]{2}`. -/
def date : RE := seqs [times 4 digit, .chr (one '-'), times 2 digit, .chr (one '-'), times 2 digit]

/-- js-yaml 4's timestamp, full form: `[0-9]{4}-[0-9]{1,2}-[0-9]{1,2}`, then `[Tt]` or `[ \t]+`,
then `[0-9]{1,2}:[0-9]{2}:[0-9]{2}(\.[0-9]*)?`, then the optional zone
`([ \t]*(Z|[-+][0-9]{1,2}(:[0-9]{2})?))?`. -/
def timestamp : RE :=
  seqs
    [times 4 digit, .chr (one '-'), digits12, .chr (one '-'), digits12,
      alts [.chr [('T', 'T'), ('t', 't')], plus blankC], digits12, .chr (one ':'), times 2 digit,
      .chr (one ':'), times 2 digit, opt (seqs [.chr (one '.'), .many digit]),
      opt
        (seqs
          [.many blankC,
            alts
              [lit ['Z'], seqs [.chr sign, digits12, opt (seqs [.chr (one ':'), times 2 digit])]]])]

/-- Y5's literal tokens: null `~ null Null NULL` + the empty scalar, bool
`true True TRUE false False FALSE`, merge `<<`. -/
def literals : List (List Char) :=
  [[], ['~'], ['n', 'u', 'l', 'l'], ['N', 'u', 'l', 'l'], ['N', 'U', 'L', 'L'],
    ['t', 'r', 'u', 'e'], ['T', 'r', 'u', 'e'], ['T', 'R', 'U', 'E'], ['f', 'a', 'l', 's', 'e'],
    ['F', 'a', 'l', 's', 'e'], ['F', 'A', 'L', 'S', 'E'], ['<', '<']]

/-- Y5: a plain text one of the two token tables types (YAML 1.2.2 core ∪ js-yaml 4's default
implicit resolvers): no string. -/
def Typed (t : List Char) : Prop :=
  t ∈ literals ∨
    Matches coreInt t ∨
    Matches coreFloat t ∨
    Matches jsInt t ∨
    (Matches jsFloat t ∧ t.getLast? ≠ some '_') ∨ Matches date t ∨ Matches timestamp t

/-! ## Keys (Y3, Y4, Y5) -/

/-- A text's length in UTF-16 code units (a key's presentation, Y4). -/
def u16 (cs : List Char) : Nat := (cs.map fun c => if c.toNat < 0x10000 then 1 else 2).sum

/-- Y4 + Y5: an implicit key at the front of an entry's text, then `:` + `after` (nothing, or a
space first): a plain scalar no table types, or a whole quoted scalar; its presentation (source
text, quotes included) within 1,024 UTF-16 code units. -/
inductive ImplicitKeyP : List Char → String → List Char → Prop
  |
  plain {p after : List Char} :
    PlainP false p →
      ¬Typed p →
      u16 p ≤ 1024 →
      (after = [] ∨ after.head? = some ' ') →
      ImplicitKeyP (p ++ ':' :: after) (String.ofList p) after
  |
  quoted {span s after : List Char} :
    QuotedP span s →
      u16 span ≤ 1024 →
      (after = [] ∨ after.head? = some ' ') →
      ImplicitKeyP (span ++ ':' :: after) (String.ofList s) after

/-- Y3: an explicit key's text after `? `: a scalar key — plain (no table types it) or quoted, whole
— whose presentation passes 1,024 UTF-16 code units (the writers' long-key form). -/
inductive ExplicitKeyP : List Char → String → Prop
  |
  plain {p : List Char} :
    PlainP false p → ¬Typed p → 1024 < u16 p → ExplicitKeyP p (String.ofList p)
  |
  quoted {span s : List Char} :
    QuotedP span s → 1024 < u16 span → ExplicitKeyP span (String.ofList s)

/-! ## Flow collections (Y4: one line) -/

/-- A flow mapping's key: a quoted scalar or a plain one (flow context) no table types, its
presentation within 1,024 UTF-16 code units. -/
inductive FKeyP : List Char → String → List Char → Prop
  |
  quoted {span s rest : List Char} :
    QuotedP span s → u16 span ≤ 1024 → FKeyP (span ++ rest) (String.ofList s) rest
  |
  plain {p rest : List Char} :
    PlainP true p → ¬Typed p → u16 p ≤ 1024 → FKeyP (p ++ rest) (String.ofList p) rest

mutual
/-- Y4: a flow collection at the front of `cs`: `[]`, `[a, …]`, `{}`, `{k: v, …}` (separators
exactly `, ` + `: `, no space after an opening bracket). -/
inductive FlowP : List Char → Node → List Char → Prop
  | seqEmpty {rest : List Char} : FlowP ('[' :: ']' :: rest) (.seq []) rest
  |
  seq {cs rest : List Char} {items : List Node} :
    cs.head? ≠ some ' ' → ElemsP cs items rest → FlowP ('[' :: cs) (.seq items) rest
  | mapEmpty {rest : List Char} : FlowP ('{' :: '}' :: rest) (.map []) rest
  |
  map {cs rest : List Char} {kvs : List (String × Node)} :
    cs.head? ≠ some ' ' → MembersP cs kvs rest → FlowP ('{' :: cs) (.map kvs) rest
  /-- A flow sequence's elements after `[`, through its `]` (no trailing comma). -/
  inductive ElemsP : List Char → List Node → List Char → Prop
    | last {cs rest : List Char} {v : Node} : FNodeP cs v (']' :: rest) → ElemsP cs [v] rest
    |
    more {cs r rest : List Char} {v : Node} {vs : List Node} :
      FNodeP cs v (',' :: ' ' :: r) →
        r.head? ≠ some ' ' → ElemsP r vs rest → ElemsP cs (v :: vs) rest
  /-- A flow mapping's members after `{`, through its `}` (no trailing comma). -/
    inductive MembersP : List Char → List (String × Node) → List Char → Prop
      |
      last {cs r rest : List Char} {k : String} {v : Node} :
        FKeyP cs k (':' :: ' ' :: r) →
          r.head? ≠ some ' ' → FNodeP r v ('}' :: rest) → MembersP cs [(k, v)] rest
      |
      more {cs r r' rest : List Char} {k : String} {v : Node} {kvs : List (String × Node)} :
        FKeyP cs k (':' :: ' ' :: r) →
          r.head? ≠ some ' ' →
          FNodeP r v (',' :: ' ' :: r') →
          r'.head? ≠ some ' ' → MembersP r' kvs rest → MembersP cs ((k, v) :: kvs) rest
  /-- A flow node: a flow collection, a quoted scalar or a plain one (flow context). -/
        inductive FNodeP : List Char → Node → List Char → Prop
          | flow {cs rest : List Char} {v : Node} : FlowP cs v rest → FNodeP cs v rest
          |
          quoted {span s rest : List Char} :
            QuotedP span s → FNodeP (span ++ rest) (.scalar .quoted (String.ofList s)) rest
          |
          plain {p rest : List Char} :
            PlainP true p → FNodeP (p ++ rest) (.scalar .plain (String.ofList p)) rest
end

/-! ## Values (Y3, Y4) -/

/-- Y4: a literal block scalar's chomping: `|` clip, `|-` strip, `|+` keep. -/
inductive Chomp where
  | clip
  | strip
  | keep

/-- The header after `|`: nothing, `-` or `+` (an indentation indicator has none). -/
def chompOf : List Char → Option Chomp
  | [] => some .clip
  | ['-'] => some .strip
  | ['+'] => some .keep
  | _ => none

/-- YAML 1.2 §8.1.1.2's chomping of content lines `xs` (indentation removed), `brk` = a line break
follows the last: the text = the lines through the last that is not empty, joined by line feeds;
`strip` adds nothing, `clip` one line feed when any follows the text, `keep` each that follows (one
per line after the text, + the last line's own when `brk`). -/
def chomp (ch : Chomp) (xs : List (List Char)) (brk : Bool) : List Char :=
  let k := xs.length - (xs.reverse.takeWhile (· == [])).length
  let text := List.intercalate ['\n'] (xs.take k)
  let trail := xs.length - k
  match ch with
  | .strip => text
  | .clip => if 0 < trail ∨ brk = true then text ++ ['\n'] else text
  | .keep => text ++ List.replicate (trail + if brk then 1 else 0) '\n'

/-- Y4: a literal block scalar's content under an entry at column `e`: blank lines `b`, the first
line `c` that is not blank — its indentation `m` right of `e` —, then the lines `body` each blank or
at least `m` deep, until a line left of `m` that is not blank (or the end); `m` removed from each
line; a leading blank line holds at most `m` spaces; the text chomped, within B2's cap. -/
inductive BlockP : Nat → Chomp → List Line → List Char → List Line → Prop
  |
  mk {e m : Nat} {ch : Chomp} {b body rest : List Line} {c : Line} :
    (∀ x ∈ b, blank x = true ∧ x.chars.length ≤ m) →
      indent c = m →
      e < m →
      blank c = false →
      (∀ x ∈ body, blank x = true ∨ m ≤ indent x) →
      (∀ r ∈ rest.head?, blank r = false ∧ indent r < m) →
      Fits (chomp ch ((b ++ c :: body).map fun x => x.chars.drop m) (body.getLast?.getD c).brk) →
      BlockP e ch (b ++ c :: (body ++ rest))
        (chomp ch ((b ++ c :: body).map fun x => x.chars.drop m) (body.getLast?.getD c).brk) rest

/-- Y4: a one-line value: a flow collection, a whole quoted scalar or a plain one. -/
inductive InlineP : List Char → Node → Prop
  | flow {vt : List Char} {v : Node} : FlowP vt v [] → InlineP vt v
  | quoted {vt s : List Char} : QuotedP vt s → InlineP vt (.scalar .quoted (String.ofList s))
  | plain {vt : List Char} : PlainP false vt → InlineP vt (.scalar .plain (String.ofList vt))

/-- A value's text `vt` on its line, its entry at column `e`: a literal block scalar on the
following lines, or a one-line value. -/
inductive ValP : Nat → List Char → List Line → Node → List Line → Prop
  |
  block {e : Nat} {h s : List Char} {ch : Chomp} {ls rest : List Line} :
    chompOf h = some ch →
      BlockP e ch ls s rest → ValP e ('|' :: h) ls (.scalar .block (String.ofList s)) rest
  | inline {e : Nat} {vt : List Char} {ls : List Line} {v : Node} : InlineP vt v → ValP e vt ls v ls

/-! ## Block collections (Y3) -/

mutual
/-- Y3: a block mapping, its keys at column `n`: entries, then the lines after it. -/
inductive MapP : Nat → List Line → List (String × Node) → List Line → Prop
  |
  mk {n : Nat} {ls r rest : List Line} {kv : String × Node} {kvs : List (String × Node)} :
    EntryP n ls kv r → MapTailP n r kvs rest → MapP n ls (kv :: kvs) rest
  /-- A block mapping's further entries at column `n`, until its end (`Ends`). -/
  inductive MapTailP : Nat → List Line → List (String × Node) → List Line → Prop
    | stop {n : Nat} {ls : List Line} : Ends n ls → MapTailP n ls [] ls
    |
    more {n : Nat} {ls r rest : List Line} {kv : String × Node} {kvs : List (String × Node)} :
      EntryP n ls kv r → MapTailP n r kvs rest → MapTailP n ls (kv :: kvs) rest
  /-- Y3: one entry at column `n`: implicit (`<key>:` + its value), or explicit — the writers'
long-key form: `? <key>`, then the next line that is not blank at the same column `: <value>`
(exactly one space after `?` + `:`). -/
  inductive EntryP : Nat → List Line → String × Node → List Line → Prop
    |
    implicit {n : Nat} {ls ls' rest : List Line} {l : Line} {st : List Char} {kv : String × Node} :
      skipB ls = l :: ls' → Struct l n st → KeyedP n st ls' kv rest → EntryP n ls kv rest
    |
    explicit {n : Nat} {ls ls' ls'' rest : List Line} {l l2 : Line} {kt vt : List Char} {k : String}
      {v : Node} :
      skipB ls = l :: ls' →
        Struct l n ('?' :: ' ' :: kt) →
        kt.head? ≠ some ' ' →
        ExplicitKeyP kt k →
        skipB ls' = l2 :: ls'' →
        Struct l2 n (':' :: ' ' :: vt) →
        vt.head? ≠ some ' ' → AfterP n vt ls'' v rest → EntryP n ls (k, v) rest
  /-- An implicit entry's text `text` at column `c`: its key, then its value — a block collection on
the following lines (nothing after `:`), or after `: ` (exactly one space) on this line. -/
              inductive KeyedP : Nat → List Char → List Line → String × Node → List Line → Prop
                |
                child {c : Nat} {text : List Char} {ls rest : List Line} {k : String} {v : Node} :
                  ImplicitKeyP text k [] → ChildP c ls v rest → KeyedP c text ls (k, v) rest
                |
                value {c : Nat} {text vt : List Char} {ls rest : List Line} {k : String}
                  {v : Node} :
                  ImplicitKeyP text k (' ' :: vt) →
                    vt.head? ≠ some ' ' → ValP c vt ls v rest → KeyedP c text ls (k, v) rest
  /-- Y3: the block collection under a key at column `c`, on the following lines: a sequence or a
mapping at the column of the next line that is not blank, right of `c`. -/
    inductive ChildP : Nat → List Line → Node → List Line → Prop
      |
      seq {c : Nat} {ls ls' rest : List Line} {l : Line} {items : List Node} :
        skipB ls = l :: ls' →
          c < indent l → SeqP (indent l) ls items rest → ChildP c ls (.seq items) rest
      |
      map {c : Nat} {ls ls' rest : List Line} {l : Line} {kvs : List (String × Node)} :
        skipB ls = l :: ls' →
          c < indent l → MapP (indent l) ls kvs rest → ChildP c ls (.map kvs) rest
  /-- Y3: a block sequence, its `- ` at column `m`: entries, then the lines after it. -/
    inductive SeqP : Nat → List Line → List Node → List Line → Prop
      |
      mk {m : Nat} {ls r rest : List Line} {v : Node} {vs : List Node} :
        ItemP m ls v r → SeqTailP m r vs rest → SeqP m ls (v :: vs) rest
  /-- A block sequence's further entries at column `m`, until its end (`Ends`). -/
  inductive SeqTailP : Nat → List Line → List Node → List Line → Prop
    | stop {m : Nat} {ls : List Line} : Ends m ls → SeqTailP m ls [] ls
    |
    more {m : Nat} {ls r rest : List Line} {v : Node} {vs : List Node} :
      ItemP m ls v r → SeqTailP m r vs rest → SeqTailP m ls (v :: vs) rest
  /-- Y3: one sequence entry at column `m`: `- ` (exactly one space), then a compact mapping (its
keys at `m + 2`) or a value. -/
  inductive ItemP : Nat → List Line → Node → List Line → Prop
    |
    compact {m : Nat} {ls ls' rest : List Line} {l : Line} {t : List Char}
      {kvs : List (String × Node)} :
      skipB ls = l :: ls' →
        Struct l m ('-' :: ' ' :: t) →
        t.head? ≠ some ' ' → CompactP (m + 2) t ls' kvs rest → ItemP m ls (.map kvs) rest
    |
    value {m : Nat} {ls ls' rest : List Line} {l : Line} {t : List Char} {v : Node} :
      skipB ls = l :: ls' →
        Struct l m ('-' :: ' ' :: t) → t.head? ≠ some ' ' → ValP m t ls' v rest → ItemP m ls v rest
  /-- Y3: a compact mapping: its first entry's text `t` at column `c` on the current line, further
entries at `c` on the following lines. -/
      inductive CompactP : Nat → List Char → List Line → List (String × Node) → List Line → Prop
        |
        mk {c : Nat} {t : List Char} {ls r rest : List Line} {kv : String × Node}
          {kvs : List (String × Node)} :
          KeyedP c t ls kv r → MapTailP c r kvs rest → CompactP c t ls (kv :: kvs) rest
  /-- Y3: an explicit key's value after `: ` at column `n`: a compact mapping (its keys at `n + 2`)
or a value. -/
  inductive AfterP : Nat → List Char → List Line → Node → List Line → Prop
    |
    compact {n : Nat} {vt : List Char} {ls rest : List Line} {kvs : List (String × Node)} :
      CompactP (n + 2) vt ls kvs rest → AfterP n vt ls (.map kvs) rest
    |
    value {n : Nat} {vt : List Char} {ls rest : List Line} {v : Node} :
      ValP n vt ls v rest → AfterP n vt ls v rest
end

/-! ## B2's depth + Y4's unique keys -/

mutual
/-- A node's collection depth: a scalar 0, a sequence or mapping 1 + its deepest member. -/
def vdepth : Node → Nat
  | .scalar _ _ => 0
  | .seq vs => 1 + vdepthList vs
  | .map kvs => 1 + vdepthMembers kvs
/-- The deepest item. -/
def vdepthList : List Node → Nat
  | [] => 0
  | v :: vs => max (vdepth v) (vdepthList vs)
/-- The deepest member. -/
def vdepthMembers : List (String × Node) → Nat
  | [] => 0
  | (_, v) :: kvs => max (vdepth v) (vdepthMembers kvs)
end

mutual
/-- Y4: every mapping in the tree holds each decoded key once. -/
def KeysOK : Node → Prop
  | .scalar _ _ => True
  | .seq vs => KeysOKList vs
  | .map kvs => (kvs.map (·.1)).Nodup ∧ KeysOKMembers kvs
/-- Each item's mappings hold each key once. -/
def KeysOKList : List Node → Prop
  | [] => True
  | v :: vs => KeysOK v ∧ KeysOKList vs
/-- Each member's mappings hold each key once. -/
def KeysOKMembers : List (String × Node) → Prop
  | [] => True
  | (_, v) :: kvs => KeysOK v ∧ KeysOKMembers kvs
end

mutual
/-- A tree's node count (B2): a scalar 1, a sequence or mapping 1 + its members'. -/
def nodes : Node → Nat
  | .scalar _ _ => 1
  | .seq vs => 1 + nodesList vs
  | .map kvs => 1 + nodesMembers kvs
/-- The items' node counts. -/
def nodesList : List Node → Nat
  | [] => 0
  | v :: vs => nodes v + nodesList vs
/-- The members' node counts. -/
def nodesMembers : List (String × Node) → Nat
  | [] => 0
  | (_, v) :: kvs => nodes v + nodesMembers kvs
end

/-! ## The bytes -/

/-- Y2 + Y3: a document's root: a block mapping at column 0 over its lines. -/
def DocP (ls : List Line) (es : List (String × Node)) : Prop := ∃ rest, MapP 0 ls es rest

/-- Y: the bytes denote the documents `docs`, each a root mapping's entries: strict UTF-8 (Y1), no
byte order mark, the lines (Y1) + documents (Y2) of the grammar, each document within B2's 64
nested collections (the root counts 1) + its keys unique in every mapping (Y4). -/
def Doc (b : ByteArray) (docs : List (List (String × Node))) : Prop :=
  ∃ (cs : List Char) (ls : List Line) (dls : List (List Line)),
    cs.utf8Encode = b ∧
      cs.head? ≠ some '\uFEFF' ∧
      LinesP 1 cs ls ∧
      StreamP ls dls ∧
      dls.length = docs.length ∧
      (∀ p ∈ dls.zip docs, DocP p.1 p.2) ∧ ∀ d ∈ docs, vdepth (.map d) ≤ 64 ∧ KeysOK (.map d)

end FvdepAudit.Scan.Yaml.Spec
