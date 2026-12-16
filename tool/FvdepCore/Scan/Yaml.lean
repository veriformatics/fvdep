import FvdepCore.Scan.Regex
import FvdepCore.Scan.Text
import Std.Data.HashSet

/-! The YAML subset Y (§Y1–Y6 + B2 of the U12 scan contract): pnpm's lock files → their documents'
trees. Stages in order (Y6): UTF-8 over the whole file, each line's characters + line end, the
stream's documents, each document's block structure. The block reader descends one call per open
collection (≤ B2's 64 levels); sibling entries, lines + characters are self tail calls under a fuel
bound (the input's length, proven sufficient). Proven exact against
`FvdepAudit.Scan.Yaml.Spec.Doc` (`FvdepAudit/Scan/Yaml/Proof/`). -/

namespace FvdepCore.Scan.Yaml

open FvdepCore.Scan.Regex (Cls Re fullMatch one opt lit seqs alts plus times)

/-- Y5: a scalar's presentation. -/
inductive Style where
  | plain
  | quoted
  | block
  deriving Repr, DecidableEq, Inhabited

/-- Y5: mappings (keys in order, unique after decoding), sequences, scalars (style + text). -/
inductive Node where
  | scalar (style : Style) (text : String)
  | seq (items : List Node)
  | map (entries : List (String × Node))
  deriving Repr, Inhabited

/-- Y1: a physical line (1-based `num`), its characters without the line end; `brk` = a line end
follows. -/
structure Line where
  num : Nat
  chars : List Char
  brk : Bool
  deriving Repr, Inhabited

/-- B2: the deepest nesting, the root mapping counting 1. -/
def maxDepth : Nat := 64

/-- B2: the largest decoded key or scalar, in UTF-8 bytes. -/
def maxScalar : Nat := 65536

/-- Y4: the longest implicit key's presentation, in UTF-16 code units. -/
def maxKey : Nat := 1024

/-! ## Refusals -/

/-- A refusal inside a line: the characters left on the line at its position + its cause. -/
abbrev RI := Except (Nat × String)

/-- A refusal at a line + column (line 0 = the end of file). -/
abbrev RL := Except Refusal

/-- The refusal at `rest`. -/
def stop {α : Type} (rest : List Char) (cause : String) : RI α := .error (rest.length, cause)

/-- The refusal on line `l` at the position `rem` characters before its end. -/
def atRem (l : Line) (rem : Nat) (cause : String) : Refusal :=
  ⟨l.num, l.chars.length - rem + 1, cause⟩

/-- An inline result located on line `l`. -/
def onLine {α : Type} (l : Line) : RI α → RL α
  | .ok a => .ok a
  | .error (rem, cause) => .error (atRem l rem cause)

/-- An internal stop: a fuel bound reached (proven unreachable). -/
def fuelOut : String := "internal: the reader's fuel ran out"

/-! ## Characters (Y1, Y4) -/

/-- Y1: YAML's printable set inside a line. -/
def printable (c : Char) : Bool :=
  c == '\t' || (0x20 ≤ c.toNat && c.toNat ≤ 0x7E) || c.toNat == 0x85 ||
    (0xA0 ≤ c.toNat && c.toNat ≤ 0xD7FF) ||
    (0xE000 ≤ c.toNat && c.toNat ≤ 0xFFFD) ||
    0x10000 ≤ c.toNat

/-- Y4: the indicators no plain scalar starts with. -/
def indicators : List Char :=
  ['-', '?', ':', ',', '[', ']', '{', '}', '#', '&', '*', '!', '|', '>', '\'', '"', '%', '@', '`']

/-- Y4: the flow indicators. -/
def flowIndicators : List Char := [',', '[', ']', '{', '}']

/-- A character as Python's `repr` spells it (the checker's texts). -/
def pyRepr (c : Char) : String := if c == '\'' then "\"'\"" else "'" ++ c.toString ++ "'"

/-- An indicator's name in a refusal. -/
def indicatorName (c : Char) : String :=
  if c == '&' then "an anchor"
  else
    if c == '*' then "an alias"
    else
      if c == '!' then "a tag"
      else
        if c == '?' then "an explicit key"
        else
          if c == '#' then "a comment"
          else
            if c == '>' then "a folded scalar"
            else
              if c == '|' then "a block scalar header"
              else if c == '%' then "a directive" else "an indicator " ++ pyRepr c

/-- A code point as `U+XXXX` digits: uppercase hex, at least four. -/
def hexUpper (n : Nat) : String :=
  let ds := (Nat.toDigits 16 n).map Char.toUpper
  String.ofList (List.replicate (4 - ds.length) '0' ++ ds)

/-- A text's length in UTF-16 code units. -/
def u16 (cs : List Char) : Nat := (cs.map fun c => if c.toNat < 0x10000 then 1 else 2).sum

/-- `a` directly followed by `b` occurs in the text (a loop). -/
def hasPair (a b : Char) : List Char → Bool
  | x :: r =>
    match r with
    | y :: _ => (x == a && y == b) || hasPair a b r
    | [] => false
  | [] => false

/-- The index of the first `a` directly followed by `b` (a loop). -/
def findPair (a b : Char) : List Char → Nat → Option Nat
  | x :: r, i =>
    match r with
    | y :: _ => if x == a && y == b then some i else findPair a b r (i + 1)
    | [] => none
  | [], _ => none

/-- The index of the first character `p` holds for (a loop). -/
def findIdx (p : Char → Bool) : List Char → Nat → Option Nat
  | c :: r, i => if p c then some i else findIdx p r (i + 1)
  | [], _ => none

/-! ## Typing (Y5) -/

/-- `[0-9]`. -/
def digit : Cls := [('0', '9')]

/-- `[-+]`. -/
def sign : Cls := [('+', '+'), ('-', '-')]

/-- `[0-9a-fA-F]`. -/
def hexd : Cls := [('0', '9'), ('a', 'f'), ('A', 'F')]

/-- `[eE][-+]?[0-9]+`. -/
def exponent : Re := seqs [.chr [('e', 'e'), ('E', 'E')], opt (.chr sign), plus digit]

/-- `(inf|Inf|INF)`. -/
def infs : Re := alts [lit ['i', 'n', 'f'], lit ['I', 'n', 'f'], lit ['I', 'N', 'F']]

/-- `(nan|NaN|NAN)`. -/
def nans : Re := alts [lit ['n', 'a', 'n'], lit ['N', 'a', 'N'], lit ['N', 'A', 'N']]

/-- YAML 1.2.2 core int. -/
def coreInt : Re :=
  alts
    [seqs [opt (.chr sign), plus digit], seqs [lit ['0', 'o'], plus [('0', '7')]],
      seqs [lit ['0', 'x'], plus hexd]]

/-- YAML 1.2.2 core float. -/
def coreFloat : Re :=
  alts
    [seqs
        [opt (.chr sign),
          alts
            [seqs [.chr (one '.'), plus digit],
              seqs [plus digit, opt (seqs [.chr (one '.'), .many digit])]],
          opt exponent],
      seqs [opt (.chr sign), .chr (one '.'), infs], seqs [.chr (one '.'), nans]]

/-- js-yaml 4's `resolveYamlInteger`. -/
def jsInt : Re :=
  seqs
    [opt (.chr sign),
      alts
        [lit ['0'], seqs [lit ['0', 'b'], .many [('_', '_'), ('0', '1')], .chr [('0', '1')]],
          seqs [lit ['0', 'x'], .many (('_', '_') :: hexd), .chr hexd],
          seqs [lit ['0', 'o'], .many [('_', '_'), ('0', '7')], .chr [('0', '7')]],
          seqs [lit ['0'], .chr digit, opt (seqs [.many (('_', '_') :: digit), .chr digit])],
          seqs [.chr [('1', '9')], opt (seqs [.many (('_', '_') :: digit), .chr digit])]]]

/-- js-yaml 4's float (its trailing-`_` rule in `typed`). -/
def jsFloat : Re :=
  alts
    [seqs
        [opt (.chr sign), .chr digit, .many (('_', '_') :: digit),
          opt (seqs [.chr (one '.'), .many (('_', '_') :: digit)]), opt exponent],
      seqs [.chr (one '.'), plus (('_', '_') :: digit), opt exponent],
      seqs [opt (.chr sign), .chr (one '.'), infs], seqs [.chr (one '.'), nans]]

/-- `[0-9]{1,2}`. -/
def digits12 : Re := seqs [.chr digit, opt (.chr digit)]

/-- `[ \t]`. -/
def blankC : Cls := [(' ', ' '), ('\t', '\t')]

/-- js-yaml 4's timestamp, date form. -/
def date : Re := seqs [times 4 digit, .chr (one '-'), times 2 digit, .chr (one '-'), times 2 digit]

/-- js-yaml 4's timestamp, full form. -/
def timestamp : Re :=
  seqs
    [times 4 digit, .chr (one '-'), digits12, .chr (one '-'), digits12,
      alts [.chr [('T', 'T'), ('t', 't')], plus blankC], digits12, .chr (one ':'), times 2 digit,
      .chr (one ':'), times 2 digit, opt (seqs [.chr (one '.'), .many digit]),
      opt
        (seqs
          [.many blankC,
            alts
              [lit ['Z'], seqs [.chr sign, digits12, opt (seqs [.chr (one ':'), times 2 digit])]]])]

/-- Y5's literal tokens: the null, bool + merge spellings. -/
def literals : List (List Char) :=
  [[], ['~'], ['n', 'u', 'l', 'l'], ['N', 'u', 'l', 'l'], ['N', 'U', 'L', 'L'],
    ['t', 'r', 'u', 'e'], ['T', 'r', 'u', 'e'], ['T', 'R', 'U', 'E'], ['f', 'a', 'l', 's', 'e'],
    ['F', 'a', 'l', 's', 'e'], ['F', 'A', 'L', 'S', 'E'], ['<', '<']]

/-- Y5: a plain text one of the two token tables types (no string slot takes it; a mapping key
never). -/
def typed (t : List Char) : Bool :=
  literals.contains t || fullMatch coreInt t || fullMatch coreFloat t || fullMatch jsInt t ||
    (fullMatch jsFloat t && t.getLast? != some '_') ||
    fullMatch date t ||
    fullMatch timestamp t

/-! ## Scalars (Y4, B2) -/

/-- Y4: a plain scalar's text is one (`flow`: flow context). -/
def plainOK (flow : Bool) (p : List Char) : Bool :=
  match p with
  | [] => false
  | c :: _ =>
    !indicators.contains c && !hasPair ':' ' ' p && !hasPair ' ' '#' p && !p.contains '\t' &&
      p.getLast? != some ':' &&
      p.getLast? != some ' ' &&
      (!flow || !p.any flowIndicators.contains) &&
      decide ((String.ofList p).utf8ByteSize ≤ maxScalar)

/-- Why a text is no plain scalar, in the checker's order: the index of the fault + its cause. -/
def plainWhy (flow : Bool) (p : List Char) : Nat × String :=
  match p with
  | [] => (0, "an empty scalar")
  | c :: _ =>
    if indicators.contains c then (0, indicatorName c ++ " at the start of a plain scalar")
    else
      match findPair ':' ' ' p 0 with
      | some i => (i, "a \": \" inside a plain scalar")
      | none =>
        match findPair ' ' '#' p 0 with
        | some i => (i, "a comment")
        | none =>
          match findIdx (· == '\t') p 0 with
          | some i => (i, "a tab in a plain scalar")
          | none =>
            if p.getLast? == some ':' then (p.length - 1, "a plain scalar ending with \":\"")
            else
              if p.getLast? == some ' ' then (p.length - 1, "trailing whitespace")
              else
                match (if flow then findIdx flowIndicators.contains p 0 else none) with
                | some i => (i, "a flow indicator inside a plain scalar")
                | none => (0, s!"a key or scalar over {maxScalar} bytes")

/-- Y4: the plain scalar `p`, followed by `rest` on its line. -/
def plain (flow : Bool) (p rest : List Char) : RI Unit :=
  if plainOK flow p then .ok ()
  else
    let w := plainWhy flow p
    .error (p.length + rest.length - w.1, w.2)

/-- A single-quoted body after the opening quote (`q`: the last character read was a quote): the
text (reversed onto `acc`) + the rest after the closing quote. -/
def singleGo : List Char → Bool → List Char → RI (List Char × List Char)
  | c :: r, false, acc => if c == '\'' then singleGo r true acc else singleGo r false (c :: acc)
  | c :: r, true, acc =>
    if c == '\'' then singleGo r false ('\'' :: acc) else .ok (acc.reverse, c :: r)
  | [], true, acc => .ok (acc.reverse, [])
  | [], false, _ => .error (1, "an unterminated quoted scalar")

/-- Y4: a double-quoted scalar's one-character escape. -/
def escChar (e : Char) : Option Char :=
  match e with
  | '0' => some '\x00'
  | 'a' => some '\x07'
  | 'b' => some '\x08'
  | 't' => some '\t'
  | 'n' => some '\n'
  | 'v' => some '\x0b'
  | 'f' => some '\x0c'
  | 'r' => some '\r'
  | 'e' => some '\x1b'
  | '"' => some '"'
  | '/' => some '/'
  | '\\' => some '\\'
  | 'N' => some '\u0085'
  | '_' => some '\u00A0'
  | 'L' => some '\u2028'
  | 'P' => some '\u2029'
  | _ => none

/-- A hex digit's value, either case. -/
def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else
    if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

/-- The number hex digits spell, most significant first. -/
def hexNumber (hs : List Char) : Option Nat :=
  hs.foldlM (fun n c => (hexValue c).map fun v => 16 * n + v) 0

/-- The digits a hex escape letter takes. -/
def hexWidth (w : Char) : Nat :=
  if w == 'x' then 2 else if w == 'u' then 4 else if w == 'U' then 8 else 0

/-- Y4: the escape after a backslash: its character + the rest, or the refusal's cause. -/
def escape (r : List Char) : Except String (Char × List Char) :=
  match r with
  | e :: r' =>
    match escChar e with
    | some d => .ok (d, r')
    | none =>
      if hexWidth e == 0 then .error "an unsupported escape"
      else
        if (r'.take (hexWidth e)).length != hexWidth e then .error "a malformed escape"
        else
          match hexNumber (r'.take (hexWidth e)) with
          | none => .error "a malformed escape"
          | some n =>
            if n.isValidChar then .ok (Char.ofNat n, r'.drop (hexWidth e))
            else .error "an escape outside the Unicode scalar values"
  | [] => .error "an unsupported escape"

theorem escape_le {r rest : List Char} {c : Char} (h : escape r = .ok (c, rest)) :
    rest.length ≤ r.length := by
  unfold escape at h
  split at h
  · split at h
    · simp_all
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              simp only [List.length_drop, List.length_cons]
              omega
            · simp at h
  · simp at h

/-- A double-quoted body after the opening quote: the text (reversed onto `acc`) + the rest after
the closing quote. -/
def doubleGo (cs acc : List Char) : RI (List Char × List Char) :=
  match cs with
  | [] => .error (1, "an unterminated quoted scalar")
  | c :: r =>
    if c == '"' then .ok (acc.reverse, r)
    else
      if c == '\\' then
        match h : escape r with
        | .ok (d, r') =>
          have := escape_le h
          doubleGo r' (d :: acc)
        | .error msg => stop (c :: r) msg
      else doubleGo r (c :: acc)
termination_by cs.length

/-- A quoted scalar's body at the front of `cs` (its quote first): its text + the rest. -/
def quoteScan (cs : List Char) : RI (List Char × List Char) :=
  match cs with
  | c :: r =>
    if c == '\'' then singleGo r false []
    else if c == '"' then doubleGo r [] else stop cs "a quoted scalar"
  | [] => stop cs "a quoted scalar"

/-- Y4: a quoted scalar at the front of `cs`: its text + the rest after its quote; B2's cap. -/
def quoted (cs : List Char) : RI (List Char × List Char) :=
  match quoteScan cs with
  | .error e => .error e
  | .ok (s, r) =>
    if (String.ofList s).utf8ByteSize ≤ maxScalar then .ok (s, r)
    else stop cs s!"a key or scalar over {maxScalar} bytes"

/-! ## Keys (Y3, Y4, Y5) -/

/-- The text before the first `:` followed by a space or the end + the text after that `:`. -/
def splitKey : List Char → List Char → Option (List Char × List Char)
  | c :: r, acc =>
    if c == ':' && (r.isEmpty || r.head? == some ' ') then some (acc.reverse, r)
    else splitKey r (c :: acc)
  | [], _ => none

/-- Y4's implicit key cap on its presentation `pres` (`start` = the text from the key's first
character: the position). -/
def keyCap (start pres : List Char) : RI Unit :=
  if u16 pres ≤ maxKey then .ok ()
  else stop start s!"an implicit key over {maxKey} UTF-16 code units"

/-- Y4 + Y5: a block entry's implicit key at the front of `text`: the key + the text after `:`. -/
def key (text : List Char) : RI (String × List Char) :=
  match text with
  | c :: _ =>
    if c == '\'' || c == '"' then
      match quoted text with
      | .error e => .error e
      | .ok (s, r) =>
        if r.head? == some ':' then
          match keyCap text (text.take (text.length - r.length)) with
          | .error e => .error e
          | .ok () => .ok (String.ofList s, r.tail)
        else stop r "a quoted scalar where a mapping entry belongs"
    else
      match splitKey text [] with
      | none => stop text "a scalar where a mapping entry belongs"
      | some (p, after) =>
        match plain false p (':' :: after) with
        | .error e => .error e
        | .ok () =>
          if typed p then stop text ("the plain key " ++ String.ofList p ++ " is no string")
          else
            match keyCap text p with
            | .error e => .error e
            | .ok () => .ok (String.ofList p, after)
  | [] => stop text "a scalar where a mapping entry belongs"

/-- Y3: an explicit key's text after `? ` (the long-key form: past 1,024 UTF-16 code units). -/
def explicitKey (kt : List Char) : RI String :=
  match kt with
  | c :: _ =>
    let k : RI String :=
      if c == '\'' || c == '"' then
        match quoted kt with
        | .error e => .error e
        | .ok (s, r) =>
          if r.isEmpty then .ok (String.ofList s) else stop r "content after an explicit key"
      else
        match plain false kt [] with
        | .error e => .error e
        | .ok () =>
          if typed kt then stop kt ("the plain key " ++ String.ofList kt ++ " is no string")
          else .ok (String.ofList kt)
    match k with
    | .error e => .error e
    | .ok s =>
      if u16 kt ≤ maxKey then
        .error (kt.length + 2, s!"an explicit key of at most {maxKey} UTF-16 code units")
      else .ok s
  | [] => stop kt "an empty scalar"

/-- The checker's entry test: the text opens an implicit mapping entry (a quoted scalar followed by
`:`, or no flow or block start + a `: ` inside or a final `:`). -/
def startsEntry (t : List Char) : Bool :=
  match t with
  | c :: _ =>
    if c == '\'' || c == '"' then
      match quoteScan t with
      | .ok (_, r) => r.head? == some ':'
      | .error _ => false
    else !(c == '[' || c == '{' || c == '|') && (hasPair ':' ' ' t || t.getLast? == some ':')
  | [] => false

/-! ## Flow collections (Y4) -/

/-- A flow plain scalar's run: up to `,`, `]` or `}`. -/
def plainRun : List Char → List Char → List Char × List Char
  | c :: r, acc => if flowEnd c then (acc.reverse, c :: r) else plainRun r (c :: acc)
  | [], acc => (acc.reverse, [])
where
  /-- Ends a flow plain scalar. -/
  flowEnd (c : Char) : Bool := c == ',' || c == ']' || c == '}'

/-- A flow key's plain run: up to `: `, `,`, `]` or `}`. -/
def keyRun : List Char → List Char → List Char × List Char
  | c :: r, acc =>
    if (c == ':' && r.head? == some ' ') || c == ',' || c == ']' || c == '}' then
      (acc.reverse, c :: r)
    else keyRun r (c :: acc)
  | [], acc => (acc.reverse, [])

/-- Y4 + Y5: a flow mapping's key at the front of `cs`: the key + the rest after it. -/
def flowKey (cs : List Char) : RI (String × List Char) :=
  match cs with
  | c :: _ =>
    if c == '\'' || c == '"' then
      match quoted cs with
      | .error e => .error e
      | .ok (s, r) =>
        match keyCap cs (cs.take (cs.length - r.length)) with
        | .error e => .error e
        | .ok () => .ok (String.ofList s, r)
    else
      let (p, r) := keyRun cs []
      match plain true p r with
      | .error e => .error e
      | .ok () =>
        if typed p then stop cs ("the plain key " ++ String.ofList p ++ " is no string")
        else
          match keyCap cs p with
          | .error e => .error e
          | .ok () => .ok (String.ofList p, r)
  | [] => stop cs "an empty scalar"

/-- `r` opens with `, `. -/
def commaSp (r : List Char) : Bool := r.head? == some ',' && r.tail.head? == some ' '

mutual
/-- Y4: a flow collection at the front of `cs` (`[` or `{` first) at depth `dep`: the node + the
rest of the line. -/
def flow : Nat → Nat → List Char → RI (Node × List Char)
  | 0, _, cs => stop cs fuelOut
  | f + 1, dep, cs =>
    match cs with
    | c :: r =>
      if maxDepth < dep then stop cs s!"more than {maxDepth} nested collections"
      else
        if c == '[' then
          if r.head? == some ']' then .ok (.seq [], r.tail)
          else if r.head? == some ' ' then stop r "a space after \"[\"" else elems f dep [] r
        else
          if r.head? == some '}' then .ok (.map [], r.tail)
          else if r.head? == some ' ' then stop r "a space after \"{\"" else members f dep {} [] r
    | [] => stop cs fuelOut
/-- A flow sequence's elements (reversed so far in `acc`) through its `]`. -/
def elems : Nat → Nat → List Node → List Char → RI (Node × List Char)
  | 0, _, _, cs => stop cs fuelOut
  | f + 1, dep, acc, cs =>
    match fnode f dep cs with
    | .error e => .error e
    | .ok (v, r) =>
      if commaSp r then
        if r.tail.tail.head? == some ' ' then stop r.tail.tail "more than one space after \",\""
        else elems f dep (v :: acc) r.tail.tail
      else
        if r.head? == some ']' then .ok (.seq (v :: acc).reverse, r.tail)
        else stop r "expected \", \" or \"]\""
/-- A flow mapping's members (reversed so far in `acc`, their keys in `seen`) through its `}`. -/
def members :
    Nat → Nat → Std.HashSet String → List (String × Node) → List Char → RI (Node × List Char)
  | 0, _, _, _, cs => stop cs fuelOut
  | f + 1, dep, seen, acc, cs =>
    match flowKey cs with
    | .error e => .error e
    | .ok (k, r) =>
      if r.head? == some ':' && r.tail.head? == some ' ' then
        if seen.contains k then stop r.tail.tail ("the key " ++ k ++ " repeats in its mapping")
        else
          if r.tail.tail.head? == some ' ' then stop r.tail.tail "more than one space after \":\""
          else
            match fnode f dep r.tail.tail with
            | .error e => .error e
            | .ok (v, r2) =>
              if commaSp r2 then
                if r2.tail.tail.head? == some ' ' then
                  stop r2.tail.tail "more than one space after \",\""
                else members f dep (seen.insert k) ((k, v) :: acc) r2.tail.tail
              else
                if r2.head? == some '}' then .ok (.map ((k, v) :: acc).reverse, r2.tail)
                else stop r2 "expected \", \" or \"}\""
      else stop r "expected \": \""
/-- Y4: a flow node at the front of `cs` inside a collection at depth `dep`. -/
def fnode : Nat → Nat → List Char → RI (Node × List Char)
  | 0, _, cs => stop cs fuelOut
  | f + 1, dep, cs =>
    match cs with
    | c :: _ =>
      if c == '[' || c == '{' then flow f (dep + 1) cs
      else
        if c == '\'' || c == '"' then
          match quoted cs with
          | .error e => .error e
          | .ok (s, r) => .ok (.scalar .quoted (String.ofList s), r)
        else
          let (p, r) := plainRun cs []
          match plain true p r with
          | .error e => .error e
          | .ok () => .ok (.scalar .plain (String.ofList p), r)
    | [] => stop cs "an empty scalar"
end

/-! ## Lines (Y1, Y2, Y3) -/

/-- Up to the first line feed: the line's characters (reversed onto `acc`) + the rest after the line
feed, none at the end. -/
def takeLine : List Char → List Char → List Char × Option (List Char)
  | c :: r, acc => if c == '\n' then (acc, some r) else takeLine r (c :: acc)
  | [], acc => (acc, none)

/-- Y1: a line's fault in the checker's order: its first carriage return, else its first character
outside the printable set (the 1-based column + the cause). -/
def lineFault (l : List Char) : Option (Nat × String) :=
  match findIdx (· == '\r') l 0 with
  | some i => some (i + 1, "a carriage return without a line feed")
  | none =>
    match findIdx (fun c => !printable c) l 0 with
    | some i => some (i + 1, "the character U+" ++ hexUpper (l.getD i ' ').toNat)
    | none => none

/-- Y1: the lines (numbered from `k`) of `cs`, reversed onto `acc`. -/
def linesGo : Nat → Nat → List Char → List Line → RL (List Line)
  | 0, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, k, cs, acc =>
    match cs with
    | [] => .ok acc.reverse
    | _ :: _ =>
      match takeLine cs [] with
      | (rev, none) =>
        match lineFault rev.reverse with
        | some (col, cause) => .error ⟨k, col, cause⟩
        | none => .ok (⟨k, rev.reverse, false⟩ :: acc).reverse
      | (rev, some r) =>
        let l := if rev.head? == some '\r' then rev.tail.reverse else rev.reverse
        match lineFault l with
        | some (col, cause) => .error ⟨k, col, cause⟩
        | none => linesGo f (k + 1) r (⟨k, l, true⟩ :: acc)

/-- Y3: spaces alone (or empty). -/
def isBlank (l : Line) : Bool := l.chars.all (· == ' ')

/-- Leading spaces, counted onto `n` (a loop). -/
def spaces : List Char → Nat → Nat
  | c :: r, n => if c == ' ' then spaces r (n + 1) else n
  | [], n => n

/-- A line's indentation. -/
def indent (l : Line) : Nat := spaces l.chars 0

/-- After the leading spaces. -/
def dropSpaces : List Char → List Char
  | c :: r => if c == ' ' then dropSpaces r else c :: r
  | [] => []

/-- A line's content: after its indentation. -/
def content (l : Line) : List Char := dropSpaces l.chars

/-- The lines from the first that is not blank. -/
def skip : List Line → List Line
  | l :: ls => if isBlank l then skip ls else l :: ls
  | [] => []

/-- Y2: the document marker. -/
def isMarker (l : Line) : Bool := l.chars == ['-', '-', '-']

/-- Y2's refused marker lines: the 1-based column + the cause. -/
def badMarker (l : Line) : Option (Nat × String) :=
  let h := l.chars.take 3
  let n := (l.chars.drop 3).head?
  if h == ['-', '-', '-'] && (n == some ' ' || n == some '\t') then
    some (4, "content after a document marker")
  else
    if h == ['.', '.', '.'] && (n == none || n == some ' ' || n == some '\t') then
      some (1, "a document end marker")
    else none

/-- Y2: the documents' lines: `lead` = a marker or a line that is not blank came before, `cur` = the
current document's lines (reversed), `docs` = the documents before it (reversed). -/
def partGo : List Line → Bool → List Line → List (List Line) → RL (List (List Line))
  | [], _, cur, docs => .ok (cur.reverse :: docs).reverse
  | l :: ls, lead, cur, docs =>
    if isMarker l then
      if lead then
        if docs.isEmpty then partGo ls true [] [cur.reverse]
        else .error ⟨l.num, 1, "a third document"⟩
      else partGo ls true cur docs
    else
      match badMarker l with
      | some (col, cause) => .error ⟨l.num, col, cause⟩
      | none => partGo ls (lead || !isBlank l) (l :: cur) docs

/-- Y1's rules on a structural line, in the checker's order: a tab in indentation, trailing
whitespace, a comment. -/
def checkLine (l : Line) : RL Unit :=
  match content l with
  | c :: _ =>
    if c == '\t' then .error ⟨l.num, indent l + 1, "a tab in indentation"⟩
    else
      if l.chars.getLast? == some ' ' || l.chars.getLast? == some '\t' then
        .error ⟨l.num, l.chars.length, "trailing whitespace"⟩
      else if c == '#' then .error ⟨l.num, indent l + 1, "a comment"⟩ else .ok ()
  | [] => .ok ()

/-! ## Values (Y3, Y4) -/

/-- Y4: a literal block scalar's chomping. -/
inductive Chomp where
  | clip
  | strip
  | keep

/-- YAML 1.2 §8.1.1.2: the chomped text of content lines `xs` (`brk` = a line break follows the
last). -/
def chomp (ch : Chomp) (xs : List (List Char)) (brk : Bool) : List Char :=
  let k := xs.length - (xs.reverse.takeWhile (· == [])).length
  let text := List.intercalate ['\n'] (xs.take k)
  let trail := xs.length - k
  match ch with
  | .strip => text
  | .clip => if 0 < trail ∨ brk = true then text ++ ['\n'] else text
  | .keep => text ++ List.replicate (trail + if brk then 1 else 0) '\n'

/-- The leading blank lines (reversed onto `acc`) + the lines from the first that is not blank. -/
def leadBlanks : List Line → List Line → List Line × List Line
  | l :: ls, acc => if isBlank l then leadBlanks ls (l :: acc) else (acc, l :: ls)
  | [], acc => (acc, [])

/-- A block scalar's further lines at least `m` deep or blank (reversed onto `acc`) + the rest. -/
def bodyGo (m : Nat) : List Line → List Line → List Line × List Line
  | l :: ls, acc => if isBlank l || m ≤ indent l then bodyGo m ls (l :: acc) else (acc, l :: ls)
  | [], acc => (acc, [])

/-- Y4: a literal block scalar under an entry at column `e` (its header on line `hl`): its node +
the lines after it. -/
def block (e : Nat) (ch : Chomp) (hl : Line) (ls : List Line) : RL (Node × List Line) :=
  match leadBlanks ls [] with
  | (_, []) => .error ⟨hl.num, e + 1, "an empty block scalar"⟩
  | (bs, c :: r) =>
    let m := indent c
    if m ≤ e then .error ⟨hl.num, e + 1, "an empty block scalar"⟩
    else
      if bs.any fun x => m < x.chars.length then
        .error ⟨hl.num + 1, m + 1, "a leading blank line deeper than the block scalar content"⟩
      else
        match bodyGo m r [] with
        | (body, rest) =>
          let s :=
            chomp ch ((bs.reverse ++ c :: body.reverse).map fun x => x.chars.drop m)
              (body.head?.getD c).brk
          if (String.ofList s).utf8ByteSize ≤ maxScalar then
            .ok (.scalar .block (String.ofList s), rest)
          else .error ⟨hl.num, e + 1, s!"a key or scalar over {maxScalar} bytes"⟩

/-- Y4: a one-line value: the whole rest `vt` of its line; `dep` = the depth a flow collection
takes. -/
def inline (dep : Nat) (vt : List Char) : RI Node :=
  match vt with
  | c :: _ =>
    if c == '[' || c == '{' then
      match flow (3 * vt.length + 3) dep vt with
      | .error e => .error e
      | .ok (v, r) => if r.isEmpty then .ok v else stop r "content after a flow collection"
    else
      if c == '\'' || c == '"' then
        match quoted vt with
        | .error e => .error e
        | .ok (s, r) =>
          if r.isEmpty then .ok (.scalar .quoted (String.ofList s))
          else stop r "content after a quoted scalar"
      else
        match plain false vt [] with
        | .error e => .error e
        | .ok () => .ok (.scalar .plain (String.ofList vt))
  | [] => stop vt "an empty scalar"

/-- Y3 + Y4: a value's text `vt` on line `l`, its entry at column `e`: a block scalar on the
following lines, or a one-line value (a flow collection at depth `dep`). -/
def value (dep e : Nat) (l : Line) (vt : List Char) (ls : List Line) : RL (Node × List Line) :=
  if vt == ['|'] then block e .clip l ls
  else
    if vt == ['|', '-'] then block e .strip l ls
    else
      if vt == ['|', '+'] then block e .keep l ls
      else
        match onLine l (inline dep vt) with
        | .error e => .error e
        | .ok v => .ok (v, ls)

/-! ## Block collections (Y3) -/

mutual
/-- Y3: a block mapping's entries at column `n` (the mapping at depth `dep`; its keys so far in
`seen`, its entries so far reversed in `acc`): the entries + the lines after the mapping. -/
def mapRest :
    Nat →
      Nat →
      Nat →
      Std.HashSet String → List (String × Node) → List Line → RL (List (String × Node) × List Line)
  | 0, _, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, n, seen, acc, ls =>
    match skip ls with
    | [] => .ok (acc.reverse, ls)
    | l :: ls' =>
      if indent l < n then .ok (acc.reverse, ls)
      else
        match checkLine l with
        | .error e => .error e
        | .ok () =>
          if indent l == n then
            match entry f dep n seen l ls' with
            | .error e => .error e
            | .ok (kv, r) => mapRest f dep n (seen.insert kv.1) (kv :: acc) r
          else .error ⟨l.num, indent l + 1, "an indentation that matches no open collection"⟩
/-- Y3: one entry of the mapping at column `n`: its checked line `l` + the lines after it. -/
def entry :
    Nat → Nat → Nat → Std.HashSet String → Line → List Line → RL ((String × Node) × List Line)
  | 0, _, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, n, seen, l, ls =>
    let st := content l
    if st.take 2 == ['?', ' '] then
      let kt := st.drop 2
      if kt.head? == some ' ' then .error ⟨l.num, n + 3, "more than one space after \"?\""⟩
      else
        match onLine l (explicitKey kt) with
        | .error e => .error e
        | .ok k =>
          if seen.contains k then
            .error ⟨l.num, n + 3, "the key " ++ k ++ " repeats in its mapping"⟩
          else
            match skip ls with
            | [] => .error ⟨l.num, n + 1, "an explicit key without its \": \" line"⟩
            | l2 :: ls2 =>
              match checkLine l2 with
              | .error e => .error e
              | .ok () =>
                let st2 := content l2
                if indent l2 != n || st2.take 2 != [':', ' '] then
                  .error ⟨l.num, n + 1, "an explicit key without its \": \" line"⟩
                else
                  let vt := st2.drop 2
                  if vt.head? == some ' ' then
                    .error ⟨l2.num, n + 3, "more than one space after \":\""⟩
                  else
                    if vt == ['-'] || vt.take 2 == ['-', ' '] then
                      .error ⟨l2.num, n + 3, "a block sequence after an explicit key"⟩
                    else
                      match explicitValue f dep n l2 vt ls2 with
                      | .error e => .error e
                      | .ok (v, r) => .ok ((k, v), r)
    else keyed f dep n seen l st ls
/-- Y3: an implicit entry's text `text` (on line `l`, at column `c`) of a mapping at depth `dep`:
its key, then its value on the following lines or after `: `. -/
def keyed :
    Nat →
      Nat →
      Nat → Std.HashSet String → Line → List Char → List Line → RL ((String × Node) × List Line)
  | 0, _, _, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, c, seen, l, text, ls =>
    match onLine l (key text) with
    | .error e => .error e
    | .ok (k, aft) =>
      if seen.contains k then
        .error (atRem l text.length ("the key " ++ k ++ " repeats in its mapping"))
      else
        match aft with
        | [] =>
          match child f dep c l ls with
          | .error e => .error e
          | .ok (v, r) => .ok ((k, v), r)
        | a :: vt =>
          if a != ' ' then .error (atRem l aft.length "no space after \":\"")
          else
            if vt.head? == some ' ' then
              .error (atRem l vt.length "more than one space after \":\"")
            else
              match value (dep + 1) c l vt ls with
              | .error e => .error e
              | .ok (v, r) => .ok ((k, v), r)
/-- Y3: the block collection under line `kl`'s key at column `c` (its mapping at depth `dep`). -/
def child : Nat → Nat → Nat → Line → List Line → RL (Node × List Line)
  | 0, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, c, kl, ls =>
    match skip ls with
    | [] => .error ⟨kl.num, c + 1, "an empty value"⟩
    | l :: _ =>
      match checkLine l with
      | .error e => .error e
      | .ok () =>
        let m := indent l
        if m ≤ c then .error ⟨kl.num, c + 1, "an empty value"⟩
        else
          if maxDepth < dep + 1 then
            .error ⟨l.num, m + 1, s!"more than {maxDepth} nested collections"⟩
          else
            let st := content l
            if st == ['-'] || st.take 2 == ['-', ' '] then
              match seqRest f (dep + 1) m [] ls with
              | .error e => .error e
              | .ok (items, r) => .ok (.seq items, r)
            else
              match mapRest f (dep + 1) m {} [] ls with
              | .error e => .error e
              | .ok (kvs, r) => .ok (.map kvs, r)
/-- Y3: a block sequence's entries at column `m` (the sequence at depth `dep`; its items so far
reversed in `acc`): the items + the lines after the sequence. -/
def seqRest : Nat → Nat → Nat → List Node → List Line → RL (List Node × List Line)
  | 0, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, m, acc, ls =>
    match skip ls with
    | [] => .ok (acc.reverse, ls)
    | l :: ls' =>
      if indent l < m then .ok (acc.reverse, ls)
      else
        match checkLine l with
        | .error e => .error e
        | .ok () =>
          if indent l != m then
            .error ⟨l.num, indent l + 1, "an indentation that matches no open collection"⟩
          else
            let st := content l
            if st == ['-'] then .error ⟨l.num, m + 1, "an empty sequence entry"⟩
            else
              if st.take 2 != ['-', ' '] then
                .error ⟨l.num, m + 1, "a mapping entry where a sequence entry belongs"⟩
              else
                match item f dep m l (st.drop 2) ls' with
                | .error e => .error e
                | .ok (v, r) => seqRest f dep m (v :: acc) r
/-- Y3: a sequence entry's text `t` after `- ` (on line `l`, the `-` at column `m`; the sequence at
depth `dep`): a compact mapping or a value. -/
def item : Nat → Nat → Nat → Line → List Char → List Line → RL (Node × List Line)
  | 0, _, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, m, l, t, ls =>
    if t.head? == some ' ' then .error ⟨l.num, m + 3, "more than one space after \"-\""⟩
    else
      if startsEntry t then
        if maxDepth < dep + 1 then
          .error ⟨l.num, m + 3, s!"more than {maxDepth} nested collections"⟩
        else
          match compact f (dep + 1) (m + 2) l t ls with
          | .error e => .error e
          | .ok (kvs, r) => .ok (.map kvs, r)
      else value (dep + 1) m l t ls
/-- Y3: a compact mapping at column `c` (at depth `dep`), its first entry's text `t` on line `l`. -/
def compact : Nat → Nat → Nat → Line → List Char → List Line → RL (List (String × Node) × List Line)
  | 0, _, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, c, l, t, ls =>
    match keyed f dep c {} l t ls with
    | .error e => .error e
    | .ok (kv, r) => mapRest f dep c (({} : Std.HashSet String).insert kv.1) [kv] r
/-- Y3: an explicit key's value text `vt` after `: ` (on line `l`, at column `n`; the mapping at
depth `dep`): a compact mapping or a value. -/
def explicitValue : Nat → Nat → Nat → Line → List Char → List Line → RL (Node × List Line)
  | 0, _, _, _, _, _ => .error ⟨0, 0, fuelOut⟩
  | f + 1, dep, n, l, vt, ls =>
    if startsEntry vt then
      if maxDepth < dep + 1 then .error ⟨l.num, n + 3, s!"more than {maxDepth} nested collections"⟩
      else
        match compact f (dep + 1) (n + 2) l vt ls with
        | .error e => .error e
        | .ok (kvs, r) => .ok (.map kvs, r)
    else value (dep + 1) n l vt ls
end

/-! ## Documents -/

/-- Y2 + Y3: a document's root mapping (column 0, depth 1); `fuel` bounds the descent. -/
def doc (fuel : Nat) (ls : List Line) : RL (List (String × Node)) :=
  match skip ls with
  | [] => .error ⟨0, 0, "an empty document"⟩
  | l :: _ =>
    match checkLine l with
    | .error e => .error e
    | .ok () =>
      let st := content l
      if indent l != 0 || !(startsEntry st || st.take 2 == ['?', ' ']) then
        .error ⟨l.num, indent l + 1, "a document that is no block mapping"⟩
      else
        match mapRest fuel 1 0 {} [] ls with
        | .error e => .error e
        | .ok (es, _) => .ok es

/-- Each document's root mapping, in order (the first refusal wins). -/
def docs : List (List Line) → RL (List (List (String × Node)))
  | [] => .ok []
  | d :: ds =>
    match doc (5 * d.length + 5) d with
    | .error e => .error e
    | .ok es =>
      match docs ds with
      | .error e => .error e
      | .ok rest => .ok (es :: rest)

/-- The byte offset of the first malformed UTF-8 sequence at or after `i`. -/
def firstBad (b : ByteArray) (i : Nat) : Nat :=
  if _h : i < b.size then
    match b.utf8DecodeChar? i with
    | some c =>
      have := c.utf8Size_pos
      firstBad b (i + c.utf8Size)
    | none => i
  else i
termination_by b.size - i

/-- Y: a lock file's bytes → its documents (each a root mapping's entries), or the first refusal:
UTF-8 over the whole file, the byte order mark, each line, the stream, each document (A6, Y6). -/
def read (b : ByteArray) : Except Refusal (List (List (String × Node))) :=
  match decode b with
  | none =>
    .error (refusal ((decode (b.extract 0 (firstBad b 0))).getD []) 0 "the bytes are not UTF-8")
  | some cs =>
    if cs.head? == some '\uFEFF' then .error ⟨1, 1, "a byte order mark"⟩
    else
      match linesGo (cs.length + 1) 1 cs [] with
      | .error e => .error e
      | .ok ls =>
        match partGo ls false [] [] with
        | .error e => .error e
        | .ok dls => docs dls

end FvdepCore.Scan.Yaml
