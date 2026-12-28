import FvdepCore.Scan.Toml

/-! The TOML subset M of the U12 scan contract (M1–M5, B2) as a character grammar + the table rules:
which bytes denote which tree. Each relation `P cs x rest` reads `x`'s text from the front of `cs`,
leaving `rest`; runs (blanks, digits, bare keys, comment bodies) are maximal. Written from the
contract + TOML 1.0.0's ABNF (`toml.abnf`), restricted as M states; never imported by shipped
code. -/

namespace FvdepAudit.Scan.Toml.Spec

open FvdepCore.Scan.Toml (Value)

/-! ## Characters (M1, M2) -/

/-- ABNF `wschar`: space or tab. -/
def IsWs (c : Char) : Prop := c = ' ' ∨ c = '\t'

/-- A character raw inside a comment, a basic or a literal string (M2, M3): tab, or no C0 control
character and no DEL. -/
def Allowed (c : Char) : Prop := c = '\t' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F)

/-- A bare key's character (M2): `[A-Za-z0-9_-]`. -/
def IsBare (c : Char) : Prop :=
  ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c = '_' ∨ c = '-'

/-- An ASCII digit. -/
def IsDigit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- `WsP cs rest`: a maximal run of blanks (ABNF `ws`), then `rest`. -/
inductive WsP : List Char → List Char → Prop
  | stop {rest : List Char} : (∀ c ∈ rest.head?, ¬IsWs c) → WsP rest rest
  | skip {c : Char} {cs rest : List Char} : IsWs c → WsP cs rest → WsP (c :: cs) rest

/-- ABNF `newline` (M1): LF or CR LF (a CR alone is none). -/
inductive NewlineP : List Char → List Char → Prop
  | lf {rest : List Char} : NewlineP ('\n' :: rest) rest
  | crlf {rest : List Char} : NewlineP ('\r' :: '\n' :: rest) rest

/-- A comment's body after `#` (M2): allowed characters up to a line end or the end. -/
inductive CommentP : List Char → List Char → Prop
  |
  stop {rest : List Char} :
    (rest = [] ∨ rest.head? = some '\n' ∨ rest.head? = some '\r') → CommentP rest rest
  | more {c : Char} {cs rest : List Char} : Allowed c → CommentP cs rest → CommentP (c :: cs) rest

/-- No comment, or one (ABNF `[ comment ]`). -/
inductive OptCommentP : List Char → List Char → Prop
  | none {rest : List Char} : (∀ c ∈ rest.head?, c ≠ '#') → OptCommentP rest rest
  | some {cs rest : List Char} : CommentP cs rest → OptCommentP ('#' :: cs) rest

/-- ABNF `ws-comment-newline` (M3): a maximal run of blanks, line ends + comments, each comment
closed by a line end. -/
inductive WcnP : List Char → List Char → Prop
  |
  stop {rest : List Char} :
    (∀ c ∈ rest.head?, ¬IsWs c ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#') → WcnP rest rest
  | ws {c : Char} {cs rest : List Char} : IsWs c → WcnP cs rest → WcnP (c :: cs) rest
  | nl {cs cs' rest : List Char} : NewlineP cs cs' → WcnP cs' rest → WcnP cs rest
  |
  comment {cs cs' cs'' rest : List Char} :
    CommentP cs cs' → NewlineP cs' cs'' → WcnP cs'' rest → WcnP ('#' :: cs) rest

/-- Between an array's tokens (M3): outside an inline table (`ml`) blanks, line ends + comments;
inside one, blanks alone. -/
def GapP : Bool → List Char → List Char → Prop
  | true, cs, rest => WcnP cs rest
  | false, cs, rest => WsP cs rest

/-! ## Strings + keys (M2, M3, B2) -/

/-- B2: a decoded key or string holds at most 65,536 bytes of UTF-8. -/
def Fits (d : List Char) : Prop := (String.ofList d).utf8ByteSize ≤ 65536

/-- A hex digit's value, either case. -/
def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else
    if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

/-- `HexP k cs n rest`: `k` hex digits spelling `n` (most significant first), then `rest`. -/
def HexP (k : Nat) (cs : List Char) (n : Nat) (rest : List Char) : Prop :=
  ∃ (hs : List Char) (ds : List Nat),
    cs = hs ++ rest ∧
      hs.length = k ∧ hs.mapM hexValue = some ds ∧ n = ds.foldl (fun a d => 16 * a + d) 0

/-- M3's escapes after the backslash, each with its character: `\b \t \n \f \r \" \\`, `\uXXXX` +
`\UXXXXXXXX` naming a Unicode scalar value (a surrogate or a code point past U+10FFFF names
none). -/
inductive EscapeP : List Char → Char → List Char → Prop
  | b {rest : List Char} : EscapeP ('b' :: rest) (Char.ofNat 8) rest
  | t {rest : List Char} : EscapeP ('t' :: rest) '\t' rest
  | n {rest : List Char} : EscapeP ('n' :: rest) '\n' rest
  | f {rest : List Char} : EscapeP ('f' :: rest) (Char.ofNat 12) rest
  | r {rest : List Char} : EscapeP ('r' :: rest) '\r' rest
  | quote {rest : List Char} : EscapeP ('"' :: rest) '"' rest
  | backslash {rest : List Char} : EscapeP ('\\' :: rest) '\\' rest
  |
  u {cs rest : List Char} {n : Nat} :
    HexP 4 cs n rest → n.isValidChar → EscapeP ('u' :: cs) (Char.ofNat n) rest
  |
  U {cs rest : List Char} {n : Nat} :
    HexP 8 cs n rest → n.isValidChar → EscapeP ('U' :: cs) (Char.ofNat n) rest

/-- A basic string's body after `"` through its closing quote ↦ its decoded characters (M3):
allowed characters other than `"` + `\` stand for themselves; `\` starts an escape. -/
inductive BasicBodyP : List Char → List Char → List Char → Prop
  | close {rest : List Char} : BasicBodyP ('"' :: rest) [] rest
  |
  raw {c : Char} {cs d rest : List Char} :
    Allowed c → c ≠ '"' → c ≠ '\\' → BasicBodyP cs d rest → BasicBodyP (c :: cs) (c :: d) rest
  |
  esc {c : Char} {cs cs' d rest : List Char} :
    EscapeP cs c cs' → BasicBodyP cs' d rest → BasicBodyP ('\\' :: cs) (c :: d) rest

/-- A literal string's body after `'` through its closing quote ↦ its characters (M3): allowed
characters other than `'`. -/
inductive LiteralBodyP : List Char → List Char → List Char → Prop
  | close {rest : List Char} : LiteralBodyP ('\'' :: rest) [] rest
  |
  raw {c : Char} {cs d rest : List Char} :
    Allowed c → c ≠ '\'' → LiteralBodyP cs d rest → LiteralBodyP (c :: cs) (c :: d) rest

/-- A basic or literal string ↦ its text (M3, B2). A multi-line string's opening `"""` reads as an
empty string followed by a quote, which no rule lets follow a string. -/
inductive StrP : List Char → String → List Char → Prop
  |
  basic {cs d rest : List Char} :
    BasicBodyP cs d rest → Fits d → StrP ('"' :: cs) (String.ofList d) rest
  |
  literal {cs d rest : List Char} :
    LiteralBodyP cs d rest → Fits d → StrP ('\'' :: cs) (String.ofList d) rest

/-- A maximal run of bare-key characters. -/
inductive BareP : List Char → List Char → List Char → Prop
  | stop {rest : List Char} : (∀ c ∈ rest.head?, ¬IsBare c) → BareP rest [] rest
  |
  more {c : Char} {cs s rest : List Char} :
    IsBare c → BareP cs s rest → BareP (c :: cs) (c :: s) rest

/-- ABNF `simple-key` (M2, B2): bare, basic-quoted or literal-quoted. -/
inductive KeyP : List Char → String → List Char → Prop
  |
  bare {cs s rest : List Char} : BareP cs s rest → s ≠ [] → Fits s → KeyP cs (String.ofList s) rest
  | str {cs rest : List Char} {k : String} : StrP cs k rest → KeyP cs k rest

/-- A header's key path (M2): keys joined by `.` with blanks around each dot, + the blanks after the
last key. -/
inductive KeyPathP : List Char → List String → List Char → Prop
  |
  one {cs r rest : List Char} {k : String} :
    KeyP cs k r → WsP r rest → (∀ c ∈ rest.head?, c ≠ '.') → KeyPathP cs [k] rest
  |
  more {cs r r' r'' rest : List Char} {k : String} {ks : List String} :
    KeyP cs k r → WsP r ('.' :: r') → WsP r' r'' → KeyPathP r'' ks rest → KeyPathP cs (k :: ks) rest

/-! ## Integers (M3) -/

/-- A maximal run of digits, possibly empty. -/
inductive DigitsP : List Char → List Char → List Char → Prop
  | stop {rest : List Char} : (∀ c ∈ rest.head?, ¬IsDigit c) → DigitsP rest [] rest
  |
  more {c : Char} {cs ds rest : List Char} :
    IsDigit c → DigitsP cs ds rest → DigitsP (c :: cs) (c :: ds) rest

/-- The value of decimal digits (most significant first). -/
def decimalVal (ds : List Char) : Nat := ds.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0

/-- An unsigned decimal (M3): `0`, or a nonzero digit + a maximal digit run (no leading zero, no
`_`). -/
inductive UnsignedP : List Char → List Char → List Char → Prop
  | zero {rest : List Char} : UnsignedP ('0' :: rest) ['0'] rest
  |
  nonzero {d : Char} {cs ds rest : List Char} :
    '1' ≤ d → d ≤ '9' → DigitsP cs ds rest → UnsignedP (d :: cs) (d :: ds) rest

/-- A decimal integer (M3): an optional sign, |n| ≤ 2^63 − 1 (so −2^63 is none). -/
inductive IntP : List Char → Int → List Char → Prop
  |
  plain {cs ds rest : List Char} :
    UnsignedP cs ds rest → decimalVal ds ≤ 2 ^ 63 - 1 → IntP cs (decimalVal ds) rest
  |
  plus {cs ds rest : List Char} :
    UnsignedP cs ds rest → decimalVal ds ≤ 2 ^ 63 - 1 → IntP ('+' :: cs) (decimalVal ds) rest
  |
  minus {cs ds rest : List Char} :
    UnsignedP cs ds rest →
      decimalVal ds ≤ 2 ^ 63 - 1 → IntP ('-' :: cs) (-(decimalVal ds : Int)) rest

/-! ## Values (M3) -/

mutual
/-- ABNF `val` restricted (M3): strings, decimal integers, booleans, arrays, inline tables; `ml` =
outside any inline table. -/
inductive ValP : Bool → List Char → Value → List Char → Prop
  | str {ml : Bool} {cs rest : List Char} {s : String} : StrP cs s rest → ValP ml cs (.str s) rest
  | int {ml : Bool} {cs rest : List Char} {n : Int} : IntP cs n rest → ValP ml cs (.int n) rest
  |
  true' {ml : Bool} {rest : List Char} :
    ValP ml ('t' :: 'r' :: 'u' :: 'e' :: rest) (.bool true) rest
  |
  false' {ml : Bool} {rest : List Char} :
    ValP ml ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) (.bool false) rest
  |
  arr {ml : Bool} {cs cs' rest : List Char} {xs : List Value} :
    GapP ml cs cs' → ElemsP ml cs' xs rest → ValP ml ('[' :: cs) (.arr xs) rest
  |
  tblEmpty {ml : Bool} {cs rest : List Char} :
    WsP cs ('}' :: rest) → ValP ml ('{' :: cs) (.tbl []) rest
  |
  tbl {ml : Bool} {cs cs' rest : List Char} {kvs : List (String × Value)} :
    WsP cs cs' →
      MembersP cs' kvs rest → (kvs.map Prod.fst).Nodup → ValP ml ('{' :: cs) (.tbl kvs) rest
  /-- ABNF `array-values` after the gap that follows `[` or a `,`, through `]`: values with gaps
around each, `,` between them, a trailing `,` allowed. -/
    inductive ElemsP : Bool → List Char → List Value → List Char → Prop
      | close {ml : Bool} {rest : List Char} : ElemsP ml (']' :: rest) [] rest
      |
      last {ml : Bool} {cs r rest : List Char} {v : Value} :
        ValP ml cs v r → GapP ml r (']' :: rest) → ElemsP ml cs [v] rest
      |
      cons {ml : Bool} {cs r r' r'' rest : List Char} {v : Value} {vs : List Value} :
        ValP ml cs v r →
          GapP ml r (',' :: r') →
          GapP ml r' r'' → ElemsP ml r'' vs rest → ElemsP ml cs (v :: vs) rest
  /-- ABNF `inline-table-keyvals` (M3: one line, no trailing comma) through `}`. -/
      inductive MembersP : List Char → List (String × Value) → List Char → Prop
        |
        last {cs r rest : List Char} {k : String} {v : Value} :
          KeyvalP false cs k v r → WsP r ('}' :: rest) → MembersP cs [(k, v)] rest
        |
        cons {cs r r' r'' rest : List Char} {k : String} {v : Value} {kvs : List (String × Value)} :
          KeyvalP false cs k v r →
            WsP r (',' :: r') →
            WsP r' r'' → MembersP r'' kvs rest → MembersP cs ((k, v) :: kvs) rest
  /-- ABNF `keyval` with one key (M2: a dotted key is none). -/
      inductive KeyvalP : Bool → List Char → String → Value → List Char → Prop
        |
        mk {ml : Bool} {cs r1 r2 r3 rest : List Char} {k : String} {v : Value} :
          KeyP cs k r1 → WsP r1 ('=' :: r2) → WsP r2 r3 → ValP ml r3 v rest → KeyvalP ml cs k v rest
end

/-! ## The document (M2) -/

/-- A statement. -/
inductive Stmt where
  | kv (k : String) (v : Value)
  | table (p : List String)
  | aot (p : List String)

/-- ABNF `expression` (M2) up to its line end: a blank or comment line, a key-value pair, a table
header or an array-of-tables header, each with blanks + an optional comment after. -/
inductive ExprP : List Char → Option Stmt → List Char → Prop
  | blank {cs r rest : List Char} : WsP cs r → OptCommentP r rest → ExprP cs none rest
  |
  kv {cs r1 r2 r3 rest : List Char} {k : String} {v : Value} :
    WsP cs r1 →
      KeyvalP true r1 k v r2 → WsP r2 r3 → OptCommentP r3 rest → ExprP cs (some (.kv k v)) rest
  |
  table {cs r1 r2 r3 r4 rest : List Char} {p : List String} :
    WsP cs ('[' :: r1) →
      WsP r1 r2 →
      KeyPathP r2 p (']' :: r3) → WsP r3 r4 → OptCommentP r4 rest → ExprP cs (some (.table p)) rest
  |
  aot {cs r1 r2 r3 r4 rest : List Char} {p : List String} :
    WsP cs ('[' :: '[' :: r1) →
      WsP r1 r2 →
      KeyPathP r2 p (']' :: ']' :: r3) →
      WsP r3 r4 → OptCommentP r4 rest → ExprP cs (some (.aot p)) rest

/-- ABNF `toml`: expressions joined by line ends. -/
inductive TomlP : List Char → List Stmt → Prop
  | last {cs : List Char} {o : Option Stmt} : ExprP cs o [] → TomlP cs o.toList
  |
  more {cs r r' : List Char} {o : Option Stmt} {st : List Stmt} :
    ExprP cs o r → NewlineP r r' → TomlP r' st → TomlP cs (o.toList ++ st)

/-! ## B2's depth -/

mutual
/-- A value's collection depth: a scalar 0, an array or inline table 1 + its deepest element. -/
def vdepth : Value → Nat
  | .arr xs => 1 + vdepthList xs
  | .tbl kvs => 1 + vdepthMembers kvs
  | _ => 0
/-- The deepest element. -/
def vdepthList : List Value → Nat
  | [] => 0
  | x :: xs => max (vdepth x) (vdepthList xs)
/-- The deepest member. -/
def vdepthMembers : List (String × Value) → Nat
  | [] => 0
  | (_, v) :: ms => max (vdepth v) (vdepthMembers ms)
end

mutual
/-- A tree's node count (B2): a scalar 1, an array or table 1 + its elements' or members'. -/
def nodes : Value → Nat
  | .str _ => 1
  | .int _ => 1
  | .bool _ => 1
  | .arr xs => 1 + nodesList xs
  | .tbl kvs => 1 + nodesMembers kvs
/-- The elements' node counts. -/
def nodesList : List Value → Nat
  | [] => 0
  | x :: xs => nodes x + nodesList xs
/-- The members' node counts. -/
def nodesMembers : List (String × Value) → Nat
  | [] => 0
  | (_, v) :: ms => nodes v + nodesMembers ms
end

/-- B2 (M4): the root counts 1, each header path component 1 more, each array or inline table
level 1 more, never past 64; `cur` = the current table's path length. -/
def DepthOK : Nat → List Stmt → Prop
  | _, [] => True
  | cur, .kv _ v :: r => 1 + cur + vdepth v ≤ 64 ∧ DepthOK cur r
  | _, .table p :: r => 1 + p.length ≤ 64 ∧ DepthOK p.length r
  | _, .aot p :: r => 1 + p.length ≤ 64 ∧ DepthOK p.length r

/-! ## The table rules (M4) -/

/-- A table's entry: a table a header made (its index), an array of tables (its elements' indices,
in order), a key's value. -/
inductive Entry where
  | tab (id : Nat)
  | aot (ids : List Nat)
  | val (v : Value)

/-- A table: its entries in definition order + whether a header defined it (an implicit table, made
by a longer header's path, may be defined once later). -/
structure Table where
  entries : List (String × Entry)
  explicit : Bool

/-- All tables so far (index 0 = the root) + the current one (the last header's). -/
structure State where
  tables : List Table
  cur : Nat

/-- The table at an index. -/
def tableAt (ts : List Table) (t : Nat) : Table := ts.getD t ⟨[], false⟩

/-- The entry at a key. -/
def entryAt (ts : List Table) (t : Nat) (k : String) : Option Entry :=
  (tableAt ts t).entries.lookup k

/-- A new last entry `(k, e)` in table `t`. -/
def addEntry (ts : List Table) (t : Nat) (k : String) (e : Entry) : List Table :=
  ts.modify t fun x => { x with entries := x.entries ++ [(k, e)] }

/-- A header path's step through key `k` of table `t` (M4): an absent key makes an implicit table;
a table continues there; an array of tables continues at its latest element; a value (a scalar, an
array, an inline table) stops the header. -/
def stepS (ts : List Table) (t : Nat) (k : String) : Option (List Table × Nat) :=
  match entryAt ts t k with
  | none => some (addEntry ts t k (.tab ts.length) ++ [⟨[], false⟩], ts.length)
  | some (.tab id) => some (ts, id)
  | some (.aot ids) => ids.getLast?.map fun id => (ts, id)
  | some (.val _) => none

/-- The prefix of a header path, from table `t`. -/
def walkS (ts : List Table) (t : Nat) : List String → Option (List Table × Nat)
  | [] => some (ts, t)
  | k :: ks => (stepS ts t k).bind fun p => walkS p.1 p.2 ks

/-- `[p]` (M4): the table at `p`; its last key absent = a new table, an implicit table becomes
defined; a defined table, an array of tables or a value = defined twice. -/
def defineS (ts : List Table) (t : Nat) (k : String) : Option (List Table × Nat) :=
  match entryAt ts t k with
  | none => some (addEntry ts t k (.tab ts.length) ++ [⟨[], true⟩], ts.length)
  | some (.tab id) =>
    if (tableAt ts id).explicit then none
    else some (ts.modify id fun x => { x with explicit := true }, id)
  | some _ => none

/-- `[[p]]` (M4): one more table in the array of tables at `p` (absent = a new array); at anything
but an array of tables, none. -/
def appendS (ts : List Table) (t : Nat) (k : String) : Option (List Table × Nat) :=
  match entryAt ts t k with
  | none => some (addEntry ts t k (.aot [ts.length]) ++ [⟨[], true⟩], ts.length)
  | some (.aot ids) =>
    some
      (ts.modify t
            (fun x =>
              { x with
                entries :=
                  x.entries.map fun e => if e.1 = k then (k, .aot (ids ++ [ts.length])) else e }) ++
          [⟨[], true⟩],
        ts.length)
  | some _ => none

/-- A header's path: its prefix walked from the root, then `last` at its final key. -/
def headerS (ts : List Table) (p : List String)
    (last : List Table → Nat → String → Option (List Table × Nat)) : Option (List Table × Nat) :=
  match p.reverse with
  | [] => none
  | k :: pre => (walkS ts 0 pre.reverse).bind fun q => last q.1 q.2 k

/-- One statement (M4): a key defined twice in its table is none. -/
def applyS (s : State) : Stmt → Option State
  | .kv k v =>
    match entryAt s.tables s.cur k with
    | none => some { s with tables := addEntry s.tables s.cur k (.val v) }
    | some _ => none
  | .table p => (headerS s.tables p defineS).map fun q => ⟨q.1, q.2⟩
  | .aot p => (headerS s.tables p appendS).map fun q => ⟨q.1, q.2⟩

/-- The tree of table `t` (M5); `fuel` bounds the descent. -/
def treeOf (ts : List Table) : Nat → Nat → Value
  | 0, _ => .tbl []
  | f + 1, t =>
    .tbl
      ((tableAt ts t).entries.map fun e =>
        (e.1,
          match e.2 with
          | .tab id => treeOf ts f id
          | .aot ids => .arr (ids.map (treeOf ts f))
          | .val v => v))

/-- The statements' tree (M4, M5), when the table rules admit them all. -/
def run (stmts : List Stmt) : Option Value :=
  (stmts.foldlM applyS ⟨[⟨[], true⟩], 0⟩).map fun s => treeOf s.tables (s.tables.length + 1) 0

/-! ## The bytes -/

/-- M: the bytes denote tree `t`: strict UTF-8 (M1), no byte order mark, a document of the grammar
whose statements stay within B2's depth + the table rules give `t`. -/
def Doc (b : ByteArray) (t : Value) : Prop :=
  ∃ (cs : List Char) (stmts : List Stmt),
    cs.utf8Encode = b ∧
      cs.head? ≠ some '\ufeff' ∧ TomlP cs stmts ∧ DepthOK 0 stmts ∧ run stmts = some t

end FvdepAudit.Scan.Toml.Spec
