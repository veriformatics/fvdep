import FvdepCore.Scan.Text
import Std.Data.HashMap
import Std.Data.HashSet

/-! The TOML subset M (§M1–M6 + B2 of the U12 scan contract): Cargo's + uv's lock files → a tree.
One pass over the decoded characters: lexical loops recurse on the list, nesting recursion on B2's
depth budget alone (≤ 64 frames), sibling + statement loops are self tail calls under a fuel bound
(the input's length, proven sufficient); the table rules run over a flat store (each table its key
index). Proven exact against `FvdepAudit.Scan.Toml.Spec.Doc` (`FvdepAudit/Scan/Toml/Proof/`). -/

namespace FvdepCore.Scan.Toml

/-- M5: tables (keys in order, unique), arrays, strings, integers, booleans. -/
inductive Value where
  | str (s : String)
  | int (n : Int)
  | bool (b : Bool)
  | arr (xs : List Value)
  | tbl (kvs : List (String × Value))
  deriving Repr, Inhabited

/-- B2: the deepest nesting, the root table counting 1. -/
def maxDepth : Nat := 64

/-- B2: the largest decoded key or string, in UTF-8 bytes. -/
def maxScalar : Nat := 65536

/-- M3: the largest integer magnitude, 2^63 − 1 (−2^63 refused). `@[noinline]`: a folded literal
past 2^32 compiles to a GMP parse at each use. -/
@[noinline]
def maxInt : Nat := 2 ^ 63 - 1

/-- A refusal inside the reader: the number of characters left at its position + its cause. -/
abbrev R := Except (Nat × String)

/-- The refusal at `rest`. -/
def stop {α : Type} (rest : List Char) (cause : String) : R α := .error (rest.length, cause)

/-! ## Characters -/

/-- `wschar`: space or tab. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t'

/-- Raw inside a comment or a string: tab, or no C0 control and no DEL (M2, M3). -/
def allowed (c : Char) : Bool := c == '\t' || (0x20 ≤ c.toNat && c.toNat != 0x7F)

/-- A bare key's character: an ASCII letter or digit, `_`, `-`. -/
def isBare (c : Char) : Bool :=
  (65 ≤ c.toNat && c.toNat ≤ 90) || (97 ≤ c.toNat && c.toNat ≤ 122) ||
    (48 ≤ c.toNat && c.toNat ≤ 57) ||
    c == '_' ||
    c == '-'

/-- An ASCII digit. -/
def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- The rest after a maximal run of blanks. -/
def skipWs : List Char → List Char
  | c :: r => if isWs c then skipWs r else c :: r
  | [] => []

/-- A comment's body after `#` (M2): allowed characters up to a line end or the end; the rest. -/
def comment : List Char → R (List Char)
  | c :: r =>
    if allowed c then comment r
    else
      if c == '\n' || c == '\r' then .ok (c :: r)
      else stop (c :: r) "a control character in a comment"
  | [] => .ok []

/-- A line end (LF or CR LF: M1) or the end at the front: the rest after it. -/
def lineEnd : List Char → R (List Char)
  | [] => .ok []
  | c :: r =>
    if c == '\n' then .ok r
    else
      if c == '\r' && r.head? == some '\n' then .ok r.tail
      else
        stop (c :: r)
          (if c == '\r' then "a carriage return without a line feed" else "content after a value")

/-- After a statement (M2): blanks, an optional comment, a line end or the end; the rest after
it. -/
def eol (cs : List Char) : R (List Char) :=
  match skipWs cs with
  | [] => .ok []
  | c :: r =>
    if c == '#' then
      match comment r with
      | .error e => .error e
      | .ok r' => lineEnd r'
    else lineEnd (c :: r)

/-! ## Strings + keys (M2, M3) -/

/-- A hex digit's value, either case. -/
def hexDigit (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else
    if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87) else none

/-- Hex digits' value (most significant first). -/
def hexVal : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    match hexDigit c with
    | some d => hexVal cs (16 * acc + d)
    | none => none

/-- The character a `\u` or `\U` escape's hex digits name, or the refusal's cause. -/
def unicode (hs : List Char) : Except String Char :=
  match hexVal hs 0 with
  | none => .error "a malformed escape"
  | some n =>
    if n.isValidChar then .ok (Char.ofNat n)
    else .error "an escape outside the Unicode scalar values"

/-- The escape after a backslash (M3): its character + the rest, or the refusal's cause. -/
def escape : List Char → Except String (Char × List Char)
  | 'b' :: r => .ok (Char.ofNat 8, r)
  | 't' :: r => .ok ('\t', r)
  | 'n' :: r => .ok ('\n', r)
  | 'f' :: r => .ok (Char.ofNat 12, r)
  | 'r' :: r => .ok ('\r', r)
  | '"' :: r => .ok ('"', r)
  | '\\' :: r => .ok ('\\', r)
  | 'u' :: a :: b :: c :: d :: r => (unicode [a, b, c, d]).map fun ch => (ch, r)
  | 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    (unicode [a, b, c, d, e, f, g, h]).map fun ch => (ch, r)
  | 'u' :: _ => .error "a malformed escape"
  | 'U' :: _ => .error "a malformed escape"
  | _ => .error "an unsupported escape"

theorem escape_lt {cs rest : List Char} {c : Char} (h : escape cs = .ok (c, rest)) :
    rest.length < cs.length := by
  unfold escape at h
  split at h <;> simp_all [Except.map] <;> split at h <;> simp_all <;> omega

/-- A basic string's body after `"` (M3): the decoded characters, reversed in `acc`, + the rest
after the closing quote. -/
def basicBody (cs acc : List Char) : R (List Char × List Char) :=
  match cs with
  | [] => stop [] "an unterminated string"
  | c :: r =>
    if c == '"' then .ok (acc.reverse, r)
    else
      if c == '\\' then
        match h : escape r with
        | .ok (ch, r') =>
          have := escape_lt h
          basicBody r' (ch :: acc)
        | .error msg => stop (c :: r) msg
      else
        if allowed c then basicBody r (c :: acc)
        else
          stop (c :: r)
            (if c == '\n' || c == '\r' then "an unterminated string"
            else "a control character in a string")
termination_by cs.length

/-- A literal string's body after `'` (M3): its characters, reversed in `acc`, + the rest after the
closing quote. -/
def literalBody : List Char → List Char → R (List Char × List Char)
  | c :: r, acc =>
    if c == '\'' then .ok (acc.reverse, r)
    else
      if allowed c then literalBody r (c :: acc)
      else
        stop (c :: r)
          (if c == '\n' || c == '\r' then "an unterminated string"
          else "a control character in a string")
  | [], _ => stop [] "an unterminated string"

/-- A decoded key or string within B2's cap, or the refusal at its start. -/
def capped (start d : List Char) : R String :=
  if (String.ofList d).utf8ByteSize ≤ maxScalar then .ok (String.ofList d)
  else stop start "a key or string over 65536 bytes"

/-- A basic or literal string at the front (M3; a multi-line one refused): its text + the rest. -/
def str (cs : List Char) : R (String × List Char) :=
  match cs with
  | [] => stop cs "expected a key"
  | q :: r =>
    if r.take 2 == [q, q] && (q == '"' || q == '\'') then stop cs "a multi-line string"
    else
      if q == '"' then
        match basicBody r [] with
        | .error e => .error e
        | .ok (d, rest) => (capped cs d).map fun s => (s, rest)
      else
        if q == '\'' then
          match literalBody r [] with
          | .error e => .error e
          | .ok (d, rest) => (capped cs d).map fun s => (s, rest)
        else stop cs "expected a key"

/-- A maximal run of bare-key characters (reversed in `acc` until the end) + the rest. -/
def bareRun : List Char → List Char → List Char × List Char
  | c :: r, acc => if isBare c then bareRun r (c :: acc) else (acc.reverse, c :: r)
  | [], acc => (acc.reverse, [])

/-- A key at the front (M2): bare, basic-quoted or literal-quoted (no dotted key here). -/
def key (cs : List Char) : R (String × List Char) :=
  if cs.head? == some '"' || cs.head? == some '\'' then str cs
  else
    match bareRun cs [] with
    | ([], _) => stop cs "expected a key"
    | (c :: run, rest) => (capped cs (c :: run)).map fun s => (s, rest)

/-- A header's key path (M2): keys joined by `.`, blanks around each dot; the rest after the blanks
following the last key. `fuel` bounds the keys (each takes ≥ 1 character). -/
def keyPath : Nat → List Char → List String → R (List String × List Char)
  | 0, cs, _ => stop cs "expected a key"
  | f + 1, cs, acc =>
    match key cs with
    | .error e => .error e
    | .ok (k, r) =>
      match skipWs r with
      | [] => .ok ((k :: acc).reverse, [])
      | c :: r' =>
        if c == '.' then keyPath f (skipWs r') (k :: acc) else .ok ((k :: acc).reverse, c :: r')

/-! ## Scalars (M3) -/

/-- What may follow a value that is no string (M3): blanks, a separator or closer, a comment, a
line end, or the end. -/
def delim : List Char → Bool
  | [] => true
  | c :: _ => isWs c || c == ',' || c == ']' || c == '}' || c == '#' || c == '\r' || c == '\n'

/-- The value of decimal digits. -/
def decimal (ds : List Char) : Nat := ds.foldl (fun a c => 10 * a + (c.toNat - 48)) 0

/-- The refusal for a value outside M3. -/
def unsupported {α : Type} (cs : List Char) : R α :=
  stop cs "an unsupported value (a float, date, time, multi-line string or non-decimal integer)"

/-- A maximal run of digits (reversed in `acc` until the end) + the rest. -/
def digitRun : List Char → List Char → List Char × List Char
  | c :: r, acc => if isDigit c then digitRun r (c :: acc) else (acc.reverse, c :: r)
  | [], acc => (acc.reverse, [])

/-- An unsigned decimal at the front (M3: `0`, or a nonzero digit + a maximal digit run): its digits
+ the rest. -/
def unsigned : List Char → Option (List Char × List Char)
  | c :: r =>
    if c == '0' then some (['0'], r)
    else
      if 49 ≤ c.toNat && c.toNat ≤ 57 then
        match digitRun r [] with
        | (ds, rest) => some (c :: ds, rest)
      else none
  | [] => none

/-- A decimal integer's text at the front (M3): negative?, its digits, the rest. -/
def intText : List Char → Option (Bool × List Char × List Char)
  | [] => none
  | c :: r =>
    if c == '+' then (unsigned r).map fun p => (false, p.1, p.2)
    else
      if c == '-' then (unsigned r).map fun p => (true, p.1, p.2)
      else (unsigned (c :: r)).map fun p => (false, p.1, p.2)

/-- `true`, `false` or a decimal integer before a delimiter (M3); else the unsupported-value
refusal. -/
def scalar (cs : List Char) : R (Value × List Char) :=
  if cs.take 4 == ['t', 'r', 'u', 'e'] then
    if delim (cs.drop 4) then .ok (.bool true, cs.drop 4) else unsupported cs
  else
    if cs.take 5 == ['f', 'a', 'l', 's', 'e'] then
      if delim (cs.drop 5) then .ok (.bool false, cs.drop 5) else unsupported cs
    else
      match intText cs with
      | none => unsupported cs
      | some (neg, ds, rest) =>
        if delim rest then
          if ds.length ≤ 19 && decide (decimal ds ≤ maxInt) then
            .ok (.int (if neg then -(decimal ds : Int) else (decimal ds : Int)), rest)
          else stop cs "an integer outside the supported range"
        else unsupported cs

/-! ## Gaps between tokens -/

/-- Where a `ws-comment-newline` run stands: between tokens, inside a comment, or after a CR. -/
inductive Wcn where
  | blank
  | comment
  | cr

/-- `ws-comment-newline` (M3: between an array's tokens outside an inline table): blanks, line
ends + comments, each closed by a line end; the rest at the next token. -/
def wcn : Wcn → List Char → R (List Char)
  | .blank, c :: r =>
    if isWs c || c == '\n' then wcn .blank r
    else if c == '#' then wcn .comment r else if c == '\r' then wcn .cr r else .ok (c :: r)
  | .comment, c :: r =>
    if c == '\n' then wcn .blank r
    else
      if c == '\r' then wcn .cr r
      else if allowed c then wcn .comment r else stop (c :: r) "a control character in a comment"
  | .cr, c :: r =>
    if c == '\n' then wcn .blank r
    else stop ('\r' :: c :: r) "a carriage return without a line feed"
  | .blank, [] => .ok []
  | .comment, [] => stop [] "an unterminated array"
  | .cr, [] => stop ['\r'] "a carriage return without a line feed"

/-- The gap between an array's tokens: lines + comments outside an inline table, blanks inside. -/
def gap (ml : Bool) (cs : List Char) : R (List Char) :=
  if ml then wcn .blank cs else .ok (skipWs cs)

/-- A line break or a comment at the front: refused inside an inline table (M3). -/
def breaks (cs : List Char) : Bool :=
  cs.head? == some '\n' || cs.head? == some '\r' || cs.head? == some '#'

/-- The refusal where a token was expected: inside an inline table a line break or comment there is
the inline rule's (M3), anything else `what`. -/
def expected {α : Type} (ml : Bool) (cs : List Char) (what : String) : R α :=
  if !ml && breaks cs then stop cs "a line break or comment inside an inline table"
  else stop cs what

/-! ## Collections (M3) -/

mutual
/-- A value at the front, `n` more collection levels allowed (B2), `ml` = outside any inline table
(arrays may then span lines). `fuel` bounds the call chain (`docLoop` passes twice the input's
length, proven sufficient): nesting recursion stays within `n` ≤ 64 frames, sibling + member loops
are self tail calls. -/
def value (fuel n : Nat) (ml : Bool) (cs : List Char) : R (Value × List Char) :=
  match fuel with
  | 0 => stop cs "the reader ran out of steps"
  | fuel + 1 =>
    match cs with
    | [] => unsupported []
    | c :: r =>
      if c == '"' || c == '\'' then (str (c :: r)).map fun p => (.str p.1, p.2)
      else
        if c == '[' then
          match n with
          | 0 => stop (c :: r) "more than 64 nested collections"
          | n + 1 =>
            match gap ml r with
            | .error e => .error e
            | .ok r1 => elems fuel n ml r1 []
        else
          if c == '{' then
            match n with
            | 0 => stop (c :: r) "more than 64 nested collections"
            | n + 1 =>
              let r1 := skipWs r
              if r1.head? == some '}' then .ok (.tbl [], r1.tail) else members fuel n r1 [] {}
          else
            if !ml && breaks (c :: r) then
              stop (c :: r) "a line break or comment inside an inline table"
            else scalar (c :: r)
/-- An array's elements from the token after `[` or a `,` (+ its gap) through `]` (a trailing comma
allowed); `acc` = the elements so far, reversed. -/
def elems (fuel n : Nat) (ml : Bool) (cs : List Char) (acc : List Value) : R (Value × List Char) :=
  match fuel with
  | 0 => stop cs "the reader ran out of steps"
  | fuel + 1 =>
    if cs.head? == some ']' then .ok (.arr acc.reverse, cs.tail)
    else
      match value fuel n ml cs with
      | .error e => .error e
      | .ok (v, r1) =>
        match gap ml r1 with
        | .error e => .error e
        | .ok r2 =>
          if r2.head? == some ',' then
            match gap ml r2.tail with
            | .error e => .error e
            | .ok r3 => elems fuel n ml r3 (v :: acc)
          else
            if r2.head? == some ']' then .ok (.arr (v :: acc).reverse, r2.tail)
            else expected ml r2 "expected \",\" or \"]\""
/-- An inline table's members from the first key after `{` + blanks through `}` (M3: one line, keys
unique, no trailing comma); `acc` = the members so far, reversed, `seen` = their keys. -/
def members (fuel n : Nat) (cs : List Char) (acc : List (String × Value))
    (seen : Std.HashSet String) : R (Value × List Char) :=
  match fuel with
  | 0 => stop cs "the reader ran out of steps"
  | fuel + 1 =>
    if breaks cs then stop cs "a line break or comment inside an inline table"
    else
      match key cs with
      | .error e => .error e
      | .ok (k, r1) =>
        let r2 := skipWs r1
        if r2.head? == some '=' then
          if seen.contains k then stop cs s!"the key {k} is defined twice"
          else
            match value fuel n false (skipWs r2.tail) with
            | .error e => .error e
            | .ok (v, r3) =>
              let r4 := skipWs r3
              if r4.head? == some '}' then .ok (.tbl ((k, v) :: acc).reverse, r4.tail)
              else
                if r4.head? == some ',' then
                  let r5 := skipWs r4.tail
                  if r5.head? == some '}' then stop r5 "a trailing comma in an inline table"
                  else members fuel n r5 ((k, v) :: acc) (seen.insert k)
                else expected false r4 "expected \",\" or \"}\""
        else if r2.head? == some '.' then stop cs "a dotted key" else stop r2 "expected \"=\""
end

/-! ## The table rules (M4) -/

/-- A table's entry: a table a header made, an array of tables (its element tables, in order), or a
key's value. -/
inductive Slot where
  | tab (id : Nat)
  | aot (ids : Array Nat)
  | val (v : Value)
  deriving Inhabited

/-- A table of the store: its entries in definition order, their positions by key, whether a header
defined it (an implicit table may be defined once later). -/
structure Tab where
  slots : Array (String × Slot)
  index : Std.HashMap String Nat
  explicit : Bool
  deriving Inhabited

/-- An empty table. -/
def Tab.empty (explicit : Bool) : Tab := ⟨#[], {}, explicit⟩

/-- The entry at a key. -/
def Tab.find? (t : Tab) (k : String) : Option Slot :=
  match t.index[k]? with
  | some i => t.slots[i]?.map (·.2)
  | none => none

/-- A new last entry. -/
def Tab.add (t : Tab) (k : String) (s : Slot) : Tab :=
  { t with
    slots := t.slots.push (k, s), index := t.index.insert k t.slots.size }

/-- One more element table in the array of tables at a key (in place: the slot is taken out of its
array, so the id array stays unshared). -/
def Tab.pushAot (t : Tab) (k : String) (id : Nat) : Tab :=
  match t.index[k]? with
  | some i =>
    { t with
      slots :=
        t.slots.modify i fun e =>
          (e.1,
            match e.2 with
            | .aot ids => .aot (ids.push id)
            | s => s) }
  | none => t

/-- The tables: id 0 = the root, a new table the next id. -/
abbrev Store := Array Tab

/-- The table at an id. -/
def tabAt (st : Store) (t : Nat) : Tab := st[t]?.getD (Tab.empty false)

/-- A header's step into `k` of table `t` (M4): an absent key adds an implicit table; a table, or an
array of tables' last element, continues; a value stops. -/
def step (st : Store) (t : Nat) (k : String) : Except String (Store × Nat) :=
  let n := st.size
  match (tabAt st t).find? k with
  | none => .ok ((st.modify t (·.add k (.tab n))).push (Tab.empty false), n)
  | some (.tab id) => .ok (st, id)
  | some (.aot ids) =>
    match ids.back? with
    | some id => .ok (st, id)
    | none => .error s!"the header passes through the value {k}"
  | some (.val _) => .error s!"the header passes through the value {k}"

/-- A header path's prefix walked from table `t`. -/
def walk (st : Store) (t : Nat) : List String → Except String (Store × Nat)
  | [] => .ok (st, t)
  | k :: ks =>
    match step st t k with
    | .error e => .error e
    | .ok (st', t') => walk st' t' ks

/-- `[p]`'s last key `k` in table `t` (M4): absent = a new table; an implicit table becomes defined;
anything else is defined twice. -/
def defineTable (st : Store) (t : Nat) (k name : String) : Except String (Store × Nat) :=
  let n := st.size
  match (tabAt st t).find? k with
  | none => .ok ((st.modify t (·.add k (.tab n))).push (Tab.empty true), n)
  | some (.tab id) =>
    if (tabAt st id).explicit then .error s!"the table {name} is defined twice"
    else .ok (st.modify id fun x => { x with explicit := true }, id)
  | some _ => .error s!"the table {name} is defined twice"

/-- `[[p]]`'s last key `k` in table `t` (M4): a new array of tables, or one more element of one. -/
def appendAot (st : Store) (t : Nat) (k name : String) : Except String (Store × Nat) :=
  let n := st.size
  match (tabAt st t).find? k with
  | none => .ok ((st.modify t (·.add k (.aot #[n]))).push (Tab.empty true), n)
  | some (.aot _) => .ok ((st.modify t (·.pushAot k n)).push (Tab.empty true), n)
  | some _ => .error s!"the array of tables {name} names another value"

/-- A header's table: its prefix walked from the root, then `final` at its last key. -/
def header (st : Store) (path : List String)
    (final : Store → Nat → String → String → Except String (Store × Nat)) :
    Except String (Store × Nat) :=
  match path.reverse with
  | [] => .error "expected a key"
  | k :: pre =>
    match walk st 0 pre.reverse with
    | .error e => .error e
    | .ok (st', t) => final st' t k (String.intercalate "." path)

/-- The tree of table `t` (M5); `fuel` bounds the descent. -/
def build (st : Store) : Nat → Nat → Value
  | 0, _ => .tbl []
  | f + 1, t =>
    .tbl
      ((tabAt st t).slots.toList.map fun e =>
        (e.1,
          match e.2 with
          | .tab id => build st f id
          | .aot ids => .arr (ids.toList.map (build st f))
          | .val v => v))

/-! ## The document (M2, M4) -/

/-- After a header's key path: its closing `]]` (an array of tables) or `]`, then the rest. -/
def closer : Bool → List Char → Option (List Char)
  | true, ']' :: ']' :: r => some r
  | false, ']' :: r => some r
  | _, _ => none

/-- Statements to the end (blank + comment lines, headers, key-value pairs, in byte order) over the
store `st`, the current table `cur` (the last header's) + its depth (the root 1). `fuel` bounds the
statements (each takes ≥ 1 character). -/
def docLoop (fuel : Nat) (st : Store) (cur depth : Nat) (cs : List Char) : R Store :=
  match fuel with
  | 0 => stop cs "the reader ran out of steps"
  | f + 1 =>
    match skipWs cs with
    | [] => .ok st
    | c :: r =>
      if c == '#' then
        match comment r with
        | .error e => .error e
        | .ok r1 =>
          match lineEnd r1 with
          | .error e => .error e
          | .ok r2 => docLoop f st cur depth r2
      else
        if c == '\n' then docLoop f st cur depth r
        else
          if c == '\r' then
            if r.head? == some '\n' then docLoop f st cur depth r.tail
            else stop (c :: r) "a carriage return without a line feed"
          else
            if c == '[' then
              let aot := r.head? == some '['
              match keyPath (f + 1) (skipWs (if aot then r.tail else r)) [] with
              | .error e => .error e
              | .ok (path, r1) =>
                match closer aot r1 with
                | none => stop r1 (if aot then "expected \"]]\"" else "expected \"]\"")
                | some r2 =>
                  match header st path (if aot then appendAot else defineTable) with
                  | .error msg => stop (c :: r) msg
                  | .ok (st', t) =>
                    if path.length + 1 ≤ maxDepth then
                      match eol r2 with
                      | .error e => .error e
                      | .ok r3 => docLoop f st' t (path.length + 1) r3
                    else stop (c :: r) "more than 64 nested collections"
            else
              match key (c :: r) with
              | .error e => .error e
              | .ok (k, r1) =>
                let r2 := skipWs r1
                if r2.head? == some '.' then stop (c :: r) "a dotted key"
                else
                  if ((tabAt st cur).find? k).isSome then
                    stop (c :: r) s!"the key {k} is defined twice"
                  else
                    if r2.head? == some '=' then
                      match value (2 * (f + 1)) (maxDepth - depth) true (skipWs r2.tail) with
                      | .error e => .error e
                      | .ok (v, r3) =>
                        match eol r3 with
                        | .error e => .error e
                        | .ok r4 => docLoop f (st.modify cur (·.add k (.val v))) cur depth r4
                    else stop r2 "expected \"=\""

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

/-- M: a lock file's bytes → its tree, or the first refusal: UTF-8 over the whole file first, then
one pass in byte order (A6, M6). -/
def read (b : ByteArray) : Except Refusal Value :=
  match decode b with
  | none =>
    .error (refusal ((decode (b.extract 0 (firstBad b 0))).getD []) 0 "the bytes are not UTF-8")
  | some cs =>
    match cs with
    | '\uFEFF' :: _ => .error (refusal cs cs.length "a byte order mark")
    | _ =>
      match docLoop (cs.length + 1) #[Tab.empty true] 0 1 cs with
      | .error (rem, cause) => .error (refusal cs rem cause)
      | .ok st => .ok (build st (st.size + 1) 0)

end FvdepCore.Scan.Toml
