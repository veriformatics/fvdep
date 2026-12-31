import FvdepCore.Lifecycle.Record
import Tests.LifecycleT

/-! ## U11 L2–L4: the lifecycle record (contract `docs/contracts/U11-updates.md` L)

The codec + its relations, L3's read + L4's transition are claimed (`RecordClaims`); these cases
pin the reasons' texts + the canonical bytes through the compiled code. -/

namespace RecordT

open FvdepCore FvdepCore.Ids FvdepCore.Lifecycle LifecycleT

def key : String := String.ofList (List.replicate 64 'b')

def other : String := String.ofList (List.replicate 64 'c')

def c1 : Commit :=
  (Commit.parse (String.ofList (List.replicate 40 'c'))).getD FvdepCore.Doc.defaultCommit

def t0 : String := "2026-12-11T10:00:00Z"

/-- `rich`'s first notice. -/
def n1 : Notice := ⟨.operation (mod "base64.encode"), ver "1.0.0", "superseded", some (ver "1.1.0")⟩

/-- A retraction a later head no longer lists. -/
def gone : Notice := ⟨.operation (mod "base64.decode"), ver "0.8.0", "withdrawn", none⟩

/-- The record after a first fetch of `rich`. -/
def first : Record := afterFetch key none rich c1 t0

/-- A record's canonical bytes (empty when refused). -/
def bytesOf (r : Record) :
    ByteArray := match encodeRecord r with
  | .ok b => b
  | .error _ => .empty

/-- The encoder's refusal, rendered (`ok` = accepted). -/
def refusal (r : Record) : String :=
  match encodeRecord r with
  | .ok _ => "ok"
  | .error e => e.render

/-- `first`'s text with its `source` member moved first: J reads it, fvdep never writes it. -/
def reordered : ByteArray :=
  let cs := (FvdepCore.Index.Command.textOfBytes (bytesOf first)).toList
  let tail := (",\"source\":\"" ++ key ++ "\"}\n").toList
  let mid := (cs.drop 1).take (cs.length - 1 - tail.length)
  let head := "{\"source\":\"".toList ++ key.toList ++ "\",".toList
  (String.ofList (head ++ mid ++ "}\n".toList)).toUTF8

def cases : List (String × (Unit → Bool)) :=
  [("record: a first fetch observes the feed's notices in order; its bytes read back (L2, L4)",
      fun _ =>
      first.observed == rich.notices && readRecord key (.bytes (bytesOf first)) == .valid first),
    ("record: the canonical text — members in key order, schema 1, final LF (L2)", fun _ =>
      let r := afterFetch key none ⟨"t", [], [], [], []⟩ c1 t0
      FvdepCore.Index.Command.textOfBytes (bytesOf r) ==
        "{\"commit\":\"" ++ toString c1 ++ "\",\"document\":{\"notices\":[],\"operations\":[]," ++
          "\"profiles\":[],\"removed\":[],\"schema\":1,\"toolchain\":\"t\"},\"fetched\":\"" ++
          t0 ++
          "\",\"observed\":[],\"schema\":1,\"source\":\"" ++
          key ++
          "\"}\n"),
    ("record: later fetches keep every observed notice + add new ones once, in order (L4)", fun _ =>
      let prev := { first with observed := gone :: first.observed }
      let n4 : Notice :=
        ⟨.operation (mod "base64.encode"), ver "1.1.0", "superseded", some (ver "1.2.0")⟩
      let rich2 := { rich with notices := rich.notices ++ [n4] }
      let next := afterFetch key (some prev) rich c1 t0
      let next2 := afterFetch key (some next) rich2 c1 t0
      next.observed == gone :: rich.notices && next2.observed == gone :: (rich.notices ++ [n4]) &&
        (afterFetch key (some next2) rich2 c1 t0).observed == next2.observed &&
        readRecord key (.bytes (bytesOf next2)) == .valid next2),
    ("record: relational refusals — an observed notice repeated, invalid alone or in the wrong " ++
        "class; a document notice not observed (L2)",
      fun _ =>
      let add (n : Notice) : String := refusal { first with observed := first.observed ++ [n] }
      add n1 == "/observed/3 bad_value object" &&
        add { n1 with replacement := some (ver "1.0.0") } == "/observed/3 bad_value object" &&
        add { n1 with id := .profile "base64.encode" } == "/observed/3 bad_value object" &&
        refusal { first with observed := first.observed.drop 1 } ==
          "/document/notices/0 bad_value object"),
    ("record: L3's read — absent = never fetched; a link, a special file, over the cap, a " ++
        "fault, another store's record, bytes outside schema 1, noncanonical bytes = damaged",
      fun _ =>
      let dam (o : Project.FileObs) (why : String) : Bool := readRecord key o == .damaged why
      let outside (o : Project.FileObs) : Bool :=
        match readRecord key o with
        | .damaged why => why.startsWith "lifecycle.json is outside schema 1: "
        | _ => false
      readRecord key .absent == .absent && dam (.nonregular .link) "lifecycle.json is a link" &&
        dam (.nonregular .fifo) "lifecycle.json is not a regular file" &&
        dam .tooLarge "lifecycle.json is over 4 MiB" &&
        dam (.fault "EIO") "lifecycle.json could not be read: EIO" &&
        readRecord other (.bytes (bytesOf first)) ==
          .damaged "lifecycle.json is outside schema 1: /source bad_value string" &&
        outside (.bytes "{".toUTF8) &&
        outside (.bytes .empty) &&
        dam (.bytes reordered) "lifecycle.json is not in canonical form"),
    ("record: L4's transition writes the record's canonical bytes (L4)", fun _ =>
      match transition key none rich c1 t0 with
      | .write r b => r == first && b.data == (bytesOf first).data
      | _ => false)]

end RecordT
