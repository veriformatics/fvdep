import FvdepCore.Hash.Frame
import FvdepCore.Package.Grammar

/-! K4's SRI syntax (contract `docs/contracts/U12-scan.md`): F1 + F2's readers call `parse` on every
`integrity` text at layout, reached or not (`none` = `lockfile`); a token's digest = its bytes as
lowercase hex (`Hash.hex`: the digest half of a profile's `artifact`). -/

namespace FvdepCore.Scan.Sri

/-- RFC 4648 §4 Table 1: a character's value (`none` outside the alphabet, `=` included). -/
def sextet (c : Char) : Option Nat :=
  if 65 ≤ c.toNat && c.toNat ≤ 90 then some (c.toNat - 65)
  else
    if 97 ≤ c.toNat && c.toNat ≤ 122 then some (c.toNat - 71)
    else
      if 48 ≤ c.toNat && c.toNat ≤ 57 then some (c.toNat + 4)
      else if c.toNat == 43 then some 62 else if c.toNat == 47 then some 63 else none

/-- Canonical padded base64 (RFC 4648 §4) → its bytes: whole quads of characters, `=` only as the
last quad's last one or two, every unused bit zero (`none` otherwise). -/
def decode : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: c :: d :: rest => do
    let p ← sextet a
    let q ← sextet b
    if rest.isEmpty && c == '=' && d == '=' then
      if q % 16 == 0 then
        some [(p * 4 + q / 16).toUInt8]
      else
        none
    else
      let r ← sextet c
      if rest.isEmpty && d == '=' then
        if r % 4 == 0 then
          some [(p * 4 + q / 16).toUInt8, (q % 16 * 16 + r / 4).toUInt8]
        else
          none
      else
        let s ← sextet d
        let t ← decode rest
        some
            ((p * 4 + q / 16).toUInt8 ::
              (q % 16 * 16 + r / 4).toUInt8 :: (r % 4 * 64 + s).toUInt8 :: t)
  | _ => none

/-- K4's algorithms → their digest sizes in bytes. -/
def algBytes : List Char → Option Nat
  | ['s', 'h', 'a', '1'] => some 20
  | ['s', 'h', 'a', '2', '5', '6'] => some 32
  | ['s', 'h', 'a', '3', '8', '4'] => some 48
  | ['s', 'h', 'a', '5', '1', '2'] => some 64
  | _ => none

/-- One token `<alg>-<base64>` → (alg, lowercase hex of its bytes), the bytes of the algorithm's
size. -/
def token (cs : List Char) : Option (String × String) :=
  match Package.Grammar.brk '-' cs with
  | (alg, some text) =>
    match algBytes alg, decode text with
    | some n, some bs =>
      if bs.length == n then some (String.ofList alg, Hash.hex ⟨bs.toArray⟩) else none
    | _, _ => none
  | (_, none) => none

/-- K4: an `integrity` text → each token's (alg, hex) in order; tokens split on single ASCII spaces
(an empty token = malformed). -/
def parse (s : String) : Option (List (String × String)) := (Ids.cut ' ' s.toList).mapM token

end FvdepCore.Scan.Sri
