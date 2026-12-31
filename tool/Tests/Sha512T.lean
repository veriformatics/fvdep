import FvdepIO.Sha512
import Tests.Hash

/-! Compiled-code checks for SHA-512 (contract `docs/contracts/U13-growth.md` I3 + A5; residue
`sha`): the FIPS 180-4 examples, NIST CAVP's byte-oriented short messages + Monte Carlo
checkpoints (`tests/sha512/nist`, each file's bytes pinned by its `SHA256SUMS`), the padding edges
+ 1 MiB ± 1 against coreutils' `sha512sum`, the borrowed input left unchanged. The chunked path
past the one-shot limit runs at lowered ceilings in fuzz target `sha512` (stage `fuzz-replay`:
gcc ASan + UBSan). -/

namespace Sha512T

open FvdepIO.Hash

/-- FIPS 180-4's two-block example (896 bits). -/
def msg896 : String :=
  "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
    "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"

/-- `n` bytes, byte `i` = (7 · i + n) mod 251: each length its own content. -/
def pattern (n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => ((7 * i + n) % 251).toUInt8).toArray⟩

/-- A lowercase hex digit's value. -/
def digit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

/-- Lowercase hex → its bytes, else `none`. -/
def unhexL : List Char → Option (List UInt8)
  | [] => some []
  | h :: l :: t => do
    let a ← digit h
    let b ← digit l
    let r ← unhexL t
    pure ((16 * a + b).toUInt8 :: r)
  | [_] => none

def unhex (s : String) : Option ByteArray := (unhexL s.toList).map fun xs => ⟨xs.toArray⟩

/-- A CAVP line `key = value` (CR dropped), else `none`. -/
def field (line : String) : Option (String × String) :=
  match (String.ofList (line.toList.filter (· != '\r'))).splitOn " = " with
  | [k, v] => some (k, v)
  | _ => none

/-- ShortMsg's records in order: `Len` (bits), `Msg`, `MD`. -/
def shortL : List (String × String) → List (Nat × String × String)
  | ("Len", n) :: ("Msg", m) :: ("MD", d) :: rest => (n.toNat!, m, d) :: shortL rest
  | _ :: rest => shortL rest
  | [] => []

/-- SHAVS 6.4's Monte Carlo step: three copies of the seed, then 1,000 hashes, each of the last
three digests joined. -/
def monteStep (seed : ByteArray) : ByteArray :=
  ((List.range 1000).foldl (fun (a, b, c) _ => (b, c, sha512 (a ++ b ++ c))) (seed, seed, seed)).2.2

/-- One `.rsp` file of `tests/sha512/nist`, its bytes = its `SHA256SUMS` line's. -/
def pinned (name : String) : IO String := do
  let dir : System.FilePath := ".." / "tests" / "sha512" / "nist"
  let sums ← IO.FS.readFile (dir / "SHA256SUMS")
  let b ← IO.FS.readBinFile (dir / name)
  unless (sums.splitOn "\n").contains (sha256Hex b ++ "  " ++ name) do
    throw (IO.userError s!"{name}: its bytes differ from SHA256SUMS")
  match String.fromUTF8? b with
  | some t =>
    pure t
  | none =>
    throw (IO.userError s!"{name} is not UTF-8")

/-- coreutils' `sha512sum` over `b` (a file in a fresh directory): its 128 hex digits. -/
def coreutils (b : ByteArray) : IO String := do
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeBinFile (dir / "m") b
    let o ← IO.Process.output { cmd := "sha512sum", args := #[(dir / "m").toString] }
    unless o.exitCode == 0 do
      throw (IO.userError s!"sha512sum exited {o.exitCode}: {o.stderr}")
    pure (String.ofList (o.stdout.toList.take 128))
  finally
    IO.FS.removeDirAll dir

def cases : List (String × (Unit → Bool)) :=
  [("sha512: FIPS 180-4 examples (empty, abc, 896-bit, 10^6 × a)", fun _ =>
      sha512Hex .empty ==
          "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
            "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e" &&
        sha512Hex (Hash.text "abc") ==
          "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
            "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" &&
        sha512Hex (Hash.text msg896) ==
          "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
            "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909" &&
        sha512Hex Hash.million ==
          "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb" ++
            "de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"),
    ("sha512: 64 bytes out; the borrowed input stays unchanged", fun _ =>
      let b := pattern 300
      (sha512 b).size == 64 && b.size == 300 &&
        (List.range 300).all fun i => b.get! i == ((7 * i + 300) % 251).toUInt8)]

def ioCases : List (String × IO Bool) :=
  [("sha512: NIST CAVP short messages (129 vectors, 0–1,024 bits; pinned bytes)", do
      let vs := shortL (((← pinned "SHA512ShortMsg.rsp").splitOn "\n").filterMap field)
      return vs.length == 129 &&
          vs.all fun (n, m, d) =>
            n % 8 == 0 &&
              (match unhex m with
              | some b => sha512Hex (b.extract 0 (n / 8)) == d
              | none => false)),
    ("sha512: NIST CAVP Monte Carlo (100 checkpoints of 1,000 chained hashes; pinned bytes)", do
      let fs := ((← pinned "SHA512Monte.rsp").splitOn "\n").filterMap field
      let mds := (fs.filter (·.1 == "MD")).map (·.2)
      match (fs.find? (·.1 == "Seed")).bind (unhex ·.2) with
      | some seed =>
        let (_, ok) :=
          mds.foldl
            (fun (s, acc) md =>
              let n := monteStep s
              (n, acc && FvdepCore.Hash.hex n == md))
            (seed, true)
        return mds.length == 100 && ok
      | none =>
        return false),
    ("sha512: padding edges + 1 MiB ± 1 = coreutils' sha512sum", do
      [0, 1, 111, 112, 113, 127, 128, 129, 239, 240, 255, 256, 257, 1048575, 1048576, 1048577].allM
          fun n => do
          let b := pattern n
          return sha512Hex b == (← coreutils b))]

end Sha512T
