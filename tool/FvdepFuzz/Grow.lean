import FvdepCore.Grow.Delta
import FvdepFuzz.Library

/-! Fuzz target `growth-delta` (contract U13 G3, T6): byte 0 even = raw (any bytes through `read`:
an accepted output printed back as git prints it must give the input, + `first` names a refused
record's path or none when every record is allowed: no panic, no hang); odd = generated (records of
a known kind built from the bytes — each allowed or refused by construction — printed as git prints
them: `read` must return exactly them + `first` the path of the first one built refused). -/

namespace FvdepFuzz

open FvdepCore.Grow.Delta

/-- A record as git prints it under `-z` (`:` m1 SP m2 SP o1 SP o2 SP S NUL path NUL). -/
def deltaBytes (r : Rec) : List UInt8 :=
  [58] ++ r.src ++ [32] ++ r.dst ++ [32] ++ r.srcOid ++ [32] ++ r.dstOid ++ [32, r.status, 0] ++
    r.path ++
    [0]

/-- Text as bytes. -/
def utf (s : String) : List UInt8 := s.toUTF8.data.toList

/-- A plain name of 1–8 letters + digits from the bytes at `i`. -/
def nameOf (b : ByteArray) (i : Nat) : String :=
  let alphabet := "abcxyzABC0189".toList
  String.ofList <|
    (List.range ((at0 b i).toNat % 8 + 1)).map fun k =>
      alphabet.getD ((at0 b (i + 1 + k)).toNat % alphabet.length) 'a'

/-- A path inside the growth file set from the bytes at `i`. -/
def insidePath (b : ByteArray) (i : Nat) : String :=
  let n := nameOf b (i + 1)
  match (at0 b i).toNat % 5 with
  | 0 => "Fvdep/" ++ n ++ ".lean"
  | 1 => "FvdepProofs/" ++ n ++ "/P.lean"
  | 2 => "profiles/npm/" ++ n ++ "/1.0.0/adapter.mjs"
  | 3 => "index.json"
  | _ => "FvdepPreview/" ++ n ++ ".lean"

/-- A path outside it from the bytes at `i`: another directory, a sibling name, a dot-led
component. -/
def outsidePath (b : ByteArray) (i : Nat) : String :=
  let n := nameOf b (i + 1)
  match (at0 b i).toNat % 3 with
  | 0 => "tests/" ++ n ++ ".py"
  | 1 => "FvdepX/" ++ n
  | _ => "Fvdep/." ++ n

def none6 : List UInt8 := utf "000000"

def zeros40 : List UInt8 := List.replicate 40 48

/-- A record of kind `k` (0–2 allowed, 3–10 refused) from the bytes at `i`. -/
def deltaOf (b : ByteArray) (i : Nat) : Rec × Bool :=
  let o1 := oidOf b (i + 2)
  let o2 := oidOf b (i + 22)
  let pin := utf (insidePath b (i + 42))
  let pout := utf (outsidePath b (i + 42))
  let f := utf "100644"
  let x := utf "100755"
  match (at0 b i).toNat % 11 with
  | 0 => (⟨none6, f, zeros40, o2, 65, pin⟩, true)
  | 1 => (⟨f, f, o1, o2, 77, pin⟩, true)
  | 2 => (⟨x, x, o1, o2, 77, pin⟩, true)
  | 3 => (⟨f, none6, o1, zeros40, 68, pin⟩, false)
  | 4 => (⟨none6, utf "120000", zeros40, o2, 65, pin⟩, false)
  | 5 => (⟨none6, utf "160000", zeros40, o2, 65, pin⟩, false)
  | 6 => (⟨none6, x, zeros40, o2, 65, pin⟩, false)
  | 7 => (⟨f, x, o1, o1, 77, pin⟩, false)
  | 8 => (⟨f, utf "120000", o1, o2, 84, pin⟩, false)
  | 9 => (⟨none6, f, zeros40, o2, 65, pout⟩, false)
  | _ => (⟨utf "120000", utf "120000", o1, o2, 77, pin⟩, false)

@[export fvdep_fuzz_growth_delta]
def growthDeltaTarget (b : ByteArray) : UInt8 :=
  if at0 b 0 % 2 == 0 then
    let input := b.extract 1 b.size
    match FvdepCore.Grow.Delta.read input with
    | some rs =>
      if rs.flatMap deltaBytes != input.data.toList then
        panic! "growth-delta: an accepted output printed back changed"
      else
        match first rs with
        | some p =>
          if rs.any fun r => r.path == p && !allowed r then 0
          else panic! "growth-delta: the named path is no refused record's"
        | none => if rs.all allowed then 0 else panic! "growth-delta: a refused record passed"
    | none => 0
  else
    let made := (List.range ((b.size - 1) / 64 + 1)).map fun k => deltaOf b (1 + 64 * k)
    let rs := made.map (·.1)
    let bytes := (rs.flatMap deltaBytes).toByteArray
    match FvdepCore.Grow.Delta.read bytes with
    | some rs' =>
      if rs' != rs then panic! "growth-delta: a generated output read back changed"
      else
        if first rs != (made.find? fun m => !m.2).map (·.1.path) then
          panic! "growth-delta: the first refused record differs from the generated one"
        else 0
    | none => panic! "growth-delta: a generated output was refused"

end FvdepFuzz
