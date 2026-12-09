/-! Package-profile algebra v1.0.0 (`docs/library.md` Profiles; contract
`docs/contracts/U10-profiles.md` A): a profile's exact relation + deviation witnesses, stated by
fvdep from the registry record, plus the total representation adapters the launch profiles use. -/

namespace Fvdep.Profile.V1_0_0

/-- One deviation: where `guard` holds, the package does `behaviour`. -/
structure Deviation (X Y : Type) where
  guard : X → Bool
  behaviour : X → Y

/-- The first deviation whose guard holds, applied. -/
def pick {X Y : Type} : List (Deviation X Y) → X → Option Y
  | [], _ => none
  | d :: ds, x => if d.guard x then some (d.behaviour x) else pick ds x

/-- The contract with the deviations applied: the first matching guard's behaviour, else the
contract through the adapters; `none` where neither applies (the input adapter fails). -/
def expected {X Y A B : Type} (devs : List (Deviation X Y)) (input : X → Option A) (output : B → Y)
    (contract : A → B) (x : X) : Option Y :=
  match pick devs x with
  | some y => some y
  | none => (input x).map fun a => output (contract a)

/-- The exact relation: over the domain, the model = the contract with the deviations applied. -/
def Exact {X Y A B : Type} (model : X → Y) (domain : X → Bool) (devs : List (Deviation X Y))
    (input : X → Option A) (output : B → Y) (contract : A → B) : Prop :=
  ∀ x, domain x = true → some (model x) = expected devs input output contract x

/-- A deviation's witness `w`: inside the domain, outside every earlier guard, inside its own guard,
and the deviation's behaviour differs from the contract there. -/
def Witness {X Y A B : Type} (domain : X → Bool) (before : List (Deviation X Y)) (d : Deviation X Y)
    (input : X → Option A) (output : B → Y) (contract : A → B) (w : X) : Prop :=
  domain w = true ∧
    pick before w = none ∧
    d.guard w = true ∧ some (d.behaviour w) ≠ (input w).map fun a => output (contract a)

/-- A two-argument function as a function on pairs. -/
def uncurry2 {A1 A2 B : Type} (f : A1 → A2 → B) : A1 × A2 → B := fun p => f p.1 p.2

/-- Each byte as the character with that code point (Latin-1): bytes read as text. -/
def latin1 (b : List UInt8) : List Char := b.map fun x => Char.ofNat x.toNat

/-- Each character's code point modulo 256: injective on ASCII text. -/
def ascii (s : List Char) : List UInt8 := s.map fun c => UInt8.ofNat c.toNat

/-- UTF-16 code units as scalar values: a surrogate pair → its code point, an unpaired surrogate →
U+FFFD (WHATWG Infra: convert a string into a scalar value string). -/
def scalars : List UInt16 → List Char
  | [] => []
  | [u] => [if u.toNat < 55296 || 57343 < u.toNat then Char.ofNat u.toNat else Char.ofNat 65533]
  | u :: v :: more =>
    if u.toNat < 55296 || 57343 < u.toNat then Char.ofNat u.toNat :: scalars (v :: more)
    else
      if u.toNat < 56320 && 56320 ≤ v.toNat && v.toNat ≤ 57343 then
        Char.ofNat (65536 + (u.toNat - 55296) * 1024 + (v.toNat - 56320)) :: scalars more
      else Char.ofNat 65533 :: scalars (v :: more)

/-- Scalar values as UTF-16 code units. -/
def utf16 : List Char → List UInt16
  | [] => []
  | c :: rest =>
    if c.toNat < 65536 then UInt16.ofNat c.toNat :: utf16 rest
    else
      let n := c.toNat - 65536
      UInt16.ofNat (55296 + n / 1024) :: UInt16.ofNat (56320 + n % 1024) :: utf16 rest

end Fvdep.Profile.V1_0_0
