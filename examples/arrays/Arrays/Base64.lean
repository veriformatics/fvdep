/-! Array example: the four base64 operations straight over bytes, for the C library's shapes
(`Fvdep.Abi.V1_0_0`): the input is read in place, the output is pushed onto one array of the final
size, no list is built. Two 64-byte tables hold the alphabets, two 256-byte tables their inverses
(255 = no symbol). -/

namespace Arrays.Base64

def standard : ByteArray :=
  ⟨#[65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    114, 115, 116, 117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 43, 47]⟩

def url : ByteArray :=
  ⟨#[65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    114, 115, 116, 117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 45, 95]⟩

def standardValues : ByteArray :=
  ⟨#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 62, 255, 255, 255, 63, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 255,
    255, 255, 255, 255, 255, 255, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 255, 255, 255, 255, 255, 255, 26, 27, 28, 29, 30, 31, 32, 33,
    34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]⟩

def urlValues : ByteArray :=
  ⟨#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 62, 255, 255, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 255,
    255, 255, 255, 255, 255, 255, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 255, 255, 255, 255, 63, 255, 26, 27, 28, 29, 30, 31, 32, 33,
    34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]⟩

/-- The table's byte at `i`. -/
def entry (table : ByteArray) (i : UInt8) : UInt8 := table.get! i.toNat

/-- The encoding of `b` from byte `i` on, after `out`. -/
def encodeFrom (table b : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 2 < b.size then
    let x := b[i]
    let y := b[i + 1]
    let z := b[i + 2]
    encodeFrom table b (i + 3)
      ((((out.push (entry table (x / 4))).push (entry table (x % 4 * 16 + y / 16))).push
        (entry table (y % 16 * 4 + z / 64))).push (entry table (z % 64)))
  else if h : i + 1 < b.size then
    let x := b[i]
    let y := b[i + 1]
    (((out.push (entry table (x / 4))).push (entry table (x % 4 * 16 + y / 16))).push
      (entry table (y % 16 * 4))).push 61
  else if h : i < b.size then
    let x := b[i]
    (((out.push (entry table (x / 4))).push (entry table (x % 4 * 16))).push 61).push 61
  else out
termination_by b.size - i

def encodeWith (table b : ByteArray) : ByteArray :=
  encodeFrom table b 0 (ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4))

def encode (b : ByteArray) : ByteArray := encodeWith standard b

def encodeUrl (b : ByteArray) : ByteArray := encodeWith url b

/-- The last four symbols' bytes after `out`: `xx==` = one byte, `xxx=` = two (their filling bits
zero), else three. A symbol outside the alphabet has the value 255, so the values joined by `|||`
stay below 64 exactly when every one of them does. -/
def last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=
  let x := entry values c0
  let y := entry values c1
  if c3 = 61 then
    if c2 = 61 then
      if x ||| y < 64 then
        if y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none
      else none
    else
      let z := entry values c2
      if x ||| y ||| z < 64 then
        if z % 4 = 0 then some ((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)) else none
      else none
  else
    let z := entry values c2
    let w := entry values c3
    if x ||| y ||| z ||| w < 64 then
      some (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))
    else none

/-- The bytes of `b`'s symbols from byte `i` on, after `out`. -/
def decodeFrom (values b : ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :=
  if h : i + 4 < b.size then
    let x := entry values b[i]
    let y := entry values b[i + 1]
    let z := entry values b[i + 2]
    let w := entry values b[i + 3]
    if x ||| y ||| z ||| w < 64 then
      decodeFrom values b (i + 4)
        (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))
    else none
  else if h : i + 4 = b.size then last values b[i] b[i + 1] b[i + 2] b[i + 3] out
  else if i = b.size then some out
  else none
termination_by b.size - i

def decodeWith (values b : ByteArray) : Option ByteArray :=
  decodeFrom values b 0 (ByteArray.emptyWithCapacity (b.size / 4 * 3))

def decode (b : ByteArray) : Option ByteArray := decodeWith standardValues b

def decodeUrl (b : ByteArray) : Option ByteArray := decodeWith urlValues b

end Arrays.Base64
