window.STEPS = {
 "operations": [
  {
   "id": "base64.encode",
   "module": "Base64/Encode",
   "dependency": "base64",
   "title": "Encode bytes as base64 text",
   "standard": "RFC 4648, section 4",
   "type": "List UInt8 → List Char",
   "example": {
    "input": "Man",
    "bytes": [
     77,
     97,
     110
    ],
    "result": "TWFu"
   },
   "statement": {
    "short": "Every six bits of the input become one symbol of the text.",
    "correct": "CorrectEncoder",
    "relation": "IsBase64",
    "says": "An encoder is correct when, for every list of bytes, its result is the base64 text of those bytes.",
    "clauses": [
     {
      "plain": "Write each byte as eight bits, highest bit first, in the order of the input. Add zeros at the end when the last group needs them. Read this row in groups of six bits.",
      "lean": "groups.flatMap groupBits = bytes.flatMap byteBits ++ List.replicate zeros false"
     },
     {
      "plain": "Add only as many zeros as the last group needs: fewer than six.",
      "lean": "zeros < 6"
     },
     {
      "plain": "Each group is a number from 0 to 63. Write the symbol at that place in the alphabet: A to Z, a to z, 0 to 9, + and /. The = signs come after the symbols.",
      "lean": "text = groups.map (fun g => symbol g.val) ++ List.replicate pads '='"
     },
     {
      "plain": "Add only as many = signs as make the length a multiple of four: fewer than four.",
      "lean": "pads < 4 ∧ 4 ∣ text.length"
     }
    ],
    "helpers": [
     {
      "name": "alphabet",
      "lean": "/-- The 64 symbols, in order: symbol number 0 is `A`, symbol number 63 is `/`. -/\ndef alphabet : List Char :=\n  \"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList"
     },
     {
      "name": "symbol",
      "lean": "def symbol (n : Nat) : Char := alphabet.getD n '='"
     },
     {
      "name": "bits",
      "lean": "/-- `n` written with `width` binary digits, highest digit first. -/\ndef bits (width n : Nat) : List Bool := (List.range width).reverse.map n.testBit"
     },
     {
      "name": "byteBits",
      "lean": "def byteBits (b : UInt8) : List Bool := bits 8 b.toNat"
     },
     {
      "name": "groupBits",
      "lean": "def groupBits (g : Fin 64) : List Bool := bits 6 g.val"
     }
    ],
    "only": {
     "theorem": "Steps.Proof.Encode.S1.only",
     "plain": "For every input there is exactly one correct result. A program is correct exactly when it always gives the result of step 1.",
     "status": "proven",
     "statement": "∀ (f : List UInt8 → List Char), Steps.Base64.CorrectEncoder f ↔ f = Steps.Base64.Encode.S1.encode"
    },
    "bytes": {
     "correct": "CorrectByteEncoder",
     "says": "Steps on byte arrays follow the same statement. The bytes of the result must be a text, in UTF-8, that is the base64 text of the input.",
     "lean": "def CorrectByteEncoder (encode : ByteArray → ByteArray) : Prop :=\n  ∀ input, ∃ text : String, encode input = text.toUTF8 ∧ IsBase64 text.toList input.data.toList"
    },
    "lean": "/-- `text` is the base64 text of `bytes`. -/\ndef IsBase64 (text : List Char) (bytes : List UInt8) : Prop :=\n  ∃ (groups : List (Fin 64)) (zeros pads : Nat),\n    groups.flatMap groupBits = bytes.flatMap byteBits ++ List.replicate zeros false ∧\n    zeros < 6 ∧\n    text = groups.map (fun g => symbol g.val) ++ List.replicate pads '=' ∧\n    pads < 4 ∧ 4 ∣ text.length",
    "correctLean": "/-- A correct encoder: its result is the base64 text of its input. -/\ndef CorrectEncoder (encode : List UInt8 → List Char) : Prop :=\n  ∀ bytes, IsBase64 (encode bytes) bytes",
    "library": {
     "id": "base64.encode@1.0.0",
     "plain": "Step 1 gives the same result as the library's base64.encode@1.0.0 for every input.",
     "status": "proven",
     "theorem": "Steps.Proof.Library.encode",
     "statement": "Steps.Base64.Encode.S1.encode = Fvdep.Base64.Encode.V1_0_0.encode"
    }
   },
   "steps": [
    {
     "title": "Follow the statement",
     "idea": "Write all bits in one list, cut the list into groups of six, fill the last group with zeros, and look up a symbol for each group. Then add the = signs.",
     "why": "This is the statement as a program. It is not made for speed.",
     "learn": "Lists of bits",
     "number": 1,
     "code": "/-- The number that a list of binary digits writes. -/\ndef number (digits : List Bool) : Nat := digits.foldl (fun n digit => 2 * n + digit.toNat) 0\n\n/-- Groups of six digits, the last one filled with zeros. -/\ndef sixes : List Bool → List (List Bool)\n  | a :: b :: c :: d :: e :: f :: rest => [a, b, c, d, e, f] :: sixes rest\n  | [] => []\n  | short => [short ++ List.replicate (6 - short.length) false]\n\ndef encode (bytes : List UInt8) : List Char :=\n  let text := (sixes (bytes.flatMap byteBits)).map fun group => symbol (number group)\n  text ++ List.replicate (3 * text.length % 4) '='",
     "lines": 8,
     "tokens": 126,
     "definitions": [
      "number",
      "sixes",
      "encode"
     ],
     "data": "lists",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Encode.S1.correct",
      "statement": "Steps.Base64.CorrectEncoder Steps.Base64.Encode.S1.encode",
      "lines": 23
     },
     "change": null,
     "speed": {
      "1000": {
       "megabytesPerSecond": 3.15,
       "milliseconds": 0.318,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 2.65,
       "milliseconds": 377.107,
       "memoryMiB": 509.2
      }
     },
     "timesFirst": 1.0,
     "timesPrevious": null
    },
    {
     "title": "Three bytes at a time",
     "idea": "Three bytes are 24 bits, which are four symbols. Join the three bytes into one number and take the four groups out of it by division.",
     "why": "The program no longer makes a list with one entry for each bit.",
     "learn": "Arithmetic in place of bits, and a separate case for the last one or two bytes",
     "number": 2,
     "code": "def encode : List UInt8 → List Char\n  | a :: b :: c :: rest =>\n    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat\n    symbol (n / 262144) :: symbol (n / 4096 % 64) :: symbol (n / 64 % 64) :: symbol (n % 64) ::\n      encode rest\n  | [a, b] =>\n    let n := a.toNat * 65536 + b.toNat * 256\n    [symbol (n / 262144), symbol (n / 4096 % 64), symbol (n / 64 % 64), '=']\n  | [a] =>\n    let n := a.toNat * 65536\n    [symbol (n / 262144), symbol (n / 4096 % 64), '=', '=']\n  | [] => []",
     "lines": 12,
     "tokens": 139,
     "definitions": [
      "encode"
     ],
     "data": "lists",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Encode.S2.correct",
      "statement": "Steps.Base64.CorrectEncoder Steps.Base64.Encode.S2.encode",
      "lines": 4
     },
     "change": [
      {
       "kind": "removed",
       "text": "/-- The number that a list of binary digits writes. -/"
      },
      {
       "kind": "removed",
       "text": "def number (digits : List Bool) : Nat := digits.foldl (fun n digit => 2 * n + digit.toNat) 0"
      },
      {
       "kind": "removed",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "/-- Groups of six digits, the last one filled with zeros. -/"
      },
      {
       "kind": "removed",
       "text": "def sixes : List Bool → List (List Bool)"
      },
      {
       "kind": "removed",
       "text": "  | a :: b :: c :: d :: e :: f :: rest => [a, b, c, d, e, f] :: sixes rest"
      },
      {
       "kind": "added",
       "text": "def encode : List UInt8 → List Char"
      },
      {
       "kind": "added",
       "text": "  | a :: b :: c :: rest =>"
      },
      {
       "kind": "added",
       "text": "    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat"
      },
      {
       "kind": "added",
       "text": "    symbol (n / 262144) :: symbol (n / 4096 % 64) :: symbol (n / 64 % 64) :: symbol (n % 64) ::"
      },
      {
       "kind": "added",
       "text": "      encode rest"
      },
      {
       "kind": "added",
       "text": "  | [a, b] =>"
      },
      {
       "kind": "added",
       "text": "    let n := a.toNat * 65536 + b.toNat * 256"
      },
      {
       "kind": "added",
       "text": "    [symbol (n / 262144), symbol (n / 4096 % 64), symbol (n / 64 % 64), '=']"
      },
      {
       "kind": "added",
       "text": "  | [a] =>"
      },
      {
       "kind": "added",
       "text": "    let n := a.toNat * 65536"
      },
      {
       "kind": "added",
       "text": "    [symbol (n / 262144), symbol (n / 4096 % 64), '=', '=']"
      },
      {
       "kind": "same",
       "text": "  | [] => []"
      },
      {
       "kind": "removed",
       "text": "  | short => [short ++ List.replicate (6 - short.length) false]"
      },
      {
       "kind": "removed",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def encode (bytes : List UInt8) : List Char :="
      },
      {
       "kind": "removed",
       "text": "  let text := (sixes (bytes.flatMap byteBits)).map fun group => symbol (number group)"
      },
      {
       "kind": "removed",
       "text": "  text ++ List.replicate (3 * text.length % 4) '='"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 11.26,
       "milliseconds": 0.089,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 10.29,
       "milliseconds": 97.201,
       "memoryMiB": 102.9
      }
     },
     "timesFirst": 3.9,
     "timesPrevious": 3.9
    },
    {
     "title": "A table of symbols",
     "idea": "Put the 64 symbols into an array, so that symbol number n is at position n.",
     "why": "Before this step, the program walked along the alphabet for each symbol, past up to 63 others.",
     "learn": "A lookup table",
     "number": 3,
     "code": "/-- The 64 symbols in an array: symbol number `n` is at position `n`. -/\ndef symbols : Array Char := alphabet.toArray\n\ndef symbolAt (n : Nat) : Char := symbols.getD n '='\n\ndef encode : List UInt8 → List Char\n  | a :: b :: c :: rest =>\n    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat\n    symbolAt (n / 262144) :: symbolAt (n / 4096 % 64) :: symbolAt (n / 64 % 64) ::\n      symbolAt (n % 64) :: encode rest\n  | [a, b] =>\n    let n := a.toNat * 65536 + b.toNat * 256\n    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), symbolAt (n / 64 % 64), '=']\n  | [a] =>\n    let n := a.toNat * 65536\n    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), '=', '=']\n  | [] => []",
     "lines": 14,
     "tokens": 160,
     "definitions": [
      "symbols",
      "symbolAt",
      "encode"
     ],
     "data": "lists",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Encode.S3.correct",
      "statement": "Steps.Base64.CorrectEncoder Steps.Base64.Encode.S3.encode",
      "lines": 9
     },
     "change": [
      {
       "kind": "added",
       "text": "/-- The 64 symbols in an array: symbol number `n` is at position `n`. -/"
      },
      {
       "kind": "added",
       "text": "def symbols : Array Char := alphabet.toArray"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "added",
       "text": "def symbolAt (n : Nat) : Char := symbols.getD n '='"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "same",
       "text": "def encode : List UInt8 → List Char"
      },
      {
       "kind": "same",
       "text": "  | a :: b :: c :: rest =>"
      },
      {
       "kind": "same",
       "text": "    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat"
      },
      {
       "kind": "removed",
       "text": "    symbol (n / 262144) :: symbol (n / 4096 % 64) :: symbol (n / 64 % 64) :: symbol (n % 64) ::"
      },
      {
       "kind": "removed",
       "text": "      encode rest"
      },
      {
       "kind": "added",
       "text": "    symbolAt (n / 262144) :: symbolAt (n / 4096 % 64) :: symbolAt (n / 64 % 64) ::"
      },
      {
       "kind": "added",
       "text": "      symbolAt (n % 64) :: encode rest"
      },
      {
       "kind": "same",
       "text": "  | [a, b] =>"
      },
      {
       "kind": "same",
       "text": "    let n := a.toNat * 65536 + b.toNat * 256"
      },
      {
       "kind": "removed",
       "text": "    [symbol (n / 262144), symbol (n / 4096 % 64), symbol (n / 64 % 64), '=']"
      },
      {
       "kind": "added",
       "text": "    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), symbolAt (n / 64 % 64), '=']"
      },
      {
       "kind": "same",
       "text": "  | [a] =>"
      },
      {
       "kind": "same",
       "text": "    let n := a.toNat * 65536"
      },
      {
       "kind": "removed",
       "text": "    [symbol (n / 262144), symbol (n / 4096 % 64), '=', '=']"
      },
      {
       "kind": "added",
       "text": "    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), '=', '=']"
      },
      {
       "kind": "same",
       "text": "  | [] => []"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 53.34,
       "milliseconds": 0.019,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 37.32,
       "milliseconds": 26.794,
       "memoryMiB": 113.2
      }
     },
     "timesFirst": 14.1,
     "timesPrevious": 3.6
    },
    {
     "title": "Byte arrays in place of lists",
     "idea": "Read the input from an array and add the result to the end of another array. The table of symbols becomes an array of bytes too.",
     "why": "In Lean, a list uses a separate memory cell for each element. An array of bytes keeps them side by side.",
     "learn": "A position that moves through the input, and a proof that it ends",
     "number": 4,
     "code": "/-- The 64 symbols, one byte each, side by side in memory. -/\ndef letters : ByteArray := ⟨(alphabet.map fun c => c.toNat.toUInt8).toArray⟩\n\ndef letter (n : Nat) : UInt8 := letters.get! n\n\n/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/\ndef encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    encodeFrom input (i + 3)\n      ((((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push\n        (letter (n / 64 % 64))).push (letter (n % 64)))\n  else if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push\n      (letter (n / 64 % 64))).push 61\n  else if h : i < input.size then\n    let n := input[i].toNat * 65536\n    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push 61).push 61\n  else out\ntermination_by input.size - i\n\ndef encode (input : ByteArray) : ByteArray := encodeFrom input 0 ByteArray.empty",
     "lines": 18,
     "tokens": 250,
     "definitions": [
      "letters",
      "letter",
      "encodeFrom",
      "encode"
     ],
     "data": "byte arrays",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Encode.S4.correct",
      "statement": "Steps.Base64.CorrectByteEncoder Steps.Base64.Encode.S4.encode",
      "lines": 68
     },
     "change": [
      {
       "kind": "removed",
       "text": "/-- The 64 symbols in an array: symbol number `n` is at position `n`. -/"
      },
      {
       "kind": "removed",
       "text": "def symbols : Array Char := alphabet.toArray"
      },
      {
       "kind": "added",
       "text": "/-- The 64 symbols, one byte each, side by side in memory. -/"
      },
      {
       "kind": "added",
       "text": "def letters : ByteArray := ⟨(alphabet.map fun c => c.toNat.toUInt8).toArray⟩"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def symbolAt (n : Nat) : Char := symbols.getD n '='"
      },
      {
       "kind": "added",
       "text": "def letter (n : Nat) : UInt8 := letters.get! n"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def encode : List UInt8 → List Char"
      },
      {
       "kind": "removed",
       "text": "  | a :: b :: c :: rest =>"
      },
      {
       "kind": "removed",
       "text": "    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat"
      },
      {
       "kind": "removed",
       "text": "    symbolAt (n / 262144) :: symbolAt (n / 4096 % 64) :: symbolAt (n / 64 % 64) ::"
      },
      {
       "kind": "removed",
       "text": "      symbolAt (n % 64) :: encode rest"
      },
      {
       "kind": "removed",
       "text": "  | [a, b] =>"
      },
      {
       "kind": "removed",
       "text": "    let n := a.toNat * 65536 + b.toNat * 256"
      },
      {
       "kind": "removed",
       "text": "    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), symbolAt (n / 64 % 64), '=']"
      },
      {
       "kind": "removed",
       "text": "  | [a] =>"
      },
      {
       "kind": "removed",
       "text": "    let n := a.toNat * 65536"
      },
      {
       "kind": "removed",
       "text": "    [symbolAt (n / 262144), symbolAt (n / 4096 % 64), '=', '=']"
      },
      {
       "kind": "removed",
       "text": "  | [] => []"
      },
      {
       "kind": "added",
       "text": "/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/"
      },
      {
       "kind": "added",
       "text": "def encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :="
      },
      {
       "kind": "added",
       "text": "  if h : i + 2 < input.size then"
      },
      {
       "kind": "added",
       "text": "    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat"
      },
      {
       "kind": "added",
       "text": "    encodeFrom input (i + 3)"
      },
      {
       "kind": "added",
       "text": "      ((((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push"
      },
      {
       "kind": "added",
       "text": "        (letter (n / 64 % 64))).push (letter (n % 64)))"
      },
      {
       "kind": "added",
       "text": "  else if h : i + 1 < input.size then"
      },
      {
       "kind": "added",
       "text": "    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256"
      },
      {
       "kind": "added",
       "text": "    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push"
      },
      {
       "kind": "added",
       "text": "      (letter (n / 64 % 64))).push 61"
      },
      {
       "kind": "added",
       "text": "  else if h : i < input.size then"
      },
      {
       "kind": "added",
       "text": "    let n := input[i].toNat * 65536"
      },
      {
       "kind": "added",
       "text": "    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push 61).push 61"
      },
      {
       "kind": "added",
       "text": "  else out"
      },
      {
       "kind": "added",
       "text": "termination_by input.size - i"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "added",
       "text": "def encode (input : ByteArray) : ByteArray := encodeFrom input 0 ByteArray.empty"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 299.94,
       "milliseconds": 0.003,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 313.05,
       "milliseconds": 3.194,
       "memoryMiB": 21.8
      },
      "30000000": {
       "megabytesPerSecond": 288.12,
       "milliseconds": 104.124,
       "memoryMiB": 259.5
      }
     },
     "timesFirst": 118.1,
     "timesPrevious": 8.4
    },
    {
     "title": "Arithmetic on single bytes",
     "idea": "Compute each group from the one or two bytes that hold its bits. Reserve the memory for the whole result at the start.",
     "why": "A number of one byte needs no check for a large value. The reserved memory holds the whole result, so the array does not move while it grows.",
     "learn": "Which bits of which byte each group takes",
     "number": 5,
     "code": "/-- The 64 symbols, one byte each, side by side in memory. -/\ndef letters : ByteArray := ⟨(alphabet.map fun c => c.toNat.toUInt8).toArray⟩\n\ndef letter (n : UInt8) : UInt8 := letters.get! n.toNat\n\n/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/\ndef encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 2 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let c := input[i + 2]\n    encodeFrom input (i + 3)\n      ((((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push\n        (letter (b % 16 * 4 + c / 64))).push (letter (c % 64)))\n  else if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    (((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push\n      (letter (b % 16 * 4))).push 61\n  else if h : i < input.size then\n    let a := input[i]\n    (((out.push (letter (a / 4))).push (letter (a % 4 * 16))).push 61).push 61\n  else out\ntermination_by input.size - i\n\ndef encode (input : ByteArray) : ByteArray :=\n  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))",
     "lines": 22,
     "tokens": 263,
     "definitions": [
      "letters",
      "letter",
      "encodeFrom",
      "encode"
     ],
     "data": "byte arrays",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Encode.S5.correct",
      "statement": "Steps.Base64.CorrectByteEncoder Steps.Base64.Encode.S5.encode",
      "lines": 70
     },
     "change": [
      {
       "kind": "same",
       "text": "/-- The 64 symbols, one byte each, side by side in memory. -/"
      },
      {
       "kind": "same",
       "text": "def letters : ByteArray := ⟨(alphabet.map fun c => c.toNat.toUInt8).toArray⟩"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def letter (n : Nat) : UInt8 := letters.get! n"
      },
      {
       "kind": "added",
       "text": "def letter (n : UInt8) : UInt8 := letters.get! n.toNat"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/"
      },
      {
       "kind": "same",
       "text": "def encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :="
      },
      {
       "kind": "same",
       "text": "  if h : i + 2 < input.size then"
      },
      {
       "kind": "removed",
       "text": "    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat"
      },
      {
       "kind": "added",
       "text": "    let a := input[i]"
      },
      {
       "kind": "added",
       "text": "    let b := input[i + 1]"
      },
      {
       "kind": "added",
       "text": "    let c := input[i + 2]"
      },
      {
       "kind": "same",
       "text": "    encodeFrom input (i + 3)"
      },
      {
       "kind": "removed",
       "text": "      ((((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push"
      },
      {
       "kind": "removed",
       "text": "        (letter (n / 64 % 64))).push (letter (n % 64)))"
      },
      {
       "kind": "added",
       "text": "      ((((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push"
      },
      {
       "kind": "added",
       "text": "        (letter (b % 16 * 4 + c / 64))).push (letter (c % 64)))"
      },
      {
       "kind": "same",
       "text": "  else if h : i + 1 < input.size then"
      },
      {
       "kind": "removed",
       "text": "    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256"
      },
      {
       "kind": "removed",
       "text": "    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push"
      },
      {
       "kind": "removed",
       "text": "      (letter (n / 64 % 64))).push 61"
      },
      {
       "kind": "added",
       "text": "    let a := input[i]"
      },
      {
       "kind": "added",
       "text": "    let b := input[i + 1]"
      },
      {
       "kind": "added",
       "text": "    (((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push"
      },
      {
       "kind": "added",
       "text": "      (letter (b % 16 * 4))).push 61"
      },
      {
       "kind": "same",
       "text": "  else if h : i < input.size then"
      },
      {
       "kind": "removed",
       "text": "    let n := input[i].toNat * 65536"
      },
      {
       "kind": "removed",
       "text": "    (((out.push (letter (n / 262144))).push (letter (n / 4096 % 64))).push 61).push 61"
      },
      {
       "kind": "added",
       "text": "    let a := input[i]"
      },
      {
       "kind": "added",
       "text": "    (((out.push (letter (a / 4))).push (letter (a % 4 * 16))).push 61).push 61"
      },
      {
       "kind": "same",
       "text": "  else out"
      },
      {
       "kind": "same",
       "text": "termination_by input.size - i"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def encode (input : ByteArray) : ByteArray := encodeFrom input 0 ByteArray.empty"
      },
      {
       "kind": "added",
       "text": "def encode (input : ByteArray) : ByteArray :="
      },
      {
       "kind": "added",
       "text": "  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 337.27,
       "milliseconds": 0.003,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 334.38,
       "milliseconds": 2.991,
       "memoryMiB": 14.3
      },
      "30000000": {
       "megabytesPerSecond": 297.69,
       "milliseconds": 100.776,
       "memoryMiB": 119.7
      }
     },
     "timesFirst": 126.2,
     "timesPrevious": 1.1
    },
    {
     "title": "No range check on the table",
     "idea": "Repeat the alphabet four times to get a table of 256 symbols. Every byte is then a position in the table.",
     "why": "The program reads the table without a check that the position is inside it. The proof shows that it always is.",
     "learn": "Numbers that wrap at 256, and a proof inside the program",
     "number": 6,
     "code": "/-- The 64 symbols four times over: 256 bytes, so every byte is a position in this table. -/\ndef letters : ByteArray :=\n  ⟨((alphabet ++ alphabet ++ alphabet ++ alphabet).map fun c => c.toNat.toUInt8).toArray⟩\n\ntheorem letters_size : letters.size = 256 := by\n  simp [letters, ByteArray.size, show alphabet.length = 64 by decide]\n\n/-- The symbol of the last six bits of `n`. The read needs no range check. -/\ndef letter (n : UInt8) : UInt8 :=\n  letters.uget n.toUSize (by simpa [letters_size] using n.toNat_lt)\n\n/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/\ndef encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 2 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let c := input[i + 2]\n    encodeFrom input (i + 3)\n      ((((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push\n        (letter (b * 4 + c / 64))).push (letter c))\n  else if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    (((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push (letter (b * 4))).push 61\n  else if h : i < input.size then\n    let a := input[i]\n    (((out.push (letter (a / 4))).push (letter (a * 16))).push 61).push 61\n  else out\ntermination_by input.size - i\n\ndef encode (input : ByteArray) : ByteArray :=\n  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))",
     "lines": 25,
     "tokens": 288,
     "definitions": [
      "letters",
      "letters_size",
      "letter",
      "encodeFrom",
      "encode"
     ],
     "data": "byte arrays",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Encode.S6.correct",
      "statement": "Steps.Base64.CorrectByteEncoder Steps.Base64.Encode.S6.encode",
      "lines": 68
     },
     "change": [
      {
       "kind": "removed",
       "text": "/-- The 64 symbols, one byte each, side by side in memory. -/"
      },
      {
       "kind": "removed",
       "text": "def letters : ByteArray := ⟨(alphabet.map fun c => c.toNat.toUInt8).toArray⟩"
      },
      {
       "kind": "added",
       "text": "/-- The 64 symbols four times over: 256 bytes, so every byte is a position in this table. -/"
      },
      {
       "kind": "added",
       "text": "def letters : ByteArray :="
      },
      {
       "kind": "added",
       "text": "  ⟨((alphabet ++ alphabet ++ alphabet ++ alphabet).map fun c => c.toNat.toUInt8).toArray⟩"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def letter (n : UInt8) : UInt8 := letters.get! n.toNat"
      },
      {
       "kind": "added",
       "text": "theorem letters_size : letters.size = 256 := by"
      },
      {
       "kind": "added",
       "text": "  simp [letters, ByteArray.size, show alphabet.length = 64 by decide]"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "added",
       "text": "/-- The symbol of the last six bits of `n`. The read needs no range check. -/"
      },
      {
       "kind": "added",
       "text": "def letter (n : UInt8) : UInt8 :="
      },
      {
       "kind": "added",
       "text": "  letters.uget n.toUSize (by simpa [letters_size] using n.toNat_lt)"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/"
      },
      {
       "kind": "same",
       "text": "def encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :="
      },
      {
       "kind": "same",
       "text": "  if h : i + 2 < input.size then"
      },
      {
       "kind": "same",
       "text": "    let a := input[i]"
      },
      {
       "kind": "same",
       "text": "    let b := input[i + 1]"
      },
      {
       "kind": "same",
       "text": "    let c := input[i + 2]"
      },
      {
       "kind": "same",
       "text": "    encodeFrom input (i + 3)"
      },
      {
       "kind": "removed",
       "text": "      ((((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push"
      },
      {
       "kind": "removed",
       "text": "        (letter (b % 16 * 4 + c / 64))).push (letter (c % 64)))"
      },
      {
       "kind": "added",
       "text": "      ((((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push"
      },
      {
       "kind": "added",
       "text": "        (letter (b * 4 + c / 64))).push (letter c))"
      },
      {
       "kind": "same",
       "text": "  else if h : i + 1 < input.size then"
      },
      {
       "kind": "same",
       "text": "    let a := input[i]"
      },
      {
       "kind": "same",
       "text": "    let b := input[i + 1]"
      },
      {
       "kind": "removed",
       "text": "    (((out.push (letter (a / 4))).push (letter (a % 4 * 16 + b / 16))).push"
      },
      {
       "kind": "removed",
       "text": "      (letter (b % 16 * 4))).push 61"
      },
      {
       "kind": "added",
       "text": "    (((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push (letter (b * 4))).push 61"
      },
      {
       "kind": "same",
       "text": "  else if h : i < input.size then"
      },
      {
       "kind": "same",
       "text": "    let a := input[i]"
      },
      {
       "kind": "removed",
       "text": "    (((out.push (letter (a / 4))).push (letter (a % 4 * 16))).push 61).push 61"
      },
      {
       "kind": "added",
       "text": "    (((out.push (letter (a / 4))).push (letter (a * 16))).push 61).push 61"
      },
      {
       "kind": "same",
       "text": "  else out"
      },
      {
       "kind": "same",
       "text": "termination_by input.size - i"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "def encode (input : ByteArray) : ByteArray :="
      },
      {
       "kind": "same",
       "text": "  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 362.19,
       "milliseconds": 0.003,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 359.06,
       "milliseconds": 2.785,
       "memoryMiB": 14.3
      },
      "30000000": {
       "megabytesPerSecond": 324.05,
       "milliseconds": 92.579,
       "memoryMiB": 119.5
      }
     },
     "timesFirst": 135.5,
     "timesPrevious": 1.1
    },
    {
     "title": "Pieces in parallel",
     "idea": "Cut the input into pieces of at most 196,608 bytes, encode each piece in its own task, and join the results.",
     "why": "The tasks can run on several processor cores at the same time. To start a task costs time, so this step is slower on a small input.",
     "learn": "Tasks that run at the same time, and why the pieces join without a seam",
     "number": 7,
     "code": "/-- The 64 symbols four times over: 256 bytes, so every byte is a position in this table. -/\ndef letters : ByteArray :=\n  ⟨((alphabet ++ alphabet ++ alphabet ++ alphabet).map fun c => c.toNat.toUInt8).toArray⟩\n\ntheorem letters_size : letters.size = 256 := by\n  simp [letters, ByteArray.size, show alphabet.length = 64 by decide]\n\n/-- The symbol of the last six bits of `n`. The read needs no range check. -/\ndef letter (n : UInt8) : UInt8 :=\n  letters.uget n.toUSize (by simpa [letters_size] using n.toNat_lt)\n\n/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/\ndef encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 2 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let c := input[i + 2]\n    encodeFrom input (i + 3)\n      ((((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push\n        (letter (b * 4 + c / 64))).push (letter c))\n  else if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    (((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push (letter (b * 4))).push 61\n  else if h : i < input.size then\n    let a := input[i]\n    (((out.push (letter (a / 4))).push (letter (a * 16))).push 61).push 61\n  else out\ntermination_by input.size - i\n\ndef encodePiece (input : ByteArray) : ByteArray :=\n  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n\n/-- The size of a piece in groups of three bytes. -/\ndef groups : Nat := 65536\n\n/-- One task for each piece. Every piece but the last holds whole groups of three bytes, so the\ntexts of the pieces join without a seam. -/\ndef pieces (input : ByteArray) (start : Nat) : List (Task ByteArray) :=\n  if start < input.size then\n    Task.spawn (fun _ => encodePiece (input.extract start (start + 3 * groups))) ::\n      pieces input (start + 3 * groups)\n  else []\ntermination_by input.size - start\ndecreasing_by simp only [groups]; omega\n\ndef encode (input : ByteArray) : ByteArray :=\n  (pieces input 0).foldl (fun out piece => out ++ piece.get)\n    (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))",
     "lines": 36,
     "tokens": 394,
     "definitions": [
      "letters",
      "letters_size",
      "letter",
      "encodeFrom",
      "encodePiece",
      "groups",
      "pieces",
      "encode"
     ],
     "data": "byte arrays",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Encode.S7.correct",
      "statement": "Steps.Base64.CorrectByteEncoder Steps.Base64.Encode.S7.encode",
      "lines": 104
     },
     "change": [
      {
       "kind": "same",
       "text": "/-- The 64 symbols four times over: 256 bytes, so every byte is a position in this table. -/"
      },
      {
       "kind": "same",
       "text": "def letters : ByteArray :="
      },
      {
       "kind": "same",
       "text": "  ⟨((alphabet ++ alphabet ++ alphabet ++ alphabet).map fun c => c.toNat.toUInt8).toArray⟩"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "theorem letters_size : letters.size = 256 := by"
      },
      {
       "kind": "same",
       "text": "  simp [letters, ByteArray.size, show alphabet.length = 64 by decide]"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- The symbol of the last six bits of `n`. The read needs no range check. -/"
      },
      {
       "kind": "same",
       "text": "def letter (n : UInt8) : UInt8 :="
      },
      {
       "kind": "same",
       "text": "  letters.uget n.toUSize (by simpa [letters_size] using n.toNat_lt)"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/"
      },
      {
       "kind": "same",
       "text": "def encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :="
      },
      {
       "kind": "same",
       "text": "  if h : i + 2 < input.size then"
      },
      {
       "kind": "same",
       "text": "    let a := input[i]"
      },
      {
       "kind": "same",
       "text": "    let b := input[i + 1]"
      },
      {
       "kind": "same",
       "text": "    let c := input[i + 2]"
      },
      {
       "kind": "same",
       "text": "    encodeFrom input (i + 3)"
      },
      {
       "kind": "same",
       "text": "      ((((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push"
      },
      {
       "kind": "same",
       "text": "        (letter (b * 4 + c / 64))).push (letter c))"
      },
      {
       "kind": "same",
       "text": "  else if h : i + 1 < input.size then"
      },
      {
       "kind": "same",
       "text": "    let a := input[i]"
      },
      {
       "kind": "same",
       "text": "    let b := input[i + 1]"
      },
      {
       "kind": "same",
       "text": "    (((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push (letter (b * 4))).push 61"
      },
      {
       "kind": "same",
       "text": "  else if h : i < input.size then"
      },
      {
       "kind": "same",
       "text": "    let a := input[i]"
      },
      {
       "kind": "same",
       "text": "    (((out.push (letter (a / 4))).push (letter (a * 16))).push 61).push 61"
      },
      {
       "kind": "same",
       "text": "  else out"
      },
      {
       "kind": "same",
       "text": "termination_by input.size - i"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "added",
       "text": "def encodePiece (input : ByteArray) : ByteArray :="
      },
      {
       "kind": "added",
       "text": "  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "added",
       "text": "/-- The size of a piece in groups of three bytes. -/"
      },
      {
       "kind": "added",
       "text": "def groups : Nat := 65536"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "added",
       "text": "/-- One task for each piece. Every piece but the last holds whole groups of three bytes, so the"
      },
      {
       "kind": "added",
       "text": "texts of the pieces join without a seam. -/"
      },
      {
       "kind": "added",
       "text": "def pieces (input : ByteArray) (start : Nat) : List (Task ByteArray) :="
      },
      {
       "kind": "added",
       "text": "  if start < input.size then"
      },
      {
       "kind": "added",
       "text": "    Task.spawn (fun _ => encodePiece (input.extract start (start + 3 * groups))) ::"
      },
      {
       "kind": "added",
       "text": "      pieces input (start + 3 * groups)"
      },
      {
       "kind": "added",
       "text": "  else []"
      },
      {
       "kind": "added",
       "text": "termination_by input.size - start"
      },
      {
       "kind": "added",
       "text": "decreasing_by simp only [groups]; omega"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "same",
       "text": "def encode (input : ByteArray) : ByteArray :="
      },
      {
       "kind": "removed",
       "text": "  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))"
      },
      {
       "kind": "added",
       "text": "  (pieces input 0).foldl (fun out piece => out ++ piece.get)"
      },
      {
       "kind": "added",
       "text": "    (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 146.84,
       "milliseconds": 0.007,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 845.99,
       "milliseconds": 1.182,
       "memoryMiB": 43.9
      },
      "30000000": {
       "megabytesPerSecond": 1249.63,
       "milliseconds": 24.007,
       "memoryMiB": 181.8
      }
     },
     "timesFirst": 319.2,
     "timesPrevious": 2.4
    }
   ]
  },
  {
   "id": "base64.decode",
   "module": "Base64/Decode",
   "dependency": "base64",
   "title": "Decode base64 text to bytes",
   "standard": "RFC 4648, section 4",
   "type": "List Char → Option (List UInt8)",
   "example": {
    "input": "TWFu",
    "bytes": [
     77,
     97,
     110
    ],
    "result": "Man"
   },
   "statement": {
    "short": "The decoder gives back the bytes that were encoded, and refuses every other text.",
    "correct": "CorrectDecoder",
    "relation": "IsBase64",
    "says": "A decoder is correct when it returns a list of bytes exactly when the text is the base64 text of that list.",
    "clauses": [
     {
      "plain": "The decoder returns a list of bytes exactly when the text is the base64 text of that list. When the text is not the base64 text of any list, the decoder gives no result. “Base64 text” means the same as in base64.encode.",
      "lean": "decode text = some bytes ↔ IsBase64 text bytes"
     }
    ],
    "helpers": [
     {
      "name": "IsBase64",
      "lean": "/-- `text` is the base64 text of `bytes`. -/\ndef IsBase64 (text : List Char) (bytes : List UInt8) : Prop :=\n  ∃ (groups : List (Fin 64)) (zeros pads : Nat),\n    groups.flatMap groupBits = bytes.flatMap byteBits ++ List.replicate zeros false ∧\n    zeros < 6 ∧\n    text = groups.map (fun g => symbol g.val) ++ List.replicate pads '=' ∧\n    pads < 4 ∧ 4 ∣ text.length"
     },
     {
      "name": "alphabet",
      "lean": "/-- The 64 symbols, in order: symbol number 0 is `A`, symbol number 63 is `/`. -/\ndef alphabet : List Char :=\n  \"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList"
     },
     {
      "name": "symbol",
      "lean": "def symbol (n : Nat) : Char := alphabet.getD n '='"
     },
     {
      "name": "bits",
      "lean": "/-- `n` written with `width` binary digits, highest digit first. -/\ndef bits (width n : Nat) : List Bool := (List.range width).reverse.map n.testBit"
     },
     {
      "name": "byteBits",
      "lean": "def byteBits (b : UInt8) : List Bool := bits 8 b.toNat"
     },
     {
      "name": "groupBits",
      "lean": "def groupBits (g : Fin 64) : List Bool := bits 6 g.val"
     }
    ],
    "only": {
     "theorem": "Steps.Proof.Decode.S1.only",
     "plain": "For every text there is exactly one correct answer. A program is correct exactly when it always gives the result of step 1.",
     "status": "proven",
     "statement": "∀ (f : List Char → Option (List UInt8)), Steps.Base64.CorrectDecoder f ↔ f = Steps.Base64.Decode.S1.decode"
    },
    "bytes": {
     "correct": "CorrectByteDecoder",
     "says": "Steps on byte arrays follow the same statement. The program returns an array of bytes exactly when the input is a text, in UTF-8, that is the base64 text of those bytes.",
     "lean": "def CorrectByteDecoder (decode : ByteArray → Option ByteArray) : Prop :=\n  ∀ input output, decode input = some output ↔\n    ∃ text : String, input = text.toUTF8 ∧ IsBase64 text.toList output.data.toList"
    },
    "lean": "/-- `text` is the base64 text of `bytes`. -/\ndef IsBase64 (text : List Char) (bytes : List UInt8) : Prop :=\n  ∃ (groups : List (Fin 64)) (zeros pads : Nat),\n    groups.flatMap groupBits = bytes.flatMap byteBits ++ List.replicate zeros false ∧\n    zeros < 6 ∧\n    text = groups.map (fun g => symbol g.val) ++ List.replicate pads '=' ∧\n    pads < 4 ∧ 4 ∣ text.length",
    "correctLean": "/-- A correct decoder: it returns `bytes` exactly when the text is the base64 text of `bytes`. -/\ndef CorrectDecoder (decode : List Char → Option (List UInt8)) : Prop :=\n  ∀ text bytes, decode text = some bytes ↔ IsBase64 text bytes",
    "library": {
     "id": "base64.decode@1.0.0",
     "plain": "Step 1 gives the same result as the library's base64.decode@1.0.0 for every input.",
     "status": "proven",
     "theorem": "Steps.Proof.Library.decode",
     "statement": "Steps.Base64.Decode.S1.decode = Fvdep.Base64.Decode.V1_0_0.decode"
    }
   },
   "steps": [
    {
     "title": "Read back, then check",
     "idea": "Turn the symbols into bits and the bits into bytes. Then encode the bytes, and accept them only when the same text comes out.",
     "why": "The check at the end refuses every wrong text, so the program does not have to test the symbols and the = signs one by one. It is not made for speed.",
     "learn": "Lists of bits",
     "number": 1,
     "code": "/-- The number that a list of binary digits writes. -/\ndef number (digits : List Bool) : Nat := digits.foldl (fun n digit => 2 * n + digit.toNat) 0\n\n/-- Whole groups of eight digits, one byte each. An incomplete last group is dropped. -/\ndef eights : List Bool → List UInt8\n  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>\n    (number [a, b, c, d, e, f, g, h]).toUInt8 :: eights rest\n  | _ => []\n\ndef decode (text : List Char) : Option (List UInt8) :=\n  let symbols := text.takeWhile (· ≠ '=')\n  let bytes := eights (symbols.flatMap fun c => bits 6 (alphabet.idxOf c))\n  if Encode.S1.encode bytes = text then some bytes else none",
     "lines": 9,
     "tokens": 126,
     "definitions": [
      "number",
      "eights",
      "decode"
     ],
     "data": "lists",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Decode.S1.correct",
      "statement": "Steps.Base64.CorrectDecoder Steps.Base64.Decode.S1.decode",
      "lines": 50
     },
     "change": null,
     "speed": {
      "1000": {
       "megabytesPerSecond": 2.15,
       "milliseconds": 0.465,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 1.82,
       "milliseconds": 548.507,
       "memoryMiB": 436.1
      }
     },
     "timesFirst": 1.0,
     "timesPrevious": null
    },
    {
     "title": "Four symbols at a time",
     "idea": "Four symbols give three bytes, and the last four can give two bytes or one. Compute the bytes by division. Refuse a wrong symbol, a wrong = sign, or an unused bit that is not zero.",
     "why": "The program makes no list of bits and does not encode the result again.",
     "learn": "The rules for the last group",
     "number": 2,
     "code": "/-- The number of a symbol. `none` for every other character. -/\ndef value (c : Char) : Option Nat := alphabet.idxOf? c\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text\ndoes not use must be zero. -/\ndef group (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do\n  let v0 ← value c0\n  let v1 ← value c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then some [(v0 * 4 + v1 / 16).toUInt8] else none\n  else\n    let v2 ← value c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else none\n    else\n      let v3 ← value c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8,\n        (v2 % 4 * 64 + v3).toUInt8]\n\ndef decode : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group c0 c1 c2 c3 rest.isEmpty\n    let more ← decode rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none",
     "lines": 23,
     "tokens": 222,
     "definitions": [
      "value",
      "group",
      "decode"
     ],
     "data": "lists",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Decode.S2.correct",
      "statement": "Steps.Base64.CorrectDecoder Steps.Base64.Decode.S2.decode",
      "lines": 49
     },
     "change": [
      {
       "kind": "removed",
       "text": "/-- The number that a list of binary digits writes. -/"
      },
      {
       "kind": "removed",
       "text": "def number (digits : List Bool) : Nat := digits.foldl (fun n digit => 2 * n + digit.toNat) 0"
      },
      {
       "kind": "added",
       "text": "/-- The number of a symbol. `none` for every other character. -/"
      },
      {
       "kind": "added",
       "text": "def value (c : Char) : Option Nat := alphabet.idxOf? c"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "/-- Whole groups of eight digits, one byte each. An incomplete last group is dropped. -/"
      },
      {
       "kind": "removed",
       "text": "def eights : List Bool → List UInt8"
      },
      {
       "kind": "removed",
       "text": "  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>"
      },
      {
       "kind": "removed",
       "text": "    (number [a, b, c, d, e, f, g, h]).toUInt8 :: eights rest"
      },
      {
       "kind": "removed",
       "text": "  | _ => []"
      },
      {
       "kind": "added",
       "text": "/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text"
      },
      {
       "kind": "added",
       "text": "does not use must be zero. -/"
      },
      {
       "kind": "added",
       "text": "def group (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do"
      },
      {
       "kind": "added",
       "text": "  let v0 ← value c0"
      },
      {
       "kind": "added",
       "text": "  let v1 ← value c1"
      },
      {
       "kind": "added",
       "text": "  if last && c2 == '=' && c3 == '=' then"
      },
      {
       "kind": "added",
       "text": "    if v1 % 16 = 0 then some [(v0 * 4 + v1 / 16).toUInt8] else none"
      },
      {
       "kind": "added",
       "text": "  else"
      },
      {
       "kind": "added",
       "text": "    let v2 ← value c2"
      },
      {
       "kind": "added",
       "text": "    if last && c3 == '=' then"
      },
      {
       "kind": "added",
       "text": "      if v2 % 4 = 0 then"
      },
      {
       "kind": "added",
       "text": "        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]"
      },
      {
       "kind": "added",
       "text": "      else none"
      },
      {
       "kind": "added",
       "text": "    else"
      },
      {
       "kind": "added",
       "text": "      let v3 ← value c3"
      },
      {
       "kind": "added",
       "text": "      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8,"
      },
      {
       "kind": "added",
       "text": "        (v2 % 4 * 64 + v3).toUInt8]"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def decode (text : List Char) : Option (List UInt8) :="
      },
      {
       "kind": "removed",
       "text": "  let symbols := text.takeWhile (· ≠ '=')"
      },
      {
       "kind": "removed",
       "text": "  let bytes := eights (symbols.flatMap fun c => bits 6 (alphabet.idxOf c))"
      },
      {
       "kind": "removed",
       "text": "  if Encode.S1.encode bytes = text then some bytes else none"
      },
      {
       "kind": "added",
       "text": "def decode : List Char → Option (List UInt8)"
      },
      {
       "kind": "added",
       "text": "  | c0 :: c1 :: c2 :: c3 :: rest => do"
      },
      {
       "kind": "added",
       "text": "    let bytes ← group c0 c1 c2 c3 rest.isEmpty"
      },
      {
       "kind": "added",
       "text": "    let more ← decode rest"
      },
      {
       "kind": "added",
       "text": "    some (bytes ++ more)"
      },
      {
       "kind": "added",
       "text": "  | [] => some []"
      },
      {
       "kind": "added",
       "text": "  | _ => none"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 12.66,
       "milliseconds": 0.079,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 11.33,
       "milliseconds": 88.26,
       "memoryMiB": 81.2
      }
     },
     "timesFirst": 6.2,
     "timesPrevious": 6.2
    },
    {
     "title": "A table of numbers",
     "idea": "For each of the 128 ASCII characters, store the number of its symbol, or nothing when it is no symbol.",
     "why": "Before this step, the program searched the alphabet for each symbol.",
     "learn": "A lookup table",
     "number": 3,
     "code": "/-- For each of the first 128 characters the number of its symbol, or `none`. -/\ndef values : Array (Option Nat) :=\n  ((List.range 128).map fun c => alphabet.idxOf? (Char.ofNat c)).toArray\n\n/-- The number of a symbol. `none` for every other character. -/\ndef value (c : Char) : Option Nat := values.getD c.toNat none\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text\ndoes not use must be zero. -/\ndef group (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do\n  let v0 ← value c0\n  let v1 ← value c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then some [(v0 * 4 + v1 / 16).toUInt8] else none\n  else\n    let v2 ← value c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else none\n    else\n      let v3 ← value c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8,\n        (v2 % 4 * 64 + v3).toUInt8]\n\ndef decode : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group c0 c1 c2 c3 rest.isEmpty\n    let more ← decode rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none",
     "lines": 25,
     "tokens": 246,
     "definitions": [
      "values",
      "value",
      "group",
      "decode"
     ],
     "data": "lists",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Decode.S3.correct",
      "statement": "Steps.Base64.CorrectDecoder Steps.Base64.Decode.S3.decode",
      "lines": 64
     },
     "change": [
      {
       "kind": "added",
       "text": "/-- For each of the first 128 characters the number of its symbol, or `none`. -/"
      },
      {
       "kind": "added",
       "text": "def values : Array (Option Nat) :="
      },
      {
       "kind": "added",
       "text": "  ((List.range 128).map fun c => alphabet.idxOf? (Char.ofNat c)).toArray"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- The number of a symbol. `none` for every other character. -/"
      },
      {
       "kind": "removed",
       "text": "def value (c : Char) : Option Nat := alphabet.idxOf? c"
      },
      {
       "kind": "added",
       "text": "def value (c : Char) : Option Nat := values.getD c.toNat none"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text"
      },
      {
       "kind": "same",
       "text": "does not use must be zero. -/"
      },
      {
       "kind": "same",
       "text": "def group (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do"
      },
      {
       "kind": "same",
       "text": "  let v0 ← value c0"
      },
      {
       "kind": "same",
       "text": "  let v1 ← value c1"
      },
      {
       "kind": "same",
       "text": "  if last && c2 == '=' && c3 == '=' then"
      },
      {
       "kind": "same",
       "text": "    if v1 % 16 = 0 then some [(v0 * 4 + v1 / 16).toUInt8] else none"
      },
      {
       "kind": "same",
       "text": "  else"
      },
      {
       "kind": "same",
       "text": "    let v2 ← value c2"
      },
      {
       "kind": "same",
       "text": "    if last && c3 == '=' then"
      },
      {
       "kind": "same",
       "text": "      if v2 % 4 = 0 then"
      },
      {
       "kind": "same",
       "text": "        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]"
      },
      {
       "kind": "same",
       "text": "      else none"
      },
      {
       "kind": "same",
       "text": "    else"
      },
      {
       "kind": "same",
       "text": "      let v3 ← value c3"
      },
      {
       "kind": "same",
       "text": "      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8,"
      },
      {
       "kind": "same",
       "text": "        (v2 % 4 * 64 + v3).toUInt8]"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "def decode : List Char → Option (List UInt8)"
      },
      {
       "kind": "same",
       "text": "  | c0 :: c1 :: c2 :: c3 :: rest => do"
      },
      {
       "kind": "same",
       "text": "    let bytes ← group c0 c1 c2 c3 rest.isEmpty"
      },
      {
       "kind": "same",
       "text": "    let more ← decode rest"
      },
      {
       "kind": "same",
       "text": "    some (bytes ++ more)"
      },
      {
       "kind": "same",
       "text": "  | [] => some []"
      },
      {
       "kind": "same",
       "text": "  | _ => none"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 33.64,
       "milliseconds": 0.03,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 27.41,
       "milliseconds": 36.477,
       "memoryMiB": 81.2
      }
     },
     "timesFirst": 15.1,
     "timesPrevious": 2.4
    },
    {
     "title": "Byte arrays in place of lists",
     "idea": "Read the text from an array and add the bytes to the end of another array. Join the four numbers with the bitwise “or”, so that one test finds a wrong symbol in any of them.",
     "why": "In Lean, a list uses a separate memory cell for each element. An array of bytes keeps them side by side.",
     "learn": "A position that moves through the text, and a test that covers four numbers",
     "number": 4,
     "code": "/-- For each of the 256 bytes the number of its symbol, 64 for a byte that is no symbol. -/\ndef values : ByteArray :=\n  ⟨((List.range 256).map fun c => (alphabet.idxOf (Char.ofNat c)).toUInt8).toArray⟩\n\ndef value (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- The bytes of the last four symbols, after `out`. The byte 61 is `=`. -/\ndef last (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value c0\n  let y := value c1\n  if c3 = 61 then\n    if c2 = 61 then\n      if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        some ((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4))\n      else none\n  else\n    let z := value c2\n    let w := value c3\n    if x ||| y ||| z ||| w < 64 then\n      some (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))\n    else none\n\n/-- The bytes of the text from position `i` on, after `out`. -/\ndef decodeFrom (text : ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value text[i]\n    let y := value text[i + 1]\n    let z := value text[i + 2]\n    let w := value text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom text (i + 4)\n        (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))\n    else none\n  else if h : i + 4 = text.size then\n    last text[i] text[i + 1] text[i + 2] text[i + 3] out\n  else if i = text.size then some out\n  else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))",
     "lines": 37,
     "tokens": 398,
     "definitions": [
      "values",
      "value",
      "last",
      "decodeFrom",
      "decode"
     ],
     "data": "byte arrays",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Decode.S4.correct",
      "statement": "Steps.Base64.CorrectByteDecoder Steps.Base64.Decode.S4.decode",
      "lines": 127
     },
     "change": [
      {
       "kind": "removed",
       "text": "/-- For each of the first 128 characters the number of its symbol, or `none`. -/"
      },
      {
       "kind": "removed",
       "text": "def values : Array (Option Nat) :="
      },
      {
       "kind": "removed",
       "text": "  ((List.range 128).map fun c => alphabet.idxOf? (Char.ofNat c)).toArray"
      },
      {
       "kind": "added",
       "text": "/-- For each of the 256 bytes the number of its symbol, 64 for a byte that is no symbol. -/"
      },
      {
       "kind": "added",
       "text": "def values : ByteArray :="
      },
      {
       "kind": "added",
       "text": "  ⟨((List.range 256).map fun c => (alphabet.idxOf (Char.ofNat c)).toUInt8).toArray⟩"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "/-- The number of a symbol. `none` for every other character. -/"
      },
      {
       "kind": "removed",
       "text": "def value (c : Char) : Option Nat := values.getD c.toNat none"
      },
      {
       "kind": "added",
       "text": "def value (c : UInt8) : UInt8 := values.get! c.toNat"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text"
      },
      {
       "kind": "removed",
       "text": "does not use must be zero. -/"
      },
      {
       "kind": "removed",
       "text": "def group (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do"
      },
      {
       "kind": "removed",
       "text": "  let v0 ← value c0"
      },
      {
       "kind": "removed",
       "text": "  let v1 ← value c1"
      },
      {
       "kind": "removed",
       "text": "  if last && c2 == '=' && c3 == '=' then"
      },
      {
       "kind": "removed",
       "text": "    if v1 % 16 = 0 then some [(v0 * 4 + v1 / 16).toUInt8] else none"
      },
      {
       "kind": "added",
       "text": "/-- The bytes of the last four symbols, after `out`. The byte 61 is `=`. -/"
      },
      {
       "kind": "added",
       "text": "def last (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :="
      },
      {
       "kind": "added",
       "text": "  let x := value c0"
      },
      {
       "kind": "added",
       "text": "  let y := value c1"
      },
      {
       "kind": "added",
       "text": "  if c3 = 61 then"
      },
      {
       "kind": "added",
       "text": "    if c2 = 61 then"
      },
      {
       "kind": "added",
       "text": "      if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none"
      },
      {
       "kind": "added",
       "text": "    else"
      },
      {
       "kind": "added",
       "text": "      let z := value c2"
      },
      {
       "kind": "added",
       "text": "      if x ||| y ||| z < 64 && z % 4 = 0 then"
      },
      {
       "kind": "added",
       "text": "        some ((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4))"
      },
      {
       "kind": "added",
       "text": "      else none"
      },
      {
       "kind": "same",
       "text": "  else"
      },
      {
       "kind": "removed",
       "text": "    let v2 ← value c2"
      },
      {
       "kind": "removed",
       "text": "    if last && c3 == '=' then"
      },
      {
       "kind": "removed",
       "text": "      if v2 % 4 = 0 then"
      },
      {
       "kind": "removed",
       "text": "        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]"
      },
      {
       "kind": "removed",
       "text": "      else none"
      },
      {
       "kind": "removed",
       "text": "    else"
      },
      {
       "kind": "removed",
       "text": "      let v3 ← value c3"
      },
      {
       "kind": "removed",
       "text": "      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8,"
      },
      {
       "kind": "removed",
       "text": "        (v2 % 4 * 64 + v3).toUInt8]"
      },
      {
       "kind": "added",
       "text": "    let z := value c2"
      },
      {
       "kind": "added",
       "text": "    let w := value c3"
      },
      {
       "kind": "added",
       "text": "    if x ||| y ||| z ||| w < 64 then"
      },
      {
       "kind": "added",
       "text": "      some (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))"
      },
      {
       "kind": "added",
       "text": "    else none"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def decode : List Char → Option (List UInt8)"
      },
      {
       "kind": "removed",
       "text": "  | c0 :: c1 :: c2 :: c3 :: rest => do"
      },
      {
       "kind": "removed",
       "text": "    let bytes ← group c0 c1 c2 c3 rest.isEmpty"
      },
      {
       "kind": "removed",
       "text": "    let more ← decode rest"
      },
      {
       "kind": "removed",
       "text": "    some (bytes ++ more)"
      },
      {
       "kind": "removed",
       "text": "  | [] => some []"
      },
      {
       "kind": "removed",
       "text": "  | _ => none"
      },
      {
       "kind": "added",
       "text": "/-- The bytes of the text from position `i` on, after `out`. -/"
      },
      {
       "kind": "added",
       "text": "def decodeFrom (text : ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :="
      },
      {
       "kind": "added",
       "text": "  if h : i + 4 < text.size then"
      },
      {
       "kind": "added",
       "text": "    let x := value text[i]"
      },
      {
       "kind": "added",
       "text": "    let y := value text[i + 1]"
      },
      {
       "kind": "added",
       "text": "    let z := value text[i + 2]"
      },
      {
       "kind": "added",
       "text": "    let w := value text[i + 3]"
      },
      {
       "kind": "added",
       "text": "    if x ||| y ||| z ||| w < 64 then"
      },
      {
       "kind": "added",
       "text": "      decodeFrom text (i + 4)"
      },
      {
       "kind": "added",
       "text": "        (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))"
      },
      {
       "kind": "added",
       "text": "    else none"
      },
      {
       "kind": "added",
       "text": "  else if h : i + 4 = text.size then"
      },
      {
       "kind": "added",
       "text": "    last text[i] text[i + 1] text[i + 2] text[i + 3] out"
      },
      {
       "kind": "added",
       "text": "  else if i = text.size then some out"
      },
      {
       "kind": "added",
       "text": "  else none"
      },
      {
       "kind": "added",
       "text": "termination_by text.size - i"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "added",
       "text": "def decode (text : ByteArray) : Option ByteArray :="
      },
      {
       "kind": "added",
       "text": "  decodeFrom text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 431.59,
       "milliseconds": 0.002,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 425.65,
       "milliseconds": 2.349,
       "memoryMiB": 14.3
      },
      "30000000": {
       "megabytesPerSecond": 402.97,
       "milliseconds": 74.446,
       "memoryMiB": 83.5
      }
     },
     "timesFirst": 233.9,
     "timesPrevious": 15.5
    },
    {
     "title": "No range check on the table",
     "idea": "Read the table without a check that the position is inside it.",
     "why": "The table has 256 entries and a byte is always below 256. The proof shows this, so the check is not necessary.",
     "learn": "A proof inside the program",
     "number": 5,
     "code": "/-- For each of the 256 bytes the number of its symbol, 64 for a byte that is no symbol. -/\ndef values : ByteArray :=\n  ⟨((List.range 256).map fun c => (alphabet.idxOf (Char.ofNat c)).toUInt8).toArray⟩\n\ntheorem values_size : values.size = 256 := by simp [values, ByteArray.size]\n\n/-- A byte is always below 256, so the read needs no range check. -/\ndef value (c : UInt8) : UInt8 :=\n  values.uget c.toUSize (by simpa [values_size] using c.toNat_lt)\n\n/-- The bytes of the last four symbols, after `out`. The byte 61 is `=`. -/\ndef last (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value c0\n  let y := value c1\n  if c3 = 61 then\n    if c2 = 61 then\n      if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        some ((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4))\n      else none\n  else\n    let z := value c2\n    let w := value c3\n    if x ||| y ||| z ||| w < 64 then\n      some (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))\n    else none\n\n/-- The bytes of the text from position `i` on, after `out`. -/\ndef decodeFrom (text : ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value text[i]\n    let y := value text[i + 1]\n    let z := value text[i + 2]\n    let w := value text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom text (i + 4)\n        (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))\n    else none\n  else if h : i + 4 = text.size then\n    last text[i] text[i + 1] text[i + 2] text[i + 3] out\n  else if i = text.size then some out\n  else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))",
     "lines": 39,
     "tokens": 421,
     "definitions": [
      "values",
      "values_size",
      "value",
      "last",
      "decodeFrom",
      "decode"
     ],
     "data": "byte arrays",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Decode.S5.correct",
      "statement": "Steps.Base64.CorrectByteDecoder Steps.Base64.Decode.S5.decode",
      "lines": 129
     },
     "change": [
      {
       "kind": "same",
       "text": "/-- For each of the 256 bytes the number of its symbol, 64 for a byte that is no symbol. -/"
      },
      {
       "kind": "same",
       "text": "def values : ByteArray :="
      },
      {
       "kind": "same",
       "text": "  ⟨((List.range 256).map fun c => (alphabet.idxOf (Char.ofNat c)).toUInt8).toArray⟩"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "removed",
       "text": "def value (c : UInt8) : UInt8 := values.get! c.toNat"
      },
      {
       "kind": "added",
       "text": "theorem values_size : values.size = 256 := by simp [values, ByteArray.size]"
      },
      {
       "kind": "added",
       "text": ""
      },
      {
       "kind": "added",
       "text": "/-- A byte is always below 256, so the read needs no range check. -/"
      },
      {
       "kind": "added",
       "text": "def value (c : UInt8) : UInt8 :="
      },
      {
       "kind": "added",
       "text": "  values.uget c.toUSize (by simpa [values_size] using c.toNat_lt)"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- The bytes of the last four symbols, after `out`. The byte 61 is `=`. -/"
      },
      {
       "kind": "same",
       "text": "def last (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :="
      },
      {
       "kind": "same",
       "text": "  let x := value c0"
      },
      {
       "kind": "same",
       "text": "  let y := value c1"
      },
      {
       "kind": "same",
       "text": "  if c3 = 61 then"
      },
      {
       "kind": "same",
       "text": "    if c2 = 61 then"
      },
      {
       "kind": "same",
       "text": "      if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none"
      },
      {
       "kind": "same",
       "text": "    else"
      },
      {
       "kind": "same",
       "text": "      let z := value c2"
      },
      {
       "kind": "same",
       "text": "      if x ||| y ||| z < 64 && z % 4 = 0 then"
      },
      {
       "kind": "same",
       "text": "        some ((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4))"
      },
      {
       "kind": "same",
       "text": "      else none"
      },
      {
       "kind": "same",
       "text": "  else"
      },
      {
       "kind": "same",
       "text": "    let z := value c2"
      },
      {
       "kind": "same",
       "text": "    let w := value c3"
      },
      {
       "kind": "same",
       "text": "    if x ||| y ||| z ||| w < 64 then"
      },
      {
       "kind": "same",
       "text": "      some (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))"
      },
      {
       "kind": "same",
       "text": "    else none"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "/-- The bytes of the text from position `i` on, after `out`. -/"
      },
      {
       "kind": "same",
       "text": "def decodeFrom (text : ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :="
      },
      {
       "kind": "same",
       "text": "  if h : i + 4 < text.size then"
      },
      {
       "kind": "same",
       "text": "    let x := value text[i]"
      },
      {
       "kind": "same",
       "text": "    let y := value text[i + 1]"
      },
      {
       "kind": "same",
       "text": "    let z := value text[i + 2]"
      },
      {
       "kind": "same",
       "text": "    let w := value text[i + 3]"
      },
      {
       "kind": "same",
       "text": "    if x ||| y ||| z ||| w < 64 then"
      },
      {
       "kind": "same",
       "text": "      decodeFrom text (i + 4)"
      },
      {
       "kind": "same",
       "text": "        (((out.push (x * 4 + y / 16)).push (y % 16 * 16 + z / 4)).push (z % 4 * 64 + w))"
      },
      {
       "kind": "same",
       "text": "    else none"
      },
      {
       "kind": "same",
       "text": "  else if h : i + 4 = text.size then"
      },
      {
       "kind": "same",
       "text": "    last text[i] text[i + 1] text[i + 2] text[i + 3] out"
      },
      {
       "kind": "same",
       "text": "  else if i = text.size then some out"
      },
      {
       "kind": "same",
       "text": "  else none"
      },
      {
       "kind": "same",
       "text": "termination_by text.size - i"
      },
      {
       "kind": "same",
       "text": ""
      },
      {
       "kind": "same",
       "text": "def decode (text : ByteArray) : Option ByteArray :="
      },
      {
       "kind": "same",
       "text": "  decodeFrom text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))"
      }
     ],
     "speed": {
      "1000": {
       "megabytesPerSecond": 490.92,
       "milliseconds": 0.002,
       "memoryMiB": 14.3
      },
      "1000000": {
       "megabytesPerSecond": 481.02,
       "milliseconds": 2.079,
       "memoryMiB": 14.3
      },
      "30000000": {
       "megabytesPerSecond": 422.01,
       "milliseconds": 71.088,
       "memoryMiB": 83.7
      }
     },
     "timesFirst": 264.3,
     "timesPrevious": 1.1
    }
   ]
  },
  {
   "id": "semver.compare",
   "module": "Semver/Compare",
   "dependency": "semver",
   "title": "Compare two versions",
   "standard": "Semantic Versioning 2.0.0, section 11",
   "type": "Version → Version → Ordering",
   "example": {
    "input": "1.0.0-beta.2 and 1.0.0-beta.11",
    "result": "lt"
   },
   "statement": {
    "short": "The first difference decides.",
    "correct": "CorrectCompare",
    "relation": "Precedes",
    "says": "A comparison is correct when it answers “lower” exactly when the first version comes before the second, “higher” exactly when the second comes before the first, and “equal” in every other case.",
    "clauses": [
     {
      "plain": "Compare major, then minor, then patch. At the first difference, the lower number comes first.",
      "lean": "Before (· < ·) [a.major, a.minor, a.patch] [b.major, b.minor, b.patch] ∨"
     },
     {
      "plain": "When these three are the same, a pre-release comes before its release.",
      "lean": "[a.major, a.minor, a.patch] = [b.major, b.minor, b.patch] ∧\n  a.pre ≠ [] ∧ (b.pre = [] ∨"
     },
     {
      "plain": "For two pre-releases, compare the identifiers from left to right. Numbers compare by value, words by character code, and a number comes before a word. A list that ends first comes first. Build metadata does not count.",
      "lean": "Before LowerIdent a.pre b.pre)"
     }
    ],
    "helpers": [
     {
      "name": "Before",
      "lean": "/-- `p` comes before `q`: at the first place where they differ, `p` has the lower element, or `p`\nends there. -/\ndef Before {α : Type} (Lower : α → α → Prop) (p q : List α) : Prop :=\n  ∃ same restP restQ, p = same ++ restP ∧ q = same ++ restQ ∧\n    match restP, restQ with\n    | x :: _, y :: _ => Lower x y\n    | [], _ :: _ => True\n    | _, [] => False"
     },
     {
      "name": "LowerIdent",
      "lean": "/-- Numbers by value, words by character code, and a number before a word. -/\ndef LowerIdent : Ident → Ident → Prop\n  | .num a, .num b => a < b\n  | .num _, .alnum _ => True\n  | .alnum _, .num _ => False\n  | .alnum a, .alnum b => Before (fun x y : Char => x.toNat < y.toNat) a b"
     }
    ],
    "only": {
     "theorem": "Steps.Proof.Compare.S1.only",
     "plain": "For every two versions there is exactly one correct answer. A program is correct exactly when it always gives the result of step 1.",
     "status": "proven",
     "statement": "∀ (f : Fvdep.Semver.Version.V1_0_0.Version → Fvdep.Semver.Version.V1_0_0.Version → Ordering),\n  Steps.Semver.CorrectCompare f ↔ f = Steps.Semver.Compare.S1.compare"
    },
    "lean": "/-- The first difference in major, minor, patch decides. Without one, a pre-release comes before\nits release, and two pre-releases follow their identifiers. Build metadata does not count. -/\ndef Precedes (a b : Version) : Prop :=\n  Before (· < ·) [a.major, a.minor, a.patch] [b.major, b.minor, b.patch] ∨\n    [a.major, a.minor, a.patch] = [b.major, b.minor, b.patch] ∧\n      a.pre ≠ [] ∧ (b.pre = [] ∨ Before LowerIdent a.pre b.pre)",
    "correctLean": "/-- A correct comparison: `lt` exactly when `a` precedes `b`, `gt` exactly when `b` precedes `a`. -/\ndef CorrectCompare (compare : Version → Version → Ordering) : Prop :=\n  ∀ a b, (compare a b = .lt ↔ Precedes a b) ∧ (compare a b = .gt ↔ Precedes b a)",
    "library": {
     "id": "semver.compare@1.0.0",
     "plain": "Step 1 gives the same result as the library's semver.compare@1.0.0 for every input.",
     "status": "proven",
     "theorem": "Steps.Proof.Library.compare",
     "statement": "Steps.Semver.Compare.S1.compare = Fvdep.Semver.Compare.V1_0_0.compare"
    }
   },
   "steps": [
    {
     "title": "Follow the statement",
     "idea": "Compare the parts from left to right. The first difference gives the answer.",
     "why": "This is the statement as a program.",
     "learn": "How two lists of identifiers compare",
     "number": 1,
     "code": "def number (a b : Nat) : Ordering := if a < b then .lt else if a = b then .eq else .gt\n\n/-- The first difference decides. A list that ends first comes first. -/\ndef lists {α : Type} (compare : α → α → Ordering) : List α → List α → Ordering\n  | x :: xs, y :: ys => (compare x y).then (lists compare xs ys)\n  | [], _ :: _ => .lt\n  | _ :: _, [] => .gt\n  | [], [] => .eq\n\ndef ident : Ident → Ident → Ordering\n  | .num a, .num b => number a b\n  | .num _, .alnum _ => .lt\n  | .alnum _, .num _ => .gt\n  | .alnum a, .alnum b => lists (fun x y : Char => number x.toNat y.toNat) a b\n\ndef pre : List Ident → List Ident → Ordering\n  | [], [] => .eq\n  | [], _ :: _ => .gt\n  | _ :: _, [] => .lt\n  | a, b => lists ident a b\n\ndef compare (a b : Version) : Ordering :=\n  (number a.major b.major).then <|\n    (number a.minor b.minor).then <| (number a.patch b.patch).then (pre a.pre b.pre)",
     "lines": 19,
     "tokens": 221,
     "definitions": [
      "number",
      "lists",
      "ident",
      "pre",
      "compare"
     ],
     "data": "lists",
     "proof": {
      "status": "proven",
      "theorem": "Steps.Proof.Compare.S1.correct",
      "statement": "Steps.Semver.CorrectCompare Steps.Semver.Compare.S1.compare",
      "lines": 126
     },
     "change": null,
     "speed": {}
    }
   ],
   "note": "This operation has only its simplest program so far."
  }
 ],
 "measured": {
  "processor": "Intel(R) Core(TM) i7-8665U CPU @ 1.90GHz, 8 threads",
  "date": "2026-12-29"
 }
};
