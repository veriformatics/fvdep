window.STEPS = {
 "schema": 1,
 "repository": "https://github.com/veriformatics/fvdep",
 "run": {
  "id": "52559451126",
  "url": "https://github.com/veriformatics/fvdep/actions/runs/52559451126",
  "date": "2026-12-29",
  "processor": "AMD EPYC 7763 64-Core Processor",
  "processors": 4,
  "memory": "15.6 GiB",
  "system": "Ubuntu 26.04.1 LTS",
  "void": []
 },
 "sheets": [
  {
   "id": "base64.encode",
   "version": "1.1.0",
   "current": "1.1.0",
   "older": [
    "1.0.0"
   ],
   "title": "Encode bytes as base64 text",
   "short": "Every six bits of the input become one symbol of the text.",
   "standard": "RFC 4648, section 4",
   "link": "https://www.rfc-editor.org/rfc/rfc4648.html#section-4",
   "type": "List UInt8 → List Char",
   "module": "Fvdep.Base64.Encode.V1_1_0",
   "file": "Fvdep/Base64/Encode/V1_1_0.lean",
   "bytesForm": "Fvdep.Abi.V1_0_0.encoder",
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is an encoder correct?",
      "doc": "A correct encoder gives the base64 text of every list of bytes.",
      "head": "def Correct (encode : List UInt8 → List Char) : Prop :=",
      "file": "Fvdep/Base64/Encode/V1_1_0.lean",
      "line": 11,
      "rows": [
       {
        "says": "An encoder is correct when, for every list of bytes, its result is the base64 text of these bytes. The alphabet is the standard one: A to Z, a to z, 0 to 9, + and /.",
        "lean": "∀ bytes, IsBase64 standard (encode bytes) bytes",
        "needs": []
       }
      ],
      "uses": [
       "IsBase64",
       "standard"
      ]
     },
     {
      "name": "IsBase64",
      "lead": "A text is the base64 text of a list of bytes when all of this is true.",
      "doc": "`text` is the base64 text of `bytes`. The bits of the bytes, with as few zeros as possible after them, make groups of six. Each group gives one symbol of the alphabet. As few `=` signs as possible after the symbols make the length a multiple of four.",
      "head": "def IsBase64 (alphabet : Vector Char 64) (text : List Char) (bytes : List UInt8) : Prop :=",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 25,
      "rows": [
       {
        "says": "There is a list of groups of six bits, a number of zeros and a number of = signs, as follows. The list can be empty, and both numbers can be 0.",
        "lean": "∃ (groups : List (BitVec 6)) (zeros pads : Nat),",
        "needs": []
       },
       {
        "says": "Write each byte as eight bits, the highest bit first, in the order of the input. Add the zeros at the end. Read this row of bits in groups of six, the highest bit first.",
        "lean": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false ∧",
        "needs": [
         {
          "part": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TR=="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.bits",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more zeros than the last group needs: fewer than six.",
        "lean": "zeros < 6 ∧",
        "needs": [
         {
          "part": "zeros < 6",
          "if": "With `zeros ≤ 6`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFuA==="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.zeros",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Each group is a number from 0 to 63. Write the symbol at that place in the alphabet. The text is these symbols, then the = signs, and nothing else.",
        "lean": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '=' ∧",
        "needs": [
         {
          "part": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '='",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ=A"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.text",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "The number of characters in the text is a multiple of four.",
        "lean": "text.length % 4 = 0 ∧",
        "needs": [
         {
          "part": "text.length % 4 = 0",
          "if": "Without this part",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.length",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more = signs than this needs: fewer than four.",
        "lean": "pads < 4",
        "needs": [
         {
          "part": "pads < 4",
          "if": "With `pads ≤ 4`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFu===="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.pads",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       }
      ],
      "uses": [
       "bits"
      ]
     }
    ],
    "bytes": [
     {
      "name": "CorrectBytes",
      "lead": "When is an encoder over byte arrays correct?",
      "doc": "The same statement for a program over byte arrays: its result is the text in UTF-8.",
      "head": "def CorrectBytes (encode : ByteArray → ByteArray) : Prop :=",
      "file": "Fvdep/Base64/Encode/V1_1_0.lean",
      "line": 15,
      "rows": [
       {
        "says": "A program over byte arrays is correct when, for every input, the bytes of its result are a text in UTF-8, and this text is the base64 text of the input.",
        "lean": "∀ input, ∃ text : String, encode input = text.toUTF8 ∧ IsBase64 standard text.toList input.data.toList",
        "needs": [
         {
          "part": "encode input = text.toUTF8",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "encode",
            "kind": "name",
            "text": "nothing",
            "lean": "def nothing (_ : ByteArray) : ByteArray := \"\".toUTF8"
           }
          ],
          "proof": "Statements.Base64.encode_result",
          "file": "steps/Statements/Base64.lean"
         },
         {
          "part": "IsBase64 standard text.toList input.data.toList",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "encode",
            "kind": "name",
            "text": "nothing",
            "lean": "def nothing (_ : ByteArray) : ByteArray := \"\".toUTF8"
           }
          ],
          "proof": "Statements.Base64.encode_text",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       }
      ],
      "uses": [
       "IsBase64",
       "standard"
      ]
     }
    ],
    "words": [
     {
      "name": "standard",
      "doc": "§4, Table 1: the symbols for 0 to 63, in order.",
      "lean": "def standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 14
     },
     {
      "name": "bits",
      "doc": "The bits of `x`, the highest first.",
      "lean": "def bits {width : Nat} (x : BitVec width) : List Bool := List.ofFn x.getMsb",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 22
     }
    ]
   },
   "about": [
    "`base64.encode@1.1.0`: RFC 4648 §4, the standard alphabet. `Correct` is the statement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is.",
    "What a base64 text is, from RFC 4648: §4 (the standard alphabet) and §5 (the alphabet for URLs and file names). `IsBase64` is the whole statement. The two alphabets and `bits` stand above it. The programs below it are the simplest ones that follow it.",
    "A text holds symbols of its alphabet, then the `=` signs that it needs (§3.2), and nothing else: no line breaks (§3.1) and no other characters (§3.3). The bits that hold no data are zeros. The RFC lets a decoder refuse other bits there (§3.5), and this contract refuses them. So in each alphabet, each list of bytes has exactly one text.",
    "Shared by `base64.encode`, `base64.decode`, `base64.encode_url` and `base64.decode_url` 1.1.0."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `encode` for every input.",
     "lean": "∀ f, Correct f ↔ f = encode",
     "file": "Fvdep/Base64/Encode/V1_1_0.lean",
     "line": 24,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/Encode/V1_1_0.lean",
      "line": 11
     }
    },
    {
     "name": "oneResultBytes",
     "says": "A program over byte arrays is correct exactly when it gives the same result as `encode`, with the text in UTF-8, for every input.",
     "lean": "∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.encoder encode",
     "file": "Fvdep/Base64/Encode/V1_1_0.lean",
     "line": 27,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/Encode/V1_1_0.lean",
      "line": 13
     }
    }
   ],
   "examples": [
    {
     "given": [
      {
       "kind": "bytes",
       "hex": ""
      }
     ],
     "answer": {
      "kind": "text",
      "text": ""
     },
     "note": "No bytes give the empty text."
    },
    {
     "given": [
      {
       "kind": "bytes",
       "hex": "4D",
       "text": "M"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "TQ=="
     },
     "note": "One byte gives two symbols and two = signs."
    },
    {
     "given": [
      {
       "kind": "bytes",
       "hex": "4D 61",
       "text": "Ma"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "TWE="
     },
     "note": "Two bytes give three symbols and one = sign."
    },
    {
     "given": [
      {
       "kind": "bytes",
       "hex": "4D 61 6E",
       "text": "Man"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "TWFu"
     },
     "note": "Three bytes give four symbols."
    },
    {
     "given": [
      {
       "kind": "bytes",
       "hex": "FB FF"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "+/8="
     },
     "note": "These two bytes use the symbols + and /."
    }
   ],
   "figure": {
    "kind": "bits",
    "back": false,
    "bytes": [
     {
      "kind": "bytes",
      "hex": "4D",
      "text": "M"
     },
     {
      "kind": "bytes",
      "hex": "61",
      "text": "a"
     },
     {
      "kind": "bytes",
      "hex": "6E",
      "text": "n"
     }
    ],
    "bits": "010011010110000101101110",
    "zeros": 0,
    "symbols": "TWFu",
    "pads": 0
   },
   "stepsOf": null,
   "measured": {
    "per": "one call",
    "inputs": "Each call encodes one input of this size. Its bytes follow no pattern.",
    "cases": [
     {
      "name": "32",
      "group": "Input",
      "label": "32 bytes",
      "unit": "µs"
     },
     {
      "name": "3000",
      "group": "Input",
      "label": "3,000 bytes",
      "unit": "µs"
     },
     {
      "name": "300001",
      "group": "Input",
      "label": "300,001 bytes",
      "unit": "ms"
     },
     {
      "name": "12000000",
      "group": "Input",
      "label": "12,000,000 bytes",
      "unit": "ms"
     }
    ],
    "memory": {
     "case": "300001",
     "first": {
      "300001": {
       "label": "300,001 bytes",
       "of": ""
      },
      "12000000": {
       "label": "12,000,000 bytes",
       "of": ""
      }
     }
    }
   },
   "steps": [
    {
     "slug": "contract",
     "shape": "fn",
     "title": "Follow the statement",
     "idea": "Put all the bits in one list. Cut it into groups of six. Fill a short last group with zeros. Write the symbol of each group, then add the = signs that are needed.",
     "why": "This is the statement as a program. It is made to be read, not to be fast.",
     "learn": "Bytes and symbols are two ways to cut the same list of bits",
     "program": {
      "file": "Fvdep/Base64/Encode/V1_1_0.lean",
      "text": "import Fvdep.Abi.V1_0_0\nimport Fvdep.Base64.Rfc4648.V1_1_0\n\n/-! `base64.encode@1.1.0`: RFC 4648 §4, the standard alphabet. `Correct` is the statement.\n`IsBase64`, which it uses, says what the base64 text of a list of bytes is. -/\n\nnamespace Fvdep.Base64.Encode.V1_1_0\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- A correct encoder gives the base64 text of every list of bytes. -/\ndef Correct (encode : List UInt8 → List Char) : Prop :=\n  ∀ bytes, IsBase64 standard (encode bytes) bytes\n\n/-- The same statement for a program over byte arrays: its result is the text in UTF-8. -/\ndef CorrectBytes (encode : ByteArray → ByteArray) : Prop :=\n  ∀ input,\n    ∃ text : String, encode input = text.toUTF8 ∧ IsBase64 standard text.toList input.data.toList\n\n/-! ## The simplest program -/\n\ndef encode : List UInt8 → List Char := encodeWith standard\n\n/-- A program is correct exactly when it gives the same result as `encode` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = encode\n\n/-- A program over byte arrays is correct exactly when it gives the same result as `encode`, with\nthe text in UTF-8, for every input. -/\ndef oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.encoder encode\n\nend Fvdep.Base64.Encode.V1_1_0\n",
      "code": "/-- Groups of six bits. Whole bytes leave no bits, two bits or four bits at the end, and zeros fill\nthat last group. -/\ndef sixes : List Bool → List (BitVec 6)\n  | a :: b :: c :: d :: e :: f :: rest => .ofBoolListBE [a, b, c, d, e, f] :: sixes rest\n  | [a, b, c, d] => [.ofBoolListBE [a, b, c, d, false, false]]\n  | [a, b] => [.ofBoolListBE [a, b, false, false, false, false]]\n  | _ => []\n\n/-- One symbol for each group, then `=` signs up to a multiple of four. -/\ndef encodeWith (alphabet : Vector Char 64) (bytes : List UInt8) : List Char :=\n  let groups := sixes (bytes.flatMap fun b => bits b.toBitVec)\n  let text := groups.map fun g => alphabet.get g.toFin\n  text ++ List.replicate ((4 - text.length % 4) % 4) '='\n\ndef encode : List UInt8 → List Char := encodeWith standard",
      "lines": 10
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Base64.Encode.encode",
       "module": "base64.encode",
       "proof": "Simplest.Base64.EncodeProof.encode",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "7cf2173ac9d360d10c152e4a00382db974a2d1dd39b135b9dbb5b1d17dde8667",
       "phase1_export": "9fd10d345477769e37674ea3d87c841b8ce058e519bb282cf61f61bbd3c060ee",
       "proof_sources": "6f9c60a88664b41e933be19362ddce1cc319f041c23873e14b2915b8bc092237",
       "solution_export": "059d522a33274ae9c6d5c768b13f7198d8ebbdc6b3e891633c183d69b773a3e9",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Base64.Encode.encode = Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "times": {
       "32": {
        "text": "12.0",
        "least": "11.8",
        "most": "12.5",
        "used": "11.9",
        "ns": 11950.0,
        "each": [
         12030.0,
         12490.0,
         11880.0,
         11830.0,
         11980.0,
         11920.0,
         11910.0,
         12150.0
        ],
        "change": ""
       },
       "3000": {
        "text": "1,150",
        "least": "1,150",
        "most": "1,170",
        "used": "1,150",
        "ns": 1153000.0,
        "each": [
         1149000.0,
         1152000.0,
         1152000.0,
         1166000.0,
         1155000.0,
         1153000.0,
         1157000.0,
         1154000.0
        ],
        "change": ""
       },
       "300001": {
        "text": "133",
        "least": "132",
        "most": "137",
        "used": "133",
        "ns": 133300000.0,
        "each": [
         133000000.0,
         134000000.0,
         135700000.0,
         136800000.0,
         132400000.0,
         133500000.0,
         132800000.0,
         132200000.0
        ],
        "change": ""
       },
       "12000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       }
      },
      "memory": {
       "300001": {
        "text": "136",
        "kib": 139244
       }
      }
     }
    },
    {
     "slug": "groups",
     "shape": "fn",
     "title": "Three bytes at a time",
     "idea": "Three bytes hold 24 bits: four groups of six. Join the bytes into one number. Take each group out of it with a division and a remainder.",
     "why": "The program no longer makes a list with one entry for each bit.",
     "learn": "Arithmetic instead of bits, and separate cases for the last one or two bytes",
     "program": {
      "file": "steps/Steps/Base64/Encode/Groups.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The symbol for the lowest six bits of `n`. -/\ndef symbol (alphabet : Vector Char 64) (n : Nat) : Char := alphabet.get (Fin.ofNat 64 n)\n\ndef encodeWith (alphabet : Vector Char 64) : List UInt8 → List Char\n  | a :: b :: c :: rest =>\n    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat\n    symbol alphabet (n / 262144) ::\n      symbol alphabet (n / 4096) ::\n      symbol alphabet (n / 64) :: symbol alphabet n :: encodeWith alphabet rest\n  | [a, b] =>\n    let n := a.toNat * 65536 + b.toNat * 256\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), symbol alphabet (n / 64), '=']\n  | [a] =>\n    let n := a.toNat * 65536\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), '=', '=']\n  | [] => []\n\ndef encode : List UInt8 → List Char := encodeWith standard\n\ndef encodeUrl : List UInt8 → List Char := encodeWith url\n\nend Steps.Base64.Encode.Groups\n",
      "code": "/-- The symbol for the lowest six bits of `n`. -/\ndef symbol (alphabet : Vector Char 64) (n : Nat) : Char := alphabet.get (Fin.ofNat 64 n)\n\ndef encodeWith (alphabet : Vector Char 64) : List UInt8 → List Char\n  | a :: b :: c :: rest =>\n    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat\n    symbol alphabet (n / 262144) ::\n      symbol alphabet (n / 4096) ::\n      symbol alphabet (n / 64) :: symbol alphabet n :: encodeWith alphabet rest\n  | [a, b] =>\n    let n := a.toNat * 65536 + b.toNat * 256\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), symbol alphabet (n / 64), '=']\n  | [a] =>\n    let n := a.toNat * 65536\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), '=', '=']\n  | [] => []\n\ndef encode : List UInt8 → List Char := encodeWith standard",
      "lines": 15
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Groups.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Groups\nimport StepsProof.Base64.Text\n\nnamespace StepsProof.Base64.Encode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (standard url)\n\ntheorem same (a : Vector Char 64) :\n    ∀ b, Steps.Base64.Encode.Groups.encodeWith a b = Fvdep.Base64.Rfc4648.V1_1_0.encodeWith a b\n  | x :: y :: z :: rest => by\n    rw [encodeWith_three, ← same a rest]\n    rfl\n  | [x, y] => (encodeWith_two a x y).symm\n  | [x] => (encodeWith_one a x).symm\n  | [] => (encodeWith_nil a).symm\n\ntheorem encode :\n    Steps.Base64.Encode.Groups.encode = Fvdep.Base64.Encode.V1_1_0.encode := funext (same standard)\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Groups.encodeUrl = Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=\n  funext (same url)\n\nend StepsProof.Base64.Encode.Groups\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Groups.encode",
       "module": "base64.encode",
       "proof": "StepsProof.Base64.Encode.Groups.encode",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "019f6c31d630b90895c6967e906c65b92b8f9674928c1f4dc353d62bede99925",
       "phase1_export": "f1c2210dc01c2c556538f0b4dde270e83d952cb28019fbba43ebdba6c4373173",
       "proof_sources": "18b4c111a5ce1fcd3ff650c456212264db3c60805ff141ecd4ae65c61379938e",
       "solution_export": "78aab3d4cb0bbb301be64af7d0cd0fa3c95208937cfcbc122f080bb71b3e901f",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Groups.encode = Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Groups.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Encode/Groups.lean"
      ],
      "text": "[modules.\"base64.encode\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Base64.Encode.Groups\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Encode.Groups\",\n]\nimpl = \"Steps.Base64.Encode.Groups.encode\"\nproof = \"StepsProof.Base64.Encode.Groups.encode\"\n"
     },
     "measured": {
      "times": {
       "32": {
        "text": "0.716",
        "least": "0.713",
        "most": "0.736",
        "used": "0.716",
        "ns": 716.0,
        "each": [
         717.5,
         732.2,
         714.8,
         712.9,
         736.0,
         712.6,
         713.7,
         717.3
        ],
        "change": "about 17 times as fast as the step before"
       },
       "3000": {
        "text": "63.2",
        "least": "62.7",
        "most": "64.0",
        "used": "63.2",
        "ns": 63180.0,
        "each": [
         63440.0,
         64010.0,
         63490.0,
         62930.0,
         62990.0,
         63240.0,
         63110.0,
         62700.0
        ],
        "change": "about 18 times as fast as the step before"
       },
       "300001": {
        "text": "8.43",
        "least": "7.53",
        "most": "8.90",
        "used": "8.43",
        "ns": 8431000.0,
        "each": [
         8546000.0,
         8882000.0,
         8218000.0,
         8899000.0,
         8317000.0,
         8646000.0,
         7709000.0,
         7531000.0
        ],
        "change": "about 16 times as fast as the step before"
       },
       "12000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       }
      },
      "memory": {
       "300001": {
        "text": "20.4",
        "kib": 20936,
        "less": true
       }
      }
     }
    },
    {
     "slug": "arrays",
     "shape": "abi",
     "title": "Byte arrays instead of lists",
     "idea": "Read the input from one byte array, and add each symbol and each = sign to the end of another one.",
     "why": "In Lean, a list stores each item in a memory cell of its own. A byte array keeps all its bytes side by side.",
     "learn": "A place that moves through the input, and a proof that it reaches the end",
     "program": {
      "file": "steps/Steps/Base64/Encode/Arrays.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\ndef encode (input : ByteArray) : ByteArray := encodeFrom standard input 0 ByteArray.empty\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeFrom url input 0 ByteArray.empty\n\nend Steps.Base64.Encode.Arrays\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\ndef encode (input : ByteArray) : ByteArray := encodeFrom standard input 0 ByteArray.empty",
      "lines": 28
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Arrays.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Arrays\nimport StepsProof.Base64.Bytes\n\nnamespace StepsProof.Base64.Encode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Arrays (encodeFrom)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.Arrays.letter a n = letter a n := rfl\n\n/-- The loop writes the text of the bytes from place `i` on after `out`. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (input : ByteArray) (i : Nat)\n    (out : ByteArray) :\n    (encodeFrom a input i out).data.toList =\n      out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop i)) := by\n  fun_induction encodeFrom a input i out with\n  | case1 i out h n out1 out2 out3 out4\n    ih =>\n    have h' : i + 2 < input.data.toList.length := h\n    rw [ih, List.drop_eq_getElem_cons (i := i) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega), encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, ByteArray.data_push, n, out1, out2, out3, out4,\n      ByteArray.getElem_eq_getElem_data]\n  | case2 i out h0 h n out1 out2\n    out3 =>\n    have h' : i + 1 < input.data.toList.length := h\n    have h1 : input.data.toList.length ≤ i + 1 + 1 := Nat.le_of_not_lt h0\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_nil_of_le h1, encodeWith_two]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case3 i out h0 h1 h n out1 out2\n    out3 =>\n    have h' : i < input.data.toList.length := h\n    have h2 : input.data.toList.length ≤ i + 1 := Nat.le_of_not_lt h1\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le h2, encodeWith_one]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case4 i out h0 h1\n    h =>\n    have h' : input.data.toList.length ≤ i := Nat.le_of_not_lt h\n    rw [List.drop_eq_nil_of_le h', bytes_nil, List.append_nil]\n\ntheorem encode :\n    Steps.Base64.Encode.Arrays.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode :=\n  encoder_of fun input => encodeFrom_eq standard_ascii input 0 ByteArray.empty\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Arrays.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=\n  encoder_of fun input => encodeFrom_eq url_ascii input 0 ByteArray.empty\n\nend StepsProof.Base64.Encode.Arrays\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Arrays.encode",
       "module": "base64.encode",
       "proof": "StepsProof.Base64.Encode.Arrays.encode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "03f051cc7fe8194f18c72d9370500871ab87a8c6f9ba3470b1333846ebd7aaf5",
       "phase1_export": "d3ea4e4b4eae18e1b99afbbff2a1203d2cfb6bdc6ade1f41600862a4f02c8807",
       "proof_sources": "e5b57a7aa39d91edef66d09ff2a06a120f2600568d051b3201400c727b2336c7",
       "solution_export": "7525f9739b668046fc3a4a1a26c8cb965987396b0d320abede91df41bb303c72",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Arrays.encode = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Arrays.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Encode/Arrays.lean"
      ],
      "text": "[modules.\"base64.encode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Arrays\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Encode.Arrays\",\n]\nimpl = \"Steps.Base64.Encode.Arrays.encode\"\nproof = \"StepsProof.Base64.Encode.Arrays.encode\"\n"
     },
     "measured": {
      "times": {
       "32": {
        "text": "0.203",
        "least": "0.201",
        "most": "0.207",
        "used": "0.203",
        "ns": 203.3,
        "each": [
         201.9,
         206.7,
         200.5,
         206.5,
         204.0,
         203.2,
         203.2,
         203.4
        ],
        "change": "about 3.5 times as fast as the step before"
       },
       "3000": {
        "text": "11.6",
        "least": "11.5",
        "most": "11.7",
        "used": "11.6",
        "ns": 11600.0,
        "each": [
         11550.0,
         11700.0,
         11610.0,
         11630.0,
         11580.0,
         11530.0,
         11700.0,
         11550.0
        ],
        "change": "about 5.4 times as fast as the step before"
       },
       "300001": {
        "text": "1.17",
        "least": "1.16",
        "most": "1.17",
        "used": "1.17",
        "ns": 1166000.0,
        "each": [
         1165000.0,
         1169000.0,
         1159000.0,
         1167000.0,
         1174000.0,
         1174000.0,
         1164000.0,
         1159000.0
        ],
        "change": "about 7.2 times as fast as the step before"
       },
       "12000000": {
        "text": "46.9",
        "least": "46.9",
        "most": "47.0",
        "used": "46.9",
        "ns": 46910000.0,
        "each": [
         46910000.0,
         46870000.0,
         46930000.0,
         46940000.0,
         46900000.0,
         46990000.0,
         46920000.0,
         46870000.0
        ],
        "change": ""
       }
      },
      "memory": {
       "300001": {
        "text": "0.922",
        "kib": 944,
        "less": true
       },
       "12000000": {
        "text": "31.3",
        "kib": 32096
       }
      }
     }
    },
    {
     "slug": "reserve",
     "shape": "abi",
     "title": "Ask for the memory once",
     "idea": "The size of the input gives the size of the text: four characters for every three bytes, rounded up. Ask for this memory at the start.",
     "why": "An array that grows moves to a larger block of memory each time it is full. During the copy, both blocks are in use. An array with reserved memory never moves.",
     "learn": "The size of the result, before there is a result",
     "program": {
      "file": "steps/Steps/Base64/Encode/Reserve.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\n/-- Ask once for the memory of the whole text: four bytes for every three, rounded up. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  encodeFrom alphabet input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input\n\nend Steps.Base64.Encode.Reserve\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\n/-- Ask once for the memory of the whole text: four bytes for every three, rounded up. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  encodeFrom alphabet input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input",
      "lines": 30
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Reserve.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Reserve\nimport StepsProof.Base64.Bytes\n\nnamespace StepsProof.Base64.Encode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Reserve (encodeFrom)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.Reserve.letter a n = letter a n := rfl\n\n/-- The loop writes the text of the bytes from place `i` on after `out`. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (input : ByteArray) (i : Nat)\n    (out : ByteArray) :\n    (encodeFrom a input i out).data.toList =\n      out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop i)) := by\n  fun_induction encodeFrom a input i out with\n  | case1 i out h n out1 out2 out3 out4\n    ih =>\n    have h' : i + 2 < input.data.toList.length := h\n    rw [ih, List.drop_eq_getElem_cons (i := i) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega), encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, ByteArray.data_push, n, out1, out2, out3, out4,\n      ByteArray.getElem_eq_getElem_data]\n  | case2 i out h0 h n out1 out2\n    out3 =>\n    have h' : i + 1 < input.data.toList.length := h\n    have h1 : input.data.toList.length ≤ i + 1 + 1 := Nat.le_of_not_lt h0\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_nil_of_le h1, encodeWith_two]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case3 i out h0 h1 h n out1 out2\n    out3 =>\n    have h' : i < input.data.toList.length := h\n    have h2 : input.data.toList.length ≤ i + 1 := Nat.le_of_not_lt h1\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le h2, encodeWith_one]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case4 i out h0 h1\n    h =>\n    have h' : input.data.toList.length ≤ i := Nat.le_of_not_lt h\n    rw [List.drop_eq_nil_of_le h', bytes_nil, List.append_nil]\n\ntheorem encode :\n    Steps.Base64.Encode.Reserve.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode :=\n  encoder_of fun input => encodeFrom_eq standard_ascii input 0 _\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Reserve.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=\n  encoder_of fun input => encodeFrom_eq url_ascii input 0 _\n\nend StepsProof.Base64.Encode.Reserve\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Reserve.encode",
       "module": "base64.encode",
       "proof": "StepsProof.Base64.Encode.Reserve.encode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "f36d13fbfa8c6f3e92e95aed0ea5b8908bd84d396e623645e0456e92af000a33",
       "phase1_export": "b8ce974102a4b2f9d81a9a5d85b3d212512e2d5f246666ade5c08409585ed3a5",
       "proof_sources": "885f8ab998534fb704194836879180844d0b6373f5f1ab67c92f206237401db9",
       "solution_export": "8648bb60ed94ccff91b665197ccef0b8001a3a96af3651d0171b02dd454efc83",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Reserve.encode = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Reserve.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Encode/Reserve.lean"
      ],
      "text": "[modules.\"base64.encode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Reserve\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Encode.Reserve\",\n]\nimpl = \"Steps.Base64.Encode.Reserve.encode\"\nproof = \"StepsProof.Base64.Encode.Reserve.encode\"\n"
     },
     "measured": {
      "times": {
       "32": {
        "text": "0.135",
        "least": "0.133",
        "most": "0.135",
        "used": "0.135",
        "ns": 134.7,
        "each": [
         134.2,
         134.7,
         134.9,
         134.3,
         134.7,
         135.2,
         135.3,
         133.3
        ],
        "change": "about 1.5 times as fast as the step before",
        "near": true
       },
       "3000": {
        "text": "10.0",
        "least": "10.0",
        "most": "10.1",
        "used": "10.0",
        "ns": 10040.0,
        "each": [
         10070.0,
         10020.0,
         10060.0,
         10050.0,
         10030.0,
         10060.0,
         10030.0,
         10020.0
        ],
        "change": "about 1.2 times as fast as the step before"
       },
       "300001": {
        "text": "1.11",
        "least": "1.11",
        "most": "1.12",
        "used": "1.11",
        "ns": 1112000.0,
        "each": [
         1112000.0,
         1112000.0,
         1110000.0,
         1115000.0,
         1111000.0,
         1114000.0,
         1117000.0,
         1112000.0
        ],
        "change": "no clear difference from the step before"
       },
       "12000000": {
        "text": "44.5",
        "least": "44.4",
        "most": "44.7",
        "used": "44.5",
        "ns": 44530000.0,
        "each": [
         44570000.0,
         44450000.0,
         44490000.0,
         44530000.0,
         44420000.0,
         44530000.0,
         44680000.0,
         44560000.0
        ],
        "change": "no clear difference from the step before"
       }
      },
      "memory": {
       "300001": {
        "text": "0.383",
        "kib": 392,
        "less": true
       },
       "12000000": {
        "text": "15.3",
        "kib": 15632,
        "less": true
       }
      }
     }
    },
    {
     "slug": "words",
     "shape": "abi",
     "title": "Small pieces, small places",
     "idea": "Read the input in pieces of at most 49,152 bytes. Each place in a piece then fits in 32 bits, and the program computes it with the processor's own arithmetic.",
     "why": "A natural number in Lean can have any size, so the program checks its size before each calculation. A 32-bit number needs no such check. The next step builds on these places.",
     "learn": "Pieces of whole three-byte groups: their texts join without a gap",
     "program": {
      "file": "steps/Steps/Base64/Encode/Words.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- Encode the whole three-byte groups of a piece from place `i` on, and add the text to `out`. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) out\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => encodeFrom alphabet (pieceOf input k) 0 out)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input\n\nend Steps.Base64.Encode.Words\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- Encode the whole three-byte groups of a piece from place `i` on, and add the text to `out`. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) out\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => encodeFrom alphabet (pieceOf input k) 0 out)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input",
      "lines": 45
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Words.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Words\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Words (Piece encodeFrom encodeWhole pieceOf)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.Words.letter a n = letter a n := rfl\n\n/-- The loop writes the text of the whole groups from place `i` on after `out`. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i : UInt32)\n    (out : ByteArray) :\n    (encodeFrom a piece i out).data.toList =\n      out.data.toList ++ bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom a piece i out with\n  | case1 i out h n out1 out2 out3 out4 small next\n    ih =>\n    rw [ih, show (i + 3).toNat = i.toNat + 3 by omega, drop_three (i := i.toNat) (by omega),\n      triples_next, encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, n, out1, out2, out3, out4, ByteArray.data_push,\n      ByteArray.getElem_eq_getElem_data]\n  | case2 i out h =>\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole a = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  refine encoder_pieces (lastNumber_eq ascii input (by omega)) (fun out k => ?_) rfl\n  rw [encodeFrom_eq ascii]\n  show _ ++ bytesOf (encodeWith a (triples (List.drop 0 (pieceOf input k).val.data.toList))) = _\n  rw [List.drop_zero, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.Words.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Words.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.Words\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Words.encode",
       "module": "base64.encode",
       "proof": "StepsProof.Base64.Encode.Words.encode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "8f62004253c73a5a7d5ee1d6aea29020b934aadc062be136ddcc479e40b35238",
       "phase1_export": "a024ddfaf3c8e9c001a44bc5a6876f46a8a2f8af24c4cfc382bd4925be7475dc",
       "proof_sources": "31439e2287c85b101c300beb460158b6bf1ac3239a86785a702ad15ea8c832da",
       "solution_export": "08bcfe344439b83ca1b57be1f5039a573d02cfb68b88d53139139d94512cbf93",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Words.encode = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Words.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/Words.lean"
      ],
      "text": "[modules.\"base64.encode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Words\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.Words\",\n]\nimpl = \"Steps.Base64.Encode.Words.encode\"\nproof = \"StepsProof.Base64.Encode.Words.encode\"\n"
     },
     "measured": {
      "times": {
       "32": {
        "text": "0.160",
        "least": "0.158",
        "most": "0.169",
        "used": "0.160",
        "ns": 160.3,
        "each": [
         160.9,
         160.5,
         160.1,
         158.1,
         161.2,
         160.0,
         168.7,
         158.1
        ],
        "change": "about 1.2 times as long as the step before"
       },
       "3000": {
        "text": "8.60",
        "least": "8.53",
        "most": "9.16",
        "used": "8.60",
        "ns": 8599.0,
        "each": [
         8562.0,
         8586.0,
         8621.0,
         8611.0,
         8613.0,
         9161.0,
         8545.0,
         8529.0
        ],
        "change": "no clear difference from the step before"
       },
       "300001": {
        "text": "1.05",
        "least": "1.05",
        "most": "1.06",
        "used": "1.05",
        "ns": 1052000.0,
        "each": [
         1056000.0,
         1049000.0,
         1048000.0,
         1050000.0,
         1053000.0,
         1052000.0,
         1056000.0,
         1054000.0
        ],
        "change": "no clear difference from the step before"
       },
       "12000000": {
        "text": "42.6",
        "least": "42.5",
        "most": "200",
        "used": "42.6",
        "ns": 42640000.0,
        "each": [
         42550000.0,
         42620000.0,
         199700000.0,
         42660000.0,
         42600000.0,
         42590000.0,
         42690000.0,
         200200000.0
        ],
        "change": "",
        "apart": "this",
        "unsteady": true
       }
      },
      "memory": {
       "300001": {
        "text": "0.445",
        "kib": 456
       }
      }
     }
    },
    {
     "slug": "inplace",
     "shape": "abi",
     "title": "Write into an array of the final size",
     "idea": "For each piece, first make an array of the final size. Then write each symbol to its place.",
     "why": "To add a byte at the end of an array, the program looks for free space and changes the size of the array. To write to a place that is there already, it does neither.",
     "learn": "A second place that moves through the result",
     "program": {
      "file": "steps/Steps/Base64/Encode/InPlace.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) (j + 4)\n      (write out j (letter alphabet (n / 262144)) (letter alphabet (n / 4096))\n        (letter alphabet (n / 64)) (letter alphabet n) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (alphabet : Vector Char 64) (piece : Piece) : ByteArray :=\n  encodeFrom alphabet piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece alphabet (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input\n\nend Steps.Base64.Encode.InPlace\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) (j + 4)\n      (write out j (letter alphabet (n / 262144)) (letter alphabet (n / 4096))\n        (letter alphabet (n / 64)) (letter alphabet n) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (alphabet : Vector Char 64) (piece : Piece) : ByteArray :=\n  encodeFrom alphabet piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece alphabet (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input",
      "lines": 57
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/InPlace.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.InPlace\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.InPlace (Piece blank encodeFrom encodePiece encodeWhole pieceOf write)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.InPlace.letter a n = letter a n := rfl\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).data.toList =\n      (((out.data.toList.set j.toNat w).set (j.toNat + 1) x).set (j.toNat + 2) y).set (j.toNat + 3)\n        z := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).size = out.size := by\n  show (write out j w x y z h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the text of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i j : UInt32)\n    (out : ByteArray) (size : out.size = j.toNat + 4 * ((piece.val.size - i.toNat) / 3))\n    (few : out.size ≤ 65536) :\n    (encodeFrom a piece i j out).data.toList =\n      out.data.toList.take j.toNat ++\n        bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom a piece i j out with\n  | case1 i j out h n small next\n    ih =>\n    have next' : (j + 4).toNat = (j.toNat + 4) % 4294967296 := rfl\n    have room : j.toNat + 4 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 3).toNat = i.toNat + 3 by omega, show (j + 4).toNat = j.toNat + 4 by omega,\n      write_eq, take_set_four room, drop_three (i := i.toNat) (by omega), triples_next,\n      encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, n, ByteArray.getElem_eq_getElem_data]\n  | case2 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil, List.take_of_length_le full]\n\ntheorem blank_size {piece : ByteArray} {groups : Nat} (h : 3 * groups ≤ piece.size) :\n    (blank piece groups).size = 4 * groups := by\n  have first := copy_size (dest := ByteArray.emptyWithCapacity (4 * groups)) (size := 0) rfl h\n  rw [blank]\n  dsimp only\n  rw [copy_size (first.trans (Nat.zero_add _)) (by omega)]\n  omega\n\n/-- The text of a piece. -/\ntheorem encodePiece_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) :\n    (encodePiece a piece).data.toList = bytesOf (encodeWith a (triples piece.val.data.toList)) := by\n  have small := piece.property\n  have size := blank_size (piece := piece.val) (groups := piece.val.size / 3) (by omega)\n  rw [encodePiece,\n    encodeFrom_eq ascii piece 0 0 _\n      (by\n        rw [size]\n        show _ = 0 + 4 * ((piece.val.size - 0) / 3)\n        omega)\n      (by omega)]\n  show List.take 0 _ ++ bytesOf (encodeWith a (triples (List.drop 0 _))) = _\n  rw [List.take_zero, List.drop_zero, List.nil_append]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole a = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  refine encoder_pieces (lastNumber_eq ascii input (by omega)) (fun out k => ?_) rfl\n  rw [ByteArray.data_append, Array.toList_append, encodePiece_eq ascii, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.InPlace.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.InPlace.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.InPlace\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.InPlace.encode",
       "module": "base64.encode",
       "proof": "StepsProof.Base64.Encode.InPlace.encode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "d5dbe01de4ef937726dbd5bfc0f44242130d604ba8077eab636953173b62e68a",
       "phase1_export": "b7684dbd7502f76c97dd1081fdc4b45a85350e71768ab3e3dd76a7f68d0b768f",
       "proof_sources": "1102c8378c23eb12d75978bcc4cd25d37daa5787b1190494781d3e2b1e4dd179",
       "solution_export": "d32b61648ced18d6e49db3a1d1f57b27897743330062d27eee3dcfd0e57775b8",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.InPlace.encode = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/InPlace.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/InPlace.lean"
      ],
      "text": "[modules.\"base64.encode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.InPlace\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.InPlace\",\n]\nimpl = \"Steps.Base64.Encode.InPlace.encode\"\nproof = \"StepsProof.Base64.Encode.InPlace.encode\"\n"
     },
     "measured": {
      "times": {
       "32": {
        "text": "0.131",
        "least": "0.129",
        "most": "0.134",
        "used": "0.131",
        "ns": 131.1,
        "each": [
         130.2,
         132.9,
         131.9,
         133.6,
         129.9,
         128.7,
         129.8,
         133.2
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true
       },
       "3000": {
        "text": "3.03",
        "least": "3.02",
        "most": "3.04",
        "used": "3.03",
        "ns": 3031.0,
        "each": [
         3026.0,
         3020.0,
         3023.0,
         3030.0,
         3033.0,
         3040.0,
         3041.0,
         3041.0
        ],
        "change": "about 2.8 times as fast as the step before"
       },
       "300001": {
        "text": "0.307",
        "least": "0.306",
        "most": "0.314",
        "used": "0.307",
        "ns": 307300.0,
        "each": [
         308300.0,
         307400.0,
         307300.0,
         306200.0,
         307200.0,
         313800.0,
         306400.0,
         305800.0
        ],
        "change": "about 3.4 times as fast as the step before"
       },
       "12000000": {
        "text": "13.0",
        "least": "12.9",
        "most": "13.0",
        "used": "13.0",
        "ns": 12960000.0,
        "each": [
         13050000.0,
         12970000.0,
         12920000.0,
         12950000.0,
         12930000.0,
         12970000.0,
         12980000.0,
         12940000.0
        ],
        "change": "",
        "apart": "before"
       }
      },
      "memory": {
       "300001": {
        "text": "0.520",
        "kib": 532
       }
      }
     }
    },
    {
     "slug": "table",
     "shape": "abi",
     "title": "A table with a place for every byte",
     "idea": "Repeat the 64 symbols four times in a table of 256 places, one for each byte. Then compute with single bytes: a number past 255 starts again at zero, and its place still has the right symbol.",
     "why": "The program no longer joins three bytes into one number, and no longer takes a remainder for each symbol. A symbol needs one or two bytes and one look into the table.",
     "learn": "Bytes that start again at zero after 255, and a proof that every byte is a place in the table",
     "program": {
      "file": "steps/Steps/Base64/Encode/Table.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece letters (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole (lettersOf standard) input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole (lettersOf url) input\n\nend Steps.Base64.Encode.Table\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece letters (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole (lettersOf standard) input",
      "lines": 60
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Table.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Table\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Table (Piece blank encodeFrom encodePiece encodeWhole lettersOf pieceOf\n  write)\n\ntheorem letter_eq (a : Vector Char 64) (n : UInt8) :\n    Steps.Base64.Encode.Table.letter (lettersOf a) n = letter a n.toNat := read_ofFn _ _ n.toNat_lt\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).data.toList =\n      (((out.data.toList.set j.toNat w).set (j.toNat + 1) x).set (j.toNat + 2) y).set (j.toNat + 3)\n        z := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).size = out.size := by\n  show (write out j w x y z h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the text of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i j : UInt32)\n    (out : ByteArray) (size : out.size = j.toNat + 4 * ((piece.val.size - i.toNat) / 3))\n    (few : out.size ≤ 65536) :\n    (encodeFrom (lettersOf a) piece i j out).data.toList =\n      out.data.toList.take j.toNat ++\n        bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom (lettersOf a) piece i j out with\n  | case1 i j out h x y z small next\n    ih =>\n    have next' : (j + 4).toNat = (j.toNat + 4) % 4294967296 := rfl\n    have room : j.toNat + 4 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 3).toNat = i.toNat + 3 by omega, show (j + 4).toNat = j.toNat + 4 by omega,\n      write_eq, take_set_four room, drop_three (i := i.toNat) (by omega), triples_next,\n      bytes_three ascii]\n    simp [x, y, z, letter_eq, ByteArray.getElem_eq_getElem_data]\n  | case2 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil, List.take_of_length_le full]\n\ntheorem blank_size {piece : ByteArray} {groups : Nat} (h : 3 * groups ≤ piece.size) :\n    (blank piece groups).size = 4 * groups := by\n  have first := copy_size (dest := ByteArray.emptyWithCapacity (4 * groups)) (size := 0) rfl h\n  rw [blank]\n  dsimp only\n  rw [copy_size (first.trans (Nat.zero_add _)) (by omega)]\n  omega\n\n/-- The text of a piece. -/\ntheorem encodePiece_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) :\n    (encodePiece (lettersOf a) piece).data.toList =\n      bytesOf (encodeWith a (triples piece.val.data.toList)) := by\n  have small := piece.property\n  have size := blank_size (piece := piece.val) (groups := piece.val.size / 3) (by omega)\n  rw [encodePiece,\n    encodeFrom_eq ascii piece 0 0 _\n      (by\n        rw [size]\n        show _ = 0 + 4 * ((piece.val.size - 0) / 3)\n        omega)\n      (by omega)]\n  show List.take 0 _ ++ bytesOf (encodeWith a (triples (List.drop 0 _))) = _\n  rw [List.take_zero, List.drop_zero, List.nil_append]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole (lettersOf a) = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  refine encoder_pieces (lastText_eq ascii (letter_eq a) input (by omega)) (fun out k => ?_) rfl\n  rw [ByteArray.data_append, Array.toList_append, encodePiece_eq ascii, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.Table.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Table.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.Table\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Table.encode",
       "module": "base64.encode",
       "proof": "StepsProof.Base64.Encode.Table.encode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "7404fed52022aedd4f10cd2d5e6ef4a879ac47f17d1735e931dee08b2f2be8d9",
       "phase1_export": "c3c8a41bfa343d7f979c1d1beb261c3664802339aba0b914d1b0ab2884e0401f",
       "proof_sources": "56e884bc9770ccd7d24996731b6d82924ae14def2a4505262edb331d0bd9bc4e",
       "solution_export": "9aefdf39acd3b83241ad93621ce1dbb2ca5b385e1aecdf2edd2642d5a8936547",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Table.encode = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Table.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/Table.lean"
      ],
      "text": "[modules.\"base64.encode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Table\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.Table\",\n]\nimpl = \"Steps.Base64.Encode.Table.encode\"\nproof = \"StepsProof.Base64.Encode.Table.encode\"\n"
     },
     "measured": {
      "times": {
       "32": {
        "text": "0.139",
        "least": "0.138",
        "most": "0.174",
        "used": "0.139",
        "ns": 139.1,
        "each": [
         143.4,
         173.8,
         143.2,
         138.4,
         138.5,
         139.5,
         138.7,
         138.7
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "3000": {
        "text": "2.41",
        "least": "2.41",
        "most": "2.42",
        "used": "2.41",
        "ns": 2411.0,
        "each": [
         2409.0,
         2416.0,
         2406.0,
         2412.0,
         2416.0,
         2421.0,
         2408.0,
         2408.0
        ],
        "change": "about 1.3 times as fast as the step before",
        "near": true
       },
       "300001": {
        "text": "0.245",
        "least": "0.244",
        "most": "0.247",
        "used": "0.245",
        "ns": 244800.0,
        "each": [
         244100.0,
         246100.0,
         244100.0,
         246800.0,
         245400.0,
         245600.0,
         243700.0,
         244300.0
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "12000000": {
        "text": "10.5",
        "least": "10.3",
        "most": "10.6",
        "used": "10.5",
        "ns": 10490000.0,
        "each": [
         10560000.0,
         10580000.0,
         10420000.0,
         10420000.0,
         10550000.0,
         10300000.0,
         10600000.0,
         10330000.0
        ],
        "change": "about 1.2 times as fast as the step before"
       }
      },
      "memory": {
       "300001": {
        "text": "0.520",
        "kib": 532
       }
      }
     }
    },
    {
     "slug": "tasks",
     "shape": "abi",
     "title": "Pieces at the same time",
     "idea": "Encode each full piece in a task of its own, and the last piece in the program itself. Join the results in their order.",
     "why": "The tasks can run on several processor cores at the same time. To start a task is extra work, so an input smaller than one piece starts none.",
     "learn": "Tasks that run at the same time and still give one fixed result",
     "program": {
      "file": "steps/Steps/Base64/Encode/Tasks.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself encodes the last\npiece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let count := input.size / 49152\n  let tasks :=\n    (List.range count).map fun k => Task.spawn fun _ => encodePiece letters (pieceOf input k)\n  let rest := encodePiece letters (pieceOf input count)\n  let out :=\n    tasks.foldl (fun out task => out ++ task.get)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) (out ++ rest)\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole (lettersOf standard) input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole (lettersOf url) input\n\nend Steps.Base64.Encode.Tasks\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself encodes the last\npiece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let count := input.size / 49152\n  let tasks :=\n    (List.range count).map fun k => Task.spawn fun _ => encodePiece letters (pieceOf input k)\n  let rest := encodePiece letters (pieceOf input count)\n  let out :=\n    tasks.foldl (fun out task => out ++ task.get)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) (out ++ rest)\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole (lettersOf standard) input",
      "lines": 63
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Tasks.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Tasks\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Tasks (Piece blank encodeFrom encodePiece encodeWhole lettersOf pieceOf\n  write)\n\ntheorem letter_eq (a : Vector Char 64) (n : UInt8) :\n    Steps.Base64.Encode.Tasks.letter (lettersOf a) n = letter a n.toNat := read_ofFn _ _ n.toNat_lt\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).data.toList =\n      (((out.data.toList.set j.toNat w).set (j.toNat + 1) x).set (j.toNat + 2) y).set (j.toNat + 3)\n        z := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).size = out.size := by\n  show (write out j w x y z h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the text of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i j : UInt32)\n    (out : ByteArray) (size : out.size = j.toNat + 4 * ((piece.val.size - i.toNat) / 3))\n    (few : out.size ≤ 65536) :\n    (encodeFrom (lettersOf a) piece i j out).data.toList =\n      out.data.toList.take j.toNat ++\n        bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom (lettersOf a) piece i j out with\n  | case1 i j out h x y z small next\n    ih =>\n    have next' : (j + 4).toNat = (j.toNat + 4) % 4294967296 := rfl\n    have room : j.toNat + 4 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 3).toNat = i.toNat + 3 by omega, show (j + 4).toNat = j.toNat + 4 by omega,\n      write_eq, take_set_four room, drop_three (i := i.toNat) (by omega), triples_next,\n      bytes_three ascii]\n    simp [x, y, z, letter_eq, ByteArray.getElem_eq_getElem_data]\n  | case2 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil, List.take_of_length_le full]\n\ntheorem blank_size {piece : ByteArray} {groups : Nat} (h : 3 * groups ≤ piece.size) :\n    (blank piece groups).size = 4 * groups := by\n  have first := copy_size (dest := ByteArray.emptyWithCapacity (4 * groups)) (size := 0) rfl h\n  rw [blank]\n  dsimp only\n  rw [copy_size (first.trans (Nat.zero_add _)) (by omega)]\n  omega\n\n/-- The text of a piece. -/\ntheorem encodePiece_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) :\n    (encodePiece (lettersOf a) piece).data.toList =\n      bytesOf (encodeWith a (triples piece.val.data.toList)) := by\n  have small := piece.property\n  have size := blank_size (piece := piece.val) (groups := piece.val.size / 3) (by omega)\n  rw [encodePiece,\n    encodeFrom_eq ascii piece 0 0 _\n      (by\n        rw [size]\n        show _ = 0 + 4 * ((piece.val.size - 0) / 3)\n        omega)\n      (by omega)]\n  show List.take 0 _ ++ bytesOf (encodeWith a (triples (List.drop 0 _))) = _\n  rw [List.take_zero, List.drop_zero, List.nil_append]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole (lettersOf a) = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  rw [encodeWhole]\n  dsimp only\n  rw [tasks_append fun k => encodePiece (lettersOf a) (pieceOf input k)]\n  refine encoder_pieces (lastText_eq ascii (letter_eq a) input (by omega)) (fun out k => ?_) rfl\n  rw [ByteArray.data_append, Array.toList_append, encodePiece_eq ascii, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.Tasks.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Tasks.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.Tasks\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Tasks.encode",
       "module": "base64.encode",
       "proof": "StepsProof.Base64.Encode.Tasks.encode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "6acec73b05467cd649aabe79d2a93a16acdb641eb388e55e4b74827ccf6b0d97",
       "phase1_export": "b955d3704977b018a83f53edbf7ac8c870c20dcc7a5694447a76d24458893ed0",
       "proof_sources": "ebdff461fc07c6392efb797517485119e24d60f52f976b6a31f5c7be0ef44795",
       "solution_export": "8e1187b0066a28862d4314f97742f193c5d2fd83a94ff118857050df6c466ff8",
       "spec_closure": "f1b6f57cdb9a293d3105f34efe42f96cf342f0927942d8dd53b5c7601c7db978"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Tasks.encode = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Tasks.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/Tasks.lean"
      ],
      "text": "[modules.\"base64.encode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Tasks\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.Tasks\",\n]\nimpl = \"Steps.Base64.Encode.Tasks.encode\"\nproof = \"StepsProof.Base64.Encode.Tasks.encode\"\n"
     },
     "measured": {
      "times": {
       "32": {
        "text": "0.127",
        "least": "0.125",
        "most": "0.163",
        "used": "0.127",
        "ns": 127.0,
        "each": [
         126.6,
         162.6,
         125.6,
         128.2,
         127.5,
         125.5,
         124.8,
         132.5
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "3000": {
        "text": "2.41",
        "least": "2.39",
        "most": "2.43",
        "used": "2.41",
        "ns": 2406.0,
        "each": [
         2393.0,
         2421.0,
         2431.0,
         2398.0,
         2402.0,
         2409.0,
         2427.0,
         2397.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "300001": {
        "text": "0.213",
        "least": "0.210",
        "most": "0.218",
        "used": "0.561",
        "ns": 213100.0,
        "each": [
         215400.0,
         217900.0,
         209800.0,
         212200.0,
         213900.0,
         212300.0,
         210800.0,
         216300.0
        ],
        "change": "about 1.1 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       },
       "12000000": {
        "text": "5.15",
        "least": "5.08",
        "most": "5.27",
        "used": "20.1",
        "ns": 5147000.0,
        "each": [
         5137000.0,
         5147000.0,
         5147000.0,
         5150000.0,
         5267000.0,
         5138000.0,
         5189000.0,
         5084000.0
        ],
        "change": "about 2.0 times as fast as the step before",
        "several": true
       }
      },
      "memory": {
       "300001": {
        "text": "1.00",
        "kib": 1024
       }
      }
     }
    }
   ],
   "retired": []
  },
  {
   "id": "base64.decode",
   "version": "1.1.0",
   "current": "1.1.0",
   "older": [
    "1.0.0"
   ],
   "title": "Decode base64 text to bytes",
   "short": "The decoder turns base64 text back into bytes, and refuses every other text.",
   "standard": "RFC 4648, section 4",
   "link": "https://www.rfc-editor.org/rfc/rfc4648.html#section-4",
   "type": "List Char → Option (List UInt8)",
   "module": "Fvdep.Base64.Decode.V1_1_0",
   "file": "Fvdep/Base64/Decode/V1_1_0.lean",
   "bytesForm": "Fvdep.Abi.V1_0_0.decoder",
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is a decoder correct?",
      "doc": "A correct decoder returns `bytes` exactly when the text is the base64 text of `bytes`. It refuses every other text.",
      "head": "def Correct (decode : List Char → Option (List UInt8)) : Prop :=",
      "file": "Fvdep/Base64/Decode/V1_1_0.lean",
      "line": 11,
      "rows": [
       {
        "says": "A decoder is correct when it returns a list of bytes exactly when the text is the base64 text of that list. It refuses every other text. The alphabet is the standard one: A to Z, a to z, 0 to 9, + and /.",
        "lean": "∀ text bytes, decode text = some bytes ↔ IsBase64 standard text bytes",
        "needs": []
       }
      ],
      "uses": [
       "IsBase64",
       "standard"
      ]
     },
     {
      "name": "IsBase64",
      "lead": "A text is the base64 text of a list of bytes when all of this is true.",
      "doc": "`text` is the base64 text of `bytes`. The bits of the bytes, with as few zeros as possible after them, make groups of six. Each group gives one symbol of the alphabet. As few `=` signs as possible after the symbols make the length a multiple of four.",
      "head": "def IsBase64 (alphabet : Vector Char 64) (text : List Char) (bytes : List UInt8) : Prop :=",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 25,
      "rows": [
       {
        "says": "There is a list of groups of six bits, a number of zeros and a number of = signs, as follows. The list can be empty, and both numbers can be 0.",
        "lean": "∃ (groups : List (BitVec 6)) (zeros pads : Nat),",
        "needs": []
       },
       {
        "says": "Write each byte as eight bits, the highest bit first, in the order of the input. Add the zeros at the end. Read this row of bits in groups of six, the highest bit first.",
        "lean": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false ∧",
        "needs": [
         {
          "part": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TR=="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.bits",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more zeros than the last group needs: fewer than six.",
        "lean": "zeros < 6 ∧",
        "needs": [
         {
          "part": "zeros < 6",
          "if": "With `zeros ≤ 6`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFuA==="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.zeros",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Each group is a number from 0 to 63. Write the symbol at that place in the alphabet. The text is these symbols, then the = signs, and nothing else.",
        "lean": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '=' ∧",
        "needs": [
         {
          "part": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '='",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ=A"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.text",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "The number of characters in the text is a multiple of four.",
        "lean": "text.length % 4 = 0 ∧",
        "needs": [
         {
          "part": "text.length % 4 = 0",
          "if": "Without this part",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.length",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more = signs than this needs: fewer than four.",
        "lean": "pads < 4",
        "needs": [
         {
          "part": "pads < 4",
          "if": "With `pads ≤ 4`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFu===="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.pads",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       }
      ],
      "uses": [
       "bits"
      ]
     }
    ],
    "bytes": [
     {
      "name": "CorrectBytes",
      "lead": "When is a decoder over byte arrays correct?",
      "doc": "The same statement for a program over byte arrays: its input is the text in UTF-8. It also refuses an input that is not UTF-8.",
      "head": "def CorrectBytes (decode : ByteArray → Option ByteArray) : Prop :=",
      "file": "Fvdep/Base64/Decode/V1_1_0.lean",
      "line": 16,
      "rows": [
       {
        "says": "A program over byte arrays is correct when it returns an array of bytes exactly when the input is a text in UTF-8 and this text is the base64 text of that array. It refuses every other input.",
        "lean": "∀ input output, decode input = some output ↔ ∃ text : String, input = text.toUTF8 ∧ IsBase64 standard text.toList output.data.toList",
        "needs": []
       }
      ],
      "uses": [
       "IsBase64",
       "standard"
      ]
     }
    ],
    "words": [
     {
      "name": "standard",
      "doc": "§4, Table 1: the symbols for 0 to 63, in order.",
      "lean": "def standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 14
     },
     {
      "name": "bits",
      "doc": "The bits of `x`, the highest first.",
      "lean": "def bits {width : Nat} (x : BitVec width) : List Bool := List.ofFn x.getMsb",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 22
     }
    ]
   },
   "about": [
    "`base64.decode@1.1.0`: RFC 4648 §4, the standard alphabet. `Correct` is the statement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is.",
    "What a base64 text is, from RFC 4648: §4 (the standard alphabet) and §5 (the alphabet for URLs and file names). `IsBase64` is the whole statement. The two alphabets and `bits` stand above it. The programs below it are the simplest ones that follow it.",
    "A text holds symbols of its alphabet, then the `=` signs that it needs (§3.2), and nothing else: no line breaks (§3.1) and no other characters (§3.3). The bits that hold no data are zeros. The RFC lets a decoder refuse other bits there (§3.5), and this contract refuses them. So in each alphabet, each list of bytes has exactly one text.",
    "Shared by `base64.encode`, `base64.decode`, `base64.encode_url` and `base64.decode_url` 1.1.0."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `decode` for every input.",
     "lean": "∀ f, Correct f ↔ f = decode",
     "file": "Fvdep/Base64/Decode/V1_1_0.lean",
     "line": 27,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/Decode/V1_1_0.lean",
      "line": 11
     }
    },
    {
     "name": "oneResultBytes",
     "says": "A program over byte arrays is correct exactly when it reads its input as a text in UTF-8 and gives the same result as `decode`, for every input. It refuses an input that is not UTF-8.",
     "lean": "∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.decoder decode",
     "file": "Fvdep/Base64/Decode/V1_1_0.lean",
     "line": 30,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/Decode/V1_1_0.lean",
      "line": 13
     }
    }
   ],
   "examples": [
    {
     "given": [
      {
       "kind": "text",
       "text": ""
      }
     ],
     "answer": {
      "kind": "bytes",
      "hex": ""
     },
     "note": "The empty text gives no bytes."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "TWFu"
      }
     ],
     "answer": {
      "kind": "bytes",
      "hex": "4D 61 6E",
      "text": "Man"
     },
     "note": "Four symbols give three bytes."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "TQ=="
      }
     ],
     "answer": {
      "kind": "bytes",
      "hex": "4D",
      "text": "M"
     },
     "note": "Two symbols and two = signs give one byte."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "TQ"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "The = signs are missing."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "TR=="
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "The last symbol has bits that hold no data, and they are not zeros."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "TWFu\n"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "A line end is not a symbol."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "TQ=A"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "A symbol follows an = sign."
    }
   ],
   "figure": {
    "kind": "bits",
    "back": true,
    "bytes": [
     {
      "kind": "bytes",
      "hex": "4D",
      "text": "M"
     },
     {
      "kind": "bytes",
      "hex": "61",
      "text": "a"
     },
     {
      "kind": "bytes",
      "hex": "6E",
      "text": "n"
     }
    ],
    "bits": "010011010110000101101110",
    "zeros": 0,
    "symbols": "TWFu",
    "pads": 0
   },
   "stepsOf": null,
   "measured": {
    "per": "one call",
    "inputs": "Each call decodes one text of this size: the base64 text of bytes without a pattern, or the same text with one wrong symbol.",
    "cases": [
     {
      "name": "valid-44",
      "group": "Correct text",
      "label": "44 bytes",
      "unit": "µs"
     },
     {
      "name": "valid-4000",
      "group": "Correct text",
      "label": "4,000 bytes",
      "unit": "µs"
     },
     {
      "name": "valid-400004",
      "group": "Correct text",
      "label": "400,004 bytes",
      "unit": "ms"
     },
     {
      "name": "valid-16000000",
      "group": "Correct text",
      "label": "16,000,000 bytes",
      "unit": "ms"
     },
     {
      "name": "last-44",
      "group": "Refused: the last symbol is wrong",
      "label": "44 bytes",
      "unit": "µs"
     },
     {
      "name": "last-4000",
      "group": "Refused: the last symbol is wrong",
      "label": "4,000 bytes",
      "unit": "µs"
     },
     {
      "name": "last-400004",
      "group": "Refused: the last symbol is wrong",
      "label": "400,004 bytes",
      "unit": "ms"
     },
     {
      "name": "last-16000000",
      "group": "Refused: the last symbol is wrong",
      "label": "16,000,000 bytes",
      "unit": "ms"
     },
     {
      "name": "first-4000",
      "group": "Refused: the first symbol is wrong",
      "label": "4,000 bytes",
      "unit": "ns",
      "loop": "9.05"
     },
     {
      "name": "first-131072",
      "group": "Refused: the first symbol is wrong",
      "label": "131,072 bytes",
      "unit": "ns",
      "loop": "9.07"
     }
    ],
    "memory": {
     "case": "valid-400004",
     "first": {
      "valid-400004": {
       "label": "400,004 bytes",
       "of": "correct text"
      },
      "valid-16000000": {
       "label": "16,000,000 bytes",
       "of": "correct text"
      }
     }
    }
   },
   "steps": [
    {
     "slug": "contract",
     "shape": "fn",
     "title": "Decode, then encode to check",
     "idea": "Turn the symbols into bits and the bits into bytes. Then encode these bytes, and accept them only when the same text comes out.",
     "why": "The check at the end refuses every wrong text. So the program does not test the symbols, the = signs and the unused bits one by one. It is made to be read, not to be fast.",
     "learn": "A result can be checked by going the other way",
     "program": {
      "file": "Fvdep/Base64/Decode/V1_1_0.lean",
      "text": "import Fvdep.Abi.V1_0_0\nimport Fvdep.Base64.Rfc4648.V1_1_0\n\n/-! `base64.decode@1.1.0`: RFC 4648 §4, the standard alphabet. `Correct` is the statement.\n`IsBase64`, which it uses, says what the base64 text of a list of bytes is. -/\n\nnamespace Fvdep.Base64.Decode.V1_1_0\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- A correct decoder returns `bytes` exactly when the text is the base64 text of `bytes`. It\nrefuses every other text. -/\ndef Correct (decode : List Char → Option (List UInt8)) : Prop :=\n  ∀ text bytes, decode text = some bytes ↔ IsBase64 standard text bytes\n\n/-- The same statement for a program over byte arrays: its input is the text in UTF-8. It also\nrefuses an input that is not UTF-8. -/\ndef CorrectBytes (decode : ByteArray → Option ByteArray) : Prop :=\n  ∀ input output,\n    decode input = some output ↔\n      ∃ text : String, input = text.toUTF8 ∧ IsBase64 standard text.toList output.data.toList\n\n/-! ## The simplest program -/\n\ndef decode : List Char → Option (List UInt8) := decodeWith standard\n\n/-- A program is correct exactly when it gives the same result as `decode` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = decode\n\n/-- A program over byte arrays is correct exactly when it reads its input as a text in UTF-8 and\ngives the same result as `decode`, for every input. It refuses an input that is not UTF-8. -/\ndef oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.decoder decode\n\nend Fvdep.Base64.Decode.V1_1_0\n",
      "code": "/-- Groups of six bits. Whole bytes leave no bits, two bits or four bits at the end, and zeros fill\nthat last group. -/\ndef sixes : List Bool → List (BitVec 6)\n  | a :: b :: c :: d :: e :: f :: rest => .ofBoolListBE [a, b, c, d, e, f] :: sixes rest\n  | [a, b, c, d] => [.ofBoolListBE [a, b, c, d, false, false]]\n  | [a, b] => [.ofBoolListBE [a, b, false, false, false, false]]\n  | _ => []\n\n/-- One symbol for each group, then `=` signs up to a multiple of four. -/\ndef encodeWith (alphabet : Vector Char 64) (bytes : List UInt8) : List Char :=\n  let groups := sixes (bytes.flatMap fun b => bits b.toBitVec)\n  let text := groups.map fun g => alphabet.get g.toFin\n  text ++ List.replicate ((4 - text.length % 4) % 4) '='\n\n/-- Whole groups of eight bits, one byte each. Bits after the last whole group give no byte. -/\ndef eights : List Bool → List UInt8\n  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>\n    .ofBitVec (.ofBoolListBE [a, b, c, d, e, f, g, h]) :: eights rest\n  | _ => []\n\n/-- The program reads the bytes from the symbols before the first `=`. It accepts the text exactly\nwhen the text is the base64 text of these bytes. -/\ndef decodeWith (alphabet : Vector Char 64) (text : List Char) : Option (List UInt8) :=\n  let symbols := text.takeWhile (· ≠ '=')\n  let bytes := eights (symbols.flatMap fun c => bits (BitVec.ofNat 6 (alphabet.toList.idxOf c)))\n  if encodeWith alphabet bytes = text then some bytes else none\n\ndef decode : List Char → Option (List UInt8) := decodeWith standard",
      "lines": 18
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Base64.Decode.decode",
       "module": "base64.decode",
       "proof": "Simplest.Base64.DecodeProof.decode",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "912d61f810e236453931ae23d0ad7f2fcad6869bd894b8c77ec1b557caa2470a",
       "phase1_export": "f00313a044882def7e5e7373769bde1f83dd1bbe825b9f03612e45043822e8b4",
       "proof_sources": "9e2f0f6c7d9dca8a85ac221312346dad2ac48263154366100ac50ff3e84daa6c",
       "solution_export": "01c8dcea851748c0ac6cfd83b2101a7f2751aad97df2b1301d7f46f369b7ae21",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Base64.Decode.decode = Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "times": {
       "valid-44": {
        "text": "51.1",
        "least": "50.5",
        "most": "52.1",
        "used": "51.1",
        "ns": 51130.0,
        "each": [
         50500.0,
         50910.0,
         51380.0,
         52140.0,
         50780.0,
         51360.0,
         51700.0,
         50860.0
        ],
        "change": ""
       },
       "valid-4000": {
        "text": "4,710",
        "least": "4,680",
        "most": "4,790",
        "used": "4,710",
        "ns": 4709000.0,
        "each": [
         4677000.0,
         4739000.0,
         4691000.0,
         4683000.0,
         4790000.0,
         4709000.0,
         4709000.0,
         4713000.0
        ],
        "change": ""
       },
       "valid-400004": {
        "text": "515",
        "least": "513",
        "most": "532",
        "used": "515",
        "ns": 514600000.0,
        "each": [
         514700000.0,
         532000000.0,
         518500000.0,
         513400000.0,
         514300000.0,
         517400000.0,
         514400000.0,
         514100000.0
        ],
        "change": ""
       },
       "valid-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "last-44": {
        "text": "50.5",
        "least": "50.1",
        "most": "51.4",
        "used": "50.5",
        "ns": 50500.0,
        "each": [
         50400.0,
         50140.0,
         50200.0,
         51360.0,
         51160.0,
         50070.0,
         50770.0,
         50600.0
        ],
        "change": ""
       },
       "last-4000": {
        "text": "4,800",
        "least": "4,770",
        "most": "5,350",
        "used": "4,800",
        "ns": 4797000.0,
        "each": [
         4798000.0,
         4831000.0,
         5347000.0,
         4790000.0,
         4784000.0,
         4771000.0,
         4939000.0,
         4795000.0
        ],
        "change": ""
       },
       "last-400004": {
        "text": "514",
        "least": "509",
        "most": "520",
        "used": "514",
        "ns": 514000000.0,
        "each": [
         512000000.0,
         520000000.0,
         515000000.0,
         514000000.0,
         520400000.0,
         509800000.0,
         509100000.0,
         514000000.0
        ],
        "change": ""
       },
       "last-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "first-4000": {
        "text": "4,670,000",
        "least": "4,640,000",
        "most": "4,690,000",
        "used": "4,670,000",
        "ns": 4673000.0,
        "each": [
         4661000.0,
         4638000.0,
         4679000.0,
         4671000.0,
         4679000.0,
         4685000.0,
         4663000.0,
         4675000.0
        ],
        "change": ""
       },
       "first-131072": {
        "text": "164,000,000",
        "least": "163,000,000",
        "most": "169,000,000",
        "used": "164,000,000",
        "ns": 164500000.0,
        "each": [
         163100000.0,
         169200000.0,
         163600000.0,
         166800000.0,
         165800000.0,
         165300000.0,
         162800000.0,
         163200000.0
        ],
        "change": ""
       }
      },
      "memory": {
       "valid-400004": {
        "text": "157",
        "kib": 161164
       }
      }
     }
    },
    {
     "slug": "groups",
     "shape": "fn",
     "title": "Four characters at a time",
     "idea": "Read four characters at a time and compute up to three bytes from them. Refuse a wrong length, a character that is no symbol, a wrong = sign, and unused bits that are not zero.",
     "why": "The program no longer makes a list of bits, and no longer encodes the result to check the text.",
     "learn": "The rules for the last group",
     "program": {
      "file": "steps/Steps/Base64/Decode/Groups.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The number of a symbol. `none` for every other character. -/\ndef value (alphabet : Vector Char 64) (c : Char) : Option Nat := alphabet.toList.idxOf? c\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (alphabet : Vector Char 64) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do\n  let v0 ← value alphabet c0\n  let v1 ← value alphabet c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value alphabet c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value alphabet c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (alphabet : Vector Char 64) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group alphabet c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith alphabet rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decode : List Char → Option (List UInt8) := decodeWith standard\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith url\n\nend Steps.Base64.Decode.Groups\n",
      "code": "/-- The number of a symbol. `none` for every other character. -/\ndef value (alphabet : Vector Char 64) (c : Char) : Option Nat := alphabet.toList.idxOf? c\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (alphabet : Vector Char 64) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do\n  let v0 ← value alphabet c0\n  let v1 ← value alphabet c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value alphabet c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value alphabet c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (alphabet : Vector Char 64) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group alphabet c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith alphabet rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decode : List Char → Option (List UInt8) := decodeWith standard",
      "lines": 27
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Groups.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Groups\nimport StepsProof.Base64.Text\n\nnamespace StepsProof.Base64.Decode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\n\ntheorem same {a : Vector Char 64} (good : Good a) :\n    ∀ text, Steps.Base64.Decode.Groups.decodeWith a text = decodeWith a text\n  | c0 :: c1 :: c2 :: c3 :: rest => by\n    rw [decodeWith_four good, ← same good rest]\n    rfl\n  | [] => (decodeWith_nil a).symm\n  | [_] | [_, _] | [_, _, _] => (decodeWith_short good _ (by simp) (by simp)).symm\n\ntheorem decode : Steps.Base64.Decode.Groups.decode = Fvdep.Base64.Decode.V1_1_0.decode :=\n  funext (same standard_good)\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Groups.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  funext (same url_good)\n\nend StepsProof.Base64.Decode.Groups\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Groups.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.Groups.decode",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "5dacb1f5c266ae74d06a3ecdea9d2cb6ddf1ace809ede7d61114c9df6c23db1e",
       "phase1_export": "78e66facd6f3babd0daae39d50c8f84670762babd93fce5bf47f10784329ce20",
       "proof_sources": "c665488f3ac4dce60b426ea6f6aee17fd291595862f40225d34e7052354c3cab",
       "solution_export": "65e3fef25781b61acddf85daaa82b4a7e677452e2cbf5e8856c3d5434f5f6022",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Groups.decode = Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Groups.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Decode/Groups.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Base64.Decode.Groups\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Decode.Groups\",\n]\nimpl = \"Steps.Base64.Decode.Groups.decode\"\nproof = \"StepsProof.Base64.Decode.Groups.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "23.7",
        "least": "23.6",
        "most": "24.3",
        "used": "23.7",
        "ns": 23730.0,
        "each": [
         23650.0,
         23720.0,
         24030.0,
         24330.0,
         23740.0,
         23630.0,
         23580.0,
         23870.0
        ],
        "change": "about 2.2 times as fast as the step before"
       },
       "valid-4000": {
        "text": "2,220",
        "least": "2,210",
        "most": "2,250",
        "used": "2,220",
        "ns": 2223000.0,
        "each": [
         2214000.0,
         2216000.0,
         2230000.0,
         2237000.0,
         2218000.0,
         2228000.0,
         2246000.0,
         2218000.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "valid-400004": {
        "text": "230",
        "least": "229",
        "most": "234",
        "used": "230",
        "ns": 230100000.0,
        "each": [
         230300000.0,
         232200000.0,
         228900000.0,
         231200000.0,
         234100000.0,
         229800000.0,
         228800000.0,
         228900000.0
        ],
        "change": "about 2.2 times as fast as the step before"
       },
       "valid-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "last-44": {
        "text": "23.0",
        "least": "22.9",
        "most": "31.9",
        "used": "23.0",
        "ns": 23020.0,
        "each": [
         22960.0,
         23040.0,
         22990.0,
         22890.0,
         31890.0,
         23170.0,
         23150.0,
         23000.0
        ],
        "change": "about 2.2 times as fast as the step before"
       },
       "last-4000": {
        "text": "2,230",
        "least": "2,210",
        "most": "2,280",
        "used": "2,230",
        "ns": 2233000.0,
        "each": [
         2236000.0,
         2224000.0,
         2234000.0,
         2211000.0,
         2222000.0,
         2231000.0,
         2279000.0,
         2239000.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "last-400004": {
        "text": "225",
        "least": "224",
        "most": "228",
        "used": "225",
        "ns": 225100000.0,
        "each": [
         224200000.0,
         225000000.0,
         224900000.0,
         226500000.0,
         225300000.0,
         225800000.0,
         224200000.0,
         228100000.0
        ],
        "change": "about 2.3 times as fast as the step before"
       },
       "last-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "first-4000": {
        "text": "57,700",
        "least": "57,500",
        "most": "58,300",
        "used": "57,700",
        "ns": 57730.0,
        "each": [
         57820.0,
         57460.0,
         58330.0,
         58060.0,
         57710.0,
         57740.0,
         57640.0,
         57710.0
        ],
        "change": "about 81 times as fast as the step before"
       },
       "first-131072": {
        "text": "1,950,000",
        "least": "1,940,000",
        "most": "1,960,000",
        "used": "1,950,000",
        "ns": 1953000.0,
        "each": [
         1938000.0,
         1958000.0,
         1955000.0,
         1954000.0,
         1952000.0,
         1957000.0,
         1941000.0,
         1948000.0
        ],
        "change": "about 84 times as fast as the step before"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "22.5",
        "kib": 23012,
        "less": true
       }
      }
     }
    },
    {
     "slug": "table",
     "shape": "fn",
     "title": "A table of numbers",
     "idea": "Make a table for the 128 ASCII characters. Each place holds the number of the symbol, or nothing for a character that is no symbol.",
     "why": "The program no longer searches the alphabet for each character.",
     "learn": "A table that is made once and read many times",
     "program": {
      "file": "steps/Steps/Base64/Decode/Table.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- For each of the 128 ASCII characters, the number of its symbol, or `none`. -/\ndef valuesOf (alphabet : Vector Char 64) : Array (Option Nat) :=\n  Array.ofFn fun c : Fin 128 => alphabet.toList.idxOf? (Char.ofNat c)\n\n/-- The number of a symbol. `none` for every other character. -/\ndef value (values : Array (Option Nat)) (c : Char) : Option Nat := values.getD c.toNat none\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (values : Array (Option Nat)) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) :=\n  do\n  let v0 ← value values c0\n  let v1 ← value values c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value values c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value values c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (values : Array (Option Nat)) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group values c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith values rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decode : List Char → Option (List UInt8) := decodeWith (valuesOf standard)\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith (valuesOf url)\n\nend Steps.Base64.Decode.Table\n",
      "code": "/-- For each of the 128 ASCII characters, the number of its symbol, or `none`. -/\ndef valuesOf (alphabet : Vector Char 64) : Array (Option Nat) :=\n  Array.ofFn fun c : Fin 128 => alphabet.toList.idxOf? (Char.ofNat c)\n\n/-- The number of a symbol. `none` for every other character. -/\ndef value (values : Array (Option Nat)) (c : Char) : Option Nat := values.getD c.toNat none\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (values : Array (Option Nat)) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) :=\n  do\n  let v0 ← value values c0\n  let v1 ← value values c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value values c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value values c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (values : Array (Option Nat)) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group values c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith values rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decode : List Char → Option (List UInt8) := decodeWith (valuesOf standard)",
      "lines": 30
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Table.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Table\nimport StepsProof.Base64.Bytes\n\nnamespace StepsProof.Base64.Decode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Table (valuesOf)\n\n/-- Every symbol has a place in the table. Every other character has no number. -/\ntheorem value_eq {a : Vector Char 64} (ascii : Ascii a) (c : Char) :\n    Steps.Base64.Decode.Table.value (valuesOf a) c = number a c := by\n  have get (n : Nat) :\n    (valuesOf a).getD n none = if n < 128 then a.toList.idxOf? (Char.ofNat n) else none := by\n    rw [valuesOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]\n    split <;> rfl\n  rw [Steps.Base64.Decode.Table.value, get, Char.ofNat_toNat]\n  split\n  · rfl\n  · rename_i large\n    refine (List.idxOf?_eq_none_iff.mpr fun h => large ?_).symm\n    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h\n    have small := ascii ⟨n, Nat.lt_of_lt_of_eq hn (by simp)⟩\n    rw [Vector.getElem_toList]\n    exact UInt32.lt_iff_toNat_lt.mp small\n\ntheorem group_eq {a : Vector Char 64} (ascii : Ascii a) (c0 c1 c2 c3 : Char) (last : Bool) :\n    Steps.Base64.Decode.Table.group (valuesOf a) c0 c1 c2 c3 last = group a c0 c1 c2 c3 last := by\n  simp only [Steps.Base64.Decode.Table.group, group, value_eq ascii]\n\ntheorem same {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    ∀ text, Steps.Base64.Decode.Table.decodeWith (valuesOf a) text = decodeWith a text\n  | c0 :: c1 :: c2 :: c3 :: rest => by\n    rw [decodeWith_four good, ← same good ascii rest, ← group_eq ascii]\n    rfl\n  | [] => (decodeWith_nil a).symm\n  | [_] | [_, _] | [_, _, _] => (decodeWith_short good _ (by simp) (by simp)).symm\n\ntheorem decode : Steps.Base64.Decode.Table.decode = Fvdep.Base64.Decode.V1_1_0.decode :=\n  funext (same standard_good standard_ascii)\n\ntheorem decodeUrl : Steps.Base64.Decode.Table.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  funext (same url_good url_ascii)\n\nend StepsProof.Base64.Decode.Table\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Table.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.Table.decode",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "3c9beef54b69cb4058f3b1694b979cfa868115c00ac60d2ae91a6d4efb345bf0",
       "phase1_export": "9fc02eb9f82f787f82c4108aa037fa380bb1b54da9b13b650ea7a6392d2c1bc6",
       "proof_sources": "fdf132d233d9a8a0122ea4bea53987e7d4e7e677338c75923b5be9e62587ac8b",
       "solution_export": "d507d3fab8af0e6a4032173dc1b1ffffdb79d510f44a604d773d20b39b541b5b",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Table.decode = Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Table.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Decode/Table.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Base64.Decode.Table\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Decode.Table\",\n]\nimpl = \"Steps.Base64.Decode.Table.decode\"\nproof = \"StepsProof.Base64.Decode.Table.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "1.54",
        "least": "1.53",
        "most": "1.68",
        "used": "1.54",
        "ns": 1544.0,
        "each": [
         1534.0,
         1551.0,
         1526.0,
         1680.0,
         1536.0,
         1544.0,
         1544.0,
         1545.0
        ],
        "change": "about 15 times as fast as the step before"
       },
       "valid-4000": {
        "text": "136",
        "least": "134",
        "most": "162",
        "used": "136",
        "ns": 135700.0,
        "each": [
         135000.0,
         136000.0,
         135500.0,
         134400.0,
         136100.0,
         135200.0,
         136100.0,
         162400.0
        ],
        "change": "about 16 times as fast as the step before"
       },
       "valid-400004": {
        "text": "15.3",
        "least": "15.0",
        "most": "15.6",
        "used": "15.3",
        "ns": 15330000.0,
        "each": [
         14980000.0,
         15350000.0,
         15280000.0,
         15400000.0,
         15520000.0,
         15310000.0,
         15080000.0,
         15600000.0
        ],
        "change": "about 15 times as fast as the step before"
       },
       "valid-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "last-44": {
        "text": "1.24",
        "least": "1.23",
        "most": "1.25",
        "used": "1.24",
        "ns": 1235.0,
        "each": [
         1237.0,
         1238.0,
         1246.0,
         1235.0,
         1235.0,
         1228.0,
         1230.0,
         1232.0
        ],
        "change": "about 19 times as fast as the step before"
       },
       "last-4000": {
        "text": "118",
        "least": "116",
        "most": "162",
        "used": "118",
        "ns": 118100.0,
        "each": [
         118400.0,
         118200.0,
         118200.0,
         118000.0,
         116200.0,
         117800.0,
         161600.0,
         117800.0
        ],
        "change": "about 19 times as fast as the step before"
       },
       "last-400004": {
        "text": "13.4",
        "least": "13.1",
        "most": "13.7",
        "used": "13.4",
        "ns": 13360000.0,
        "each": [
         13280000.0,
         13130000.0,
         13490000.0,
         13540000.0,
         13430000.0,
         13680000.0,
         13290000.0,
         13280000.0
        ],
        "change": "about 17 times as fast as the step before"
       },
       "last-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "first-4000": {
        "text": "56,600",
        "least": "56,300",
        "most": "57,000",
        "used": "56,600",
        "ns": 56630.0,
        "each": [
         56670.0,
         56600.0,
         56880.0,
         56980.0,
         56900.0,
         56360.0,
         56320.0,
         56520.0
        ],
        "change": "no clear difference from the step before"
       },
       "first-131072": {
        "text": "1,950,000",
        "least": "1,940,000",
        "most": "2,010,000",
        "used": "1,950,000",
        "ns": 1951000.0,
        "each": [
         1938000.0,
         1950000.0,
         1953000.0,
         2015000.0,
         1957000.0,
         1953000.0,
         1950000.0,
         1946000.0
        ],
        "change": "no clear difference from the step before"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "22.5",
        "kib": 23012
       }
      }
     }
    },
    {
     "slug": "arrays",
     "shape": "abi",
     "title": "Byte arrays instead of lists",
     "idea": "Read the text from one byte array, and add the bytes of the result to the end of another one. The table is a byte array too, with 64 for every byte that is no symbol.",
     "why": "In Lean, a list stores each item in a memory cell of its own. A byte array keeps all its bytes side by side.",
     "learn": "One test for four bytes: the bitwise “or” of their numbers is below 64 only when each number is",
     "program": {
      "file": "steps/Steps/Base64/Decode/Arrays.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf standard) text 0 ByteArray.empty\n\ndef decodeUrl (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf url) text 0 ByteArray.empty\n\nend Steps.Base64.Decode.Arrays\n",
      "code": "/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf standard) text 0 ByteArray.empty",
      "lines": 41
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Arrays.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Arrays\nimport StepsProof.Base64.Numbers\n\nnamespace StepsProof.Base64.Decode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Arrays (decodeFrom valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Arrays.value (valuesOf a) c = place a c := get_ofFn _ c c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Arrays.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Arrays.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the text from place `i` on after `out`. -/\ntheorem decodeFrom_eq {a : Vector Char 64} (good : Good a) (text : ByteArray) (i : Nat)\n    (out : ByteArray) (hi : i ≤ text.size) :\n    (decodeFrom (valuesOf a) text i out).map (·.data.toList) =\n      (decodeWith a ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by\n  have length : text.data.toList.length = text.size := rfl\n  fun_induction decodeFrom (valuesOf a) text i out with\n  | case1 i out h x y z w hs out1 out2 out3\n    ih =>\n    rw [ih (by omega), drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]\n    cases decodeWith a ((text.data.toList.drop (i + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w hs =>\n    rw [drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,\n      Option.map_none]\n  | case3 i out h0\n    h =>\n    rw [last_eq good, drop_four (i := i) (by omega), List.drop_eq_nil_of_le (i := i + 4) (by omega)]\n    rfl\n  | case4 out h0\n    h1 =>\n    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decodeWith_nil]\n    simp\n  | case5 i out h0 h1\n    h =>\n    rw [decodeWith_short good _\n        (by\n          simp; omega)\n        (by\n          simp; omega)]\n    rfl\n\ntheorem decode :\n    Steps.Base64.Decode.Arrays.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decoder_of standard_good standard_ascii fun text => by\n    rw [Steps.Base64.Decode.Arrays.decode, decodeFrom_eq standard_good text 0 _ (Nat.zero_le _)]\n    simp\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Arrays.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decoder_of url_good url_ascii fun text => by\n    rw [Steps.Base64.Decode.Arrays.decodeUrl, decodeFrom_eq url_good text 0 _ (Nat.zero_le _)]\n    simp\n\nend StepsProof.Base64.Decode.Arrays\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Arrays.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.Arrays.decode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "4d0f216562116d9bd801dcb6e5bc6cac5aa03a9954378b81b05c45d57cb4418a",
       "phase1_export": "d4b1b9f490e8c0d3234620e93fc1d3fe4063431b831ef6d7fd1e3ad7dd0150f8",
       "proof_sources": "dda867823f6042d021e6d6da66b77a9821e60e3c51abd02d96966623ff610d66",
       "solution_export": "a1fcbc75a4cbe9e3509226ee60979ca743dbb4ad406a8b994dff3c39493b735e",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Arrays.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Arrays.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Decode/Arrays.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Arrays\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Decode.Arrays\",\n]\nimpl = \"Steps.Base64.Decode.Arrays.decode\"\nproof = \"StepsProof.Base64.Decode.Arrays.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "0.211",
        "least": "0.207",
        "most": "0.218",
        "used": "0.210",
        "ns": 210.9,
        "each": [
         212.3,
         209.4,
         207.1,
         211.8,
         210.0,
         217.5,
         207.2,
         211.7
        ],
        "change": "about 7.3 times as fast as the step before"
       },
       "valid-4000": {
        "text": "10.5",
        "least": "10.4",
        "most": "10.6",
        "used": "10.5",
        "ns": 10470.0,
        "each": [
         10410.0,
         10500.0,
         10480.0,
         10380.0,
         10400.0,
         10500.0,
         10460.0,
         10550.0
        ],
        "change": "about 13 times as fast as the step before"
       },
       "valid-400004": {
        "text": "1.22",
        "least": "1.05",
        "most": "1.39",
        "used": "1.22",
        "ns": 1219000.0,
        "each": [
         1357000.0,
         1388000.0,
         1062000.0,
         1083000.0,
         1356000.0,
         1054000.0,
         1360000.0,
         1051000.0
        ],
        "change": "",
        "apart": "this",
        "unsteady": true
       },
       "valid-16000000": {
        "text": "41.9",
        "least": "41.8",
        "most": "42.1",
        "used": "41.9",
        "ns": 41930000.0,
        "each": [
         41790000.0,
         41910000.0,
         42080000.0,
         41840000.0,
         42000000.0,
         42000000.0,
         41950000.0,
         41890000.0
        ],
        "change": ""
       },
       "last-44": {
        "text": "0.179",
        "least": "0.178",
        "most": "0.184",
        "used": "0.179",
        "ns": 179.3,
        "each": [
         178.5,
         184.0,
         178.4,
         177.8,
         180.0,
         180.7,
         183.2,
         178.4
        ],
        "change": "about 6.9 times as fast as the step before"
       },
       "last-4000": {
        "text": "10.6",
        "least": "10.6",
        "most": "10.7",
        "used": "10.6",
        "ns": 10600.0,
        "each": [
         10580.0,
         10580.0,
         10610.0,
         10580.0,
         10620.0,
         10620.0,
         10720.0,
         10590.0
        ],
        "change": "about 11 times as fast as the step before"
       },
       "last-400004": {
        "text": "1.06",
        "least": "1.05",
        "most": "2.28",
        "used": "1.06",
        "ns": 1063000.0,
        "each": [
         1048000.0,
         1064000.0,
         1052000.0,
         1766000.0,
         1072000.0,
         1060000.0,
         1061000.0,
         2280000.0
        ],
        "change": "",
        "apart": "this",
        "unsteady": true
       },
       "last-16000000": {
        "text": "42.7",
        "least": "42.0",
        "most": "43.0",
        "used": "42.7",
        "ns": 42660000.0,
        "each": [
         42360000.0,
         42500000.0,
         42680000.0,
         42630000.0,
         41970000.0,
         43040000.0,
         42790000.0,
         43020000.0
        ],
        "change": ""
       },
       "first-4000": {
        "text": "17.1",
        "least": "15.7",
        "most": "18.1",
        "used": "17.1",
        "ns": 17.12,
        "each": [
         17.13,
         15.72,
         17.15,
         18.11,
         17.1,
         15.74,
         17.1,
         18.08
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "17.2",
        "least": "15.6",
        "most": "17.4",
        "used": "17.2",
        "ns": 17.2,
        "each": [
         17.28,
         17.27,
         17.39,
         17.14,
         17.09,
         15.58,
         17.24,
         17.17
        ],
        "change": "",
        "apart": "null"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "0.832",
        "kib": 852,
        "less": true
       },
       "valid-16000000": {
        "text": "27.5",
        "kib": 28188
       }
      }
     }
    },
    {
     "slug": "reserve",
     "shape": "abi",
     "title": "Ask for the memory once",
     "idea": "The size of the text gives the largest size of the result: three bytes for every four characters. Ask for this memory at the start.",
     "why": "An array that grows moves to a larger block of memory each time it is full. During the copy, both blocks are in use. An array with reserved memory never moves.",
     "learn": "The largest size of the result, before there is a result",
     "program": {
      "file": "steps/Steps/Base64/Decode/Reserve.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf standard) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\ndef decodeUrl (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf url) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\nend Steps.Base64.Decode.Reserve\n",
      "code": "/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf standard) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))",
      "lines": 41
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Reserve.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Reserve\nimport StepsProof.Base64.Numbers\n\nnamespace StepsProof.Base64.Decode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Reserve (decodeFrom valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Reserve.value (valuesOf a) c = place a c := get_ofFn _ c c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Reserve.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Reserve.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the text from place `i` on after `out`. -/\ntheorem decodeFrom_eq {a : Vector Char 64} (good : Good a) (text : ByteArray) (i : Nat)\n    (out : ByteArray) (hi : i ≤ text.size) :\n    (decodeFrom (valuesOf a) text i out).map (·.data.toList) =\n      (decodeWith a ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by\n  have length : text.data.toList.length = text.size := rfl\n  fun_induction decodeFrom (valuesOf a) text i out with\n  | case1 i out h x y z w hs out1 out2 out3\n    ih =>\n    rw [ih (by omega), drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]\n    cases decodeWith a ((text.data.toList.drop (i + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w hs =>\n    rw [drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,\n      Option.map_none]\n  | case3 i out h0\n    h =>\n    rw [last_eq good, drop_four (i := i) (by omega), List.drop_eq_nil_of_le (i := i + 4) (by omega)]\n    rfl\n  | case4 out h0\n    h1 =>\n    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decodeWith_nil]\n    simp\n  | case5 i out h0 h1\n    h =>\n    rw [decodeWith_short good _\n        (by\n          simp; omega)\n        (by\n          simp; omega)]\n    rfl\n\ntheorem decode :\n    Steps.Base64.Decode.Reserve.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decoder_of standard_good standard_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Reserve.decode, decodeFrom_eq standard_good text 0 _ (Nat.zero_le _),\n      empty]\n    simp\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Reserve.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decoder_of url_good url_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Reserve.decodeUrl, decodeFrom_eq url_good text 0 _ (Nat.zero_le _),\n      empty]\n    simp\n\nend StepsProof.Base64.Decode.Reserve\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Reserve.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.Reserve.decode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "933f220ecd883aeec1ad5952d3098b2d2cf7ed68659d9cbef96fbbbf848ce9f9",
       "phase1_export": "69e455227fc85b201403a94d588d58aabacf373487b97661bfabfdea418f87e7",
       "proof_sources": "9ed231b3b6807725122502fc10e96506b7face9eec1b1f08625527dee4806ded",
       "solution_export": "9283527bec196402468839d886acb616a7ca7f3fdd8be4a7ec5839095e711330",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Reserve.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Reserve.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Decode/Reserve.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Reserve\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Decode.Reserve\",\n]\nimpl = \"Steps.Base64.Decode.Reserve.decode\"\nproof = \"StepsProof.Base64.Decode.Reserve.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "0.134",
        "least": "0.131",
        "most": "0.139",
        "used": "0.134",
        "ns": 134.2,
        "each": [
         132.3,
         131.3,
         135.1,
         134.6,
         135.0,
         131.1,
         133.8,
         139.3
        ],
        "change": "about 1.6 times as fast as the step before",
        "near": true
       },
       "valid-4000": {
        "text": "9.40",
        "least": "9.38",
        "most": "9.43",
        "used": "9.40",
        "ns": 9405.0,
        "each": [
         9392.0,
         9377.0,
         9409.0,
         9401.0,
         9429.0,
         9379.0,
         9419.0,
         9419.0
        ],
        "change": "about 1.1 times as fast as the step before"
       },
       "valid-400004": {
        "text": "1.01",
        "least": "1.01",
        "most": "1.05",
        "used": "1.01",
        "ns": 1014000.0,
        "each": [
         1012000.0,
         1050000.0,
         1019000.0,
         1024000.0,
         1013000.0,
         1013000.0,
         1011000.0,
         1015000.0
        ],
        "change": "",
        "apart": "before"
       },
       "valid-16000000": {
        "text": "40.9",
        "least": "40.6",
        "most": "42.1",
        "used": "40.9",
        "ns": 40920000.0,
        "each": [
         40940000.0,
         41180000.0,
         40990000.0,
         40880000.0,
         40860000.0,
         40900000.0,
         40620000.0,
         42080000.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-44": {
        "text": "0.123",
        "least": "0.123",
        "most": "0.130",
        "used": "0.124",
        "ns": 123.5,
        "each": [
         122.8,
         125.6,
         123.7,
         129.6,
         123.3,
         124.8,
         123.2,
         122.9
        ],
        "change": "about 1.5 times as fast as the step before",
        "near": true
       },
       "last-4000": {
        "text": "10.2",
        "least": "10.1",
        "most": "10.3",
        "used": "10.2",
        "ns": 10170.0,
        "each": [
         10120.0,
         10150.0,
         10110.0,
         10200.0,
         10320.0,
         10110.0,
         10340.0,
         10180.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-400004": {
        "text": "1.02",
        "least": "1.01",
        "most": "1.78",
        "used": "1.02",
        "ns": 1021000.0,
        "each": [
         1017000.0,
         1776000.0,
         1027000.0,
         1033000.0,
         1023000.0,
         1015000.0,
         1013000.0,
         1019000.0
        ],
        "change": "",
        "apart": "before"
       },
       "last-16000000": {
        "text": "40.5",
        "least": "40.4",
        "most": "40.9",
        "used": "40.5",
        "ns": 40540000.0,
        "each": [
         40920000.0,
         40440000.0,
         40510000.0,
         40580000.0,
         40550000.0,
         40540000.0,
         40540000.0,
         40450000.0
        ],
        "change": "no clear difference from the step before"
       },
       "first-4000": {
        "text": "37.7",
        "least": "36.3",
        "most": "39.2",
        "used": "37.7",
        "ns": 37.67,
        "each": [
         39.23,
         36.8,
         37.72,
         37.67,
         36.29,
         37.66,
         37.17,
         37.73
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "37.7",
        "least": "36.5",
        "most": "39.2",
        "used": "37.7",
        "ns": 37.73,
        "each": [
         37.78,
         39.2,
         37.87,
         38.0,
         37.68,
         36.9,
         36.88,
         36.52
        ],
        "change": "",
        "apart": "null"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "0.293",
        "kib": 300,
        "less": true
       },
       "valid-16000000": {
        "text": "11.5",
        "kib": 11728,
        "less": true
       }
      }
     }
    },
    {
     "slug": "unchecked",
     "shape": "abi",
     "title": "Every byte is a place in the table",
     "idea": "Read the table without a check that the place is inside it.",
     "why": "The table has 256 places, and every byte is below 256. A proof inside the program shows this, so the program no longer checks the place.",
     "learn": "A proof inside a program",
     "program": {
      "file": "steps/Steps/Base64/Decode/Unchecked.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Unchecked\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  decodeFrom values text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.Unchecked\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  decodeFrom values text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text",
      "lines": 44
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Unchecked.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Unchecked\nimport StepsProof.Base64.Numbers\n\nnamespace StepsProof.Base64.Decode.Unchecked\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Unchecked (decodeFrom valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Unchecked.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Unchecked.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Unchecked.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the text from place `i` on after `out`. -/\ntheorem decodeFrom_eq {a : Vector Char 64} (good : Good a) (text : ByteArray) (i : Nat)\n    (out : ByteArray) (hi : i ≤ text.size) :\n    (decodeFrom (valuesOf a) text i out).map (·.data.toList) =\n      (decodeWith a ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by\n  have length : text.data.toList.length = text.size := rfl\n  fun_induction decodeFrom (valuesOf a) text i out with\n  | case1 i out h x y z w hs out1 out2 out3\n    ih =>\n    rw [ih (by omega), drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]\n    cases decodeWith a ((text.data.toList.drop (i + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w hs =>\n    rw [drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,\n      Option.map_none]\n  | case3 i out h0\n    h =>\n    rw [last_eq good, drop_four (i := i) (by omega), List.drop_eq_nil_of_le (i := i + 4) (by omega)]\n    rfl\n  | case4 out h0\n    h1 =>\n    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decodeWith_nil]\n    simp\n  | case5 i out h0 h1\n    h =>\n    rw [decodeWith_short good _\n        (by\n          simp; omega)\n        (by\n          simp; omega)]\n    rfl\n\ntheorem decode :\n    Steps.Base64.Decode.Unchecked.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decoder_of standard_good standard_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Unchecked.decode, Steps.Base64.Decode.Unchecked.decodeWhole,\n      decodeFrom_eq standard_good text 0 _ (Nat.zero_le _), empty]\n    simp\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Unchecked.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decoder_of url_good url_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Unchecked.decodeUrl, Steps.Base64.Decode.Unchecked.decodeWhole,\n      decodeFrom_eq url_good text 0 _ (Nat.zero_le _), empty]\n    simp\n\nend StepsProof.Base64.Decode.Unchecked\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Unchecked.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.Unchecked.decode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "3dde66eb07b1c6577370b5b4eafefacbbc32bdb4c4ab0a8cbcb174a80164a64a",
       "phase1_export": "e8812c1cf4760722c2e5618565e711d78aab414cf11eb46f4258298ca065096e",
       "proof_sources": "673683b74f5439dcb262a56c0cc37b6f44558f0e7ceca18accaf7e364cc6a779",
       "solution_export": "efa1c4dbcff8186942e4914a553af1e83e611592451c125f6dd97fa8768c1c91",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Unchecked.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Unchecked.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Decode/Unchecked.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Unchecked\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Decode.Unchecked\",\n]\nimpl = \"Steps.Base64.Decode.Unchecked.decode\"\nproof = \"StepsProof.Base64.Decode.Unchecked.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "0.124",
        "least": "0.122",
        "most": "0.128",
        "used": "0.124",
        "ns": 124.4,
        "each": [
         124.8,
         123.9,
         122.4,
         125.7,
         123.1,
         123.6,
         128.3,
         125.4
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "valid-4000": {
        "text": "8.78",
        "least": "8.74",
        "most": "8.80",
        "used": "8.78",
        "ns": 8776.0,
        "each": [
         8775.0,
         8798.0,
         8777.0,
         8744.0,
         8742.0,
         8785.0,
         8804.0,
         8765.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-400004": {
        "text": "0.915",
        "least": "0.914",
        "most": "0.928",
        "used": "0.915",
        "ns": 915100.0,
        "each": [
         917800.0,
         914000.0,
         914500.0,
         918400.0,
         914400.0,
         928200.0,
         914700.0,
         915500.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-16000000": {
        "text": "36.5",
        "least": "36.4",
        "most": "36.6",
        "used": "36.5",
        "ns": 36500000.0,
        "each": [
         36510000.0,
         36490000.0,
         36560000.0,
         36380000.0,
         36510000.0,
         36470000.0,
         36490000.0,
         36500000.0
        ],
        "change": "about 1.1 times as fast as the step before"
       },
       "last-44": {
        "text": "0.115",
        "least": "0.113",
        "most": "0.118",
        "used": "0.115",
        "ns": 115.0,
        "each": [
         112.9,
         114.6,
         114.6,
         115.7,
         117.8,
         115.4,
         115.4,
         113.2
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "last-4000": {
        "text": "9.19",
        "least": "9.14",
        "most": "9.37",
        "used": "9.19",
        "ns": 9193.0,
        "each": [
         9186.0,
         9173.0,
         9137.0,
         9204.0,
         9200.0,
         9140.0,
         9371.0,
         9221.0
        ],
        "change": "about 1.1 times as fast as the step before"
       },
       "last-400004": {
        "text": "0.920",
        "least": "0.914",
        "most": "0.928",
        "used": "0.920",
        "ns": 919500.0,
        "each": [
         924000.0,
         918700.0,
         928100.0,
         920100.0,
         913600.0,
         919000.0,
         915400.0,
         928300.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-16000000": {
        "text": "36.5",
        "least": "36.4",
        "most": "36.8",
        "used": "36.5",
        "ns": 36460000.0,
        "each": [
         36770000.0,
         36450000.0,
         36410000.0,
         36520000.0,
         36450000.0,
         36460000.0,
         36600000.0,
         36370000.0
        ],
        "change": "about 1.1 times as fast as the step before"
       },
       "first-4000": {
        "text": "35.2",
        "least": "34.8",
        "most": "37.3",
        "used": "35.2",
        "ns": 35.23,
        "each": [
         35.3,
         34.96,
         35.96,
         35.16,
         35.16,
         37.28,
         34.83,
         36.77
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "35.5",
        "least": "34.8",
        "most": "36.3",
        "used": "35.5",
        "ns": 35.55,
        "each": [
         35.37,
         34.82,
         35.87,
         35.49,
         36.31,
         36.12,
         35.28,
         35.6
        ],
        "change": "",
        "apart": "null"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "0.293",
        "kib": 300
       }
      }
     }
    },
    {
     "slug": "words",
     "shape": "abi",
     "title": "Small pieces, small places",
     "idea": "Read the text in pieces of at most 65,536 bytes. Each place in a piece then fits in 32 bits, and the program computes it with the processor's own arithmetic.",
     "why": "A natural number in Lean can have any size, so the program checks its size before each calculation. A 32-bit number needs no such check. The next step builds on these places.",
     "learn": "The last group stays outside the pieces, because only it can have = signs",
     "program": {
      "file": "steps/Steps/Base64/Decode/Words.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- Decode the whole four-byte groups of a piece from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values piece (i + 4) out\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => decodeFrom values (pieceOf text (4 * groups) k) 0 out)\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.Words\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- Decode the whole four-byte groups of a piece from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values piece (i + 4) out\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => decodeFrom values (pieceOf text (4 * groups) k) 0 out)\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text",
      "lines": 60
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Words.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Words\nimport StepsProof.Base64.Whole\n\nnamespace StepsProof.Base64.Decode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Words (Piece decodeFrom decodeWhole pieceOf valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Words.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Words.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Words.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the whole groups from place `i` on after `out`. -/\ntheorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    (decodeFrom (valuesOf a) piece i out).map (·.data.toList) =\n      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map (out.data.toList ++ ·) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction decodeFrom (valuesOf a) piece i out with\n  | case1 i out h x y z w small next hs out1 out2 out3\n    ih =>\n    rw [ih, show (i + 4).toNat = i.toNat + 4 by omega, wholes_next a (i := i.toNat) (by omega)]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte]\n    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w small next\n    hs =>\n    rw [wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]\n  | case3 i out h =>\n    rw [wholes_short a _\n        (by\n          rw [List.length_map, List.length_drop]; omega),\n      Option.map_some, Option.map_some, List.append_nil]\n\ntheorem decodeWhole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    decodeWhole (valuesOf a) = Fvdep.Abi.V1_0_0.decoder (decodeWith a) := by\n  funext text\n  rw [decodeWhole]\n  dsimp only\n  split\n  · rename_i none\n    exact empty_eq good ascii none\n  · rename_i some\n    split\n    · rename_i h\n      refine whole_eq good ascii h (all_pieces h (fun out k => ?_) rfl) (last_eq good _ _ _ _)\n      rw [decodeFrom_eq]\n      show (wholes a ((List.drop 0 (pieceOf text _ k).val.data.toList).map chr)).map _ = _\n      rw [List.drop_zero, pieceOf, piece_eq]\n    · rename_i h\n      exact odd_eq good ascii some h\n\ntheorem decode :\n    Steps.Base64.Decode.Words.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decodeWhole_eq standard_good standard_ascii\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Words.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decodeWhole_eq url_good url_ascii\n\nend StepsProof.Base64.Decode.Words\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Words.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.Words.decode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "985acd7335b66f3f2efac530a61219972206ea9896fd87c3761301a28d1de949",
       "phase1_export": "267a46a796a4fc46186820ce124c056f8dbe0dc47a81d9b9bd9b3a23d4f4da83",
       "proof_sources": "cbbf14644b0b87117e2bac524f07b83e28705355e53d3aac73090fb2ee540609",
       "solution_export": "8fc4ffe45f69ad173a9d52922a9d567839a613fd864b82fe0a6bb19fddad7020",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Words.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Words.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Whole.lean",
       "StepsProof/Base64/Decode/Words.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Words\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Whole\",\n  \"StepsProof.Base64.Decode.Words\",\n]\nimpl = \"Steps.Base64.Decode.Words.decode\"\nproof = \"StepsProof.Base64.Decode.Words.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "0.167",
        "least": "0.165",
        "most": "0.172",
        "used": "0.167",
        "ns": 166.7,
        "each": [
         167.2,
         169.5,
         167.6,
         172.0,
         165.6,
         165.0,
         165.7,
         166.1
        ],
        "change": "about 1.3 times as long as the step before"
       },
       "valid-4000": {
        "text": "6.70",
        "least": "6.68",
        "most": "6.74",
        "used": "6.70",
        "ns": 6703.0,
        "each": [
         6703.0,
         6681.0,
         6739.0,
         6703.0,
         6703.0,
         6701.0,
         6698.0,
         6711.0
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "valid-400004": {
        "text": "0.871",
        "least": "0.868",
        "most": "1.28",
        "used": "0.871",
        "ns": 870800.0,
        "each": [
         870600.0,
         1276000.0,
         878100.0,
         874200.0,
         867800.0,
         871000.0,
         870700.0,
         869500.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-16000000": {
        "text": "34.9",
        "least": "34.8",
        "most": "35.2",
        "used": "34.9",
        "ns": 34910000.0,
        "each": [
         34890000.0,
         34830000.0,
         34900000.0,
         34920000.0,
         35150000.0,
         34970000.0,
         34890000.0,
         34990000.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-44": {
        "text": "0.162",
        "least": "0.160",
        "most": "0.166",
        "used": "0.162",
        "ns": 162.0,
        "each": [
         166.0,
         164.0,
         159.8,
         161.7,
         160.1,
         165.3,
         162.2,
         160.0
        ],
        "change": "about 1.4 times as long as the step before"
       },
       "last-4000": {
        "text": "7.02",
        "least": "6.98",
        "most": "7.17",
        "used": "7.02",
        "ns": 7019.0,
        "each": [
         6983.0,
         6996.0,
         7027.0,
         6996.0,
         7014.0,
         7023.0,
         7171.0,
         7041.0
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "last-400004": {
        "text": "0.865",
        "least": "0.863",
        "most": "0.878",
        "used": "0.866",
        "ns": 865500.0,
        "each": [
         862800.0,
         864700.0,
         868200.0,
         866000.0,
         877600.0,
         864000.0,
         875200.0,
         865000.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-16000000": {
        "text": "34.9",
        "least": "34.8",
        "most": "35.1",
        "used": "34.9",
        "ns": 34910000.0,
        "each": [
         34870000.0,
         34910000.0,
         34860000.0,
         35060000.0,
         35050000.0,
         34820000.0,
         35010000.0,
         34900000.0
        ],
        "change": "no clear difference from the step before"
       },
       "first-4000": {
        "text": "119",
        "least": "116",
        "most": "119",
        "used": "119",
        "ns": 118.7,
        "each": [
         118.6,
         116.2,
         119.1,
         116.7,
         118.0,
         118.7,
         119.4,
         118.9
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "1,440",
        "least": "1,430",
        "most": "1,480",
        "used": "1,440",
        "ns": 1436.0,
        "each": [
         1447.0,
         1478.0,
         1436.0,
         1448.0,
         1434.0,
         1437.0,
         1434.0,
         1434.0
        ],
        "change": "",
        "apart": "null"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "0.363",
        "kib": 372
       }
      }
     }
    },
    {
     "slug": "inplace",
     "shape": "abi",
     "title": "Write into an array of the final size",
     "idea": "For each piece, first make an array of the final size. Then write each byte to its place.",
     "why": "To add a byte at the end of an array, the program looks for free space and changes the size of the array. To write to a place that is there already, it does neither.",
     "learn": "A second place that moves through the result",
     "program": {
      "file": "steps/Steps/Base64/Decode/InPlace.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => do\n              some (out ++ (← decodePiece values (pieceOf text (4 * groups) k))))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.InPlace\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => do\n              some (out ++ (← decodePiece values (pieceOf text (4 * groups) k))))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text",
      "lines": 67
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/InPlace.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.InPlace\nimport StepsProof.Base64.Whole\n\nnamespace StepsProof.Base64.Decode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.InPlace (Piece decodeFrom decodePiece decodeWhole pieceOf valuesOf write)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.InPlace.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.InPlace.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.InPlace.last, lastBytes, value_eq]\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).data.toList =\n      ((out.data.toList.set j.toNat a).set (j.toNat + 1) b).set (j.toNat + 2) c := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).size = out.size := by\n  show (write out j a b c h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the bytes of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray)\n    (size : out.size = j.toNat + 3 * ((piece.val.size - i.toNat) / 4)) (few : out.size ≤ 65536) :\n    (decodeFrom (valuesOf a) piece i j out).map (·.data.toList) =\n      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map\n        (out.data.toList.take j.toNat ++ ·) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction decodeFrom (valuesOf a) piece i j out with\n  | case1 i j out h x y z w small next hs\n    ih =>\n    have next' : (j + 3).toNat = (j.toNat + 3) % 4294967296 := rfl\n    have room : j.toNat + 3 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 4).toNat = i.toNat + 4 by omega, show (j + 3).toNat = j.toNat + 3 by omega,\n      write_eq, take_set_three room, wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte]\n    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;> simp [three]\n  | case2 i j out h x y z w small next\n    hs =>\n    rw [wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]\n  | case3 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [wholes_short a _\n        (by\n          rw [List.length_map, List.length_drop]; omega),\n      Option.map_some, Option.map_some, List.append_nil, List.take_of_length_le full]\n\n/-- The bytes of a piece. -/\ntheorem decodePiece_eq (a : Vector Char 64) (piece : Piece) :\n    (decodePiece (valuesOf a) piece).map (·.data.toList) =\n      wholes a (piece.val.data.toList.map chr) := by\n  have small := piece.property\n  have size : (piece.val.extract 0 (piece.val.size / 4 * 3)).size = piece.val.size / 4 * 3 := by\n    rw [ByteArray.size_extract]\n    omega\n  rw [decodePiece,\n    decodeFrom_eq a piece 0 0 _\n      (by\n        show _ = 0 + 3 * ((piece.val.size - 0) / 4)\n        omega)\n      (by omega)]\n  show (wholes a ((List.drop 0 _).map chr)).map (List.take 0 _ ++ ·) = _\n  rw [List.drop_zero, List.take_zero]\n  simp only [List.nil_append, Option.map_id']\n\n/-- One more piece after `out`. -/\ntheorem step_eq (a : Vector Char 64) (text out : ByteArray) (size k : Nat) :\n    (do\n            some (out ++ (← decodePiece (valuesOf a) (pieceOf text size k))) : Option ByteArray).map\n        (·.data.toList) =\n      (wholes a ((slice (text.data.toList.take size) (65536 * k) 65536).map chr)).map\n        (out.data.toList ++ ·) := by\n  rw [add_piece, decodePiece_eq, pieceOf, piece_eq]\n\ntheorem decodeWhole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    decodeWhole (valuesOf a) = Fvdep.Abi.V1_0_0.decoder (decodeWith a) := by\n  funext text\n  rw [decodeWhole]\n  dsimp only\n  split\n  · rename_i none\n    exact empty_eq good ascii none\n  · rename_i some\n    split\n    · rename_i h\n      exact\n        whole_eq good ascii h (all_pieces h (fun out k => step_eq a text out _ k) rfl)\n          (last_eq good _ _ _ _)\n    · rename_i h\n      exact odd_eq good ascii some h\n\ntheorem decode :\n    Steps.Base64.Decode.InPlace.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decodeWhole_eq standard_good standard_ascii\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.InPlace.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decodeWhole_eq url_good url_ascii\n\nend StepsProof.Base64.Decode.InPlace\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.InPlace.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.InPlace.decode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "4e3d99ba8edd7b83f7bcfa072d83177318fe2741130b2ad2f84e5b9c8a5e981b",
       "phase1_export": "921c92d216c2e72764da13a662ddb7693870280952b3cdcac5ce8f81032e48cf",
       "proof_sources": "ff8dbe6a8d8ab3f4bdf9d3e5612403bcce35da68c6730ffddabdbeb6cf7e13df",
       "solution_export": "7c1cd90d34c4a0c279da7f7bf1c393f3cc5e29b59cfea4e21dc9891ff40d13f2",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.InPlace.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/InPlace.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Whole.lean",
       "StepsProof/Base64/Decode/InPlace.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.InPlace\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Whole\",\n  \"StepsProof.Base64.Decode.InPlace\",\n]\nimpl = \"Steps.Base64.Decode.InPlace.decode\"\nproof = \"StepsProof.Base64.Decode.InPlace.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "0.154",
        "least": "0.151",
        "most": "0.164",
        "used": "0.154",
        "ns": 154.3,
        "each": [
         152.9,
         154.0,
         151.2,
         156.0,
         156.6,
         154.6,
         163.6,
         152.9
        ],
        "change": "no clear difference from the step before"
       },
       "valid-4000": {
        "text": "2.75",
        "least": "2.75",
        "most": "2.79",
        "used": "2.75",
        "ns": 2751.0,
        "each": [
         2748.0,
         2795.0,
         2758.0,
         2756.0,
         2750.0,
         2750.0,
         2749.0,
         2752.0
        ],
        "change": "about 2.4 times as fast as the step before",
        "near": true
       },
       "valid-400004": {
        "text": "0.277",
        "least": "0.276",
        "most": "0.281",
        "used": "0.277",
        "ns": 277300.0,
        "each": [
         278200.0,
         280800.0,
         275600.0,
         276300.0,
         276000.0,
         276900.0,
         281200.0,
         277800.0
        ],
        "change": "about 3.1 times as fast as the step before"
       },
       "valid-16000000": {
        "text": "11.6",
        "least": "11.5",
        "most": "11.7",
        "used": "11.6",
        "ns": 11610000.0,
        "each": [
         11520000.0,
         11680000.0,
         11730000.0,
         11660000.0,
         11700000.0,
         11560000.0,
         11550000.0,
         11490000.0
        ],
        "change": "about 3.0 times as fast as the step before"
       },
       "last-44": {
        "text": "0.139",
        "least": "0.135",
        "most": "0.162",
        "used": "0.139",
        "ns": 138.6,
        "each": [
         140.8,
         139.3,
         138.8,
         134.8,
         138.3,
         161.7,
         135.9,
         136.2
        ],
        "change": "no clear difference from the step before"
       },
       "last-4000": {
        "text": "2.75",
        "least": "2.74",
        "most": "2.87",
        "used": "2.75",
        "ns": 2749.0,
        "each": [
         2748.0,
         2748.0,
         2755.0,
         2741.0,
         2754.0,
         2743.0,
         2873.0,
         2749.0
        ],
        "change": "about 2.6 times as fast as the step before",
        "near": true
       },
       "last-400004": {
        "text": "0.277",
        "least": "0.276",
        "most": "0.282",
        "used": "0.278",
        "ns": 277500.0,
        "each": [
         277100.0,
         279000.0,
         281000.0,
         277900.0,
         276200.0,
         282400.0,
         276400.0,
         276400.0
        ],
        "change": "about 3.1 times as fast as the step before"
       },
       "last-16000000": {
        "text": "11.7",
        "least": "11.6",
        "most": "11.8",
        "used": "11.7",
        "ns": 11680000.0,
        "each": [
         11790000.0,
         11760000.0,
         11670000.0,
         11690000.0,
         11650000.0,
         11690000.0,
         11630000.0,
         11680000.0
        ],
        "change": "about 3.0 times as fast as the step before"
       },
       "first-4000": {
        "text": "177",
        "least": "174",
        "most": "178",
        "used": "177",
        "ns": 176.9,
        "each": [
         176.3,
         178.0,
         178.0,
         178.0,
         177.5,
         174.1,
         174.7,
         175.3
        ],
        "change": "about 1.5 times as long as the step before"
       },
       "first-131072": {
        "text": "2,490",
        "least": "2,480",
        "most": "2,500",
        "used": "2,490",
        "ns": 2487.0,
        "each": [
         2480.0,
         2484.0,
         2490.0,
         2489.0,
         2483.0,
         2503.0,
         2481.0,
         2493.0
        ],
        "change": "about 1.7 times as long as the step before"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "0.426",
        "kib": 436
       }
      }
     }
    },
    {
     "slug": "tasks",
     "shape": "abi",
     "title": "Pieces at the same time",
     "idea": "Decode each full piece in a task of its own, and the last piece in the program itself. Join the results in their order.",
     "why": "The tasks can run on several processor cores at the same time. To start a task is extra work, so a text of at most one piece starts none.",
     "learn": "One wrong piece makes the program refuse the whole text",
     "program": {
      "file": "steps/Steps/Base64/Decode/Tasks.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself decodes the last piece.\nThe last group can have `=` signs, so it stays outside the pieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let count := groups / 16384\n      let tasks :=\n        (List.range count).map fun k =>\n          Task.spawn fun _ => decodePiece values (pieceOf text (4 * groups) k)\n      let rest := decodePiece values (pieceOf text (4 * groups) count)\n      let out ←\n        tasks.foldlM\n            (fun out task => do\n              some (out ++ (← task.get)))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          (out ++ (← rest))\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.Tasks\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself decodes the last piece.\nThe last group can have `=` signs, so it stays outside the pieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let count := groups / 16384\n      let tasks :=\n        (List.range count).map fun k =>\n          Task.spawn fun _ => decodePiece values (pieceOf text (4 * groups) k)\n      let rest := decodePiece values (pieceOf text (4 * groups) count)\n      let out ←\n        tasks.foldlM\n            (fun out task => do\n              some (out ++ (← task.get)))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          (out ++ (← rest))\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text",
      "lines": 72
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Tasks.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Tasks\nimport StepsProof.Base64.Whole\n\nnamespace StepsProof.Base64.Decode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Tasks (Piece decodeFrom decodePiece decodeWhole pieceOf valuesOf write)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Tasks.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Tasks.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Tasks.last, lastBytes, value_eq]\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).data.toList =\n      ((out.data.toList.set j.toNat a).set (j.toNat + 1) b).set (j.toNat + 2) c := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).size = out.size := by\n  show (write out j a b c h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the bytes of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray)\n    (size : out.size = j.toNat + 3 * ((piece.val.size - i.toNat) / 4)) (few : out.size ≤ 65536) :\n    (decodeFrom (valuesOf a) piece i j out).map (·.data.toList) =\n      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map\n        (out.data.toList.take j.toNat ++ ·) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction decodeFrom (valuesOf a) piece i j out with\n  | case1 i j out h x y z w small next hs\n    ih =>\n    have next' : (j + 3).toNat = (j.toNat + 3) % 4294967296 := rfl\n    have room : j.toNat + 3 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 4).toNat = i.toNat + 4 by omega, show (j + 3).toNat = j.toNat + 3 by omega,\n      write_eq, take_set_three room, wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte]\n    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;> simp [three]\n  | case2 i j out h x y z w small next\n    hs =>\n    rw [wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]\n  | case3 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [wholes_short a _\n        (by\n          rw [List.length_map, List.length_drop]; omega),\n      Option.map_some, Option.map_some, List.append_nil, List.take_of_length_le full]\n\n/-- The bytes of a piece. -/\ntheorem decodePiece_eq (a : Vector Char 64) (piece : Piece) :\n    (decodePiece (valuesOf a) piece).map (·.data.toList) =\n      wholes a (piece.val.data.toList.map chr) := by\n  have small := piece.property\n  have size : (piece.val.extract 0 (piece.val.size / 4 * 3)).size = piece.val.size / 4 * 3 := by\n    rw [ByteArray.size_extract]\n    omega\n  rw [decodePiece,\n    decodeFrom_eq a piece 0 0 _\n      (by\n        show _ = 0 + 3 * ((piece.val.size - 0) / 4)\n        omega)\n      (by omega)]\n  show (wholes a ((List.drop 0 _).map chr)).map (List.take 0 _ ++ ·) = _\n  rw [List.drop_zero, List.take_zero]\n  simp only [List.nil_append, Option.map_id']\n\n/-- One more piece after `out`. -/\ntheorem step_eq (a : Vector Char 64) (text out : ByteArray) (size k : Nat) :\n    (do\n            some (out ++ (← decodePiece (valuesOf a) (pieceOf text size k))) : Option ByteArray).map\n        (·.data.toList) =\n      (wholes a ((slice (text.data.toList.take size) (65536 * k) 65536).map chr)).map\n        (out.data.toList ++ ·) := by\n  rw [add_piece, decodePiece_eq, pieceOf, piece_eq]\n\ntheorem decodeWhole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    decodeWhole (valuesOf a) = Fvdep.Abi.V1_0_0.decoder (decodeWith a) := by\n  funext text\n  rw [decodeWhole]\n  dsimp only\n  split\n  · rename_i none\n    exact empty_eq good ascii none\n  · rename_i some\n    split\n    · rename_i h\n      refine (tasks_eq (fun k => decodePiece (valuesOf a) (pieceOf text _ k)) _ _ _).trans ?_\n      exact\n        whole_eq good ascii h (all_pieces h (fun out k => step_eq a text out _ k) rfl)\n          (last_eq good _ _ _ _)\n    · rename_i h\n      exact odd_eq good ascii some h\n\ntheorem decode :\n    Steps.Base64.Decode.Tasks.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decodeWhole_eq standard_good standard_ascii\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Tasks.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decodeWhole_eq url_good url_ascii\n\nend StepsProof.Base64.Decode.Tasks\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Tasks.decode",
       "module": "base64.decode",
       "proof": "StepsProof.Base64.Decode.Tasks.decode",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "54116519bebc667e52d34a5028689ac802d7ba56f225f0086a792d9d5c016dd4",
       "phase1_export": "f636b0a0ea5aec416763c80a9f3846726b7ccd3ee241c80f930f10c361aa9aba",
       "proof_sources": "7d4c8848aa8372f7252cfdd9945b58ee11a3ff8f6e94a7d4afc920919144ca84",
       "solution_export": "74089c50a82c6aea9c433e29e6184b5720f36cee27d62139cd748d88f4549fd3",
       "spec_closure": "654eb70d04aac6972775e75d44f3d5c022b7883807eb18b0b20062fc5d3d4f9f"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Tasks.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Tasks.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Whole.lean",
       "StepsProof/Base64/Decode/Tasks.lean"
      ],
      "text": "[modules.\"base64.decode\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Tasks\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Whole\",\n  \"StepsProof.Base64.Decode.Tasks\",\n]\nimpl = \"Steps.Base64.Decode.Tasks.decode\"\nproof = \"StepsProof.Base64.Decode.Tasks.decode\"\n"
     },
     "measured": {
      "times": {
       "valid-44": {
        "text": "0.152",
        "least": "0.146",
        "most": "0.248",
        "used": "0.152",
        "ns": 151.8,
        "each": [
         151.2,
         160.4,
         152.4,
         248.2,
         146.5,
         147.7,
         150.8,
         154.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-4000": {
        "text": "2.76",
        "least": "2.75",
        "most": "2.77",
        "used": "2.76",
        "ns": 2762.0,
        "each": [
         2762.0,
         2769.0,
         2774.0,
         2748.0,
         2756.0,
         2773.0,
         2761.0,
         2755.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "valid-400004": {
        "text": "0.235",
        "least": "0.208",
        "most": "0.541",
        "used": "0.596",
        "ns": 235500.0,
        "each": [
         236800.0,
         540500.0,
         234800.0,
         261800.0,
         208100.0,
         232700.0,
         236100.0,
         234700.0
        ],
        "change": "no clear difference from the step before",
        "several": true
       },
       "valid-16000000": {
        "text": "5.67",
        "least": "5.61",
        "most": "5.71",
        "used": "22.1",
        "ns": 5675000.0,
        "each": [
         5715000.0,
         5663000.0,
         5685000.0,
         5653000.0,
         5708000.0,
         5693000.0,
         5665000.0,
         5611000.0
        ],
        "change": "about 2.0 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       },
       "last-44": {
        "text": "0.142",
        "least": "0.140",
        "most": "0.148",
        "used": "0.142",
        "ns": 141.7,
        "each": [
         142.5,
         145.7,
         141.0,
         139.7,
         144.7,
         139.6,
         140.1,
         148.3
        ],
        "change": "no clear difference from the step before"
       },
       "last-4000": {
        "text": "2.77",
        "least": "2.75",
        "most": "3.28",
        "used": "2.77",
        "ns": 2769.0,
        "each": [
         2762.0,
         2775.0,
         2754.0,
         2776.0,
         2768.0,
         3283.0,
         2752.0,
         2769.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "last-400004": {
        "text": "0.237",
        "least": "0.235",
        "most": "0.239",
        "used": "0.600",
        "ns": 236600.0,
        "each": [
         236700.0,
         236100.0,
         236500.0,
         238500.0,
         235400.0,
         236000.0,
         238900.0,
         238500.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "several": true
       },
       "last-16000000": {
        "text": "5.71",
        "least": "5.63",
        "most": "6.71",
        "used": "22.1",
        "ns": 5712000.0,
        "each": [
         5668000.0,
         5696000.0,
         5744000.0,
         5632000.0,
         6713000.0,
         5724000.0,
         5700000.0,
         5757000.0
        ],
        "change": "about 2.0 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       },
       "first-4000": {
        "text": "193",
        "least": "191",
        "most": "198",
        "used": "193",
        "ns": 193.1,
        "each": [
         192.8,
         197.6,
         193.7,
         192.5,
         193.4,
         193.8,
         192.1,
         191.4
        ],
        "change": "no clear difference from the step before"
       },
       "first-131072": {
        "text": "22,300",
        "least": "20,400",
        "most": "25,400",
        "used": "19,300",
        "ns": 22280.0,
        "each": [
         25390.0,
         23880.0,
         24530.0,
         25330.0,
         20580.0,
         20680.0,
         20420.0,
         20390.0
        ],
        "change": "",
        "apart": "this",
        "unsteady": true
       }
      },
      "memory": {
       "valid-400004": {
        "text": "0.758",
        "kib": 776
       }
      }
     }
    }
   ],
   "retired": []
  },
  {
   "id": "base64.encode_url",
   "version": "1.1.0",
   "current": "1.1.0",
   "older": [
    "1.0.0"
   ],
   "title": "Encode base64 for URLs and file names",
   "short": "The same as base64.encode, with - and _ instead of + and /.",
   "standard": "RFC 4648, section 5",
   "link": "https://www.rfc-editor.org/rfc/rfc4648.html#section-5",
   "type": "List UInt8 → List Char",
   "module": "Fvdep.Base64.EncodeUrl.V1_1_0",
   "file": "Fvdep/Base64/EncodeUrl/V1_1_0.lean",
   "bytesForm": "Fvdep.Abi.V1_0_0.encoder",
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is an encoder correct?",
      "doc": "A correct encoder gives the base64 text of every list of bytes.",
      "head": "def Correct (encode : List UInt8 → List Char) : Prop :=",
      "file": "Fvdep/Base64/EncodeUrl/V1_1_0.lean",
      "line": 11,
      "rows": [
       {
        "says": "An encoder is correct when, for every list of bytes, its result is the base64 text of these bytes. The alphabet is the one for URLs and file names: A to Z, a to z, 0 to 9, - and _.",
        "lean": "∀ bytes, IsBase64 url (encode bytes) bytes",
        "needs": []
       }
      ],
      "uses": [
       "IsBase64",
       "url"
      ]
     },
     {
      "name": "IsBase64",
      "lead": "A text is the base64 text of a list of bytes when all of this is true.",
      "doc": "`text` is the base64 text of `bytes`. The bits of the bytes, with as few zeros as possible after them, make groups of six. Each group gives one symbol of the alphabet. As few `=` signs as possible after the symbols make the length a multiple of four.",
      "head": "def IsBase64 (alphabet : Vector Char 64) (text : List Char) (bytes : List UInt8) : Prop :=",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 25,
      "rows": [
       {
        "says": "There is a list of groups of six bits, a number of zeros and a number of = signs, as follows. The list can be empty, and both numbers can be 0.",
        "lean": "∃ (groups : List (BitVec 6)) (zeros pads : Nat),",
        "needs": []
       },
       {
        "says": "Write each byte as eight bits, the highest bit first, in the order of the input. Add the zeros at the end. Read this row of bits in groups of six, the highest bit first.",
        "lean": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false ∧",
        "needs": [
         {
          "part": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TR=="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.bits",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more zeros than the last group needs: fewer than six.",
        "lean": "zeros < 6 ∧",
        "needs": [
         {
          "part": "zeros < 6",
          "if": "With `zeros ≤ 6`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFuA==="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.zeros",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Each group is a number from 0 to 63. Write the symbol at that place in the alphabet. The text is these symbols, then the = signs, and nothing else.",
        "lean": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '=' ∧",
        "needs": [
         {
          "part": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '='",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ=A"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.text",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "The number of characters in the text is a multiple of four.",
        "lean": "text.length % 4 = 0 ∧",
        "needs": [
         {
          "part": "text.length % 4 = 0",
          "if": "Without this part",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.length",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more = signs than this needs: fewer than four.",
        "lean": "pads < 4",
        "needs": [
         {
          "part": "pads < 4",
          "if": "With `pads ≤ 4`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFu===="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.pads",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       }
      ],
      "uses": [
       "bits"
      ]
     }
    ],
    "bytes": [
     {
      "name": "CorrectBytes",
      "lead": "When is an encoder over byte arrays correct?",
      "doc": "The same statement for a program over byte arrays: its result is the text in UTF-8.",
      "head": "def CorrectBytes (encode : ByteArray → ByteArray) : Prop :=",
      "file": "Fvdep/Base64/EncodeUrl/V1_1_0.lean",
      "line": 14,
      "rows": [
       {
        "says": "A program over byte arrays is correct when, for every input, the bytes of its result are a text in UTF-8, and this text is the base64 text of the input.",
        "lean": "∀ input, ∃ text : String, encode input = text.toUTF8 ∧ IsBase64 url text.toList input.data.toList",
        "needs": [
         {
          "part": "encode input = text.toUTF8",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "encode",
            "kind": "name",
            "text": "nothing",
            "lean": "def nothing (_ : ByteArray) : ByteArray := \"\".toUTF8"
           }
          ],
          "proof": "Statements.Base64.encodeUrl_result",
          "file": "steps/Statements/Base64.lean"
         },
         {
          "part": "IsBase64 url text.toList input.data.toList",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "encode",
            "kind": "name",
            "text": "nothing",
            "lean": "def nothing (_ : ByteArray) : ByteArray := \"\".toUTF8"
           }
          ],
          "proof": "Statements.Base64.encodeUrl_text",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       }
      ],
      "uses": [
       "IsBase64",
       "url"
      ]
     }
    ],
    "words": [
     {
      "name": "url",
      "doc": "§5, Table 2: the same symbols, with `-` and `_` for 62 and 63.",
      "lean": "def url : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_\".toList.toArray, rfl⟩",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 18
     },
     {
      "name": "bits",
      "doc": "The bits of `x`, the highest first.",
      "lean": "def bits {width : Nat} (x : BitVec width) : List Bool := List.ofFn x.getMsb",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 22
     }
    ]
   },
   "about": [
    "`base64.encode_url@1.1.0`: RFC 4648 §5, the alphabet for URLs and file names. `Correct` is the statement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is.",
    "What a base64 text is, from RFC 4648: §4 (the standard alphabet) and §5 (the alphabet for URLs and file names). `IsBase64` is the whole statement. The two alphabets and `bits` stand above it. The programs below it are the simplest ones that follow it.",
    "A text holds symbols of its alphabet, then the `=` signs that it needs (§3.2), and nothing else: no line breaks (§3.1) and no other characters (§3.3). The bits that hold no data are zeros. The RFC lets a decoder refuse other bits there (§3.5), and this contract refuses them. So in each alphabet, each list of bytes has exactly one text.",
    "Shared by `base64.encode`, `base64.decode`, `base64.encode_url` and `base64.decode_url` 1.1.0."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `encodeUrl` for every input.",
     "lean": "∀ f, Correct f ↔ f = encodeUrl",
     "file": "Fvdep/Base64/EncodeUrl/V1_1_0.lean",
     "line": 22,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/EncodeUrl/V1_1_0.lean",
      "line": 11
     }
    },
    {
     "name": "oneResultBytes",
     "says": "A program over byte arrays is correct exactly when it gives the same result as `encodeUrl`, with the text in UTF-8, for every input.",
     "lean": "∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.encoder encodeUrl",
     "file": "Fvdep/Base64/EncodeUrl/V1_1_0.lean",
     "line": 25,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/EncodeUrl/V1_1_0.lean",
      "line": 13
     }
    }
   ],
   "examples": [
    {
     "given": [
      {
       "kind": "bytes",
       "hex": ""
      }
     ],
     "answer": {
      "kind": "text",
      "text": ""
     },
     "note": "No bytes give the empty text."
    },
    {
     "given": [
      {
       "kind": "bytes",
       "hex": "4D",
       "text": "M"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "TQ=="
     },
     "note": "One byte gives two symbols and two = signs."
    },
    {
     "given": [
      {
       "kind": "bytes",
       "hex": "4D 61 6E",
       "text": "Man"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "TWFu"
     },
     "note": "Three bytes give four symbols."
    },
    {
     "given": [
      {
       "kind": "bytes",
       "hex": "FB FF"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "-_8="
     },
     "note": "These two bytes use the symbols - and _."
    }
   ],
   "figure": {
    "kind": "bits",
    "back": false,
    "bytes": [
     {
      "kind": "bytes",
      "hex": "4D",
      "text": "M"
     },
     {
      "kind": "bytes",
      "hex": "61",
      "text": "a"
     },
     {
      "kind": "bytes",
      "hex": "6E",
      "text": "n"
     }
    ],
    "bits": "010011010110000101101110",
    "zeros": 0,
    "symbols": "TWFu",
    "pads": 0
   },
   "stepsOf": "base64.encode@1.1.0",
   "measured": {
    "why": "Not measured for this alphabet"
   },
   "steps": [
    {
     "slug": "contract",
     "shape": "fn",
     "title": "Follow the statement",
     "idea": "Put all the bits in one list. Cut it into groups of six. Fill a short last group with zeros. Write the symbol of each group, then add the = signs that are needed.",
     "why": "This is the statement as a program. It is made to be read, not to be fast.",
     "learn": "Bytes and symbols are two ways to cut the same list of bits",
     "program": {
      "file": "Fvdep/Base64/EncodeUrl/V1_1_0.lean",
      "text": "import Fvdep.Abi.V1_0_0\nimport Fvdep.Base64.Rfc4648.V1_1_0\n\n/-! `base64.encode_url@1.1.0`: RFC 4648 §5, the alphabet for URLs and file names. `Correct` is the\nstatement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is. -/\n\nnamespace Fvdep.Base64.EncodeUrl.V1_1_0\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- A correct encoder gives the base64 text of every list of bytes. -/\ndef Correct (encode : List UInt8 → List Char) : Prop := ∀ bytes, IsBase64 url (encode bytes) bytes\n\n/-- The same statement for a program over byte arrays: its result is the text in UTF-8. -/\ndef CorrectBytes (encode : ByteArray → ByteArray) : Prop :=\n  ∀ input, ∃ text : String, encode input = text.toUTF8 ∧ IsBase64 url text.toList input.data.toList\n\n/-! ## The simplest program -/\n\ndef encodeUrl : List UInt8 → List Char := encodeWith url\n\n/-- A program is correct exactly when it gives the same result as `encodeUrl` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = encodeUrl\n\n/-- A program over byte arrays is correct exactly when it gives the same result as `encodeUrl`, with\nthe text in UTF-8, for every input. -/\ndef oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.encoder encodeUrl\n\nend Fvdep.Base64.EncodeUrl.V1_1_0\n",
      "code": "/-- Groups of six bits. Whole bytes leave no bits, two bits or four bits at the end, and zeros fill\nthat last group. -/\ndef sixes : List Bool → List (BitVec 6)\n  | a :: b :: c :: d :: e :: f :: rest => .ofBoolListBE [a, b, c, d, e, f] :: sixes rest\n  | [a, b, c, d] => [.ofBoolListBE [a, b, c, d, false, false]]\n  | [a, b] => [.ofBoolListBE [a, b, false, false, false, false]]\n  | _ => []\n\n/-- One symbol for each group, then `=` signs up to a multiple of four. -/\ndef encodeWith (alphabet : Vector Char 64) (bytes : List UInt8) : List Char :=\n  let groups := sixes (bytes.flatMap fun b => bits b.toBitVec)\n  let text := groups.map fun g => alphabet.get g.toFin\n  text ++ List.replicate ((4 - text.length % 4) % 4) '='\n\ndef encodeUrl : List UInt8 → List Char := encodeWith url",
      "lines": 10
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Base64.EncodeUrl.encodeUrl",
       "module": "base64.encode_url",
       "proof": "Simplest.Base64.EncodeUrlProof.encodeUrl",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "c3b666b0543129f9268819d171d09d9f24a118c9a11d5d6e41569eb3dab75660",
       "phase1_export": "9e16237a3cf799d649ec371881c5fbc134d9c76fff5ece4e2bfc177dfe65ca23",
       "proof_sources": "b142e642b97c75a3af014aaefa7347115367b3bccb37f2962292a35382179b29",
       "solution_export": "84ad24d1aee7ab795afa15c33112f070bb85bbc7be093b0b9fd8226e1f8500d3",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Base64.EncodeUrl.encodeUrl = Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "groups",
     "shape": "fn",
     "title": "Three bytes at a time",
     "idea": "Three bytes hold 24 bits: four groups of six. Join the bytes into one number. Take each group out of it with a division and a remainder.",
     "why": "The program no longer makes a list with one entry for each bit.",
     "learn": "Arithmetic instead of bits, and separate cases for the last one or two bytes",
     "program": {
      "file": "steps/Steps/Base64/Encode/Groups.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The symbol for the lowest six bits of `n`. -/\ndef symbol (alphabet : Vector Char 64) (n : Nat) : Char := alphabet.get (Fin.ofNat 64 n)\n\ndef encodeWith (alphabet : Vector Char 64) : List UInt8 → List Char\n  | a :: b :: c :: rest =>\n    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat\n    symbol alphabet (n / 262144) ::\n      symbol alphabet (n / 4096) ::\n      symbol alphabet (n / 64) :: symbol alphabet n :: encodeWith alphabet rest\n  | [a, b] =>\n    let n := a.toNat * 65536 + b.toNat * 256\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), symbol alphabet (n / 64), '=']\n  | [a] =>\n    let n := a.toNat * 65536\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), '=', '=']\n  | [] => []\n\ndef encode : List UInt8 → List Char := encodeWith standard\n\ndef encodeUrl : List UInt8 → List Char := encodeWith url\n\nend Steps.Base64.Encode.Groups\n",
      "code": "/-- The symbol for the lowest six bits of `n`. -/\ndef symbol (alphabet : Vector Char 64) (n : Nat) : Char := alphabet.get (Fin.ofNat 64 n)\n\ndef encodeWith (alphabet : Vector Char 64) : List UInt8 → List Char\n  | a :: b :: c :: rest =>\n    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat\n    symbol alphabet (n / 262144) ::\n      symbol alphabet (n / 4096) ::\n      symbol alphabet (n / 64) :: symbol alphabet n :: encodeWith alphabet rest\n  | [a, b] =>\n    let n := a.toNat * 65536 + b.toNat * 256\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), symbol alphabet (n / 64), '=']\n  | [a] =>\n    let n := a.toNat * 65536\n    [symbol alphabet (n / 262144), symbol alphabet (n / 4096), '=', '=']\n  | [] => []\n\ndef encodeUrl : List UInt8 → List Char := encodeWith url",
      "lines": 15
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Groups.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Groups\nimport StepsProof.Base64.Text\n\nnamespace StepsProof.Base64.Encode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (standard url)\n\ntheorem same (a : Vector Char 64) :\n    ∀ b, Steps.Base64.Encode.Groups.encodeWith a b = Fvdep.Base64.Rfc4648.V1_1_0.encodeWith a b\n  | x :: y :: z :: rest => by\n    rw [encodeWith_three, ← same a rest]\n    rfl\n  | [x, y] => (encodeWith_two a x y).symm\n  | [x] => (encodeWith_one a x).symm\n  | [] => (encodeWith_nil a).symm\n\ntheorem encode :\n    Steps.Base64.Encode.Groups.encode = Fvdep.Base64.Encode.V1_1_0.encode := funext (same standard)\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Groups.encodeUrl = Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=\n  funext (same url)\n\nend StepsProof.Base64.Encode.Groups\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Groups.encodeUrl",
       "module": "base64.encode_url",
       "proof": "StepsProof.Base64.Encode.Groups.encodeUrl",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "019f6c31d630b90895c6967e906c65b92b8f9674928c1f4dc353d62bede99925",
       "phase1_export": "39d37c2ce89142f171708e1749f07d606f11940ef8682f1788a1b35206cd2004",
       "proof_sources": "18b4c111a5ce1fcd3ff650c456212264db3c60805ff141ecd4ae65c61379938e",
       "solution_export": "03718958273404bd5f179ebb80795f71e3cf9c79d2177b087479f8b567dcd878",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Groups.encodeUrl = Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Groups.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Encode/Groups.lean"
      ],
      "text": "[modules.\"base64.encode_url\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Base64.Encode.Groups\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Encode.Groups\",\n]\nimpl = \"Steps.Base64.Encode.Groups.encodeUrl\"\nproof = \"StepsProof.Base64.Encode.Groups.encodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "arrays",
     "shape": "abi",
     "title": "Byte arrays instead of lists",
     "idea": "Read the input from one byte array, and add each symbol and each = sign to the end of another one.",
     "why": "In Lean, a list stores each item in a memory cell of its own. A byte array keeps all its bytes side by side.",
     "learn": "A place that moves through the input, and a proof that it reaches the end",
     "program": {
      "file": "steps/Steps/Base64/Encode/Arrays.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\ndef encode (input : ByteArray) : ByteArray := encodeFrom standard input 0 ByteArray.empty\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeFrom url input 0 ByteArray.empty\n\nend Steps.Base64.Encode.Arrays\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeFrom url input 0 ByteArray.empty",
      "lines": 28
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Arrays.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Arrays\nimport StepsProof.Base64.Bytes\n\nnamespace StepsProof.Base64.Encode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Arrays (encodeFrom)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.Arrays.letter a n = letter a n := rfl\n\n/-- The loop writes the text of the bytes from place `i` on after `out`. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (input : ByteArray) (i : Nat)\n    (out : ByteArray) :\n    (encodeFrom a input i out).data.toList =\n      out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop i)) := by\n  fun_induction encodeFrom a input i out with\n  | case1 i out h n out1 out2 out3 out4\n    ih =>\n    have h' : i + 2 < input.data.toList.length := h\n    rw [ih, List.drop_eq_getElem_cons (i := i) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega), encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, ByteArray.data_push, n, out1, out2, out3, out4,\n      ByteArray.getElem_eq_getElem_data]\n  | case2 i out h0 h n out1 out2\n    out3 =>\n    have h' : i + 1 < input.data.toList.length := h\n    have h1 : input.data.toList.length ≤ i + 1 + 1 := Nat.le_of_not_lt h0\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_nil_of_le h1, encodeWith_two]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case3 i out h0 h1 h n out1 out2\n    out3 =>\n    have h' : i < input.data.toList.length := h\n    have h2 : input.data.toList.length ≤ i + 1 := Nat.le_of_not_lt h1\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le h2, encodeWith_one]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case4 i out h0 h1\n    h =>\n    have h' : input.data.toList.length ≤ i := Nat.le_of_not_lt h\n    rw [List.drop_eq_nil_of_le h', bytes_nil, List.append_nil]\n\ntheorem encode :\n    Steps.Base64.Encode.Arrays.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode :=\n  encoder_of fun input => encodeFrom_eq standard_ascii input 0 ByteArray.empty\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Arrays.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=\n  encoder_of fun input => encodeFrom_eq url_ascii input 0 ByteArray.empty\n\nend StepsProof.Base64.Encode.Arrays\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Arrays.encodeUrl",
       "module": "base64.encode_url",
       "proof": "StepsProof.Base64.Encode.Arrays.encodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "03f051cc7fe8194f18c72d9370500871ab87a8c6f9ba3470b1333846ebd7aaf5",
       "phase1_export": "92124ed51a4b3a307ade4d36c1ff92c38cdd972a7fa41b1e8c9e1501d41c07ae",
       "proof_sources": "e5b57a7aa39d91edef66d09ff2a06a120f2600568d051b3201400c727b2336c7",
       "solution_export": "a6a3c666db86faecfb9f37649bb7940b1afed6185854020c59cd4d63c2ba44a1",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Arrays.encodeUrl = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Arrays.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Encode/Arrays.lean"
      ],
      "text": "[modules.\"base64.encode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Arrays\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Encode.Arrays\",\n]\nimpl = \"Steps.Base64.Encode.Arrays.encodeUrl\"\nproof = \"StepsProof.Base64.Encode.Arrays.encodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "reserve",
     "shape": "abi",
     "title": "Ask for the memory once",
     "idea": "The size of the input gives the size of the text: four characters for every three bytes, rounded up. Ask for this memory at the start.",
     "why": "An array that grows moves to a larger block of memory each time it is full. During the copy, both blocks are in use. An array with reserved memory never moves.",
     "learn": "The size of the result, before there is a result",
     "program": {
      "file": "steps/Steps/Base64/Encode/Reserve.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\n/-- Ask once for the memory of the whole text: four bytes for every three, rounded up. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  encodeFrom alphabet input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input\n\nend Steps.Base64.Encode.Reserve\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- Encode the input from place `i` on, and add the text to `out`. The byte 61 is `=`. -/\ndef encodeFrom (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) :\n    ByteArray :=\n  if h : i + 2 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256 + input[i + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    encodeFrom alphabet input (i + 3) out\n  else\n    if h : i + 1 < input.size then\n      let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push (letter alphabet (n / 64))\n      out.push 61\n    else\n      if h : i < input.size then\n        let n := input[i].toNat * 65536\n        let out := out.push (letter alphabet (n / 262144))\n        let out := out.push (letter alphabet (n / 4096))\n        let out := out.push 61\n        out.push 61\n      else out\ntermination_by input.size - i\n\n/-- Ask once for the memory of the whole text: four bytes for every three, rounded up. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  encodeFrom alphabet input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input",
      "lines": 30
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Reserve.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Reserve\nimport StepsProof.Base64.Bytes\n\nnamespace StepsProof.Base64.Encode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Reserve (encodeFrom)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.Reserve.letter a n = letter a n := rfl\n\n/-- The loop writes the text of the bytes from place `i` on after `out`. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (input : ByteArray) (i : Nat)\n    (out : ByteArray) :\n    (encodeFrom a input i out).data.toList =\n      out.data.toList ++ bytesOf (encodeWith a (input.data.toList.drop i)) := by\n  fun_induction encodeFrom a input i out with\n  | case1 i out h n out1 out2 out3 out4\n    ih =>\n    have h' : i + 2 < input.data.toList.length := h\n    rw [ih, List.drop_eq_getElem_cons (i := i) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega), encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, ByteArray.data_push, n, out1, out2, out3, out4,\n      ByteArray.getElem_eq_getElem_data]\n  | case2 i out h0 h n out1 out2\n    out3 =>\n    have h' : i + 1 < input.data.toList.length := h\n    have h1 : input.data.toList.length ≤ i + 1 + 1 := Nat.le_of_not_lt h0\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),\n      List.drop_eq_nil_of_le h1, encodeWith_two]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case3 i out h0 h1 h n out1 out2\n    out3 =>\n    have h' : i < input.data.toList.length := h\n    have h2 : input.data.toList.length ≤ i + 1 := Nat.le_of_not_lt h1\n    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le h2, encodeWith_one]\n    simp [bytesOf_symbol ascii, bytesOf_pad, letter_eq, ByteArray.data_push, n, out1, out2, out3,\n      ByteArray.getElem_eq_getElem_data, bytesOf_nil]\n  | case4 i out h0 h1\n    h =>\n    have h' : input.data.toList.length ≤ i := Nat.le_of_not_lt h\n    rw [List.drop_eq_nil_of_le h', bytes_nil, List.append_nil]\n\ntheorem encode :\n    Steps.Base64.Encode.Reserve.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode :=\n  encoder_of fun input => encodeFrom_eq standard_ascii input 0 _\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Reserve.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl :=\n  encoder_of fun input => encodeFrom_eq url_ascii input 0 _\n\nend StepsProof.Base64.Encode.Reserve\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Reserve.encodeUrl",
       "module": "base64.encode_url",
       "proof": "StepsProof.Base64.Encode.Reserve.encodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "f36d13fbfa8c6f3e92e95aed0ea5b8908bd84d396e623645e0456e92af000a33",
       "phase1_export": "8943288ed1f757b800c57d5d0b892bf6a1ec3676f1ccb92abd425d0007d9f92d",
       "proof_sources": "885f8ab998534fb704194836879180844d0b6373f5f1ab67c92f206237401db9",
       "solution_export": "b711d258f081a12852e57cec48deed813ec5bf6a3a55b20a5b492e0e1f05f247",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Reserve.encodeUrl = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Reserve.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Encode/Reserve.lean"
      ],
      "text": "[modules.\"base64.encode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Reserve\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Encode.Reserve\",\n]\nimpl = \"Steps.Base64.Encode.Reserve.encodeUrl\"\nproof = \"StepsProof.Base64.Encode.Reserve.encodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "words",
     "shape": "abi",
     "title": "Small pieces, small places",
     "idea": "Read the input in pieces of at most 49,152 bytes. Each place in a piece then fits in 32 bits, and the program computes it with the processor's own arithmetic.",
     "why": "A natural number in Lean can have any size, so the program checks its size before each calculation. A 32-bit number needs no such check. The next step builds on these places.",
     "learn": "Pieces of whole three-byte groups: their texts join without a gap",
     "program": {
      "file": "steps/Steps/Base64/Encode/Words.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- Encode the whole three-byte groups of a piece from place `i` on, and add the text to `out`. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) out\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => encodeFrom alphabet (pieceOf input k) 0 out)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input\n\nend Steps.Base64.Encode.Words\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- Encode the whole three-byte groups of a piece from place `i` on, and add the text to `out`. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    let out := out.push (letter alphabet n)\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) out\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => encodeFrom alphabet (pieceOf input k) 0 out)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input",
      "lines": 45
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Words.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Words\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Words (Piece encodeFrom encodeWhole pieceOf)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.Words.letter a n = letter a n := rfl\n\n/-- The loop writes the text of the whole groups from place `i` on after `out`. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i : UInt32)\n    (out : ByteArray) :\n    (encodeFrom a piece i out).data.toList =\n      out.data.toList ++ bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom a piece i out with\n  | case1 i out h n out1 out2 out3 out4 small next\n    ih =>\n    rw [ih, show (i + 3).toNat = i.toNat + 3 by omega, drop_three (i := i.toNat) (by omega),\n      triples_next, encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, n, out1, out2, out3, out4, ByteArray.data_push,\n      ByteArray.getElem_eq_getElem_data]\n  | case2 i out h =>\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole a = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  refine encoder_pieces (lastNumber_eq ascii input (by omega)) (fun out k => ?_) rfl\n  rw [encodeFrom_eq ascii]\n  show _ ++ bytesOf (encodeWith a (triples (List.drop 0 (pieceOf input k).val.data.toList))) = _\n  rw [List.drop_zero, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.Words.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Words.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.Words\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Words.encodeUrl",
       "module": "base64.encode_url",
       "proof": "StepsProof.Base64.Encode.Words.encodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "8f62004253c73a5a7d5ee1d6aea29020b934aadc062be136ddcc479e40b35238",
       "phase1_export": "0c5e5aee52483acf70a4c4385e19b6705dc1dd700bd7d6c4760179f6fcb0b3ee",
       "proof_sources": "31439e2287c85b101c300beb460158b6bf1ac3239a86785a702ad15ea8c832da",
       "solution_export": "c9ce9785e3ecea60d0d3a7552ae7c6067e9c0050035bc87fd3b86291ddb48e91",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Words.encodeUrl = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Words.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/Words.lean"
      ],
      "text": "[modules.\"base64.encode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Words\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.Words\",\n]\nimpl = \"Steps.Base64.Encode.Words.encodeUrl\"\nproof = \"StepsProof.Base64.Encode.Words.encodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "inplace",
     "shape": "abi",
     "title": "Write into an array of the final size",
     "idea": "For each piece, first make an array of the final size. Then write each symbol to its place.",
     "why": "To add a byte at the end of an array, the program looks for free space and changes the size of the array. To write to a place that is there already, it does neither.",
     "learn": "A second place that moves through the result",
     "program": {
      "file": "steps/Steps/Base64/Encode/InPlace.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) (j + 4)\n      (write out j (letter alphabet (n / 262144)) (letter alphabet (n / 4096))\n        (letter alphabet (n / 64)) (letter alphabet n) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (alphabet : Vector Char 64) (piece : Piece) : ByteArray :=\n  encodeFrom alphabet piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece alphabet (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole standard input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input\n\nend Steps.Base64.Encode.InPlace\n",
      "code": "/-- The byte of the symbol for the lowest six bits of `n`. -/\ndef letter (alphabet : Vector Char 64) (n : Nat) : UInt8 :=\n  (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (alphabet : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let n :=\n      piece.val[i.toNat].toNat * 65536 + piece.val[i.toNat + 1].toNat * 256 +\n        piece.val[i.toNat + 2].toNat\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom alphabet piece (i + 3) (j + 4)\n      (write out j (letter alphabet (n / 262144)) (letter alphabet (n / 4096))\n        (letter alphabet (n / 64)) (letter alphabet n) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (alphabet : Vector Char 64) (piece : Piece) : ByteArray :=\n  encodeFrom alphabet piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (alphabet : Vector Char 64) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let n := input[i].toNat * 65536 + input[i + 1].toNat * 256\n    let out := out.push (letter alphabet (n / 262144))\n    let out := out.push (letter alphabet (n / 4096))\n    let out := out.push (letter alphabet (n / 64))\n    out.push 61\n  else\n    if h : i < input.size then\n      let n := input[i].toNat * 65536\n      let out := out.push (letter alphabet (n / 262144))\n      let out := out.push (letter alphabet (n / 4096))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (alphabet : Vector Char 64) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece alphabet (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last alphabet input (input.size / 3 * 3) out\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole url input",
      "lines": 57
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/InPlace.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.InPlace\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.InPlace (Piece blank encodeFrom encodePiece encodeWhole pieceOf write)\n\ntheorem letter_eq (a : Vector Char 64) (n : Nat) :\n    Steps.Base64.Encode.InPlace.letter a n = letter a n := rfl\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).data.toList =\n      (((out.data.toList.set j.toNat w).set (j.toNat + 1) x).set (j.toNat + 2) y).set (j.toNat + 3)\n        z := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).size = out.size := by\n  show (write out j w x y z h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the text of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i j : UInt32)\n    (out : ByteArray) (size : out.size = j.toNat + 4 * ((piece.val.size - i.toNat) / 3))\n    (few : out.size ≤ 65536) :\n    (encodeFrom a piece i j out).data.toList =\n      out.data.toList.take j.toNat ++\n        bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom a piece i j out with\n  | case1 i j out h n small next\n    ih =>\n    have next' : (j + 4).toNat = (j.toNat + 4) % 4294967296 := rfl\n    have room : j.toNat + 4 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 3).toNat = i.toNat + 3 by omega, show (j + 4).toNat = j.toNat + 4 by omega,\n      write_eq, take_set_four room, drop_three (i := i.toNat) (by omega), triples_next,\n      encodeWith_three]\n    simp [bytesOf_symbol ascii, letter_eq, n, ByteArray.getElem_eq_getElem_data]\n  | case2 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil, List.take_of_length_le full]\n\ntheorem blank_size {piece : ByteArray} {groups : Nat} (h : 3 * groups ≤ piece.size) :\n    (blank piece groups).size = 4 * groups := by\n  have first := copy_size (dest := ByteArray.emptyWithCapacity (4 * groups)) (size := 0) rfl h\n  rw [blank]\n  dsimp only\n  rw [copy_size (first.trans (Nat.zero_add _)) (by omega)]\n  omega\n\n/-- The text of a piece. -/\ntheorem encodePiece_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) :\n    (encodePiece a piece).data.toList = bytesOf (encodeWith a (triples piece.val.data.toList)) := by\n  have small := piece.property\n  have size := blank_size (piece := piece.val) (groups := piece.val.size / 3) (by omega)\n  rw [encodePiece,\n    encodeFrom_eq ascii piece 0 0 _\n      (by\n        rw [size]\n        show _ = 0 + 4 * ((piece.val.size - 0) / 3)\n        omega)\n      (by omega)]\n  show List.take 0 _ ++ bytesOf (encodeWith a (triples (List.drop 0 _))) = _\n  rw [List.take_zero, List.drop_zero, List.nil_append]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole a = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  refine encoder_pieces (lastNumber_eq ascii input (by omega)) (fun out k => ?_) rfl\n  rw [ByteArray.data_append, Array.toList_append, encodePiece_eq ascii, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.InPlace.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.InPlace.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.InPlace\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.InPlace.encodeUrl",
       "module": "base64.encode_url",
       "proof": "StepsProof.Base64.Encode.InPlace.encodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "d5dbe01de4ef937726dbd5bfc0f44242130d604ba8077eab636953173b62e68a",
       "phase1_export": "894f08e8910750f5ab28c1073be049032e34a4e805bff016e69d29f43d1bb051",
       "proof_sources": "1102c8378c23eb12d75978bcc4cd25d37daa5787b1190494781d3e2b1e4dd179",
       "solution_export": "3794f5bf4bca97262eb625a43030c85c6fd02581a5c70f00dc2a0e5c74f17f57",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.InPlace.encodeUrl = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/InPlace.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/InPlace.lean"
      ],
      "text": "[modules.\"base64.encode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.InPlace\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.InPlace\",\n]\nimpl = \"Steps.Base64.Encode.InPlace.encodeUrl\"\nproof = \"StepsProof.Base64.Encode.InPlace.encodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "table",
     "shape": "abi",
     "title": "A table with a place for every byte",
     "idea": "Repeat the 64 symbols four times in a table of 256 places, one for each byte. Then compute with single bytes: a number past 255 starts again at zero, and its place still has the right symbol.",
     "why": "The program no longer joins three bytes into one number, and no longer takes a remainder for each symbol. A symbol needs one or two bytes and one look into the table.",
     "learn": "Bytes that start again at zero after 255, and a proof that every byte is a place in the table",
     "program": {
      "file": "steps/Steps/Base64/Encode/Table.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece letters (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) out\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole (lettersOf standard) input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole (lettersOf url) input\n\nend Steps.Base64.Encode.Table\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Read the input piece by piece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let out :=\n    (List.range (input.size / 49152 + 1)).foldl\n      (fun out k => out ++ encodePiece letters (pieceOf input k))\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) out\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole (lettersOf url) input",
      "lines": 60
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Table.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Table\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Table (Piece blank encodeFrom encodePiece encodeWhole lettersOf pieceOf\n  write)\n\ntheorem letter_eq (a : Vector Char 64) (n : UInt8) :\n    Steps.Base64.Encode.Table.letter (lettersOf a) n = letter a n.toNat := read_ofFn _ _ n.toNat_lt\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).data.toList =\n      (((out.data.toList.set j.toNat w).set (j.toNat + 1) x).set (j.toNat + 2) y).set (j.toNat + 3)\n        z := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).size = out.size := by\n  show (write out j w x y z h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the text of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i j : UInt32)\n    (out : ByteArray) (size : out.size = j.toNat + 4 * ((piece.val.size - i.toNat) / 3))\n    (few : out.size ≤ 65536) :\n    (encodeFrom (lettersOf a) piece i j out).data.toList =\n      out.data.toList.take j.toNat ++\n        bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom (lettersOf a) piece i j out with\n  | case1 i j out h x y z small next\n    ih =>\n    have next' : (j + 4).toNat = (j.toNat + 4) % 4294967296 := rfl\n    have room : j.toNat + 4 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 3).toNat = i.toNat + 3 by omega, show (j + 4).toNat = j.toNat + 4 by omega,\n      write_eq, take_set_four room, drop_three (i := i.toNat) (by omega), triples_next,\n      bytes_three ascii]\n    simp [x, y, z, letter_eq, ByteArray.getElem_eq_getElem_data]\n  | case2 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil, List.take_of_length_le full]\n\ntheorem blank_size {piece : ByteArray} {groups : Nat} (h : 3 * groups ≤ piece.size) :\n    (blank piece groups).size = 4 * groups := by\n  have first := copy_size (dest := ByteArray.emptyWithCapacity (4 * groups)) (size := 0) rfl h\n  rw [blank]\n  dsimp only\n  rw [copy_size (first.trans (Nat.zero_add _)) (by omega)]\n  omega\n\n/-- The text of a piece. -/\ntheorem encodePiece_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) :\n    (encodePiece (lettersOf a) piece).data.toList =\n      bytesOf (encodeWith a (triples piece.val.data.toList)) := by\n  have small := piece.property\n  have size := blank_size (piece := piece.val) (groups := piece.val.size / 3) (by omega)\n  rw [encodePiece,\n    encodeFrom_eq ascii piece 0 0 _\n      (by\n        rw [size]\n        show _ = 0 + 4 * ((piece.val.size - 0) / 3)\n        omega)\n      (by omega)]\n  show List.take 0 _ ++ bytesOf (encodeWith a (triples (List.drop 0 _))) = _\n  rw [List.take_zero, List.drop_zero, List.nil_append]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole (lettersOf a) = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  refine encoder_pieces (lastText_eq ascii (letter_eq a) input (by omega)) (fun out k => ?_) rfl\n  rw [ByteArray.data_append, Array.toList_append, encodePiece_eq ascii, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.Table.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Table.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.Table\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Table.encodeUrl",
       "module": "base64.encode_url",
       "proof": "StepsProof.Base64.Encode.Table.encodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "7404fed52022aedd4f10cd2d5e6ef4a879ac47f17d1735e931dee08b2f2be8d9",
       "phase1_export": "5cd5c8797e5e1a02dc0dfc08c3b71b29e80a053496f9382e9d7c40db9f7551b8",
       "proof_sources": "56e884bc9770ccd7d24996731b6d82924ae14def2a4505262edb331d0bd9bc4e",
       "solution_export": "927e11397aa5e1c92f4257ec983b7555a6cb043ec25c1d8b98e207aff11c6ea2",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Table.encodeUrl = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Table.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/Table.lean"
      ],
      "text": "[modules.\"base64.encode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Table\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.Table\",\n]\nimpl = \"Steps.Base64.Encode.Table.encodeUrl\"\nproof = \"StepsProof.Base64.Encode.Table.encodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "tasks",
     "shape": "abi",
     "title": "Pieces at the same time",
     "idea": "Encode each full piece in a task of its own, and the last piece in the program itself. Join the results in their order.",
     "why": "The tasks can run on several processor cores at the same time. To start a task is extra work, so an input smaller than one piece starts none.",
     "learn": "Tasks that run at the same time and still give one fixed result",
     "program": {
      "file": "steps/Steps/Base64/Encode/Tasks.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Encode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself encodes the last\npiece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let count := input.size / 49152\n  let tasks :=\n    (List.range count).map fun k => Task.spawn fun _ => encodePiece letters (pieceOf input k)\n  let rest := encodePiece letters (pieceOf input count)\n  let out :=\n    tasks.foldl (fun out task => out ++ task.get)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) (out ++ rest)\n\ndef encode (input : ByteArray) : ByteArray := encodeWhole (lettersOf standard) input\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole (lettersOf url) input\n\nend Steps.Base64.Encode.Tasks\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- The 64 symbols, four times one after the other. The two highest bits of a place do not count. -/\ndef lettersOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun n : Fin 256 => (alphabet.get (Fin.ofNat 64 n)).toNat.toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `n` is a place in it. -/\ndef letter (letters : Table256) (n : UInt8) : UInt8 :=\n  letters.val[n.toNat]'(Nat.lt_of_lt_of_eq n.toNat_lt letters.property.symm)\n\n/-- A piece of the input: at most 49,152 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 49152 }\n\n/-- Piece number `k` of the input. The last one can be smaller. -/\ndef pieceOf (input : ByteArray) (k : Nat) : Piece :=\n  ⟨input.extract (49152 * k) (49152 * k + 49152),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))⟩\n\n/-- `out` with four bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    ByteArray :=\n  let out0 := out.set j.toNat w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))\n  have h0 : j.toNat + 3 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) x (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h0))\n  have h1 : j.toNat + 3 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  let out2 := out1.set (j.toNat + 2) y (Nat.lt_of_succ_lt h1)\n  have h2 : j.toNat + 3 < out2.size := Nat.lt_of_lt_of_eq h1 (Array.size_set _).symm\n  out2.set (j.toNat + 3) z h2\n\n/-- Encode the whole three-byte groups of a piece from place `i` on. Write the text over the bytes\nof `out` from place `j` on. -/\ndef encodeFrom (letters : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) : ByteArray :=\n  if h : i.toNat + 2 < piece.val.size ∧ j.toNat + 3 < out.size then\n    let a := piece.val[i.toNat]\n    let b := piece.val[i.toNat + 1]\n    let c := piece.val[i.toNat + 2]\n    have small := piece.property\n    have next : (i + 3).toNat = (i.toNat + 3) % 4294967296 := rfl\n    encodeFrom letters piece (i + 3) (j + 4)\n      (write out j (letter letters (a / 4)) (letter letters (a * 16 + b / 16))\n        (letter letters (b * 4 + c / 64)) (letter letters c) h.2)\n  else out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- An array of `4 * groups` bytes. Their values do not matter, because the program writes over all\nof them. Two copies from the piece fill it, so no loop is necessary. -/\ndef blank (piece : ByteArray) (groups : Nat) : ByteArray :=\n  let out := ByteArray.emptyWithCapacity (4 * groups)\n  piece.copySlice 0 (piece.copySlice 0 out 0 (3 * groups)) (3 * groups) groups\n\n/-- Encode the whole groups of a piece. -/\ndef encodePiece (letters : Table256) (piece : Piece) : ByteArray :=\n  encodeFrom letters piece 0 0 (blank piece.val (piece.val.size / 3))\n\n/-- Encode the last one or two bytes, and add the text to `out`. The byte 61 is `=`. -/\ndef last (letters : Table256) (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let a := input[i]\n    let b := input[i + 1]\n    let out := out.push (letter letters (a / 4))\n    let out := out.push (letter letters (a * 16 + b / 16))\n    let out := out.push (letter letters (b * 4))\n    out.push 61\n  else\n    if h : i < input.size then\n      let a := input[i]\n      let out := out.push (letter letters (a / 4))\n      let out := out.push (letter letters (a * 16))\n      let out := out.push 61\n      out.push 61\n    else out\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself encodes the last\npiece. -/\ndef encodeWhole (letters : Table256) (input : ByteArray) : ByteArray :=\n  let count := input.size / 49152\n  let tasks :=\n    (List.range count).map fun k => Task.spawn fun _ => encodePiece letters (pieceOf input k)\n  let rest := encodePiece letters (pieceOf input count)\n  let out :=\n    tasks.foldl (fun out task => out ++ task.get)\n      (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))\n  last letters input (input.size / 3 * 3) (out ++ rest)\n\ndef encodeUrl (input : ByteArray) : ByteArray := encodeWhole (lettersOf url) input",
      "lines": 63
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Encode/Tasks.lean",
      "text": "import Fvdep.Base64.Encode.V1_1_0\nimport Fvdep.Base64.EncodeUrl.V1_1_0\nimport Steps.Base64.Encode.Tasks\nimport StepsProof.Base64.Places\n\nnamespace StepsProof.Base64.Encode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)\nopen Steps.Base64.Encode.Tasks (Piece blank encodeFrom encodePiece encodeWhole lettersOf pieceOf\n  write)\n\ntheorem letter_eq (a : Vector Char 64) (n : UInt8) :\n    Steps.Base64.Encode.Tasks.letter (lettersOf a) n = letter a n.toNat := read_ofFn _ _ n.toNat_lt\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).data.toList =\n      (((out.data.toList.set j.toNat w).set (j.toNat + 1) x).set (j.toNat + 2) y).set (j.toNat + 3)\n        z := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :\n    (write out j w x y z h).size = out.size := by\n  show (write out j w x y z h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the text of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i j : UInt32)\n    (out : ByteArray) (size : out.size = j.toNat + 4 * ((piece.val.size - i.toNat) / 3))\n    (few : out.size ≤ 65536) :\n    (encodeFrom (lettersOf a) piece i j out).data.toList =\n      out.data.toList.take j.toNat ++\n        bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction encodeFrom (lettersOf a) piece i j out with\n  | case1 i j out h x y z small next\n    ih =>\n    have next' : (j + 4).toNat = (j.toNat + 4) % 4294967296 := rfl\n    have room : j.toNat + 4 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 3).toNat = i.toNat + 3 by omega, show (j + 4).toNat = j.toNat + 4 by omega,\n      write_eq, take_set_four room, drop_three (i := i.toNat) (by omega), triples_next,\n      bytes_three ascii]\n    simp [x, y, z, letter_eq, ByteArray.getElem_eq_getElem_data]\n  | case2 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [triples_short\n        (by\n          rw [List.length_drop]; omega),\n      bytes_nil, List.append_nil, List.take_of_length_le full]\n\ntheorem blank_size {piece : ByteArray} {groups : Nat} (h : 3 * groups ≤ piece.size) :\n    (blank piece groups).size = 4 * groups := by\n  have first := copy_size (dest := ByteArray.emptyWithCapacity (4 * groups)) (size := 0) rfl h\n  rw [blank]\n  dsimp only\n  rw [copy_size (first.trans (Nat.zero_add _)) (by omega)]\n  omega\n\n/-- The text of a piece. -/\ntheorem encodePiece_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) :\n    (encodePiece (lettersOf a) piece).data.toList =\n      bytesOf (encodeWith a (triples piece.val.data.toList)) := by\n  have small := piece.property\n  have size := blank_size (piece := piece.val) (groups := piece.val.size / 3) (by omega)\n  rw [encodePiece,\n    encodeFrom_eq ascii piece 0 0 _\n      (by\n        rw [size]\n        show _ = 0 + 4 * ((piece.val.size - 0) / 3)\n        omega)\n      (by omega)]\n  show List.take 0 _ ++ bytesOf (encodeWith a (triples (List.drop 0 _))) = _\n  rw [List.take_zero, List.drop_zero, List.nil_append]\n\ntheorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :\n    encodeWhole (lettersOf a) = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by\n  funext input\n  rw [encodeWhole]\n  dsimp only\n  rw [tasks_append fun k => encodePiece (lettersOf a) (pieceOf input k)]\n  refine encoder_pieces (lastText_eq ascii (letter_eq a) input (by omega)) (fun out k => ?_) rfl\n  rw [ByteArray.data_append, Array.toList_append, encodePiece_eq ascii, pieceOf, extract_eq]\n\ntheorem encode :\n    Steps.Base64.Encode.Tasks.encode =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii\n\ntheorem encodeUrl :\n    Steps.Base64.Encode.Tasks.encodeUrl =\n      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii\n\nend StepsProof.Base64.Encode.Tasks\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Encode.Tasks.encodeUrl",
       "module": "base64.encode_url",
       "proof": "StepsProof.Base64.Encode.Tasks.encodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "6acec73b05467cd649aabe79d2a93a16acdb641eb388e55e4b74827ccf6b0d97",
       "phase1_export": "8c7394c58827769e5d6899a93dab7c8b16660dde191635a22eca38393bbe8acc",
       "proof_sources": "ebdff461fc07c6392efb797517485119e24d60f52f976b6a31f5c7be0ef44795",
       "solution_export": "8143fe7b42cb4f43955a6569a6b50fd1946ca5e921ae5db0d076c718eafebde2",
       "spec_closure": "aa584b5b5f00cd16200fab0b98bc05abea129fffa40a74835b0f1abfe4231e68"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Encode.Tasks.encodeUrl = Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Encode/Tasks.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Encode/Tasks.lean"
      ],
      "text": "[modules.\"base64.encode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Encode.Tasks\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Encode.Tasks\",\n]\nimpl = \"Steps.Base64.Encode.Tasks.encodeUrl\"\nproof = \"StepsProof.Base64.Encode.Tasks.encodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    }
   ],
   "retired": []
  },
  {
   "id": "base64.decode_url",
   "version": "1.1.0",
   "current": "1.1.0",
   "older": [
    "1.0.0"
   ],
   "title": "Decode base64 from URLs and file names",
   "short": "The same as base64.decode, with - and _ instead of + and /.",
   "standard": "RFC 4648, section 5",
   "link": "https://www.rfc-editor.org/rfc/rfc4648.html#section-5",
   "type": "List Char → Option (List UInt8)",
   "module": "Fvdep.Base64.DecodeUrl.V1_1_0",
   "file": "Fvdep/Base64/DecodeUrl/V1_1_0.lean",
   "bytesForm": "Fvdep.Abi.V1_0_0.decoder",
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is a decoder correct?",
      "doc": "A correct decoder returns `bytes` exactly when the text is the base64 text of `bytes`. It refuses every other text.",
      "head": "def Correct (decode : List Char → Option (List UInt8)) : Prop :=",
      "file": "Fvdep/Base64/DecodeUrl/V1_1_0.lean",
      "line": 11,
      "rows": [
       {
        "says": "A decoder is correct when it returns a list of bytes exactly when the text is the base64 text of that list. It refuses every other text. The alphabet is the one for URLs and file names: A to Z, a to z, 0 to 9, - and _.",
        "lean": "∀ text bytes, decode text = some bytes ↔ IsBase64 url text bytes",
        "needs": []
       }
      ],
      "uses": [
       "IsBase64",
       "url"
      ]
     },
     {
      "name": "IsBase64",
      "lead": "A text is the base64 text of a list of bytes when all of this is true.",
      "doc": "`text` is the base64 text of `bytes`. The bits of the bytes, with as few zeros as possible after them, make groups of six. Each group gives one symbol of the alphabet. As few `=` signs as possible after the symbols make the length a multiple of four.",
      "head": "def IsBase64 (alphabet : Vector Char 64) (text : List Char) (bytes : List UInt8) : Prop :=",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 25,
      "rows": [
       {
        "says": "There is a list of groups of six bits, a number of zeros and a number of = signs, as follows. The list can be empty, and both numbers can be 0.",
        "lean": "∃ (groups : List (BitVec 6)) (zeros pads : Nat),",
        "needs": []
       },
       {
        "says": "Write each byte as eight bits, the highest bit first, in the order of the input. Add the zeros at the end. Read this row of bits in groups of six, the highest bit first.",
        "lean": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false ∧",
        "needs": [
         {
          "part": "groups.flatMap bits = bytes.flatMap (fun b => bits b.toBitVec) ++ List.replicate zeros false",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TR=="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.bits",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more zeros than the last group needs: fewer than six.",
        "lean": "zeros < 6 ∧",
        "needs": [
         {
          "part": "zeros < 6",
          "if": "With `zeros ≤ 6`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFuA==="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.zeros",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Each group is a number from 0 to 63. Write the symbol at that place in the alphabet. The text is these symbols, then the = signs, and nothing else.",
        "lean": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '=' ∧",
        "needs": [
         {
          "part": "text = groups.map (fun g => alphabet.get g.toFin) ++ List.replicate pads '='",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ=A"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.text",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "The number of characters in the text is a multiple of four.",
        "lean": "text.length % 4 = 0 ∧",
        "needs": [
         {
          "part": "text.length % 4 = 0",
          "if": "Without this part",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TQ"
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D",
            "text": "M"
           }
          ],
          "proof": "Statements.Base64.length",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       },
       {
        "says": "Add no more = signs than this needs: fewer than four.",
        "lean": "pads < 4",
        "needs": [
         {
          "part": "pads < 4",
          "if": "With `pads ≤ 4`",
          "then": "this would count as true",
          "at": [
           {
            "name": "alphabet",
            "kind": "name",
            "text": "standard",
            "lean": "/-- §4, Table 1: the symbols for 0 to 63, in order. -/\ndef standard : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\".toList.toArray, rfl⟩"
           },
           {
            "name": "text",
            "kind": "text",
            "text": "TWFu===="
           },
           {
            "name": "bytes",
            "kind": "bytes",
            "hex": "4D 61 6E",
            "text": "Man"
           }
          ],
          "proof": "Statements.Base64.pads",
          "file": "steps/Statements/Base64.lean"
         }
        ]
       }
      ],
      "uses": [
       "bits"
      ]
     }
    ],
    "bytes": [
     {
      "name": "CorrectBytes",
      "lead": "When is a decoder over byte arrays correct?",
      "doc": "The same statement for a program over byte arrays: its input is the text in UTF-8. It also refuses an input that is not UTF-8.",
      "head": "def CorrectBytes (decode : ByteArray → Option ByteArray) : Prop :=",
      "file": "Fvdep/Base64/DecodeUrl/V1_1_0.lean",
      "line": 16,
      "rows": [
       {
        "says": "A program over byte arrays is correct when it returns an array of bytes exactly when the input is a text in UTF-8 and this text is the base64 text of that array. It refuses every other input.",
        "lean": "∀ input output, decode input = some output ↔ ∃ text : String, input = text.toUTF8 ∧ IsBase64 url text.toList output.data.toList",
        "needs": []
       }
      ],
      "uses": [
       "IsBase64",
       "url"
      ]
     }
    ],
    "words": [
     {
      "name": "url",
      "doc": "§5, Table 2: the same symbols, with `-` and `_` for 62 and 63.",
      "lean": "def url : Vector Char 64 :=\n  ⟨\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_\".toList.toArray, rfl⟩",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 18
     },
     {
      "name": "bits",
      "doc": "The bits of `x`, the highest first.",
      "lean": "def bits {width : Nat} (x : BitVec width) : List Bool := List.ofFn x.getMsb",
      "file": "Fvdep/Base64/Rfc4648/V1_1_0.lean",
      "line": 22
     }
    ]
   },
   "about": [
    "`base64.decode_url@1.1.0`: RFC 4648 §5, the alphabet for URLs and file names. `Correct` is the statement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is.",
    "What a base64 text is, from RFC 4648: §4 (the standard alphabet) and §5 (the alphabet for URLs and file names). `IsBase64` is the whole statement. The two alphabets and `bits` stand above it. The programs below it are the simplest ones that follow it.",
    "A text holds symbols of its alphabet, then the `=` signs that it needs (§3.2), and nothing else: no line breaks (§3.1) and no other characters (§3.3). The bits that hold no data are zeros. The RFC lets a decoder refuse other bits there (§3.5), and this contract refuses them. So in each alphabet, each list of bytes has exactly one text.",
    "Shared by `base64.encode`, `base64.decode`, `base64.encode_url` and `base64.decode_url` 1.1.0."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `decodeUrl` for every input.",
     "lean": "∀ f, Correct f ↔ f = decodeUrl",
     "file": "Fvdep/Base64/DecodeUrl/V1_1_0.lean",
     "line": 27,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/DecodeUrl/V1_1_0.lean",
      "line": 11
     }
    },
    {
     "name": "oneResultBytes",
     "says": "A program over byte arrays is correct exactly when it reads its input as a text in UTF-8 and gives the same result as `decodeUrl`, for every input. It refuses an input that is not UTF-8.",
     "lean": "∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.decoder decodeUrl",
     "file": "Fvdep/Base64/DecodeUrl/V1_1_0.lean",
     "line": 30,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Base64/DecodeUrl/V1_1_0.lean",
      "line": 13
     }
    }
   ],
   "examples": [
    {
     "given": [
      {
       "kind": "text",
       "text": ""
      }
     ],
     "answer": {
      "kind": "bytes",
      "hex": ""
     },
     "note": "The empty text gives no bytes."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "TWFu"
      }
     ],
     "answer": {
      "kind": "bytes",
      "hex": "4D 61 6E",
      "text": "Man"
     },
     "note": "Four symbols give three bytes."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "-_8="
      }
     ],
     "answer": {
      "kind": "bytes",
      "hex": "FB FF"
     },
     "note": "The symbols - and _ stand for the numbers 62 and 63."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "+/8="
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "The signs + and / are not in this alphabet."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "-_8"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "The = sign is missing."
    }
   ],
   "figure": {
    "kind": "bits",
    "back": true,
    "bytes": [
     {
      "kind": "bytes",
      "hex": "4D",
      "text": "M"
     },
     {
      "kind": "bytes",
      "hex": "61",
      "text": "a"
     },
     {
      "kind": "bytes",
      "hex": "6E",
      "text": "n"
     }
    ],
    "bits": "010011010110000101101110",
    "zeros": 0,
    "symbols": "TWFu",
    "pads": 0
   },
   "stepsOf": "base64.decode@1.1.0",
   "measured": {
    "why": "Not measured for this alphabet"
   },
   "steps": [
    {
     "slug": "contract",
     "shape": "fn",
     "title": "Decode, then encode to check",
     "idea": "Turn the symbols into bits and the bits into bytes. Then encode these bytes, and accept them only when the same text comes out.",
     "why": "The check at the end refuses every wrong text. So the program does not test the symbols, the = signs and the unused bits one by one. It is made to be read, not to be fast.",
     "learn": "A result can be checked by going the other way",
     "program": {
      "file": "Fvdep/Base64/DecodeUrl/V1_1_0.lean",
      "text": "import Fvdep.Abi.V1_0_0\nimport Fvdep.Base64.Rfc4648.V1_1_0\n\n/-! `base64.decode_url@1.1.0`: RFC 4648 §5, the alphabet for URLs and file names. `Correct` is the\nstatement. `IsBase64`, which it uses, says what the base64 text of a list of bytes is. -/\n\nnamespace Fvdep.Base64.DecodeUrl.V1_1_0\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- A correct decoder returns `bytes` exactly when the text is the base64 text of `bytes`. It\nrefuses every other text. -/\ndef Correct (decode : List Char → Option (List UInt8)) : Prop :=\n  ∀ text bytes, decode text = some bytes ↔ IsBase64 url text bytes\n\n/-- The same statement for a program over byte arrays: its input is the text in UTF-8. It also\nrefuses an input that is not UTF-8. -/\ndef CorrectBytes (decode : ByteArray → Option ByteArray) : Prop :=\n  ∀ input output,\n    decode input = some output ↔\n      ∃ text : String, input = text.toUTF8 ∧ IsBase64 url text.toList output.data.toList\n\n/-! ## The simplest program -/\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith url\n\n/-- A program is correct exactly when it gives the same result as `decodeUrl` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = decodeUrl\n\n/-- A program over byte arrays is correct exactly when it reads its input as a text in UTF-8 and\ngives the same result as `decodeUrl`, for every input. It refuses an input that is not UTF-8. -/\ndef oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_0_0.decoder decodeUrl\n\nend Fvdep.Base64.DecodeUrl.V1_1_0\n",
      "code": "/-- Groups of six bits. Whole bytes leave no bits, two bits or four bits at the end, and zeros fill\nthat last group. -/\ndef sixes : List Bool → List (BitVec 6)\n  | a :: b :: c :: d :: e :: f :: rest => .ofBoolListBE [a, b, c, d, e, f] :: sixes rest\n  | [a, b, c, d] => [.ofBoolListBE [a, b, c, d, false, false]]\n  | [a, b] => [.ofBoolListBE [a, b, false, false, false, false]]\n  | _ => []\n\n/-- One symbol for each group, then `=` signs up to a multiple of four. -/\ndef encodeWith (alphabet : Vector Char 64) (bytes : List UInt8) : List Char :=\n  let groups := sixes (bytes.flatMap fun b => bits b.toBitVec)\n  let text := groups.map fun g => alphabet.get g.toFin\n  text ++ List.replicate ((4 - text.length % 4) % 4) '='\n\n/-- Whole groups of eight bits, one byte each. Bits after the last whole group give no byte. -/\ndef eights : List Bool → List UInt8\n  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>\n    .ofBitVec (.ofBoolListBE [a, b, c, d, e, f, g, h]) :: eights rest\n  | _ => []\n\n/-- The program reads the bytes from the symbols before the first `=`. It accepts the text exactly\nwhen the text is the base64 text of these bytes. -/\ndef decodeWith (alphabet : Vector Char 64) (text : List Char) : Option (List UInt8) :=\n  let symbols := text.takeWhile (· ≠ '=')\n  let bytes := eights (symbols.flatMap fun c => bits (BitVec.ofNat 6 (alphabet.toList.idxOf c)))\n  if encodeWith alphabet bytes = text then some bytes else none\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith url",
      "lines": 18
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Base64.DecodeUrl.decodeUrl",
       "module": "base64.decode_url",
       "proof": "Simplest.Base64.DecodeUrlProof.decodeUrl",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "739b8e0db8373f8e80631963e96f68eefe66b43694e67d0fbe98c86b032e64e2",
       "phase1_export": "bced1e4a9e8a548b179ddd90a3e08fe81b82774514e5536dbf3a8955ff4c7aba",
       "proof_sources": "a77538e6057c5ab511e6a1a2ebdce5757f55fe16b4286c1f8c797d9d4169b333",
       "solution_export": "003d6973017c86f2ccfc9565c333b0542988d1576ced7a04cb15caae4aa1819d",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Base64.DecodeUrl.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "groups",
     "shape": "fn",
     "title": "Four characters at a time",
     "idea": "Read four characters at a time and compute up to three bytes from them. Refuse a wrong length, a character that is no symbol, a wrong = sign, and unused bits that are not zero.",
     "why": "The program no longer makes a list of bits, and no longer encodes the result to check the text.",
     "learn": "The rules for the last group",
     "program": {
      "file": "steps/Steps/Base64/Decode/Groups.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- The number of a symbol. `none` for every other character. -/\ndef value (alphabet : Vector Char 64) (c : Char) : Option Nat := alphabet.toList.idxOf? c\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (alphabet : Vector Char 64) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do\n  let v0 ← value alphabet c0\n  let v1 ← value alphabet c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value alphabet c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value alphabet c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (alphabet : Vector Char 64) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group alphabet c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith alphabet rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decode : List Char → Option (List UInt8) := decodeWith standard\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith url\n\nend Steps.Base64.Decode.Groups\n",
      "code": "/-- The number of a symbol. `none` for every other character. -/\ndef value (alphabet : Vector Char 64) (c : Char) : Option Nat := alphabet.toList.idxOf? c\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (alphabet : Vector Char 64) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) := do\n  let v0 ← value alphabet c0\n  let v1 ← value alphabet c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value alphabet c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value alphabet c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (alphabet : Vector Char 64) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group alphabet c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith alphabet rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith url",
      "lines": 27
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Groups.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Groups\nimport StepsProof.Base64.Text\n\nnamespace StepsProof.Base64.Decode.Groups\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\n\ntheorem same {a : Vector Char 64} (good : Good a) :\n    ∀ text, Steps.Base64.Decode.Groups.decodeWith a text = decodeWith a text\n  | c0 :: c1 :: c2 :: c3 :: rest => by\n    rw [decodeWith_four good, ← same good rest]\n    rfl\n  | [] => (decodeWith_nil a).symm\n  | [_] | [_, _] | [_, _, _] => (decodeWith_short good _ (by simp) (by simp)).symm\n\ntheorem decode : Steps.Base64.Decode.Groups.decode = Fvdep.Base64.Decode.V1_1_0.decode :=\n  funext (same standard_good)\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Groups.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  funext (same url_good)\n\nend StepsProof.Base64.Decode.Groups\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Groups.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.Groups.decodeUrl",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "5dacb1f5c266ae74d06a3ecdea9d2cb6ddf1ace809ede7d61114c9df6c23db1e",
       "phase1_export": "b9ef93b8564067e2bdb81435850aff18964ab4d53568646b621b6dd2ab3cd292",
       "proof_sources": "c665488f3ac4dce60b426ea6f6aee17fd291595862f40225d34e7052354c3cab",
       "solution_export": "a69e3295adfbcfcbdeb1a916e4a017e563ab106d70cf8b995cb61c610f420d50",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Groups.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Groups.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Decode/Groups.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Base64.Decode.Groups\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Decode.Groups\",\n]\nimpl = \"Steps.Base64.Decode.Groups.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.Groups.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "table",
     "shape": "fn",
     "title": "A table of numbers",
     "idea": "Make a table for the 128 ASCII characters. Each place holds the number of the symbol, or nothing for a character that is no symbol.",
     "why": "The program no longer searches the alphabet for each character.",
     "learn": "A table that is made once and read many times",
     "program": {
      "file": "steps/Steps/Base64/Decode/Table.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- For each of the 128 ASCII characters, the number of its symbol, or `none`. -/\ndef valuesOf (alphabet : Vector Char 64) : Array (Option Nat) :=\n  Array.ofFn fun c : Fin 128 => alphabet.toList.idxOf? (Char.ofNat c)\n\n/-- The number of a symbol. `none` for every other character. -/\ndef value (values : Array (Option Nat)) (c : Char) : Option Nat := values.getD c.toNat none\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (values : Array (Option Nat)) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) :=\n  do\n  let v0 ← value values c0\n  let v1 ← value values c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value values c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value values c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (values : Array (Option Nat)) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group values c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith values rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decode : List Char → Option (List UInt8) := decodeWith (valuesOf standard)\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith (valuesOf url)\n\nend Steps.Base64.Decode.Table\n",
      "code": "/-- For each of the 128 ASCII characters, the number of its symbol, or `none`. -/\ndef valuesOf (alphabet : Vector Char 64) : Array (Option Nat) :=\n  Array.ofFn fun c : Fin 128 => alphabet.toList.idxOf? (Char.ofNat c)\n\n/-- The number of a symbol. `none` for every other character. -/\ndef value (values : Array (Option Nat)) (c : Char) : Option Nat := values.getD c.toNat none\n\n/-- Four characters: three bytes, or two before `=`, or one before `==`. The bits that the text does\nnot use must be zero. -/\ndef group (values : Array (Option Nat)) (c0 c1 c2 c3 : Char) (last : Bool) : Option (List UInt8) :=\n  do\n  let v0 ← value values c0\n  let v1 ← value values c1\n  if last && c2 == '=' && c3 == '=' then\n    if v1 % 16 = 0 then\n      some [(v0 * 4 + v1 / 16).toUInt8]\n    else\n      none\n  else\n    let v2 ← value values c2\n    if last && c3 == '=' then\n      if v2 % 4 = 0 then\n        some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8]\n      else\n        none\n    else\n      let v3 ← value values c3\n      some [(v0 * 4 + v1 / 16).toUInt8, (v1 % 16 * 16 + v2 / 4).toUInt8, (v2 % 4 * 64 + v3).toUInt8]\n\ndef decodeWith (values : Array (Option Nat)) : List Char → Option (List UInt8)\n  | c0 :: c1 :: c2 :: c3 :: rest => do\n    let bytes ← group values c0 c1 c2 c3 rest.isEmpty\n    let more ← decodeWith values rest\n    some (bytes ++ more)\n  | [] => some []\n  | _ => none\n\ndef decodeUrl : List Char → Option (List UInt8) := decodeWith (valuesOf url)",
      "lines": 30
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Table.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Table\nimport StepsProof.Base64.Bytes\n\nnamespace StepsProof.Base64.Decode.Table\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Table (valuesOf)\n\n/-- Every symbol has a place in the table. Every other character has no number. -/\ntheorem value_eq {a : Vector Char 64} (ascii : Ascii a) (c : Char) :\n    Steps.Base64.Decode.Table.value (valuesOf a) c = number a c := by\n  have get (n : Nat) :\n    (valuesOf a).getD n none = if n < 128 then a.toList.idxOf? (Char.ofNat n) else none := by\n    rw [valuesOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]\n    split <;> rfl\n  rw [Steps.Base64.Decode.Table.value, get, Char.ofNat_toNat]\n  split\n  · rfl\n  · rename_i large\n    refine (List.idxOf?_eq_none_iff.mpr fun h => large ?_).symm\n    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h\n    have small := ascii ⟨n, Nat.lt_of_lt_of_eq hn (by simp)⟩\n    rw [Vector.getElem_toList]\n    exact UInt32.lt_iff_toNat_lt.mp small\n\ntheorem group_eq {a : Vector Char 64} (ascii : Ascii a) (c0 c1 c2 c3 : Char) (last : Bool) :\n    Steps.Base64.Decode.Table.group (valuesOf a) c0 c1 c2 c3 last = group a c0 c1 c2 c3 last := by\n  simp only [Steps.Base64.Decode.Table.group, group, value_eq ascii]\n\ntheorem same {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    ∀ text, Steps.Base64.Decode.Table.decodeWith (valuesOf a) text = decodeWith a text\n  | c0 :: c1 :: c2 :: c3 :: rest => by\n    rw [decodeWith_four good, ← same good ascii rest, ← group_eq ascii]\n    rfl\n  | [] => (decodeWith_nil a).symm\n  | [_] | [_, _] | [_, _, _] => (decodeWith_short good _ (by simp) (by simp)).symm\n\ntheorem decode : Steps.Base64.Decode.Table.decode = Fvdep.Base64.Decode.V1_1_0.decode :=\n  funext (same standard_good standard_ascii)\n\ntheorem decodeUrl : Steps.Base64.Decode.Table.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  funext (same url_good url_ascii)\n\nend StepsProof.Base64.Decode.Table\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Table.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.Table.decodeUrl",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "3c9beef54b69cb4058f3b1694b979cfa868115c00ac60d2ae91a6d4efb345bf0",
       "phase1_export": "b1299fbf3b89decc6f9a168f0a99f2d8e7769013fe2d4e950531306f6125a7c7",
       "proof_sources": "fdf132d233d9a8a0122ea4bea53987e7d4e7e677338c75923b5be9e62587ac8b",
       "solution_export": "1ac7ec6850a58bb0196fafa91b0608f9f79f542c366dd2f5c0cf7f426fd58d16",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Table.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Table.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Decode/Table.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Base64.Decode.Table\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Decode.Table\",\n]\nimpl = \"Steps.Base64.Decode.Table.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.Table.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "arrays",
     "shape": "abi",
     "title": "Byte arrays instead of lists",
     "idea": "Read the text from one byte array, and add the bytes of the result to the end of another one. The table is a byte array too, with 64 for every byte that is no symbol.",
     "why": "In Lean, a list stores each item in a memory cell of its own. A byte array keeps all its bytes side by side.",
     "learn": "One test for four bytes: the bitwise “or” of their numbers is below 64 only when each number is",
     "program": {
      "file": "steps/Steps/Base64/Decode/Arrays.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf standard) text 0 ByteArray.empty\n\ndef decodeUrl (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf url) text 0 ByteArray.empty\n\nend Steps.Base64.Decode.Arrays\n",
      "code": "/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decodeUrl (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf url) text 0 ByteArray.empty",
      "lines": 41
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Arrays.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Arrays\nimport StepsProof.Base64.Numbers\n\nnamespace StepsProof.Base64.Decode.Arrays\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Arrays (decodeFrom valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Arrays.value (valuesOf a) c = place a c := get_ofFn _ c c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Arrays.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Arrays.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the text from place `i` on after `out`. -/\ntheorem decodeFrom_eq {a : Vector Char 64} (good : Good a) (text : ByteArray) (i : Nat)\n    (out : ByteArray) (hi : i ≤ text.size) :\n    (decodeFrom (valuesOf a) text i out).map (·.data.toList) =\n      (decodeWith a ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by\n  have length : text.data.toList.length = text.size := rfl\n  fun_induction decodeFrom (valuesOf a) text i out with\n  | case1 i out h x y z w hs out1 out2 out3\n    ih =>\n    rw [ih (by omega), drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]\n    cases decodeWith a ((text.data.toList.drop (i + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w hs =>\n    rw [drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,\n      Option.map_none]\n  | case3 i out h0\n    h =>\n    rw [last_eq good, drop_four (i := i) (by omega), List.drop_eq_nil_of_le (i := i + 4) (by omega)]\n    rfl\n  | case4 out h0\n    h1 =>\n    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decodeWith_nil]\n    simp\n  | case5 i out h0 h1\n    h =>\n    rw [decodeWith_short good _\n        (by\n          simp; omega)\n        (by\n          simp; omega)]\n    rfl\n\ntheorem decode :\n    Steps.Base64.Decode.Arrays.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decoder_of standard_good standard_ascii fun text => by\n    rw [Steps.Base64.Decode.Arrays.decode, decodeFrom_eq standard_good text 0 _ (Nat.zero_le _)]\n    simp\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Arrays.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decoder_of url_good url_ascii fun text => by\n    rw [Steps.Base64.Decode.Arrays.decodeUrl, decodeFrom_eq url_good text 0 _ (Nat.zero_le _)]\n    simp\n\nend StepsProof.Base64.Decode.Arrays\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Arrays.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.Arrays.decodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "4d0f216562116d9bd801dcb6e5bc6cac5aa03a9954378b81b05c45d57cb4418a",
       "phase1_export": "7008d414fa62c190ea165942def0c20489fb49527108bc5de4966fb44f403810",
       "proof_sources": "dda867823f6042d021e6d6da66b77a9821e60e3c51abd02d96966623ff610d66",
       "solution_export": "501d71b3f53f5679546b74ac9acb99a07dc8cca4dfa397cfa8086eb7cfd1d432",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Arrays.decodeUrl = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Arrays.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Decode/Arrays.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Arrays\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Decode.Arrays\",\n]\nimpl = \"Steps.Base64.Decode.Arrays.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.Arrays.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "reserve",
     "shape": "abi",
     "title": "Ask for the memory once",
     "idea": "The size of the text gives the largest size of the result: three bytes for every four characters. Ask for this memory at the start.",
     "why": "An array that grows moves to a larger block of memory each time it is full. During the copy, both blocks are in use. An array with reserved memory never moves.",
     "learn": "The largest size of the result, before there is a result",
     "program": {
      "file": "steps/Steps/Base64/Decode/Reserve.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decode (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf standard) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\ndef decodeUrl (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf url) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\nend Steps.Base64.Decode.Reserve\n",
      "code": "/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : ByteArray :=\n  ⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩\n\ndef value (values : ByteArray) (c : UInt8) : UInt8 := values.get! c.toNat\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : ByteArray) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : ByteArray) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decodeUrl (text : ByteArray) : Option ByteArray :=\n  decodeFrom (valuesOf url) text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))",
      "lines": 41
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Reserve.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Reserve\nimport StepsProof.Base64.Numbers\n\nnamespace StepsProof.Base64.Decode.Reserve\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Reserve (decodeFrom valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Reserve.value (valuesOf a) c = place a c := get_ofFn _ c c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Reserve.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Reserve.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the text from place `i` on after `out`. -/\ntheorem decodeFrom_eq {a : Vector Char 64} (good : Good a) (text : ByteArray) (i : Nat)\n    (out : ByteArray) (hi : i ≤ text.size) :\n    (decodeFrom (valuesOf a) text i out).map (·.data.toList) =\n      (decodeWith a ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by\n  have length : text.data.toList.length = text.size := rfl\n  fun_induction decodeFrom (valuesOf a) text i out with\n  | case1 i out h x y z w hs out1 out2 out3\n    ih =>\n    rw [ih (by omega), drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]\n    cases decodeWith a ((text.data.toList.drop (i + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w hs =>\n    rw [drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,\n      Option.map_none]\n  | case3 i out h0\n    h =>\n    rw [last_eq good, drop_four (i := i) (by omega), List.drop_eq_nil_of_le (i := i + 4) (by omega)]\n    rfl\n  | case4 out h0\n    h1 =>\n    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decodeWith_nil]\n    simp\n  | case5 i out h0 h1\n    h =>\n    rw [decodeWith_short good _\n        (by\n          simp; omega)\n        (by\n          simp; omega)]\n    rfl\n\ntheorem decode :\n    Steps.Base64.Decode.Reserve.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decoder_of standard_good standard_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Reserve.decode, decodeFrom_eq standard_good text 0 _ (Nat.zero_le _),\n      empty]\n    simp\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Reserve.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decoder_of url_good url_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Reserve.decodeUrl, decodeFrom_eq url_good text 0 _ (Nat.zero_le _),\n      empty]\n    simp\n\nend StepsProof.Base64.Decode.Reserve\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Reserve.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.Reserve.decodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "933f220ecd883aeec1ad5952d3098b2d2cf7ed68659d9cbef96fbbbf848ce9f9",
       "phase1_export": "f8876925b59d690b8c9b1d7e7666db3e4944c1bc0d2def7385881b16aaec8279",
       "proof_sources": "9ed231b3b6807725122502fc10e96506b7face9eec1b1f08625527dee4806ded",
       "solution_export": "336b59b17609e1c221ada1c29b4b0c3ee10707ab9d2b9de3723bb827fce86b8b",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Reserve.decodeUrl = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Reserve.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Decode/Reserve.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Reserve\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Decode.Reserve\",\n]\nimpl = \"Steps.Base64.Decode.Reserve.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.Reserve.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "unchecked",
     "shape": "abi",
     "title": "Every byte is a place in the table",
     "idea": "Read the table without a check that the place is inside it.",
     "why": "The table has 256 places, and every byte is below 256. A proof inside the program shows this, so the program no longer checks the place.",
     "learn": "A proof inside a program",
     "program": {
      "file": "steps/Steps/Base64/Decode/Unchecked.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Unchecked\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  decodeFrom values text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.Unchecked\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Decode the text from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (text : ByteArray) (i : Nat) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i + 4 < text.size then\n    let x := value values text[i]\n    let y := value values text[i + 1]\n    let z := value values text[i + 2]\n    let w := value values text[i + 3]\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values text (i + 4) out\n    else none\n  else\n    if h : i + 4 = text.size then last values text[i] text[i + 1] text[i + 2] text[i + 3] out\n    else if i = text.size then some out else none\ntermination_by text.size - i\n\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  decodeFrom values text 0 (ByteArray.emptyWithCapacity (text.size / 4 * 3))\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text",
      "lines": 44
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Unchecked.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Unchecked\nimport StepsProof.Base64.Numbers\n\nnamespace StepsProof.Base64.Decode.Unchecked\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Unchecked (decodeFrom valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Unchecked.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Unchecked.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Unchecked.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the text from place `i` on after `out`. -/\ntheorem decodeFrom_eq {a : Vector Char 64} (good : Good a) (text : ByteArray) (i : Nat)\n    (out : ByteArray) (hi : i ≤ text.size) :\n    (decodeFrom (valuesOf a) text i out).map (·.data.toList) =\n      (decodeWith a ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by\n  have length : text.data.toList.length = text.size := rfl\n  fun_induction decodeFrom (valuesOf a) text i out with\n  | case1 i out h x y z w hs out1 out2 out3\n    ih =>\n    rw [ih (by omega), drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]\n    cases decodeWith a ((text.data.toList.drop (i + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w hs =>\n    rw [drop_four (i := i) (by omega)]\n    simp only [List.map_cons, decodeWith_four good,\n      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,\n      Option.map_none]\n  | case3 i out h0\n    h =>\n    rw [last_eq good, drop_four (i := i) (by omega), List.drop_eq_nil_of_le (i := i + 4) (by omega)]\n    rfl\n  | case4 out h0\n    h1 =>\n    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decodeWith_nil]\n    simp\n  | case5 i out h0 h1\n    h =>\n    rw [decodeWith_short good _\n        (by\n          simp; omega)\n        (by\n          simp; omega)]\n    rfl\n\ntheorem decode :\n    Steps.Base64.Decode.Unchecked.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decoder_of standard_good standard_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Unchecked.decode, Steps.Base64.Decode.Unchecked.decodeWhole,\n      decodeFrom_eq standard_good text 0 _ (Nat.zero_le _), empty]\n    simp\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Unchecked.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decoder_of url_good url_ascii fun text => by\n    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl\n    rw [Steps.Base64.Decode.Unchecked.decodeUrl, Steps.Base64.Decode.Unchecked.decodeWhole,\n      decodeFrom_eq url_good text 0 _ (Nat.zero_le _), empty]\n    simp\n\nend StepsProof.Base64.Decode.Unchecked\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Unchecked.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.Unchecked.decodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "3dde66eb07b1c6577370b5b4eafefacbbc32bdb4c4ab0a8cbcb174a80164a64a",
       "phase1_export": "2c72df334de57f7c01488f2a1b5fc90339e7848ff8eb0a3e71c160eff8e5ed93",
       "proof_sources": "673683b74f5439dcb262a56c0cc37b6f44558f0e7ceca18accaf7e364cc6a779",
       "solution_export": "c2c1efbf225464b48e943ed36d42ad6961b166686aaa859de67e9a758bd18fcd",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Unchecked.decodeUrl = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Unchecked.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Decode/Unchecked.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Unchecked\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Decode.Unchecked\",\n]\nimpl = \"Steps.Base64.Decode.Unchecked.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.Unchecked.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "words",
     "shape": "abi",
     "title": "Small pieces, small places",
     "idea": "Read the text in pieces of at most 65,536 bytes. Each place in a piece then fits in 32 bits, and the program computes it with the processor's own arithmetic.",
     "why": "A natural number in Lean can have any size, so the program checks its size before each calculation. A 32-bit number needs no such check. The next step builds on these places.",
     "learn": "The last group stays outside the pieces, because only it can have = signs",
     "program": {
      "file": "steps/Steps/Base64/Decode/Words.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- Decode the whole four-byte groups of a piece from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values piece (i + 4) out\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => decodeFrom values (pieceOf text (4 * groups) k) 0 out)\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.Words\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- Decode the whole four-byte groups of a piece from place `i` on, and add the result to `out`. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      let out := out.push (z * 64 + w)\n      decodeFrom values piece (i + 4) out\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => decodeFrom values (pieceOf text (4 * groups) k) 0 out)\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text",
      "lines": 60
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Words.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Words\nimport StepsProof.Base64.Whole\n\nnamespace StepsProof.Base64.Decode.Words\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Words (Piece decodeFrom decodeWhole pieceOf valuesOf)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Words.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Words.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Words.last, lastBytes, value_eq]\n\n/-- The loop writes the bytes of the whole groups from place `i` on after `out`. -/\ntheorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :\n    (decodeFrom (valuesOf a) piece i out).map (·.data.toList) =\n      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map (out.data.toList ++ ·) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction decodeFrom (valuesOf a) piece i out with\n  | case1 i out h x y z w small next hs out1 out2 out3\n    ih =>\n    rw [ih, show (i + 4).toNat = i.toNat + 4 by omega, wholes_next a (i := i.toNat) (by omega)]\n    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte]\n    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;>\n      simp [ByteArray.data_push, three]\n  | case2 i out h x y z w small next\n    hs =>\n    rw [wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]\n  | case3 i out h =>\n    rw [wholes_short a _\n        (by\n          rw [List.length_map, List.length_drop]; omega),\n      Option.map_some, Option.map_some, List.append_nil]\n\ntheorem decodeWhole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    decodeWhole (valuesOf a) = Fvdep.Abi.V1_0_0.decoder (decodeWith a) := by\n  funext text\n  rw [decodeWhole]\n  dsimp only\n  split\n  · rename_i none\n    exact empty_eq good ascii none\n  · rename_i some\n    split\n    · rename_i h\n      refine whole_eq good ascii h (all_pieces h (fun out k => ?_) rfl) (last_eq good _ _ _ _)\n      rw [decodeFrom_eq]\n      show (wholes a ((List.drop 0 (pieceOf text _ k).val.data.toList).map chr)).map _ = _\n      rw [List.drop_zero, pieceOf, piece_eq]\n    · rename_i h\n      exact odd_eq good ascii some h\n\ntheorem decode :\n    Steps.Base64.Decode.Words.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decodeWhole_eq standard_good standard_ascii\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Words.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decodeWhole_eq url_good url_ascii\n\nend StepsProof.Base64.Decode.Words\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Words.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.Words.decodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "985acd7335b66f3f2efac530a61219972206ea9896fd87c3761301a28d1de949",
       "phase1_export": "a841527d84a52857855c82c84836cbf5b830f5934a360b6dad3cb4af8442f2d6",
       "proof_sources": "cbbf14644b0b87117e2bac524f07b83e28705355e53d3aac73090fb2ee540609",
       "solution_export": "56186d8a31f94928807f8b239987ffe6e99206c86cd0302b7cacefc70ab74433",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Words.decodeUrl = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Words.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Whole.lean",
       "StepsProof/Base64/Decode/Words.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Words\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Whole\",\n  \"StepsProof.Base64.Decode.Words\",\n]\nimpl = \"Steps.Base64.Decode.Words.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.Words.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "inplace",
     "shape": "abi",
     "title": "Write into an array of the final size",
     "idea": "For each piece, first make an array of the final size. Then write each byte to its place.",
     "why": "To add a byte at the end of an array, the program looks for free space and changes the size of the array. To write to a place that is there already, it does neither.",
     "learn": "A second place that moves through the result",
     "program": {
      "file": "steps/Steps/Base64/Decode/InPlace.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => do\n              some (out ++ (← decodePiece values (pieceOf text (4 * groups) k))))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.InPlace\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Read the text piece by piece. The last group can have `=` signs, so it stays outside the\npieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let out ←\n        (List.range (groups / 16384 + 1)).foldlM\n            (fun out k => do\n              some (out ++ (← decodePiece values (pieceOf text (4 * groups) k))))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          out\n    else none\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text",
      "lines": 67
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/InPlace.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.InPlace\nimport StepsProof.Base64.Whole\n\nnamespace StepsProof.Base64.Decode.InPlace\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.InPlace (Piece decodeFrom decodePiece decodeWhole pieceOf valuesOf write)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.InPlace.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.InPlace.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.InPlace.last, lastBytes, value_eq]\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).data.toList =\n      ((out.data.toList.set j.toNat a).set (j.toNat + 1) b).set (j.toNat + 2) c := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).size = out.size := by\n  show (write out j a b c h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the bytes of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray)\n    (size : out.size = j.toNat + 3 * ((piece.val.size - i.toNat) / 4)) (few : out.size ≤ 65536) :\n    (decodeFrom (valuesOf a) piece i j out).map (·.data.toList) =\n      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map\n        (out.data.toList.take j.toNat ++ ·) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction decodeFrom (valuesOf a) piece i j out with\n  | case1 i j out h x y z w small next hs\n    ih =>\n    have next' : (j + 3).toNat = (j.toNat + 3) % 4294967296 := rfl\n    have room : j.toNat + 3 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 4).toNat = i.toNat + 4 by omega, show (j + 3).toNat = j.toNat + 3 by omega,\n      write_eq, take_set_three room, wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte]\n    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;> simp [three]\n  | case2 i j out h x y z w small next\n    hs =>\n    rw [wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]\n  | case3 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [wholes_short a _\n        (by\n          rw [List.length_map, List.length_drop]; omega),\n      Option.map_some, Option.map_some, List.append_nil, List.take_of_length_le full]\n\n/-- The bytes of a piece. -/\ntheorem decodePiece_eq (a : Vector Char 64) (piece : Piece) :\n    (decodePiece (valuesOf a) piece).map (·.data.toList) =\n      wholes a (piece.val.data.toList.map chr) := by\n  have small := piece.property\n  have size : (piece.val.extract 0 (piece.val.size / 4 * 3)).size = piece.val.size / 4 * 3 := by\n    rw [ByteArray.size_extract]\n    omega\n  rw [decodePiece,\n    decodeFrom_eq a piece 0 0 _\n      (by\n        show _ = 0 + 3 * ((piece.val.size - 0) / 4)\n        omega)\n      (by omega)]\n  show (wholes a ((List.drop 0 _).map chr)).map (List.take 0 _ ++ ·) = _\n  rw [List.drop_zero, List.take_zero]\n  simp only [List.nil_append, Option.map_id']\n\n/-- One more piece after `out`. -/\ntheorem step_eq (a : Vector Char 64) (text out : ByteArray) (size k : Nat) :\n    (do\n            some (out ++ (← decodePiece (valuesOf a) (pieceOf text size k))) : Option ByteArray).map\n        (·.data.toList) =\n      (wholes a ((slice (text.data.toList.take size) (65536 * k) 65536).map chr)).map\n        (out.data.toList ++ ·) := by\n  rw [add_piece, decodePiece_eq, pieceOf, piece_eq]\n\ntheorem decodeWhole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    decodeWhole (valuesOf a) = Fvdep.Abi.V1_0_0.decoder (decodeWith a) := by\n  funext text\n  rw [decodeWhole]\n  dsimp only\n  split\n  · rename_i none\n    exact empty_eq good ascii none\n  · rename_i some\n    split\n    · rename_i h\n      exact\n        whole_eq good ascii h (all_pieces h (fun out k => step_eq a text out _ k) rfl)\n          (last_eq good _ _ _ _)\n    · rename_i h\n      exact odd_eq good ascii some h\n\ntheorem decode :\n    Steps.Base64.Decode.InPlace.decode =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decodeWhole_eq standard_good standard_ascii\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.InPlace.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decodeWhole_eq url_good url_ascii\n\nend StepsProof.Base64.Decode.InPlace\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.InPlace.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.InPlace.decodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "4e3d99ba8edd7b83f7bcfa072d83177318fe2741130b2ad2f84e5b9c8a5e981b",
       "phase1_export": "842faf8a90a425655fd76afa60c92547cc9f41af94ca99f1d0a7c17a6eee17f3",
       "proof_sources": "ff8dbe6a8d8ab3f4bdf9d3e5612403bcce35da68c6730ffddabdbeb6cf7e13df",
       "solution_export": "9444b660042edffae446e7535d86da9f557254165cd0e136b2ea717da0c2ca8a",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.InPlace.decodeUrl = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/InPlace.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Whole.lean",
       "StepsProof/Base64/Decode/InPlace.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.InPlace\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Whole\",\n  \"StepsProof.Base64.Decode.InPlace\",\n]\nimpl = \"Steps.Base64.Decode.InPlace.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.InPlace.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    },
    {
     "slug": "tasks",
     "shape": "abi",
     "title": "Pieces at the same time",
     "idea": "Decode each full piece in a task of its own, and the last piece in the program itself. Join the results in their order.",
     "why": "The tasks can run on several processor cores at the same time. To start a task is extra work, so a text of at most one piece starts none.",
     "learn": "One wrong piece makes the program refuse the whole text",
     "program": {
      "file": "steps/Steps/Base64/Decode/Tasks.lean",
      "text": "import Fvdep.Base64.Rfc4648.V1_1_0\n\nnamespace Steps.Base64.Decode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0\n\n/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself decodes the last piece.\nThe last group can have `=` signs, so it stays outside the pieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let count := groups / 16384\n      let tasks :=\n        (List.range count).map fun k =>\n          Task.spawn fun _ => decodePiece values (pieceOf text (4 * groups) k)\n      let rest := decodePiece values (pieceOf text (4 * groups) count)\n      let out ←\n        tasks.foldlM\n            (fun out task => do\n              some (out ++ (← task.get)))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          (out ++ (← rest))\n    else none\n\ndef decode (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf standard) text\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text\n\nend Steps.Base64.Decode.Tasks\n",
      "code": "/-- 256 bytes, so that every byte is a place in the table. -/\nabbrev Table256 := { bytes : ByteArray // bytes.size = 256 }\n\n/-- For each of the 256 bytes, the number of its symbol, or 64 for a byte that is no symbol. -/\ndef valuesOf (alphabet : Vector Char 64) : Table256 :=\n  ⟨⟨Array.ofFn fun c : Fin 256 => (alphabet.toList.idxOf (Char.ofNat c)).toUInt8⟩, Array.size_ofFn⟩\n\n/-- Read the table without a range check: the proof beside it shows that `c` is a place in it. -/\ndef value (values : Table256) (c : UInt8) : UInt8 :=\n  values.val[c.toNat]'(Nat.lt_of_lt_of_eq c.toNat_lt values.property.symm)\n\n/-- A piece of the text: at most 65,536 bytes, so that every place in it fits in 32 bits. -/\nabbrev Piece := { bytes : ByteArray // bytes.size ≤ 65536 }\n\n/-- Piece number `k` of the first `size` bytes of the text. The last one can be smaller. -/\ndef pieceOf (text : ByteArray) (size k : Nat) : Piece :=\n  ⟨text.extract (65536 * k) (min (65536 * k + 65536) size),\n    Nat.le_trans (Nat.le_of_eq ByteArray.size_extract)\n      (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))⟩\n\n/-- `out` with three bytes from place `j` on, written without a range check. -/\ndef write (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) : ByteArray :=\n  let out0 := out.set j.toNat a (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))\n  have h0 : j.toNat + 2 < out0.size := Nat.lt_of_lt_of_eq h (Array.size_set _).symm\n  let out1 := out0.set (j.toNat + 1) b (Nat.lt_of_succ_lt h0)\n  have h1 : j.toNat + 2 < out1.size := Nat.lt_of_lt_of_eq h0 (Array.size_set _).symm\n  out1.set (j.toNat + 2) c h1\n\n/-- Decode the whole four-byte groups of a piece from place `i` on. Write the result over the bytes\nof `out` from place `j` on. -/\ndef decodeFrom (values : Table256) (piece : Piece) (i j : UInt32) (out : ByteArray) :\n    Option ByteArray :=\n  if h : i.toNat + 3 < piece.val.size ∧ j.toNat + 2 < out.size then\n    let x := value values piece.val[i.toNat]\n    let y := value values piece.val[i.toNat + 1]\n    let z := value values piece.val[i.toNat + 2]\n    let w := value values piece.val[i.toNat + 3]\n    have small := piece.property\n    have next : (i + 4).toNat = (i.toNat + 4) % 4294967296 := rfl\n    if x ||| y ||| z ||| w < 64 then\n      decodeFrom values piece (i + 4) (j + 3)\n        (write out j (x * 4 + y / 16) (y * 16 + z / 4) (z * 64 + w) h.2)\n    else none\n  else some out\ntermination_by piece.val.size - i.toNat\ndecreasing_by omega\n\n/-- Decode the whole groups of a piece. A copy of its first bytes gives an array of the final size,\nand the loop writes over it. -/\ndef decodePiece (values : Table256) (piece : Piece) : Option ByteArray :=\n  decodeFrom values piece 0 0 (piece.val.extract 0 (piece.val.size / 4 * 3))\n\n/-- Decode the last four bytes, and add the result to `out`. The byte 61 is `=`. -/\ndef last (values : Table256) (c0 c1 c2 c3 : UInt8) (out : ByteArray) : Option ByteArray :=\n  let x := value values c0\n  let y := value values c1\n  if c3 = 61 then\n    if c2 = 61 then if x ||| y < 64 && y % 16 = 0 then some (out.push (x * 4 + y / 16)) else none\n    else\n      let z := value values c2\n      if x ||| y ||| z < 64 && z % 4 = 0 then\n        let out := out.push (x * 4 + y / 16)\n        some (out.push (y * 16 + z / 4))\n      else none\n  else\n    let z := value values c2\n    let w := value values c3\n    if x ||| y ||| z ||| w < 64 then\n      let out := out.push (x * 4 + y / 16)\n      let out := out.push (y * 16 + z / 4)\n      some (out.push (z * 64 + w))\n    else none\n\n/-- Each full piece runs in a task of its own. Meanwhile the program itself decodes the last piece.\nThe last group can have `=` signs, so it stays outside the pieces. -/\ndef decodeWhole (values : Table256) (text : ByteArray) : Option ByteArray :=\n  let groups := text.size / 4 - 1\n  if text.size = 0 then some ByteArray.empty\n  else\n    if h : 4 * groups + 4 = text.size then do\n      let count := groups / 16384\n      let tasks :=\n        (List.range count).map fun k =>\n          Task.spawn fun _ => decodePiece values (pieceOf text (4 * groups) k)\n      let rest := decodePiece values (pieceOf text (4 * groups) count)\n      let out ←\n        tasks.foldlM\n            (fun out task => do\n              some (out ++ (← task.get)))\n            (ByteArray.emptyWithCapacity (3 * groups + 3))\n      last values text[4 * groups] text[4 * groups + 1] text[4 * groups + 2] text[4 * groups + 3]\n          (out ++ (← rest))\n    else none\n\ndef decodeUrl (text : ByteArray) : Option ByteArray := decodeWhole (valuesOf url) text",
      "lines": 72
     },
     "proof": {
      "file": "steps/StepsProof/Base64/Decode/Tasks.lean",
      "text": "import Fvdep.Base64.Decode.V1_1_0\nimport Fvdep.Base64.DecodeUrl.V1_1_0\nimport Steps.Base64.Decode.Tasks\nimport StepsProof.Base64.Whole\n\nnamespace StepsProof.Base64.Decode.Tasks\n\nopen Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)\nopen Steps.Base64.Decode.Tasks (Piece decodeFrom decodePiece decodeWhole pieceOf valuesOf write)\n\n/-- The table has the number of each byte. -/\ntheorem value_eq (a : Vector Char 64) (c : UInt8) :\n    Steps.Base64.Decode.Tasks.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt\n\ntheorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :\n    (Steps.Base64.Decode.Tasks.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =\n      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by\n  rw [← lastBytes_eq good]\n  simp only [Steps.Base64.Decode.Tasks.last, lastBytes, value_eq]\n\ntheorem write_eq (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).data.toList =\n      ((out.data.toList.set j.toNat a).set (j.toNat + 1) b).set (j.toNat + 2) c := by\n  simp only [write, set_eq]\n\ntheorem write_size (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :\n    (write out j a b c h).size = out.size := by\n  show (write out j a b c h).data.toList.length = out.data.toList.length\n  rw [write_eq, List.length_set, List.length_set, List.length_set]\n\n/-- The loop writes the bytes of the whole groups from place `i` on over the bytes from place `j`\non. -/\ntheorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray)\n    (size : out.size = j.toNat + 3 * ((piece.val.size - i.toNat) / 4)) (few : out.size ≤ 65536) :\n    (decodeFrom (valuesOf a) piece i j out).map (·.data.toList) =\n      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map\n        (out.data.toList.take j.toNat ++ ·) := by\n  have length : piece.val.data.toList.length = piece.val.size := rfl\n  fun_induction decodeFrom (valuesOf a) piece i j out with\n  | case1 i j out h x y z w small next hs\n    ih =>\n    have next' : (j + 3).toNat = (j.toNat + 3) % 4294967296 := rfl\n    have room : j.toNat + 3 ≤ out.data.toList.length := h.2\n    rw [ih\n        (by\n          rw [write_size]; omega)\n        (by\n          rw [write_size]; exact few),\n      show (i + 4).toNat = i.toNat + 4 by omega, show (j + 3).toNat = j.toNat + 3 by omega,\n      write_eq, take_set_three room, wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢\n    simp only [Array.getElem_toList, hs, ↓reduceIte]\n    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;> simp [three]\n  | case2 i j out h x y z w small next\n    hs =>\n    rw [wholes_next a (i := i.toNat) (by omega)]\n    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs\n    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]\n  | case3 i j out\n    h =>\n    have full : out.data.toList.length ≤ j.toNat := by\n      show out.size ≤ _\n      omega\n    rw [wholes_short a _\n        (by\n          rw [List.length_map, List.length_drop]; omega),\n      Option.map_some, Option.map_some, List.append_nil, List.take_of_length_le full]\n\n/-- The bytes of a piece. -/\ntheorem decodePiece_eq (a : Vector Char 64) (piece : Piece) :\n    (decodePiece (valuesOf a) piece).map (·.data.toList) =\n      wholes a (piece.val.data.toList.map chr) := by\n  have small := piece.property\n  have size : (piece.val.extract 0 (piece.val.size / 4 * 3)).size = piece.val.size / 4 * 3 := by\n    rw [ByteArray.size_extract]\n    omega\n  rw [decodePiece,\n    decodeFrom_eq a piece 0 0 _\n      (by\n        show _ = 0 + 3 * ((piece.val.size - 0) / 4)\n        omega)\n      (by omega)]\n  show (wholes a ((List.drop 0 _).map chr)).map (List.take 0 _ ++ ·) = _\n  rw [List.drop_zero, List.take_zero]\n  simp only [List.nil_append, Option.map_id']\n\n/-- One more piece after `out`. -/\ntheorem step_eq (a : Vector Char 64) (text out : ByteArray) (size k : Nat) :\n    (do\n            some (out ++ (← decodePiece (valuesOf a) (pieceOf text size k))) : Option ByteArray).map\n        (·.data.toList) =\n      (wholes a ((slice (text.data.toList.take size) (65536 * k) 65536).map chr)).map\n        (out.data.toList ++ ·) := by\n  rw [add_piece, decodePiece_eq, pieceOf, piece_eq]\n\ntheorem decodeWhole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :\n    decodeWhole (valuesOf a) = Fvdep.Abi.V1_0_0.decoder (decodeWith a) := by\n  funext text\n  rw [decodeWhole]\n  dsimp only\n  split\n  · rename_i none\n    exact empty_eq good ascii none\n  · rename_i some\n    split\n    · rename_i h\n      refine (tasks_eq (fun k => decodePiece (valuesOf a) (pieceOf text _ k)) _ _ _).trans ?_\n      exact\n        whole_eq good ascii h (all_pieces h (fun out k => step_eq a text out _ k) rfl)\n          (last_eq good _ _ _ _)\n    · rename_i h\n      exact odd_eq good ascii some h\n\ntheorem decode :\n    Steps.Base64.Decode.Tasks.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=\n  decodeWhole_eq standard_good standard_ascii\n\ntheorem decodeUrl :\n    Steps.Base64.Decode.Tasks.decodeUrl =\n      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=\n  decodeWhole_eq url_good url_ascii\n\nend StepsProof.Base64.Decode.Tasks\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Base64.Decode.Tasks.decodeUrl",
       "module": "base64.decode_url",
       "proof": "StepsProof.Base64.Decode.Tasks.decodeUrl",
       "shape": "abi",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "54116519bebc667e52d34a5028689ac802d7ba56f225f0086a792d9d5c016dd4",
       "phase1_export": "06cb4a4273f5f12db5a3b620fa246ad44402565ec4f6969030faed708f592846",
       "proof_sources": "7d4c8848aa8372f7252cfdd9945b58ee11a3ff8f6e94a7d4afc920919144ca84",
       "solution_export": "3e8cde3f949f40fd32e0c1375adca32847f7e55bf39216e9ad79082e0fa5902b",
       "spec_closure": "d47c69d7b97bd48fb87c830625498e60e8f743c06d903ffb45c65b891e6739c8"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Base64.Decode.Tasks.decodeUrl = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Base64/Decode/Tasks.lean",
       "StepsProof/Base64/Text.lean",
       "StepsProof/Base64/Bytes.lean",
       "StepsProof/Base64/Numbers.lean",
       "StepsProof/Base64/Places.lean",
       "StepsProof/Base64/Whole.lean",
       "StepsProof/Base64/Decode/Tasks.lean"
      ],
      "text": "[modules.\"base64.decode_url\"]\nversion = \"1.1.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Base64.Decode.Tasks\"]\nproof_modules = [\n  \"StepsProof.Base64.Text\",\n  \"StepsProof.Base64.Bytes\",\n  \"StepsProof.Base64.Numbers\",\n  \"StepsProof.Base64.Places\",\n  \"StepsProof.Base64.Whole\",\n  \"StepsProof.Base64.Decode.Tasks\",\n]\nimpl = \"Steps.Base64.Decode.Tasks.decodeUrl\"\nproof = \"StepsProof.Base64.Decode.Tasks.decodeUrl\"\n"
     },
     "measured": {
      "why": "Not measured for this alphabet"
     }
    }
   ],
   "retired": []
  },
  {
   "id": "semver.parse",
   "version": "1.1.0",
   "current": "1.1.0",
   "older": [
    "1.0.0"
   ],
   "title": "Read the text of a version",
   "short": "The parser gives back the version that the text stands for, and refuses every other text.",
   "standard": "Semantic Versioning 2.0.0, sections 2, 9 and 10",
   "link": "https://semver.org/spec/v2.0.0.html#spec-item-2",
   "type": "List Char → Option Version",
   "module": "Fvdep.Semver.Parse.V1_1_0",
   "file": "Fvdep/Semver/Parse/V1_1_0.lean",
   "bytesForm": null,
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is a parser correct?",
      "doc": "A correct parser returns `v` exactly when the text is the text of `v`. It refuses every other text.",
      "head": "def Correct (parse : List Char → Option Version) : Prop :=",
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "line": 42,
      "rows": [
       {
        "says": "A parser is correct when it returns a version exactly when the whole text is the text of that version. It refuses every other text.",
        "lean": "∀ text v, parse text = some v ↔ IsVersion text v",
        "needs": []
       }
      ],
      "uses": [
       "Version",
       "IsVersion"
      ]
     },
     {
      "name": "IsVersion",
      "lead": "What is the text of a version?",
      "doc": "`text` is the text of the version `v`. Major, minor and patch are numbers in the digits 0 to 9, without leading zeros, with a dot between them (§2). The pre-release identifiers follow a hyphen (§9), and the build identifiers follow a plus sign (§10). A build identifier is a word, even when it is digits alone. The text holds nothing else.",
      "head": "abbrev IsVersion (text : List Char) (v : Version) : Prop :=",
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "line": 31,
      "rows": [
       {
        "says": "First come major, minor and patch, with a dot between them. Each one is a number in the digits 0 to 9, without leading zeros.",
        "lean": "text = dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10)) ++",
        "needs": []
       },
       {
        "says": "When the version has pre-release identifiers, a hyphen comes next, then these identifiers with a dot between them. When it has none, there is no hyphen.",
        "lean": "part '-' (v.pre.map identText) ++",
        "needs": []
       },
       {
        "says": "When the version has build identifiers, a plus sign comes next, then these identifiers with a dot between them. When it has none, there is no plus sign. Nothing else is in the text.",
        "lean": "part '+' v.build ∧",
        "needs": [
         {
          "part": "text = dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10)) ++ part '-' (v.pre.map identText) ++ part '+' v.build",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "text",
            "kind": "text",
            "text": "1.2.4"
           },
           {
            "name": "v",
            "kind": "text",
            "text": "1.2.3"
           }
          ],
          "proof": "Statements.Semver.text",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       },
       {
        "says": "Each pre-release identifier is a number or a word. A number is in the digits 0 to 9, without leading zeros. A word has one or more characters, each an ASCII letter, an ASCII digit or a hyphen. A word is not digits alone.",
        "lean": "v.pre.all isIdent ∧",
        "needs": [
         {
          "part": "v.pre.all isIdent",
          "if": "Without this part",
          "then": "this would count as true",
          "at": [
           {
            "name": "text",
            "kind": "text",
            "text": "1.0.0-01"
           },
           {
            "name": "v",
            "kind": "text",
            "text": "1.0.0-01"
           }
          ],
          "proof": "Statements.Semver.pre_identifiers",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       },
       {
        "says": "Each build identifier has one or more characters, each an ASCII letter, an ASCII digit or a hyphen. It can be digits alone, even with leading zeros.",
        "lean": "v.build.all isWord",
        "needs": [
         {
          "part": "v.build.all isWord",
          "if": "Without this part",
          "then": "this would count as true",
          "at": [
           {
            "name": "text",
            "kind": "text",
            "text": "1.0.0+a_b"
           },
           {
            "name": "v",
            "kind": "text",
            "text": "1.0.0+a_b"
           }
          ],
          "proof": "Statements.Semver.build_identifiers",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       }
      ],
      "uses": [
       "Version",
       "dotted",
       "part",
       "identText",
       "isIdent",
       "isWord"
      ]
     }
    ],
    "bytes": [],
    "words": [
     {
      "name": "Ident",
      "doc": "A pre-release identifier (§9): numeric or alphanumeric.",
      "lean": "inductive Ident where\n  | num (n : Nat)\n  | alnum (s : List Char)\n  deriving DecidableEq, Repr",
      "file": "Fvdep/Semver/Version/V1_0_0.lean",
      "line": 6
     },
     {
      "name": "Version",
      "doc": "`major.minor.patch` (§2), pre-release identifiers (§9), build identifiers (§10).",
      "lean": "structure Version where\n  major : Nat\n  minor : Nat\n  patch : Nat\n  pre : List Ident\n  build : List (List Char)\n  deriving DecidableEq, Repr",
      "file": "Fvdep/Semver/Version/V1_0_0.lean",
      "line": 12
     },
     {
      "name": "dotted",
      "doc": "The words with a dot between them.",
      "lean": "def dotted (words : List (List Char)) : List Char := ['.'].intercalate words",
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "line": 11
     },
     {
      "name": "part",
      "doc": "`sign`, then the words with a dot between them. Nothing at all when there are no words.",
      "lean": "def part (sign : Char) (words : List (List Char)) : List Char :=\n  if words = [] then [] else sign :: dotted words",
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "line": 14
     },
     {
      "name": "identText",
      "doc": "§9: a number in the digits 0 to 9, without leading zeros. A word as it is.",
      "lean": "def identText : Ident → List Char\n  | .num n => Nat.toDigits 10 n\n  | .alnum word => word",
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "line": 18
     },
     {
      "name": "isWord",
      "doc": "§9, §10: one or more characters, each an ASCII letter, an ASCII digit or a hyphen.",
      "lean": "def isWord (word : List Char) : Bool := word ≠ [] && word.all fun c => c.isAlphanum || c = '-'",
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "line": 23
     },
     {
      "name": "isIdent",
      "doc": "§9: a number, or a word that is not digits alone. Digits alone are a number.",
      "lean": "def isIdent : Ident → Bool\n  | .num _ => true\n  | .alnum word => isWord word && !word.all Char.isDigit",
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "line": 26
     }
    ]
   },
   "about": [
    "`semver.parse@1.1.0`: SemVer 2.0.0 §2, §9 and §10, the text of a version. `Correct` is the statement. `IsVersion`, which it uses, says what the text of a version is. The definitions above it are the words that it uses. The program below it is the simplest one that follows it."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `parse` for every input.",
     "lean": "∀ f, Correct f ↔ f = parse",
     "file": "Fvdep/Semver/Parse/V1_1_0.lean",
     "line": 73,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Semver/Parse/V1_1_0.lean",
      "line": 232
     }
    }
   ],
   "examples": [
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0.0-rc.1+build.05"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "1.0.0-rc.1+build.05"
     },
     "note": "A build identifier can have leading zeros."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "One of the three numbers is missing."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "01.0.0"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "A number has no leading zeros."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0.0-01"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "This is also true for a number in a pre-release."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "v1.0.0"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "A version starts with a digit."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0.0-"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "refused"
     },
     "note": "No identifier follows the hyphen."
    }
   ],
   "figure": {
    "kind": "anatomy",
    "pieces": [
     {
      "text": "1",
      "name": "major"
     },
     {
      "text": "."
     },
     {
      "text": "0",
      "name": "minor"
     },
     {
      "text": "."
     },
     {
      "text": "0",
      "name": "patch"
     },
     {
      "text": "-"
     },
     {
      "text": "rc",
      "name": "pre-release"
     },
     {
      "text": "."
     },
     {
      "text": "1",
      "name": "pre-release"
     },
     {
      "text": "+"
     },
     {
      "text": "build",
      "name": "build"
     },
     {
      "text": "."
     },
     {
      "text": "05",
      "name": "build"
     }
    ]
   },
   "stepsOf": null,
   "measured": {
    "per": "one text, the mean of a set of texts",
    "inputs": "Releases: 8 texts, such as 4.17.21. With identifiers: 12 texts, such as 1.0.0-alpha.1. Long identifiers: 4 texts, each with an identifier of 96 letters. Refused: 8 texts that are not versions, such as v1.2.3.",
    "cases": [
     {
      "name": "releases",
      "group": "Texts",
      "label": "Releases",
      "unit": "ns"
     },
     {
      "name": "identifiers",
      "group": "Texts",
      "label": "With identifiers",
      "unit": "µs"
     },
     {
      "name": "long",
      "group": "Texts",
      "label": "Long identifiers",
      "unit": "µs"
     },
     {
      "name": "refused",
      "group": "Texts",
      "label": "Refused",
      "unit": "µs"
     }
    ],
    "memory": {
     "case": "long",
     "first": {
      "long": {
       "label": "One text",
       "of": "long identifiers"
      }
     }
    }
   },
   "steps": [
    {
     "slug": "contract",
     "shape": "fn",
     "title": "Read, then check the statement",
     "idea": "Cut the text at the plus sign, the hyphen and the dots, and read the parts into a version. Then accept it only when the statement holds: its identifiers have the right form, and the version written as a text is the input again.",
     "why": "The check at the end refuses every wrong text. So the program does not test the parts while it reads them. It is made to be read, not to be fast.",
     "learn": "How to cut a text at a sign",
     "program": {
      "file": "Fvdep/Semver/Parse/V1_1_0.lean",
      "text": "import Fvdep.Semver.Version.V1_0_0\n\n/-! `semver.parse@1.1.0`: SemVer 2.0.0 §2, §9 and §10, the text of a version. `Correct` is the\nstatement. `IsVersion`, which it uses, says what the text of a version is. The definitions above it\nare the words that it uses. The program below it is the simplest one that follows it. -/\n\nnamespace Fvdep.Semver.Parse.V1_1_0\n\nopen Fvdep.Semver.Version.V1_0_0\n\n/-- The words with a dot between them. -/\ndef dotted (words : List (List Char)) : List Char := ['.'].intercalate words\n\n/-- `sign`, then the words with a dot between them. Nothing at all when there are no words. -/\ndef part (sign : Char) (words : List (List Char)) : List Char :=\n  if words = [] then [] else sign :: dotted words\n\n/-- §9: a number in the digits 0 to 9, without leading zeros. A word as it is. -/\ndef identText : Ident → List Char\n  | .num n => Nat.toDigits 10 n\n  | .alnum word => word\n\n/-- §9, §10: one or more characters, each an ASCII letter, an ASCII digit or a hyphen. -/\ndef isWord (word : List Char) : Bool := word ≠ [] && word.all fun c => c.isAlphanum || c = '-'\n\n/-- §9: a number, or a word that is not digits alone. Digits alone are a number. -/\ndef isIdent : Ident → Bool\n  | .num _ => true\n  | .alnum word => isWord word && !word.all Char.isDigit\n\n/-- `text` is the text of the version `v`. Major, minor and patch are numbers in the digits 0 to 9,\nwithout leading zeros, with a dot between them (§2). The pre-release identifiers follow a hyphen\n(§9), and the build identifiers follow a plus sign (§10). A build identifier is a word, even when it\nis digits alone. The text holds nothing else. -/\nabbrev IsVersion (text : List Char) (v : Version) : Prop :=\n  text =\n      dotted ([v.major, v.minor, v.patch].map (Nat.toDigits 10)) ++\n        part '-' (v.pre.map identText) ++\n        part '+' v.build ∧\n    v.pre.all isIdent ∧ v.build.all isWord\n\n/-- A correct parser returns `v` exactly when the text is the text of `v`. It refuses every other\ntext. -/\ndef Correct (parse : List Char → Option Version) : Prop :=\n  ∀ text v, parse text = some v ↔ IsVersion text v\n\n/-! ## The simplest program -/\n\n/-- The number that a list of the digits 0 to 9 stands for. -/\ndef number (digits : List Char) : Nat := Nat.ofDigitChars 10 digits 0\n\ndef ident (word : List Char) : Ident :=\n  if word.all Char.isDigit then .num (number word) else .alnum word\n\n/-- The text before the first `sign`, and the text after it, cut at each dot. A part can be empty.\nWithout a `sign`: the whole text, and no parts. -/\ndef cut (sign : Char) (text : List Char) : List Char × List (List Char) :=\n  match text.dropWhile (· ≠ sign) with\n  | [] => (text, [])\n  | _ :: rest => (text.takeWhile (· ≠ sign), rest.splitOn '.')\n\n/-- The program reads the parts into a version. It accepts the text exactly when the text is the\ntext of this version. -/\ndef parse (text : List Char) : Option Version :=\n  let (rest, build) := cut '+' text\n  let (core, pre) := cut '-' rest\n  match core.splitOn '.' with\n  | [major, minor, patch] =>\n    let v : Version := ⟨number major, number minor, number patch, pre.map ident, build⟩\n    if IsVersion text v then some v else none\n  | _ => none\n\n/-- A program is correct exactly when it gives the same result as `parse` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = parse\n\nend Fvdep.Semver.Parse.V1_1_0\n",
      "code": "/-- The number that a list of the digits 0 to 9 stands for. -/\ndef number (digits : List Char) : Nat := Nat.ofDigitChars 10 digits 0\n\ndef ident (word : List Char) : Ident :=\n  if word.all Char.isDigit then .num (number word) else .alnum word\n\n/-- The text before the first `sign`, and the text after it, cut at each dot. A part can be empty.\nWithout a `sign`: the whole text, and no parts. -/\ndef cut (sign : Char) (text : List Char) : List Char × List (List Char) :=\n  match text.dropWhile (· ≠ sign) with\n  | [] => (text, [])\n  | _ :: rest => (text.takeWhile (· ≠ sign), rest.splitOn '.')\n\n/-- The program reads the parts into a version. It accepts the text exactly when the text is the\ntext of this version. -/\ndef parse (text : List Char) : Option Version :=\n  let (rest, build) := cut '+' text\n  let (core, pre) := cut '-' rest\n  match core.splitOn '.' with\n  | [major, minor, patch] =>\n    let v : Version := ⟨number major, number minor, number patch, pre.map ident, build⟩\n    if IsVersion text v then some v else none\n  | _ => none",
      "lines": 15
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Semver.Parse.parse",
       "module": "semver.parse",
       "proof": "Simplest.Semver.ParseProof.parse",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "285d808215cdff214cc90ffa06cdcd28be0500c942b4ab8239e3d7226a82a9dc",
       "phase1_export": "b6ccc3a88922aaf91c30cd12cd91d23d56bf5f30d4fcce5290ffb5eb2d503abd",
       "proof_sources": "ee27513cd2f526f89e091d1548f42a6e0112085e31e32b8b3dec0c7adbdf0735",
       "solution_export": "699ba22514815b1e6a5ab140be279c167e3dc67a0390a6fb8f46eb2ea5d5793c",
       "spec_closure": "77eccfd78b5e04a4a4f319251c591013f36ac6d36d8ea6f21592a61b77f034d2"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Semver.Parse.parse = Fvdep.Semver.Parse.V1_1_0.parse",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "times": {
       "releases": {
        "text": "558",
        "least": "538",
        "most": "591",
        "used": "558",
        "ns": 557.8,
        "each": [
         555.1,
         546.8,
         561.2,
         563.2,
         546.8,
         560.5,
         591.2,
         538.2
        ],
        "change": ""
       },
       "identifiers": {
        "text": "1.05",
        "least": "1.03",
        "most": "1.09",
        "used": "1.05",
        "ns": 1047.0,
        "each": [
         1049.0,
         1035.0,
         1044.0,
         1065.0,
         1040.0,
         1034.0,
         1094.0,
         1054.0
        ],
        "change": ""
       },
       "long": {
        "text": "12.8",
        "least": "12.6",
        "most": "13.6",
        "used": "12.8",
        "ns": 12840.0,
        "each": [
         12900.0,
         13590.0,
         12590.0,
         12900.0,
         12780.0,
         13010.0,
         12640.0,
         12580.0
        ],
        "change": ""
       },
       "refused": {
        "text": "1.12",
        "least": "1.11",
        "most": "1.15",
        "used": "1.12",
        "ns": 1119.0,
        "each": [
         1152.0,
         1113.0,
         1117.0,
         1114.0,
         1134.0,
         1150.0,
         1121.0,
         1117.0
        ],
        "change": ""
       }
      },
      "memory": {
       "long": {
        "under": "128 KiB"
       }
      }
     }
    },
    {
     "slug": "rules",
     "shape": "fn",
     "title": "A rule for each part",
     "idea": "Check each part by a rule of its own. A number has no leading zeros. A word has at least one character, and only ASCII letters, digits and hyphens.",
     "why": "The program no longer writes the version as a text to compare it with the input.",
     "learn": "What can be wrong in each part",
     "program": {
      "file": "steps/Steps/Semver/Parse/Rules.lean",
      "text": "import Fvdep.Semver.Version.V1_0_0\n\nnamespace Steps.Semver.Parse.Rules\n\nopen Fvdep.Semver.Version.V1_0_0\n\n/-- Read decimal digits as a number. An empty text and a leading zero are refused. -/\ndef number (digits : List Char) : Option Nat :=\n  match digits with\n  | [] => none\n  | ['0'] => some 0\n  | '0' :: _ => none\n  | _ => if digits.all Char.isDigit then some (Nat.ofDigitChars 10 digits 0) else none\n\ndef isWord (word : List Char) : Bool := word ≠ [] && word.all fun c => c.isAlphanum || c = '-'\n\ndef ident (word : List Char) : Option Ident :=\n  if word.all Char.isDigit then (number word).map .num\n  else if isWord word then some (.alnum word) else none\n\n/-- The text before the first `sign`, and the parts between the dots after it. -/\ndef cut (sign : Char) (text : List Char) : List Char × List (List Char) :=\n  match text.dropWhile (· ≠ sign) with\n  | [] => (text, [])\n  | _ :: rest => (text.takeWhile (· ≠ sign), rest.splitOn '.')\n\n/-- Check each part by its own rule. The program does not write the version as a text again. -/\ndef parse (text : List Char) : Option Version := do\n  let (rest, build) := cut '+' text\n  let (core, pre) := cut '-' rest\n  let [major, minor, patch] := core.splitOn '.' | none\n  let major ← number major\n  let minor ← number minor\n  let patch ← number patch\n  let pre ← pre.mapM ident\n  if build.all isWord then\n    some ⟨major, minor, patch, pre, build⟩\n  else\n    none\n\nend Steps.Semver.Parse.Rules\n",
      "code": "/-- Read decimal digits as a number. An empty text and a leading zero are refused. -/\ndef number (digits : List Char) : Option Nat :=\n  match digits with\n  | [] => none\n  | ['0'] => some 0\n  | '0' :: _ => none\n  | _ => if digits.all Char.isDigit then some (Nat.ofDigitChars 10 digits 0) else none\n\ndef isWord (word : List Char) : Bool := word ≠ [] && word.all fun c => c.isAlphanum || c = '-'\n\ndef ident (word : List Char) : Option Ident :=\n  if word.all Char.isDigit then (number word).map .num\n  else if isWord word then some (.alnum word) else none\n\n/-- The text before the first `sign`, and the parts between the dots after it. -/\ndef cut (sign : Char) (text : List Char) : List Char × List (List Char) :=\n  match text.dropWhile (· ≠ sign) with\n  | [] => (text, [])\n  | _ :: rest => (text.takeWhile (· ≠ sign), rest.splitOn '.')\n\n/-- Check each part by its own rule. The program does not write the version as a text again. -/\ndef parse (text : List Char) : Option Version := do\n  let (rest, build) := cut '+' text\n  let (core, pre) := cut '-' rest\n  let [major, minor, patch] := core.splitOn '.' | none\n  let major ← number major\n  let minor ← number minor\n  let patch ← number patch\n  let pre ← pre.mapM ident\n  if build.all isWord then\n    some ⟨major, minor, patch, pre, build⟩\n  else\n    none",
      "lines": 26
     },
     "proof": {
      "file": "steps/StepsProof/Semver/Parse/Rules.lean",
      "text": "import FvdepProofs.Semver.Parse.V1_1_0\nimport Steps.Semver.Parse.Rules\n\n/-! The 1.0.0 contract is itself a program that reads each part by its own rule. The library proves\nthat it equals the program of 1.1.0. So each rule here is compared with the one there. -/\n\nnamespace StepsProof.Semver.Parse.Rules\n\nopen Fvdep.Semver.Version.V1_0_0 (Version)\nopen FvdepProofs.Semver.Parse.V1_0_0 (splitFirst_none splitFirst_some)\nopen FvdepProofs.Semver.Parse.V1_1_0 (char_eq cut_at cut_without)\nopen Steps.Semver.Parse.Rules (cut ident isWord number)\n\ntheorem number_eq (digits : List Char) :\n    number digits = Fvdep.Semver.Parse.V1_0_0.numeric digits := by\n  unfold number Fvdep.Semver.Parse.V1_0_0.numeric\n  split\n  · rfl\n  · rfl\n  · rename_i rest h\n    cases rest with\n    | nil => exact absurd rfl h\n    | cons c rest => simp\n  · rename_i none zero zeros\n    cases digits with\n    | nil => exact absurd rfl none\n    | cons c rest =>\n      have first : c ≠ '0' := fun e => zeros rest (e ▸ rfl)\n      by_cases all : (c :: rest).all Char.isDigit = true <;>\n        simp [all, first, Nat.ofDigitChars_eq_foldl]\n\ntheorem isWord_eq (word : List Char) :\n    isWord word = !(word.isEmpty || !word.all Fvdep.Semver.Parse.V1_0_0.identChar) := by\n  simp only [isWord, char_eq]\n  cases word <;> simp\n\ntheorem ident_eq (word : List Char) : ident word = Fvdep.Semver.Parse.V1_0_0.preIdent word := by\n  rw [ident, Fvdep.Semver.Parse.V1_0_0.preIdent, isWord_eq, number_eq]\n  cases word with\n  | nil => rfl\n  | cons c rest =>\n    by_cases digits : (c :: rest).all Char.isDigit = true\n    · have all : (c :: rest).all Fvdep.Semver.Parse.V1_0_0.identChar = true :=\n        List.all_eq_true.mpr fun d hd =>\n          FvdepProofs.Semver.Parse.V1_0_0.identChar_of_isDigit (List.all_eq_true.mp digits d hd)\n      simp only [digits, all, ↓reduceIte, List.isEmpty_cons, Bool.not_true, Bool.or_self,\n        Bool.false_eq_true]\n    · by_cases all : (c :: rest).all Fvdep.Semver.Parse.V1_0_0.identChar = true <;>\n        simp only [digits, all, ↓reduceIte, List.isEmpty_cons, Bool.not_true, Bool.not_false,\n          Bool.or_self, Bool.false_or, Bool.false_eq_true]\n\ntheorem builds_eq (words : List (List Char)) :\n    words.mapM Fvdep.Semver.Parse.V1_0_0.buildIdent =\n      if words.all isWord then some words else none := by\n  induction words with\n  | nil => rfl\n  | cons word words\n    ih =>\n    have one :\n      Fvdep.Semver.Parse.V1_0_0.buildIdent word = if isWord word then some word else none := by\n      rw [Fvdep.Semver.Parse.V1_0_0.buildIdent, isWord_eq]\n      cases word.isEmpty || !word.all Fvdep.Semver.Parse.V1_0_0.identChar <;> rfl\n    rw [List.mapM_cons, ih, one, List.all_cons]\n    cases isWord word <;> cases words.all isWord <;> rfl\n\ntheorem split_eq (sign : Char) :\n    ∀ text : List Char, Fvdep.Semver.Parse.V1_0_0.splitOn sign text = text.splitOn sign\n  | [] => rfl\n  | c :: text => by\n    rw [Fvdep.Semver.Parse.V1_0_0.splitOn, List.splitOn_cons_eq_ite_modifyHead, split_eq sign text]\n    by_cases h : c = sign\n    · simp [h]\n    · have some := List.splitOn_ne_nil sign text\n      cases e : text.splitOn sign with\n      | nil => exact absurd e some\n      | cons word words => simp [h]\n\n/-- The parts that `cut` gives, from the 1.0.0 contract's way to cut. -/\ntheorem cut_eq (sign : Char) (text : List Char) :\n    cut sign text =\n      match Fvdep.Semver.Parse.V1_0_0.splitFirst sign text with\n      | (before, none) => (before, [])\n      | (before, some rest) => (before, rest.splitOn '.') := by\n  split <;> rename_i h\n  · obtain ⟨rfl, no⟩ := splitFirst_none h\n    exact cut_without no\n  · obtain ⟨rfl, no⟩ := splitFirst_some h\n    exact cut_at no\n\n/-- A check before the last part, or after it. -/\ntheorem check_eq {α β : Type} (p : Prop) [Decidable p] (a : α) (next : α → Option β) :\n    ((if p then some a else none) >>= next) = if p then next a else none := by split <;> rfl\n\ntheorem parse : Steps.Semver.Parse.Rules.parse = Fvdep.Semver.Parse.V1_1_0.parse := by\n  rw [FvdepProofs.Semver.Parse.V1_1_0.same]\n  funext text\n  have idents : ident = Fvdep.Semver.Parse.V1_0_0.preIdent := funext ident_eq\n  rw [Steps.Semver.Parse.Rules.parse, Fvdep.Semver.Parse.V1_0_0.parse, cut_eq]\n  rcases Fvdep.Semver.Parse.V1_0_0.splitFirst '+' text with ⟨rest, _ | build⟩ <;>\n    simp only [cut_eq] <;>\n    rcases Fvdep.Semver.Parse.V1_0_0.splitFirst '-' rest with ⟨core, _ | pre⟩ <;>\n    simp only [split_eq, number_eq, idents, builds_eq, check_eq] <;>\n    rcases core.splitOn '.' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, more⟩⟩⟩⟩ <;>\n    rfl\n\nend StepsProof.Semver.Parse.Rules\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Semver.Parse.Rules.parse",
       "module": "semver.parse",
       "proof": "StepsProof.Semver.Parse.Rules.parse",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "65510106f695c94259fd36d24dbf5db75f3628853d8df94ed5348263b1af6f0e",
       "phase1_export": "66fa04f8eabe1a9b9abee32e0f0429e4f2c79b040a7711c0e829a7cba5e83cc2",
       "proof_sources": "4a3008ac3fb959488bbc59e5792528c04b5578b1ffbc9fdf7386e628f622564e",
       "solution_export": "a149c781110d97ed8d80933f8921855802356990a1befb99fbd35835479de86f",
       "spec_closure": "77eccfd78b5e04a4a4f319251c591013f36ac6d36d8ea6f21592a61b77f034d2"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Semver.Parse.Rules.parse = Fvdep.Semver.Parse.V1_1_0.parse",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Semver/Parse/Rules.lean",
       "StepsProof/Semver/Parse/Rules.lean"
      ],
      "text": "[modules.\"semver.parse\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Semver.Parse.Rules\"]\nproof_modules = [\"StepsProof.Semver.Parse.Rules\"]\nimpl = \"Steps.Semver.Parse.Rules.parse\"\nproof = \"StepsProof.Semver.Parse.Rules.parse\"\n"
     },
     "measured": {
      "times": {
       "releases": {
        "text": "252",
        "least": "248",
        "most": "256",
        "used": "252",
        "ns": 252.4,
        "each": [
         248.9,
         255.9,
         247.9,
         254.0,
         254.7,
         252.2,
         252.6,
         250.1
        ],
        "change": "about 2.2 times as fast as the step before"
       },
       "identifiers": {
        "text": "0.528",
        "least": "0.496",
        "most": "0.627",
        "used": "0.527",
        "ns": 528.0,
        "each": [
         555.0,
         506.5,
         515.3,
         495.8,
         627.1,
         554.7,
         529.1,
         526.8
        ],
        "change": "about 2.0 times as fast as the step before"
       },
       "long": {
        "text": "5.42",
        "least": "5.33",
        "most": "5.75",
        "used": "5.41",
        "ns": 5415.0,
        "each": [
         5369.0,
         5754.0,
         5475.0,
         5443.0,
         5334.0,
         5347.0,
         5387.0,
         5451.0
        ],
        "change": "about 2.4 times as fast as the step before"
       },
       "refused": {
        "text": "0.497",
        "least": "0.492",
        "most": "0.521",
        "used": "0.497",
        "ns": 496.7,
        "each": [
         521.2,
         495.8,
         494.1,
         492.9,
         507.8,
         491.5,
         498.1,
         497.6
        ],
        "change": "about 2.3 times as fast as the step before"
       }
      },
      "memory": {
       "long": {
        "under": "128 KiB"
       }
      }
     }
    },
    {
     "slug": "onepass",
     "shape": "fn",
     "title": "Once from left to right",
     "idea": "Read one character after the other. A dot, a hyphen or a plus sign ends a part and says what comes next.",
     "why": "The program no longer cuts the text into parts before it reads them.",
     "learn": "Functions that give back what they have read, and the text that is left",
     "program": {
      "file": "steps/Steps/Semver/Parse/OnePass.lean",
      "text": "import Fvdep.Semver.Version.V1_0_0\n\nnamespace Steps.Semver.Parse.OnePass\n\nopen Fvdep.Semver.Version.V1_0_0\n\n/-- The number that starts with `n` and goes on with the next digits, and the text after them. -/\ndef digits (n : Nat) : List Char → Nat × List Char\n  | [] => (n, [])\n  | c :: text => if c.isDigit then digits (10 * n + (c.toNat - 48)) text else (n, c :: text)\n\n/-- The number at the start of the text, and the text after it. A leading zero ends the number. -/\ndef number : List Char → Option (Nat × List Char)\n  | [] => none\n  | '0' :: text => some (0, text)\n  | c :: text => if c.isDigit then some (digits (c.toNat - 48) text) else none\n\ndef ident (word : List Char) : Option Ident :=\n  if word.all Char.isDigit then\n    match number word with\n    | some (n, []) => some (.num n)\n    | _ => none\n  else some (.alnum word)\n\n/-- The build identifiers. `word` and `done` hold what the program has read, the last one first. -/\ndef build (word : List Char) (done : List (List Char)) : List Char → Option (List (List Char))\n  | [] => if word = [] then none else some (word.reverse :: done).reverse\n  | c :: text =>\n    if c = '.' then if word = [] then none else build [] (word.reverse :: done) text\n    else if c.isAlphanum || c = '-' then build (c :: word) done text else none\n\n/-- The pre-release identifiers, then the build identifiers when a plus sign follows. -/\ndef pre (word : List Char) (done : List Ident) : List Char → Option (List Ident × List (List Char))\n  | [] => do\n    let last ← ident word.reverse\n    some ((last :: done).reverse, [])\n  | c :: text =>\n    if c = '.' then do\n      let last ← ident word.reverse\n      pre [] (last :: done) text\n    else\n      if c = '+' then do\n        let last ← ident word.reverse\n        let build ← build [] [] text\n        some ((last :: done).reverse, build)\n      else if c.isAlphanum || c = '-' then pre (c :: word) done text else none\n\n/-- The program reads the text once, from left to right. -/\ndef parse (text : List Char) : Option Version := do\n  let (major, '.' :: text) ← number text | none\n  let (minor, '.' :: text) ← number text | none\n  let (patch, text) ← number text\n  match text with\n  | [] =>\n    some ⟨major, minor, patch, [], []⟩\n  | '-' :: text =>\n    let (pre, build) ← pre [] [] text\n    some ⟨major, minor, patch, pre, build⟩\n  | '+' :: text =>\n    let build ← build [] [] text\n    some ⟨major, minor, patch, [], build⟩\n  | _ =>\n    none\n\nend Steps.Semver.Parse.OnePass\n",
      "code": "/-- The number that starts with `n` and goes on with the next digits, and the text after them. -/\ndef digits (n : Nat) : List Char → Nat × List Char\n  | [] => (n, [])\n  | c :: text => if c.isDigit then digits (10 * n + (c.toNat - 48)) text else (n, c :: text)\n\n/-- The number at the start of the text, and the text after it. A leading zero ends the number. -/\ndef number : List Char → Option (Nat × List Char)\n  | [] => none\n  | '0' :: text => some (0, text)\n  | c :: text => if c.isDigit then some (digits (c.toNat - 48) text) else none\n\ndef ident (word : List Char) : Option Ident :=\n  if word.all Char.isDigit then\n    match number word with\n    | some (n, []) => some (.num n)\n    | _ => none\n  else some (.alnum word)\n\n/-- The build identifiers. `word` and `done` hold what the program has read, the last one first. -/\ndef build (word : List Char) (done : List (List Char)) : List Char → Option (List (List Char))\n  | [] => if word = [] then none else some (word.reverse :: done).reverse\n  | c :: text =>\n    if c = '.' then if word = [] then none else build [] (word.reverse :: done) text\n    else if c.isAlphanum || c = '-' then build (c :: word) done text else none\n\n/-- The pre-release identifiers, then the build identifiers when a plus sign follows. -/\ndef pre (word : List Char) (done : List Ident) : List Char → Option (List Ident × List (List Char))\n  | [] => do\n    let last ← ident word.reverse\n    some ((last :: done).reverse, [])\n  | c :: text =>\n    if c = '.' then do\n      let last ← ident word.reverse\n      pre [] (last :: done) text\n    else\n      if c = '+' then do\n        let last ← ident word.reverse\n        let build ← build [] [] text\n        some ((last :: done).reverse, build)\n      else if c.isAlphanum || c = '-' then pre (c :: word) done text else none\n\n/-- The program reads the text once, from left to right. -/\ndef parse (text : List Char) : Option Version := do\n  let (major, '.' :: text) ← number text | none\n  let (minor, '.' :: text) ← number text | none\n  let (patch, text) ← number text\n  match text with\n  | [] =>\n    some ⟨major, minor, patch, [], []⟩\n  | '-' :: text =>\n    let (pre, build) ← pre [] [] text\n    some ⟨major, minor, patch, pre, build⟩\n  | '+' :: text =>\n    let build ← build [] [] text\n    some ⟨major, minor, patch, [], build⟩\n  | _ =>\n    none",
      "lines": 47
     },
     "proof": {
      "file": "steps/StepsProof/Semver/Parse/OnePass.lean",
      "text": "import FvdepProofs.Semver.Parse.V1_1_0\nimport Steps.Semver.Parse.OnePass\n\n/-! The program takes the text apart from left to right. Each part of the proof says two things\nabout one loop: what it has read is a part of the version's text, and it reads every such part\nback. -/\n\nnamespace StepsProof.Semver.Parse.OnePass\n\nopen Fvdep.Semver.Parse.V1_1_0 (IsVersion dotted identText isIdent isWord part)\nopen Fvdep.Semver.Version.V1_0_0 (Ident Version)\nopen FvdepProofs.Semver.Parse.V1_0_0 (decimal_facts decimal_of_canonical)\nopen FvdepProofs.Semver.Parse.V1_1_0 (digits_all digits_eq dotted_eq number_digits)\nopen Steps.Semver.Parse.OnePass (build digits ident number pre)\n\n/-- A letter, a digit or a hyphen. -/\ndef letter (c : Char) : Bool := c.isAlphanum || c = '-'\n\ntheorem isWord_iff (word : List Char) :\n    isWord word = true ↔ word ≠ [] ∧ word.all letter = true := by\n  simp only [isWord, Bool.and_eq_true, decide_eq_true_eq]\n  exact Iff.rfl\n\ntheorem letter_ne {c : Char} (h : letter c = true) : c ≠ '.' ∧ c ≠ '+' :=\n  ⟨fun e => absurd (e ▸ h) (by decide), fun e => absurd (e ▸ h) (by decide)⟩\n\ntheorem dotted_cons (word : List Char) {words : List (List Char)} (some : words ≠ []) :\n    dotted (word :: words) = word ++ '.' :: dotted words := by\n  cases words with\n  | nil => exact absurd rfl some\n  | cons next words => simp only [dotted_eq, Fvdep.Semver.Parse.V1_0_0.joinDot]\n\ntheorem dotted_one (word : List Char) : dotted [word] = word := by\n  rw [dotted_eq, Fvdep.Semver.Parse.V1_0_0.joinDot]\n\n/-! ## Numbers -/\n\ntheorem digits_read (text : List Char) :\n    ∀ n,\n      ∃ ds,\n        ds.all Char.isDigit = true ∧\n          text = ds ++ (digits n text).2 ∧ (digits n text).1 = Nat.ofDigitChars 10 ds n := by\n  induction text with\n  | nil => exact fun n => ⟨[], rfl, rfl, rfl⟩\n  | cons c text ih =>\n    intro n\n    rw [digits]\n    split\n    · rename_i digit\n      obtain ⟨ds, all, text_eq, value⟩ := ih (10 * n + (c.toNat - 48))\n      refine\n        ⟨c :: ds, by\n          rw [List.all_cons, digit, all]; rfl, ?_, ?_⟩\n      · rw [List.cons_append, ← text_eq]\n      · rw [value, Nat.ofDigitChars_cons]\n        rfl\n    · exact ⟨[], rfl, rfl, rfl⟩\n\ntheorem digits_back {rest : List Char} (stop : ∀ c more, rest = c :: more → c.isDigit = false) :\n    ∀ (ds : List Char) (n : Nat),\n      ds.all Char.isDigit = true → digits n (ds ++ rest) = (Nat.ofDigitChars 10 ds n, rest)\n  | [], n, _ => by\n    cases rest with\n    | nil => rfl\n    | cons c more =>\n      rw [List.nil_append, digits, stop c more rfl]\n      rfl\n  | c :: ds, n, all => by\n    rw [List.all_cons, Bool.and_eq_true] at all\n    rw [List.cons_append, digits, ite_eq_left all.1, digits_back stop ds _ all.2,\n      Nat.ofDigitChars_cons]\n    rfl\n\ntheorem number_read {text rest : List Char} {n : Nat} (h : number text = some (n, rest)) :\n    text = Nat.toDigits 10 n ++ rest := by\n  unfold number at h\n  split at h\n  · cases h\n  · cases h\n    rfl\n  · rename_i c text zero\n    split at h\n    · rename_i digit\n      obtain ⟨ds, all, text_eq, value⟩ := digits_read text (c.toNat - 48)\n      have e := Option.some.inj h\n      rw [e] at text_eq value\n      have number_eq : n = (c :: ds).foldl FvdepProofs.Semver.Parse.V1_0_0.step 0 := by\n        rw [show n = Nat.ofDigitChars 10 ds (c.toNat - 48) from value, Nat.ofDigitChars_eq_foldl]\n        simp only [List.foldl_cons, FvdepProofs.Semver.Parse.V1_0_0.step, Nat.mul_zero,\n          Nat.zero_add]\n        rfl\n      have canonical :=\n        decimal_of_canonical (cs := c :: ds) (by simp)\n          (List.all_eq_true.mp\n            (by\n              rw [List.all_cons, digit, all]; rfl))\n          (fun bad => zero (Option.some.inj bad.1))\n      rw [digits_eq, number_eq, canonical, text_eq]\n      rfl\n    · cases h\n\ntheorem number_back {rest : List Char} (stop : ∀ c more, rest = c :: more → c.isDigit = false)\n    (n : Nat) : number (Nat.toDigits 10 n ++ rest) = some (n, rest) := by\n  obtain ⟨ne, -, -, first⟩ := decimal_facts n\n  have all := digits_all n\n  have value := number_digits n\n  rw [digits_eq] at all value ⊢\n  cases e : Fvdep.Semver.Parse.V1_0_0.decimal n with\n  | nil => exact absurd e ne\n  | cons c ds =>\n    rw [e] at all value first\n    rw [List.all_cons, Bool.and_eq_true] at all\n    by_cases zero : n = 0\n    · subst zero\n      have : Fvdep.Semver.Parse.V1_0_0.decimal 0 = ['0'] := by\n        rw [← digits_eq]; rfl\n      rw [this] at e\n      cases e\n      rfl\n    · have ne0 : c ≠ '0' := fun e0 =>\n        first zero\n          (by\n            rw [e0]; rfl)\n      rw [Fvdep.Semver.Parse.V1_1_0.number, Nat.ofDigitChars_cons, Nat.mul_zero,\n        Nat.zero_add] at value\n      unfold number\n      split\n      · rename_i bad\n        cases bad\n      · rename_i bad\n        exact absurd (List.cons.inj bad).1 ne0\n      · rename_i d text _ bad\n        obtain ⟨rfl, rfl⟩ := List.cons.inj bad\n        rw [ite_eq_left all.1]\n        exact congrArg some ((digits_back stop ds _ all.2).trans (congrArg (·, rest) value))\n\n/-! ## Identifiers -/\n\ntheorem ident_read {word : List Char} {i : Ident} (letters : word.all letter = true)\n    (h : ident word = some i) : identText i = word ∧ isIdent i = true := by\n  unfold ident at h\n  split at h\n  · split at h\n    · rename_i n number_eq\n      cases h\n      have := number_read number_eq\n      rw [List.append_nil] at this\n      exact ⟨this.symm, rfl⟩\n    · cases h\n  · rename_i mixed\n    cases h\n    have ne : word ≠ [] := fun e =>\n      mixed\n        (by\n          rw [e]; rfl)\n    refine ⟨rfl, ?_⟩\n    rw [isIdent, (isWord_iff word).mpr ⟨ne, letters⟩, Bool.true_and, Bool.not_eq_true']\n    exact Bool.eq_false_iff.mpr mixed\n\ntheorem ident_back {i : Ident} (h : isIdent i = true) : ident (identText i) = some i := by\n  cases i with\n  | num n =>\n    have := number_back (rest := []) (fun _ _ bad => nomatch bad) n\n    rw [List.append_nil] at this\n    simp only [ident, identText, digits_all, ↓reduceIte, this]\n  | alnum word =>\n    simp only [isIdent, Bool.and_eq_true, Bool.not_eq_true'] at h\n    simp only [ident, identText, h.2, Bool.false_eq_true, ↓reduceIte]\n\ntheorem text_letters {i : Ident} (h : isIdent i = true) : (identText i).all letter = true := by\n  cases i with\n  | num n =>\n    refine List.all_eq_true.mpr fun c hc => ?_\n    have := List.all_eq_true.mp (digits_all n) c hc\n    simp only [letter, Char.isAlphanum, this, Bool.or_true, Bool.true_or]\n  | alnum word =>\n    rw [isIdent, Bool.and_eq_true] at h\n    exact ((isWord_iff word).mp h.1).2\n\n/-! ## The build identifiers -/\n\ntheorem build_read (text : List Char) :\n    ∀ (word : List Char) (done bs : List (List Char)),\n      word.all letter = true →\n        build word done text = some bs →\n        ∃ ws,\n          ws ≠ [] ∧\n            word.reverse ++ text = dotted ws ∧ ws.all isWord = true ∧ bs = done.reverse ++ ws := by\n  induction text with\n  | nil =>\n    intro word done bs letters h\n    rw [build] at h\n    split at h\n    · cases h\n    · rename_i ne\n      cases h\n      refine ⟨[word.reverse], by simp, by rw [dotted_one, List.append_nil], ?_, by simp⟩\n      rw [List.all_cons, (isWord_iff _).mpr ⟨by simpa using ne, by rwa [List.all_reverse]⟩]\n      rfl\n  | cons c text ih =>\n    intro word done bs letters h\n    rw [build] at h\n    split at h\n    · rename_i dot\n      split at h\n      · cases h\n      · rename_i ne\n        obtain ⟨ws, some, text_eq, all, rfl⟩ := ih [] _ bs rfl h\n        refine ⟨word.reverse :: ws, by simp, ?_, ?_, by simp⟩\n        · rw [dotted_cons _ some, ← text_eq, dot]\n          rfl\n        · rw [List.all_cons, all, (isWord_iff _).mpr ⟨by simpa using ne, by rwa [List.all_reverse]⟩]\n          rfl\n    · split at h\n      · rename_i ok\n        obtain ⟨ws, some, text_eq, all, e⟩ :=\n          ih (c :: word) done bs\n            (by\n              rw [List.all_cons, letters, letter, ok]; rfl)\n            h\n        exact\n          ⟨ws, some, by\n            rw [← text_eq]; simp, all, e⟩\n      · cases h\n\ntheorem build_word (rest : List Char) (done : List (List Char)) :\n    ∀ w word : List Char,\n      w.all letter = true → build word done (w ++ rest) = build (w.reverse ++ word) done rest\n  | [], _, _ => rfl\n  | c :: w, word, h => by\n    rw [List.all_cons, Bool.and_eq_true] at h\n    have ok : (c.isAlphanum || c = '-') = true := h.1\n    rw [List.cons_append, build, ite_eq_right (letter_ne h.1).1, ite_eq_left ok,\n      build_word rest done w _ h.2]\n    simp\n\ntheorem build_back :\n    ∀ (ws done : List (List Char)),\n      ws ≠ [] → ws.all isWord = true → build [] done (dotted ws) = some (done.reverse ++ ws)\n  | [], _, bad, _ => absurd rfl bad\n  | [w], done, _, h => by\n    rw [List.all_cons, Bool.and_eq_true] at h\n    obtain ⟨ne, letters⟩ := (isWord_iff w).mp h.1\n    have := build_word [] done w [] letters\n    rw [List.append_nil, List.append_nil] at this\n    rw [dotted_one, this, build, ite_eq_right (by simpa using ne)]\n    simp\n  | w :: next :: ws, done, _, h => by\n    rw [List.all_cons, Bool.and_eq_true] at h\n    obtain ⟨ne, letters⟩ := (isWord_iff w).mp h.1\n    rw [dotted_cons w (by simp), build_word _ done w [] letters, List.append_nil, build,\n      ite_eq_left rfl, ite_eq_right (by simpa using ne), build_back (next :: ws) _ (by simp) h.2]\n    simp\n\n/-! ## The pre-release identifiers -/\n\ntheorem part_none (sign : Char) : part sign [] = [] := rfl\n\ntheorem part_some (sign : Char) {words : List (List Char)} (h : words ≠ []) :\n    part sign words = sign :: dotted words := ite_eq_right h\n\ntheorem pre_read (text : List Char) :\n    ∀ (word : List Char) (done ids : List Ident) (bs : List (List Char)),\n      word.all letter = true →\n        pre word done text = some (ids, bs) →\n        ∃ is,\n          is ≠ [] ∧\n            word.reverse ++ text = dotted (is.map identText) ++ part '+' bs ∧\n            is.all isIdent = true ∧ bs.all isWord = true ∧ ids = done.reverse ++ is := by\n  induction text with\n  | nil =>\n    intro word done ids bs letters h\n    rw [pre] at h\n    obtain ⟨last, h1, h2⟩ := Option.bind_eq_some_iff.mp h\n    obtain ⟨last_text, valid⟩ := ident_read (by rwa [List.all_reverse]) h1\n    cases h2\n    refine\n      ⟨[last], by simp, ?_, by\n        rw [List.all_cons, valid]; rfl, rfl, by simp⟩\n    rw [List.map_cons, List.map_nil, dotted_one, last_text, part_none]\n  | cons c text ih =>\n    intro word done ids bs letters h\n    rw [pre] at h\n    split at h\n    · rename_i dot\n      obtain ⟨last, h1, h2⟩ := Option.bind_eq_some_iff.mp h\n      obtain ⟨last_text, valid⟩ := ident_read (by rwa [List.all_reverse]) h1\n      obtain ⟨is, more, text_eq, all, all', rfl⟩ := ih [] _ ids bs rfl h2\n      refine\n        ⟨last :: is, by simp, ?_, by\n          rw [List.all_cons, valid, all]; rfl, all', by simp⟩\n      rw [List.map_cons, dotted_cons _ (by simpa using more), last_text, List.append_assoc,\n        List.cons_append, ← text_eq, dot]\n      rfl\n    · split at h\n      · rename_i plus\n        obtain ⟨last, h1, h2⟩ := Option.bind_eq_some_iff.mp h\n        obtain ⟨last_text, valid⟩ := ident_read (by rwa [List.all_reverse]) h1\n        obtain ⟨bs', h3, h4⟩ := Option.bind_eq_some_iff.mp h2\n        obtain ⟨ws, some, text_eq, all, e⟩ := build_read text [] [] bs' rfl h3\n        cases h4\n        rw [List.reverse_nil, List.nil_append] at e text_eq\n        subst e\n        refine\n          ⟨[last], by simp, ?_, by\n            rw [List.all_cons, valid]; rfl, all, by simp⟩\n        rw [List.map_cons, List.map_nil, dotted_one, last_text, part_some _ some, ← text_eq, plus]\n      · split at h\n        · rename_i ok\n          obtain ⟨is, more, text_eq, all, all', e⟩ :=\n            ih (c :: word) done ids bs\n              (by\n                rw [List.all_cons, letters, letter, ok]; rfl)\n              h\n          exact\n            ⟨is, more, by\n              rw [← text_eq]; simp, all, all', e⟩\n        · cases h\n\ntheorem pre_word (rest : List Char) (done : List Ident) :\n    ∀ w word : List Char,\n      w.all letter = true → pre word done (w ++ rest) = pre (w.reverse ++ word) done rest\n  | [], _, _ => rfl\n  | c :: w, word, h => by\n    rw [List.all_cons, Bool.and_eq_true] at h\n    have ok : (c.isAlphanum || c = '-') = true := h.1\n    rw [List.cons_append, pre, ite_eq_right (letter_ne h.1).1, ite_eq_right (letter_ne h.1).2,\n      ite_eq_left ok, pre_word rest done w _ h.2]\n    simp\n\ntheorem pre_back {bs : List (List Char)} (valid : bs.all isWord = true) :\n    ∀ is done : List Ident,\n      is ≠ [] →\n        is.all isIdent = true →\n        pre [] done (dotted (is.map identText) ++ part '+' bs) = some (done.reverse ++ is, bs)\n  | [], _, bad, _ => absurd rfl bad\n  | [i], done, _, h => by\n    rw [List.all_cons, Bool.and_eq_true] at h\n    rw [List.map_cons, List.map_nil, dotted_one, pre_word _ done _ [] (text_letters h.1),\n      List.append_nil]\n    by_cases none : bs = []\n    · subst none\n      rw [part_none, pre, List.reverse_reverse, ident_back h.1]\n      simp\n    · rw [part_some _ none, pre, ite_eq_right (by decide), ite_eq_left rfl, List.reverse_reverse,\n        ident_back h.1, build_back bs [] none valid]\n      simp\n  | i :: next :: is, done, _, h => by\n    rw [List.all_cons, Bool.and_eq_true] at h\n    rw [List.map_cons, dotted_cons _ (by simp), List.append_assoc, List.cons_append,\n      pre_word _ done _ [] (text_letters h.1), List.append_nil, pre, ite_eq_left rfl,\n      List.reverse_reverse, ident_back h.1]\n    show pre [] (i :: done) (dotted ((next :: is).map identText) ++ part '+' bs) = _\n    rw [pre_back valid (next :: is) _ (by simp) h.2]\n    simp\n\n/-! ## The whole version -/\n\n/-- The text of a version, from left to right. -/\ntheorem text_eq (major minor patch : Nat) (rest : List Char) :\n    dotted ([major, minor, patch].map (Nat.toDigits 10)) ++ rest =\n      Nat.toDigits 10 major ++\n        '.' :: (Nat.toDigits 10 minor ++ '.' :: (Nat.toDigits 10 patch ++ rest)) := by\n  simp only [List.map_cons, List.map_nil, dotted_cons _ (List.cons_ne_nil _ _), dotted_one,\n    List.append_assoc, List.cons_append]\n\ntheorem correct : Fvdep.Semver.Parse.V1_1_0.Correct Steps.Semver.Parse.OnePass.parse := by\n  intro text v\n  rw [IsVersion, List.append_assoc, text_eq]\n  constructor\n  · intro h\n    obtain ⟨x1, h1, h⟩ := Option.bind_eq_some_iff.mp h\n    split at h\n    · obtain ⟨x2, h2, h⟩ := Option.bind_eq_some_iff.mp h\n      split at h\n      · obtain ⟨⟨patch, tail⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h\n        rw [number_read h1, number_read h2, number_read h3]\n        dsimp only at h\n        split at h\n        · cases h\n          exact ⟨rfl, rfl, rfl⟩\n        · obtain ⟨⟨ids, bs⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h\n          cases h\n          obtain ⟨is, some, tail_eq, all, all', e⟩ := pre_read _ [] [] ids bs rfl h4\n          rw [List.reverse_nil, List.nil_append] at e tail_eq\n          subst e\n          rw [tail_eq, part_some '-' (by simpa using some)]\n          exact ⟨rfl, all, all'⟩\n        · obtain ⟨bs, h4, h⟩ := Option.bind_eq_some_iff.mp h\n          cases h\n          obtain ⟨ws, some, tail_eq, all, e⟩ := build_read _ [] [] bs rfl h4\n          rw [List.reverse_nil, List.nil_append] at e tail_eq\n          subst e\n          rw [tail_eq, part_some '+' some]\n          exact ⟨rfl, rfl, all⟩\n        · cases h\n      · cases h\n    · cases h\n  · rintro ⟨rfl, ids, words⟩\n    have dot (more : List Char) (c : Char) (rest : List Char) (e : '.' :: more = c :: rest) :\n      c.isDigit = false := (List.cons.inj e).1 ▸ rfl\n    have stop (c : Char) (rest : List Char)\n      (e : part '-' (v.pre.map identText) ++ part '+' v.build = c :: rest) : c.isDigit = false := by\n      by_cases h1 : v.pre = []\n      · by_cases h2 : v.build = []\n        · rw [h1, h2] at e\n          cases e\n        · rw [h1, List.map_nil, part_none, part_some _ h2] at e\n          exact (List.cons.inj e).1 ▸ rfl\n      · rw [part_some _ (by simpa using h1)] at e\n        exact (List.cons.inj e).1 ▸ rfl\n    rw [Steps.Semver.Parse.OnePass.parse, number_back (dot _)]\n    show\n      (do\n          let (minor, '.' :: text) ← number _ | none\n          let (patch, text) ← number text\n          _) =\n        _\n    rw [number_back (dot _)]\n    show\n      (do\n          let (patch, text) ← number _\n          _) =\n        _\n    rw [number_back stop]\n    by_cases h1 : v.pre = []\n    · by_cases h2 : v.build = []\n      · rw [h1, h2]\n        exact congrArg some (by rw [← h1, ← h2])\n      · rw [h1, List.map_nil, part_none, part_some _ h2]\n        show\n          (do\n              let words ← build [] [] (dotted v.build)\n              some (Version.mk v.major v.minor v.patch [] words)) =\n            _\n        rw [build_back _ [] h2 words, ← h1]\n        rfl\n    · rw [part_some '-' (by simpa using h1)]\n      show\n        (do\n            let (ids, words) ← pre [] [] (dotted (v.pre.map identText) ++ part '+' v.build)\n            some (Version.mk v.major v.minor v.patch ids words)) =\n          _\n      rw [pre_back words _ [] h1 ids]\n      rfl\n\ntheorem parse : Steps.Semver.Parse.OnePass.parse = Fvdep.Semver.Parse.V1_1_0.parse :=\n  (FvdepProofs.Semver.Parse.V1_1_0.oneResult _).mp correct\n\nend StepsProof.Semver.Parse.OnePass\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Semver.Parse.OnePass.parse",
       "module": "semver.parse",
       "proof": "StepsProof.Semver.Parse.OnePass.parse",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "5ae5bc155fbef27eb4420b8d44f65f5b799ec0f9687e45a86fd5d9b02c835dbd",
       "phase1_export": "e1b099e010a837f7f9b86ec5697b3e0aec7760f4b8aca1ea9e143332708625ad",
       "proof_sources": "9af3d4445339e370d8140570c51dd2510c86aee5939a6c7c2929e77c4ab5bb11",
       "solution_export": "e007cdac458e9692695ffb9b5070b602b1ce116047958234e43dcb1659508c6a",
       "spec_closure": "77eccfd78b5e04a4a4f319251c591013f36ac6d36d8ea6f21592a61b77f034d2"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Semver.Parse.OnePass.parse = Fvdep.Semver.Parse.V1_1_0.parse",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Semver/Parse/OnePass.lean",
       "StepsProof/Semver/Parse/OnePass.lean"
      ],
      "text": "[modules.\"semver.parse\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Semver.Parse.OnePass\"]\nproof_modules = [\"StepsProof.Semver.Parse.OnePass\"]\nimpl = \"Steps.Semver.Parse.OnePass.parse\"\nproof = \"StepsProof.Semver.Parse.OnePass.parse\"\n"
     },
     "measured": {
      "times": {
       "releases": {
        "text": "87.7",
        "least": "85.5",
        "most": "92.1",
        "used": "87.7",
        "ns": 87.68,
        "each": [
         86.31,
         87.04,
         90.85,
         88.32,
         92.1,
         86.72,
         91.99,
         85.5
        ],
        "change": "about 2.9 times as fast as the step before"
       },
       "identifiers": {
        "text": "0.200",
        "least": "0.195",
        "most": "0.242",
        "used": "0.200",
        "ns": 200.1,
        "each": [
         198.1,
         195.4,
         201.9,
         197.8,
         200.7,
         199.5,
         241.9,
         201.4
        ],
        "change": "about 2.6 times as fast as the step before"
       },
       "long": {
        "text": "4.47",
        "least": "4.41",
        "most": "4.50",
        "used": "4.47",
        "ns": 4470.0,
        "each": [
         4429.0,
         4459.0,
         4505.0,
         4500.0,
         4410.0,
         4485.0,
         4481.0,
         4439.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true
       },
       "refused": {
        "text": "0.196",
        "least": "0.195",
        "most": "0.204",
        "used": "0.196",
        "ns": 196.0,
        "each": [
         195.6,
         195.5,
         195.3,
         196.4,
         198.2,
         200.5,
         203.6,
         195.3
        ],
        "change": "about 2.5 times as fast as the step before"
       }
      },
      "memory": {
       "long": {
        "under": "128 KiB"
       }
      }
     }
    },
    {
     "slug": "fused",
     "shape": "fn",
     "title": "Pass each result to the next function",
     "idea": "Each function gets the parts that the program has read so far, and gives them to the next function. The function that reaches the end of the text makes the version.",
     "why": "The program no longer puts each result and the rest of the text into a pair, only to take the pair apart again.",
     "learn": "Functions that end by calling the next function",
     "program": {
      "file": "steps/Steps/Semver/Parse/Fused.lean",
      "text": "import Fvdep.Semver.Version.V1_0_0\n\nnamespace Steps.Semver.Parse.Fused\n\nopen Fvdep.Semver.Version.V1_0_0\n\n/-- Only digits: a number without leading zeros. Else a word. -/\ndef ident (word : List Char) : Option Ident :=\n  if word.all Char.isDigit then\n    match word with\n    | [] => none\n    | ['0'] => some (.num 0)\n    | '0' :: _ => none\n    | _ => some (.num (Nat.ofDigitChars 10 word 0))\n  else some (.alnum word)\n\n/-- The build identifiers. `word` and `done` hold what the program has read, the last one first. -/\ndef build (major minor patch : Nat) (pre : List Ident) (word : List Char)\n    (done : List (List Char)) : List Char → Option Version\n  | [] =>\n    if word = [] then none else some ⟨major, minor, patch, pre, (word.reverse :: done).reverse⟩\n  | c :: text =>\n    if c = '.' then\n      if word = [] then none else build major minor patch pre [] (word.reverse :: done) text\n    else if c.isAlphanum || c = '-' then build major minor patch pre (c :: word) done text else none\n\n/-- The pre-release identifiers. A plus sign ends them. -/\ndef pre (major minor patch : Nat) (word : List Char) (done : List Ident) :\n    List Char → Option Version\n  | [] =>\n    match ident word.reverse with\n    | some last => some ⟨major, minor, patch, (last :: done).reverse, []⟩\n    | none => none\n  | c :: text =>\n    if c = '.' then\n      match ident word.reverse with\n      | some last => pre major minor patch [] (last :: done) text\n      | none => none\n    else\n      if c = '+' then\n        match ident word.reverse with\n        | some last => build major minor patch (last :: done).reverse [] [] text\n        | none => none\n      else if c.isAlphanum || c = '-' then pre major minor patch (c :: word) done text else none\n\n/-- The digits of the patch number after `n`. No digit follows a leading zero. -/\ndef patch (major minor n : Nat) : List Char → Option Version\n  | [] => some ⟨major, minor, n, [], []⟩\n  | c :: text =>\n    if c = '-' then pre major minor n [] [] text\n    else\n      if c = '+' then build major minor n [] [] [] text\n      else if c.isDigit && n ≠ 0 then patch major minor (10 * n + (c.toNat - 48)) text else none\n\ndef minor (major n : Nat) : List Char → Option Version\n  | [] => none\n  | '.' :: c :: text => if c.isDigit then patch major n (c.toNat - 48) text else none\n  | c :: text => if c.isDigit && n ≠ 0 then minor major (10 * n + (c.toNat - 48)) text else none\n\ndef major (n : Nat) : List Char → Option Version\n  | [] => none\n  | '.' :: c :: text => if c.isDigit then minor n (c.toNat - 48) text else none\n  | c :: text => if c.isDigit && n ≠ 0 then major (10 * n + (c.toNat - 48)) text else none\n\n/-- Each function gives all that the program has read to the next function. -/\ndef parse : List Char → Option Version\n  | [] => none\n  | c :: text => if c.isDigit then major (c.toNat - 48) text else none\n\nend Steps.Semver.Parse.Fused\n",
      "code": "/-- Only digits: a number without leading zeros. Else a word. -/\ndef ident (word : List Char) : Option Ident :=\n  if word.all Char.isDigit then\n    match word with\n    | [] => none\n    | ['0'] => some (.num 0)\n    | '0' :: _ => none\n    | _ => some (.num (Nat.ofDigitChars 10 word 0))\n  else some (.alnum word)\n\n/-- The build identifiers. `word` and `done` hold what the program has read, the last one first. -/\ndef build (major minor patch : Nat) (pre : List Ident) (word : List Char)\n    (done : List (List Char)) : List Char → Option Version\n  | [] =>\n    if word = [] then none else some ⟨major, minor, patch, pre, (word.reverse :: done).reverse⟩\n  | c :: text =>\n    if c = '.' then\n      if word = [] then none else build major minor patch pre [] (word.reverse :: done) text\n    else if c.isAlphanum || c = '-' then build major minor patch pre (c :: word) done text else none\n\n/-- The pre-release identifiers. A plus sign ends them. -/\ndef pre (major minor patch : Nat) (word : List Char) (done : List Ident) :\n    List Char → Option Version\n  | [] =>\n    match ident word.reverse with\n    | some last => some ⟨major, minor, patch, (last :: done).reverse, []⟩\n    | none => none\n  | c :: text =>\n    if c = '.' then\n      match ident word.reverse with\n      | some last => pre major minor patch [] (last :: done) text\n      | none => none\n    else\n      if c = '+' then\n        match ident word.reverse with\n        | some last => build major minor patch (last :: done).reverse [] [] text\n        | none => none\n      else if c.isAlphanum || c = '-' then pre major minor patch (c :: word) done text else none\n\n/-- The digits of the patch number after `n`. No digit follows a leading zero. -/\ndef patch (major minor n : Nat) : List Char → Option Version\n  | [] => some ⟨major, minor, n, [], []⟩\n  | c :: text =>\n    if c = '-' then pre major minor n [] [] text\n    else\n      if c = '+' then build major minor n [] [] [] text\n      else if c.isDigit && n ≠ 0 then patch major minor (10 * n + (c.toNat - 48)) text else none\n\ndef minor (major n : Nat) : List Char → Option Version\n  | [] => none\n  | '.' :: c :: text => if c.isDigit then patch major n (c.toNat - 48) text else none\n  | c :: text => if c.isDigit && n ≠ 0 then minor major (10 * n + (c.toNat - 48)) text else none\n\ndef major (n : Nat) : List Char → Option Version\n  | [] => none\n  | '.' :: c :: text => if c.isDigit then minor n (c.toNat - 48) text else none\n  | c :: text => if c.isDigit && n ≠ 0 then major (10 * n + (c.toNat - 48)) text else none\n\n/-- Each function gives all that the program has read to the next function. -/\ndef parse : List Char → Option Version\n  | [] => none\n  | c :: text => if c.isDigit then major (c.toNat - 48) text else none",
      "lines": 51
     },
     "proof": {
      "file": "steps/StepsProof/Semver/Parse/Fused.lean",
      "text": "import Steps.Semver.Parse.Fused\nimport StepsProof.Semver.Parse.OnePass\n\n/-! This program gives the same results as the one before it. There, each part returns what it has\nread. Here, each part gives it to the next part. So each part here is the part there, and then the\nrest of the program. -/\n\nnamespace StepsProof.Semver.Parse.Fused\n\nopen Fvdep.Semver.Version.V1_0_0 (Ident Version)\nopen Steps.Semver.Parse\nopen Steps.Semver.Parse.OnePass (digits number)\n\ntheorem digit_facts {c : Char} (h : c.isDigit = true) :\n    c ≠ '.' ∧ c ≠ '-' ∧ c ≠ '+' ∧ (c.toNat - 48 = 0 ↔ c = '0') := by\n  refine\n    ⟨fun e => absurd (e ▸ h) (by decide), fun e => absurd (e ▸ h) (by decide), fun e =>\n      absurd (e ▸ h) (by decide), fun e => ?_, fun e => e ▸ rfl⟩\n  have := FvdepProofs.Semver.Parse.V1_0_0.isDigit_toNat h\n  exact Char.toNat_inj.mp (show c.toNat = 48 by omega)\n\ntheorem ident_eq (word : List Char) : Fused.ident word = OnePass.ident word := by\n  unfold Fused.ident OnePass.ident\n  split\n  · rename_i all\n    cases word with\n    | nil => rfl\n    | cons c rest =>\n      by_cases zero : c = '0'\n      · subst zero\n        cases rest <;> rfl\n      · rw [List.all_cons, Bool.and_eq_true] at all\n        have read :=\n          OnePass.digits_back (rest := []) (fun _ _ bad => nomatch bad) rest (c.toNat - 48) all.2\n        rw [List.append_nil] at read\n        have number_eq : number (c :: rest) = some (Nat.ofDigitChars 10 (c :: rest) 0, []) := by\n          unfold number\n          split\n          · rename_i bad\n            cases bad\n          · rename_i bad\n            exact absurd (List.cons.inj bad).1 zero\n          · rename_i d text _ bad\n            obtain ⟨rfl, rfl⟩ := List.cons.inj bad\n            rw [ite_eq_left all.1, read, Nat.ofDigitChars_cons, Nat.mul_zero, Nat.zero_add]\n            rfl\n        rw [number_eq]\n        split\n        · rename_i bad\n          cases bad\n        · rename_i bad\n          exact absurd (List.cons.inj bad).1 zero\n        · rename_i bad\n          exact absurd (List.cons.inj bad).1 zero\n        · rfl\n  · rfl\n\n/-! ## The identifiers, and then the version -/\n\ntheorem build_eq (major minor patch : Nat) (pre : List Ident) (text : List Char) :\n    ∀ (word : List Char) (done : List (List Char)),\n      Fused.build major minor patch pre word done text =\n        (OnePass.build word done text).map fun build => ⟨major, minor, patch, pre, build⟩ := by\n  induction text with\n  | nil =>\n    intro word done\n    rw [Fused.build, OnePass.build]\n    split <;> rfl\n  | cons c text ih =>\n    intro word done\n    rw [Fused.build, OnePass.build]\n    split\n    · split\n      · rfl\n      · exact ih _ _\n    · split\n      · exact ih _ _\n      · rfl\n\ntheorem pre_eq (major minor patch : Nat) (text : List Char) :\n    ∀ (word : List Char) (done : List Ident),\n      Fused.pre major minor patch word done text =\n        (OnePass.pre word done text).map fun (pre, build) => ⟨major, minor, patch, pre, build⟩ := by\n  induction text with\n  | nil =>\n    intro word done\n    rw [Fused.pre, OnePass.pre, ident_eq]\n    cases OnePass.ident word.reverse <;> rfl\n  | cons c text ih =>\n    intro word done\n    rw [Fused.pre, OnePass.pre, ident_eq]\n    split\n    · cases OnePass.ident word.reverse with\n      | none => rfl\n      | some last => exact ih _ _\n    · split\n      · cases OnePass.ident word.reverse with\n        | none => rfl\n        | some last =>\n          show Fused.build _ _ _ _ _ _ _ = _\n          rw [build_eq]\n          show _ = (Option.bind (OnePass.build [] [] text) _).map _\n          cases OnePass.build [] [] text <;> rfl\n      · split\n        · exact ih _ _\n        · rfl\n\n/-! ## The numbers, and then the rest -/\n\n/-- The digits after `n`, and then `next`. No digit follows a leading zero. -/\ndef after (next : Nat → List Char → Option Version) (n : Nat) (text : List Char) :\n    Option Version := if n = 0 then next 0 text else next (digits n text).1 (digits n text).2\n\ntheorem number_eq (next : Nat → List Char → Option Version) (c : Char) (text : List Char) :\n    ((number (c :: text)).bind fun (n, rest) => next n rest) =\n      if c.isDigit then after next (c.toNat - 48) text else none := by\n  by_cases zero : c = '0'\n  · subst zero\n    rfl\n  · unfold number\n    split\n    · rename_i bad\n      cases bad\n    · rename_i bad\n      exact absurd (List.cons.inj bad).1 zero\n    · rename_i d rest _ bad\n      obtain ⟨rfl, rfl⟩ := List.cons.inj bad\n      split\n      · rename_i digit\n        rw [after, ite_eq_right fun e => zero ((digit_facts digit).2.2.2.mp e)]\n        rfl\n      · rfl\n\n/-- What comes after a character that is no digit. -/\ntheorem after_sign (next : Nat → List Char → Option Version) (n : Nat) {c : Char}\n    (h : c.isDigit = false) (text : List Char) : after next n (c :: text) = next n (c :: text) := by\n  rw [after, digits, h]\n  split\n  · rename_i zero\n    rw [zero]\n  · rfl\n\n/-- What comes after a digit. -/\ntheorem after_digit (next : Nat → List Char → Option Version) {n : Nat} (ne : n ≠ 0) {c : Char}\n    (h : c.isDigit = true) (text : List Char) :\n    after next n (c :: text) = after next (10 * n + (c.toNat - 48)) text := by\n  rw [after, after, ite_eq_right ne, ite_eq_right (by omega), digits, ite_eq_left h]\n\n/-- The rest of a version after its patch number. -/\ndef finish (major minor patch : Nat) : List Char → Option Version\n  | [] => some ⟨major, minor, patch, [], []⟩\n  | '-' :: text =>\n    (OnePass.pre [] [] text).map fun (pre, build) => ⟨major, minor, patch, pre, build⟩\n  | '+' :: text => (OnePass.build [] [] text).map fun build => ⟨major, minor, patch, [], build⟩\n  | _ => none\n\ntheorem finish_none (major minor patch : Nat) {c : Char} (h : c ≠ '-') (h' : c ≠ '+')\n    (text : List Char) : finish major minor patch (c :: text) = none := by\n  unfold finish\n  split\n  · rename_i bad\n    cases bad\n  · rename_i bad\n    exact absurd (List.cons.inj bad).1 h\n  · rename_i bad\n    exact absurd (List.cons.inj bad).1 h'\n  · rfl\n\ntheorem patch_eq (major minor : Nat) (text : List Char) :\n    ∀ n, Fused.patch major minor n text = after (finish major minor) n text := by\n  induction text with\n  | nil =>\n    intro n\n    rw [Fused.patch, after]\n    split\n    · rename_i zero\n      rw [zero]\n      rfl\n    · rfl\n  | cons c text ih =>\n    intro n\n    rw [Fused.patch]\n    by_cases dash : c = '-'\n    · subst dash\n      rw [ite_eq_left rfl, after_sign _ _ rfl, pre_eq]\n      rfl\n    · by_cases plus : c = '+'\n      · subst plus\n        rw [ite_eq_right (by decide), ite_eq_left rfl, after_sign _ _ rfl, build_eq]\n        rfl\n      · rw [ite_eq_right dash, ite_eq_right plus]\n        by_cases digit : c.isDigit = true\n        · by_cases zero : n = 0\n          · subst zero\n            rw [after, ite_eq_left rfl, finish_none _ _ _ dash plus]\n            simp\n          · rw [ite_eq_left (by simp [digit, zero]), ih, after_digit _ zero digit]\n        · have no := Bool.eq_false_iff.mpr digit\n          rw [after_sign _ _ no, finish_none _ _ _ dash plus]\n          simp [no]\n\n/-- A dot, a number, and then `next`. -/\ndef dot (next : Nat → List Char → Option Version) : List Char → Option Version\n  | '.' :: text => (number text).bind fun (n, rest) => next n rest\n  | _ => none\n\ntheorem dot_none (next : Nat → List Char → Option Version) {c : Char} (h : c ≠ '.')\n    (text : List Char) : dot next (c :: text) = none := by\n  unfold dot\n  split\n  · rename_i bad\n    exact absurd (List.cons.inj bad).1 h\n  · rfl\n\n/-- A loop that reads the digits of a number, then a dot, then the first digit of the next one. -/\ntheorem read_eq {loop : Nat → List Char → Option Version}\n    {next : Nat → Nat → List Char → Option Version} (nil : ∀ n, loop n [] = none)\n    (one : ∀ n, loop n ['.'] = none)\n    (dotted :\n      ∀ n c text,\n        loop n ('.' :: c :: text) = if c.isDigit then after (next n) (c.toNat - 48) text else none)\n    (digit :\n      ∀ n c text,\n        c ≠ '.' →\n          loop n (c :: text) =\n            if c.isDigit && n ≠ 0 then loop (10 * n + (c.toNat - 48)) text else none)\n    (text : List Char) : ∀ n, loop n text = after (fun n => dot (next n)) n text := by\n  induction text with\n  | nil =>\n    intro n\n    rw [nil, after]\n    split <;> rfl\n  | cons c text ih =>\n    intro n\n    by_cases sign : c = '.'\n    · subst sign\n      rw [after_sign _ _ rfl]\n      cases text with\n      | nil => exact one n\n      | cons d text =>\n        rw [dotted, ← number_eq]\n        rfl\n    · rw [digit n c text sign]\n      by_cases h : c.isDigit = true\n      · by_cases zero : n = 0\n        · subst zero\n          rw [after, ite_eq_left rfl, dot_none _ sign]\n          simp\n        · rw [ite_eq_left (by simp [h, zero]), ih, after_digit _ zero h]\n      · have no := Bool.eq_false_iff.mpr h\n        rw [after_sign _ _ no, dot_none _ sign]\n        simp [no]\n\ntheorem minor_eq (major n : Nat) (text : List Char) :\n    Fused.minor major n text = after (fun n => dot (finish major n)) n text := by\n  refine\n    read_eq (loop := Fused.minor major) (next := finish major) (fun _ => rfl) (fun n => ?_)\n      (fun n c text => ?_) (fun n c text h => ?_) text n\n  · simp [Fused.minor]\n  · rw [Fused.minor, patch_eq]\n  · rw [Fused.minor.eq_def]\n    split\n    · rename_i bad\n      cases bad\n    · rename_i bad\n      exact absurd (List.cons.inj bad).1 h\n    · rename_i bad\n      obtain ⟨rfl, rfl⟩ := List.cons.inj bad\n      rfl\n\ntheorem major_eq (n : Nat) (text : List Char) :\n    Fused.major n text = after (fun n => dot fun m => dot (finish n m)) n text := by\n  refine\n    read_eq (loop := Fused.major) (next := fun n m => dot (finish n m)) (fun _ => rfl) (fun n => ?_)\n      (fun n c text => ?_) (fun n c text h => ?_) text n\n  · simp [Fused.major]\n  · rw [Fused.major, minor_eq]\n  · rw [Fused.major.eq_def]\n    split\n    · rename_i bad\n      cases bad\n    · rename_i bad\n      exact absurd (List.cons.inj bad).1 h\n    · rename_i bad\n      obtain ⟨rfl, rfl⟩ := List.cons.inj bad\n      rfl\n\n/-- The program before this one, with the same names for its parts. -/\ntheorem before_eq (text : List Char) :\n    Steps.Semver.Parse.OnePass.parse text =\n      (number text).bind fun (n, rest) => dot (fun m => dot (finish n m)) rest := by\n  rw [Steps.Semver.Parse.OnePass.parse]\n  show Option.bind _ _ = Option.bind _ _\n  congr 1\n  funext x\n  split\n  · show Option.bind _ _ = Option.bind _ _\n    congr 1\n    funext y\n    split\n    · show Option.bind _ _ = Option.bind _ _\n      congr 1\n      funext ⟨patch, rest⟩\n      dsimp only\n      unfold finish\n      split\n      · rfl\n      · show Option.bind _ _ = Option.map _ _\n        cases OnePass.pre [] [] _ <;> rfl\n      · show Option.bind _ _ = Option.map _ _\n        cases OnePass.build [] [] _ <;> rfl\n      · rename_i end' dash plus\n        split\n        · exact absurd rfl end'\n        · exact absurd rfl (dash _)\n        · exact absurd rfl (plus _)\n        · rfl\n    · rename_i no\n      obtain ⟨minor, rest⟩ := y\n      unfold dot\n      dsimp only\n      split\n      · exact absurd rfl (no minor _)\n      · rfl\n  · rename_i no\n    obtain ⟨major, rest⟩ := x\n    unfold dot\n    dsimp only\n    split\n    · exact absurd rfl (no major _)\n    · rfl\n\ntheorem parse : Steps.Semver.Parse.Fused.parse = Fvdep.Semver.Parse.V1_1_0.parse := by\n  rw [← StepsProof.Semver.Parse.OnePass.parse]\n  funext text\n  rw [before_eq]\n  cases text with\n  | nil => rfl\n  | cons c text =>\n    rw [Steps.Semver.Parse.Fused.parse, major_eq]\n    exact (number_eq _ c text).symm\n\nend StepsProof.Semver.Parse.Fused\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Semver.Parse.Fused.parse",
       "module": "semver.parse",
       "proof": "StepsProof.Semver.Parse.Fused.parse",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "7fe0b64071d16eac680710a004433fbe794413571f29d25bce40f2fd67bd0c9c",
       "phase1_export": "24ff559f854de7d9a0e39d4ec1ab5d41fcc506ffb6aacd0e82a59d3561f4d34b",
       "proof_sources": "37746057ea92983063501f38c0b5d9ec7c4e6aa58e53eeb9d830b5f12c5380d3",
       "solution_export": "912040a4745b1e79327cc5cd78ed2126461983f57884b066d22690ab2b752eca",
       "spec_closure": "77eccfd78b5e04a4a4f319251c591013f36ac6d36d8ea6f21592a61b77f034d2"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Semver.Parse.Fused.parse = Fvdep.Semver.Parse.V1_1_0.parse",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Semver/Parse/Fused.lean",
       "Steps/Semver/Parse/OnePass.lean",
       "StepsProof/Semver/Parse/OnePass.lean",
       "StepsProof/Semver/Parse/Fused.lean"
      ],
      "text": "[modules.\"semver.parse\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Semver.Parse.Fused\"]\nproof_modules = [\n  \"Steps.Semver.Parse.OnePass\",\n  \"StepsProof.Semver.Parse.OnePass\",\n  \"StepsProof.Semver.Parse.Fused\",\n]\nimpl = \"Steps.Semver.Parse.Fused.parse\"\nproof = \"StepsProof.Semver.Parse.Fused.parse\"\n"
     },
     "measured": {
      "times": {
       "releases": {
        "text": "35.9",
        "least": "35.7",
        "most": "53.0",
        "used": "35.9",
        "ns": 35.86,
        "each": [
         35.76,
         35.9,
         35.92,
         35.81,
         53.01,
         35.99,
         35.75,
         35.73
        ],
        "change": "about 2.4 times as fast as the step before",
        "near": true,
        "best": true
       },
       "identifiers": {
        "text": "0.131",
        "least": "0.128",
        "most": "0.135",
        "used": "0.131",
        "ns": 130.6,
        "each": [
         128.2,
         132.0,
         128.3,
         130.2,
         128.5,
         131.0,
         135.4,
         132.4
        ],
        "change": "about 1.5 times as fast as the step before",
        "near": true,
        "best": true
       },
       "long": {
        "text": "4.32",
        "least": "4.23",
        "most": "4.37",
        "used": "4.32",
        "ns": 4316.0,
        "each": [
         4317.0,
         4315.0,
         4366.0,
         4307.0,
         4347.0,
         4324.0,
         4285.0,
         4235.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "refused": {
        "text": "0.149",
        "least": "0.148",
        "most": "0.152",
        "used": "0.149",
        "ns": 149.4,
        "each": [
         151.5,
         147.8,
         151.7,
         148.8,
         149.3,
         151.6,
         149.5,
         149.1
        ],
        "change": "about 1.3 times as fast as the step before",
        "near": true,
        "best": true
       }
      },
      "memory": {
       "long": {
        "under": "128 KiB"
       }
      }
     }
    }
   ],
   "retired": []
  },
  {
   "id": "semver.compare",
   "version": "1.1.0",
   "current": "1.1.0",
   "older": [
    "1.0.0"
   ],
   "title": "Compare two versions",
   "short": "The first difference decides.",
   "standard": "Semantic Versioning 2.0.0, section 11",
   "link": "https://semver.org/spec/v2.0.0.html#spec-item-11",
   "type": "Version → Version → Ordering",
   "module": "Fvdep.Semver.Compare.V1_1_0",
   "file": "Fvdep/Semver/Compare/V1_1_0.lean",
   "bytesForm": null,
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is a comparison correct?",
      "doc": "A correct comparison answers `lt` exactly when `a` comes before `b`, and `gt` exactly when `b` comes before `a`. So it answers `eq` when neither comes first.",
      "head": "def Correct (compare : Version → Version → Ordering) : Prop :=",
      "file": "Fvdep/Semver/Compare/V1_1_0.lean",
      "line": 30,
      "rows": [
       {
        "says": "A comparison is correct when it answers “lower” exactly when the first version comes before the second one,",
        "lean": "∀ a b, (compare a b = .lt ↔ Precedes a b) ∧",
        "needs": [
         {
          "part": "compare a b = .lt ↔ Precedes a b",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "compare",
            "kind": "name",
            "text": "neverLt",
            "lean": "def neverLt (a b : Version) : Ordering := if compare b a = .lt then .gt else .eq"
           }
          ],
          "proof": "Statements.Semver.answer_lt",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       },
       {
        "says": "and “higher” exactly when the second version comes before the first one. In every other case it answers “equal”.",
        "lean": "(compare a b = .gt ↔ Precedes b a)",
        "needs": [
         {
          "part": "compare a b = .gt ↔ Precedes b a",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "compare",
            "kind": "name",
            "text": "neverGt",
            "lean": "def neverGt (a b : Version) : Ordering := if compare a b = .lt then .lt else .eq"
           }
          ],
          "proof": "Statements.Semver.answer_gt",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       }
      ],
      "uses": [
       "Version",
       "Precedes"
      ]
     },
     {
      "name": "Precedes",
      "lead": "When does version a come before version b? Build metadata does not count.",
      "doc": "§11: `a` comes before `b`. The first difference in major, minor and patch decides. Without one, a pre-release comes before its release. Between two pre-releases, the first different identifier decides. When one list ends before a difference, the shorter list comes first. Build metadata does not count.",
      "head": "def Precedes (a b : Version) : Prop :=",
      "file": "Fvdep/Semver/Compare/V1_1_0.lean",
      "line": 21,
      "rows": [
       {
        "says": "Compare major, then minor, then patch. The first difference decides: the lower number comes first.",
        "lean": "[a.major, a.minor, a.patch] < [b.major, b.minor, b.patch] ∨",
        "needs": [
         {
          "part": "[a.major, a.minor, a.patch] < [b.major, b.minor, b.patch]",
          "if": "Without this part",
          "then": "this would count as false",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.0.0"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "2.0.0"
           }
          ],
          "proof": "Statements.Semver.number_cut",
          "file": "steps/Statements/Semver.lean"
         },
         {
          "part": "[a.major, a.minor, a.patch] < [b.major, b.minor, b.patch]",
          "if": "With this part always true",
          "then": "this would count as true",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.0.0"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "1.0.0"
           }
          ],
          "proof": "Statements.Semver.number_free",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       },
       {
        "says": "When these three numbers are the same, a pre-release comes before its release.",
        "lean": "[a.major, a.minor, a.patch] = [b.major, b.minor, b.patch] ∧ a.pre ≠ [] ∧ (b.pre = [] ∨",
        "needs": [
         {
          "part": "a.pre ≠ []",
          "if": "Without this part",
          "then": "this would count as true",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.0.0"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "1.0.0-a"
           }
          ],
          "proof": "Statements.Semver.pre_release",
          "file": "steps/Statements/Semver.lean"
         },
         {
          "part": "b.pre = []",
          "if": "Without this part",
          "then": "this would count as false",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.0.0-a"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "1.0.0"
           }
          ],
          "proof": "Statements.Semver.release_cut",
          "file": "steps/Statements/Semver.lean"
         },
         {
          "part": "b.pre = []",
          "if": "With this part always true",
          "then": "this would count as true",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.0.0-b"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "1.0.0-a"
           }
          ],
          "proof": "Statements.Semver.release_free",
          "file": "steps/Statements/Semver.lean"
         },
         {
          "part": "[a.major, a.minor, a.patch] = [b.major, b.minor, b.patch]",
          "if": "If `=` required only the same length",
          "then": "this would count as true",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.1.0-a"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "1.0.0"
           }
          ],
          "proof": "Statements.Semver.same_number",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       },
       {
        "says": "Between two pre-releases, compare the identifiers from left to right. The first difference decides. When one list ends before a difference, the shorter list comes first.",
        "lean": "List.Lex LowerIdent a.pre b.pre)",
        "needs": [
         {
          "part": "List.Lex LowerIdent a.pre b.pre",
          "if": "Without this part",
          "then": "this would count as false",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.0.0-a"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "1.0.0-b"
           }
          ],
          "proof": "Statements.Semver.identifiers_cut",
          "file": "steps/Statements/Semver.lean"
         },
         {
          "part": "List.Lex LowerIdent a.pre b.pre",
          "if": "With this part always true",
          "then": "this would count as true",
          "at": [
           {
            "name": "a",
            "kind": "text",
            "text": "1.0.0-b"
           },
           {
            "name": "b",
            "kind": "text",
            "text": "1.0.0-a"
           }
          ],
          "proof": "Statements.Semver.identifiers_free",
          "file": "steps/Statements/Semver.lean"
         }
        ]
       }
      ],
      "uses": [
       "Version",
       "LowerIdent"
      ]
     },
     {
      "name": "LowerIdent",
      "lead": "When does one identifier come before another one?",
      "doc": "§11.4.1 to §11.4.3: when one identifier comes before another. Compare numbers by value. Compare words character by character, in the order of the code points (for the text of a version, the ASCII order). When one word ends before a difference, the shorter word comes first. A number comes before every word.",
      "head": "def LowerIdent : Ident → Ident → Prop",
      "file": "Fvdep/Semver/Compare/V1_1_0.lean",
      "line": 11,
      "rows": [
       {
        "says": "Two numbers: the lower number comes first.",
        "lean": "| .num a, .num b => a < b",
        "needs": []
       },
       {
        "says": "A number and a word: the number comes first.",
        "lean": "| .num _, .alnum _ => True",
        "needs": []
       },
       {
        "says": "A word never comes before a number.",
        "lean": "| .alnum _, .num _ => False",
        "needs": []
       },
       {
        "says": "Two words: compare them character by character, in code point order (for ASCII characters, the ASCII order). When one word ends before a difference, the shorter word comes first.",
        "lean": "| .alnum a, .alnum b => a < b",
        "needs": []
       }
      ],
      "uses": [
       "Ident"
      ]
     }
    ],
    "bytes": [],
    "words": [
     {
      "name": "Ident",
      "doc": "A pre-release identifier (§9): numeric or alphanumeric.",
      "lean": "inductive Ident where\n  | num (n : Nat)\n  | alnum (s : List Char)\n  deriving DecidableEq, Repr",
      "file": "Fvdep/Semver/Version/V1_0_0.lean",
      "line": 6
     },
     {
      "name": "Version",
      "doc": "`major.minor.patch` (§2), pre-release identifiers (§9), build identifiers (§10).",
      "lean": "structure Version where\n  major : Nat\n  minor : Nat\n  patch : Nat\n  pre : List Ident\n  build : List (List Char)\n  deriving DecidableEq, Repr",
      "file": "Fvdep/Semver/Version/V1_0_0.lean",
      "line": 12
     }
    ]
   },
   "about": [
    "`semver.compare@1.1.0`: SemVer 2.0.0 §11, the order of two versions. `Correct` is the statement. `Precedes`, which it uses, says when one version comes before another. The versions are any values of the type `Version`, even values that no text represents."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `compare` for every input.",
     "lean": "∀ f, Correct f ↔ f = compare",
     "file": "Fvdep/Semver/Compare/V1_1_0.lean",
     "line": 52,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Semver/Compare/V1_1_0.lean",
      "line": 109
     }
    }
   ],
   "examples": [
    {
     "given": [
      {
       "kind": "text",
       "text": "1.10.0"
      },
      {
       "kind": "text",
       "text": "1.9.0"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "higher"
     },
     "note": "The value of a number decides: 10 comes after 9."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0.0-rc.1"
      },
      {
       "kind": "text",
       "text": "1.0.0"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "lower"
     },
     "note": "A pre-release comes before its release."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0.0-beta.2"
      },
      {
       "kind": "text",
       "text": "1.0.0-beta.11"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "lower"
     },
     "note": "The value decides here too: 2 comes before 11."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0.0-1"
      },
      {
       "kind": "text",
       "text": "1.0.0-alpha"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "lower"
     },
     "note": "A number comes before every word."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "1.0.0+first"
      },
      {
       "kind": "text",
       "text": "1.0.0+second"
      }
     ],
     "answer": {
      "kind": "word",
      "text": "equal"
     },
     "note": "Build metadata does not count."
    }
   ],
   "figure": {
    "kind": "order",
    "versions": [
     [
      {
       "text": "1",
       "name": "major"
      },
      {
       "text": "."
      },
      {
       "text": "0",
       "name": "minor"
      },
      {
       "text": "."
      },
      {
       "text": "0",
       "name": "patch"
      },
      {
       "text": "-"
      },
      {
       "text": "beta",
       "name": "pre-release"
      },
      {
       "text": "."
      },
      {
       "text": "2",
       "name": "pre-release"
      }
     ],
     [
      {
       "text": "1",
       "name": "major"
      },
      {
       "text": "."
      },
      {
       "text": "0",
       "name": "minor"
      },
      {
       "text": "."
      },
      {
       "text": "0",
       "name": "patch"
      },
      {
       "text": "-"
      },
      {
       "text": "beta",
       "name": "pre-release"
      },
      {
       "text": "."
      },
      {
       "text": "11",
       "name": "pre-release"
      }
     ]
    ],
    "decides": 8,
    "answer": "lower"
   },
   "stepsOf": null,
   "measured": {
    "per": "one pair, the mean of a set of pairs",
    "inputs": "Each set holds every pair of its versions. Releases: 8 versions, such as 4.17.21. With identifiers: 12, such as 1.0.0-alpha.1. Long identifiers: 4, each with an identifier of 96 letters.",
    "cases": [
     {
      "name": "releases",
      "group": "Pairs",
      "label": "Releases",
      "unit": "ns",
      "loop": "5.94"
     },
     {
      "name": "identifiers",
      "group": "Pairs",
      "label": "With identifiers",
      "unit": "ns",
      "loop": "5.27"
     },
     {
      "name": "long",
      "group": "Pairs",
      "label": "Long identifiers",
      "unit": "µs"
     }
    ],
    "memory": {
     "case": "long",
     "first": {
      "long": {
       "label": "One pair",
       "of": "long identifiers"
      }
     }
    }
   },
   "steps": [
    {
     "slug": "contract",
     "shape": "fn",
     "title": "Follow the statement",
     "idea": "Put major, minor and patch in a list and compare the two lists. When they are the same, compare the pre-release identifiers.",
     "why": "This is the statement as a program. It is made to be read, not to be fast.",
     "learn": "How two lists of identifiers compare",
     "program": {
      "file": "Fvdep/Semver/Compare/V1_1_0.lean",
      "text": "import Fvdep.Semver.Version.V1_0_0\n\n/-! `semver.compare@1.1.0`: SemVer 2.0.0 §11, the order of two versions. `Correct` is the statement.\n`Precedes`, which it uses, says when one version comes before another. The versions are any values\nof the type `Version`, even values that no text represents. -/\n\nnamespace Fvdep.Semver.Compare.V1_1_0\n\nopen Fvdep.Semver.Version.V1_0_0\n\n/-- §11.4.1 to §11.4.3: when one identifier comes before another. Compare numbers by value. Compare\nwords character by character, in the order of the code points (for the text of a version, the ASCII\norder). When one word ends before a difference, the shorter word comes first. A number comes before\nevery word. -/\ndef LowerIdent : Ident → Ident → Prop\n  | .num a, .num b => a < b\n  | .num _, .alnum _ => True\n  | .alnum _, .num _ => False\n  | .alnum a, .alnum b => a < b\n\n/-- §11: `a` comes before `b`. The first difference in major, minor and patch decides. Without one,\na pre-release comes before its release. Between two pre-releases, the first different identifier\ndecides. When one list ends before a difference, the shorter list comes first. Build metadata does\nnot count. -/\ndef Precedes (a b : Version) : Prop :=\n  [a.major, a.minor, a.patch] < [b.major, b.minor, b.patch] ∨\n    [a.major, a.minor, a.patch] = [b.major, b.minor, b.patch] ∧\n      a.pre ≠ [] ∧ (b.pre = [] ∨ List.Lex LowerIdent a.pre b.pre)\n\n/-- A correct comparison answers `lt` exactly when `a` comes before `b`, and `gt` exactly when `b`\ncomes before `a`. So it answers `eq` when neither comes first. -/\ndef Correct (compare : Version → Version → Ordering) : Prop :=\n  ∀ a b, (compare a b = .lt ↔ Precedes a b) ∧ (compare a b = .gt ↔ Precedes b a)\n\n/-! ## The simplest program -/\n\ndef ident : Ident → Ident → Ordering\n  | .num a, .num b => Ord.compare a b\n  | .num _, .alnum _ => .lt\n  | .alnum _, .num _ => .gt\n  | .alnum a, .alnum b => Ord.compare a b\n\ndef pre : List Ident → List Ident → Ordering\n  | [], [] => .eq\n  | [], _ => .gt\n  | _, [] => .lt\n  | a, b => List.compareLex ident a b\n\ndef compare (a b : Version) : Ordering :=\n  (Ord.compare [a.major, a.minor, a.patch] [b.major, b.minor, b.patch]).then (pre a.pre b.pre)\n\n/-- A program is correct exactly when it gives the same result as `compare` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = compare\n\nend Fvdep.Semver.Compare.V1_1_0\n",
      "code": "def ident : Ident → Ident → Ordering\n  | .num a, .num b => Ord.compare a b\n  | .num _, .alnum _ => .lt\n  | .alnum _, .num _ => .gt\n  | .alnum a, .alnum b => Ord.compare a b\n\ndef pre : List Ident → List Ident → Ordering\n  | [], [] => .eq\n  | [], _ => .gt\n  | _, [] => .lt\n  | a, b => List.compareLex ident a b\n\ndef compare (a b : Version) : Ordering :=\n  (Ord.compare [a.major, a.minor, a.patch] [b.major, b.minor, b.patch]).then (pre a.pre b.pre)",
      "lines": 12
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Semver.Compare.compare",
       "module": "semver.compare",
       "proof": "Simplest.Semver.CompareProof.compare",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "bc0cdd4d8ca113f12b4b0f7d00f43198a9b48d60d9e2c0a04c5dede3bd20b959",
       "phase1_export": "776a389eec3d99fef28e745d74c4b12c21c5f0cd9429f0310a9e970b7d7f81fe",
       "proof_sources": "59dff34364fd3845ad939eafe01ddb97adae0b7e4c255dc6bce1a30153920410",
       "solution_export": "bc405a4e07c4b114502bd74ac51e4bdfc18693c31933e713d2868fb45070c389",
       "spec_closure": "5c87806c208d86375a0a15c9c1ab01a99d17d35ab807a643128e2896e7b48785"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Semver.Compare.compare = Fvdep.Semver.Compare.V1_1_0.compare",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "times": {
       "releases": {
        "text": "58.3",
        "least": "56.1",
        "most": "60.9",
        "used": "58.3",
        "ns": 58.34,
        "each": [
         60.91,
         58.14,
         57.17,
         58.16,
         58.58,
         56.12,
         58.71,
         58.52
        ],
        "change": ""
       },
       "identifiers": {
        "text": "66.7",
        "least": "64.1",
        "most": "75.7",
        "used": "66.7",
        "ns": 66.66,
        "each": [
         64.87,
         75.66,
         70.91,
         64.06,
         66.17,
         67.16,
         66.02,
         72.02
        ],
        "change": ""
       },
       "long": {
        "text": "0.246",
        "least": "0.241",
        "most": "0.247",
        "used": "0.246",
        "ns": 246.2,
        "each": [
         241.4,
         246.0,
         246.2,
         246.9,
         246.6,
         243.6,
         246.9,
         246.2
        ],
        "change": ""
       }
      },
      "memory": {
       "long": {
        "under": "128 KiB"
       }
      }
     }
    },
    {
     "slug": "fields",
     "shape": "fn",
     "title": "No lists for the three numbers",
     "idea": "Compare major, then minor, then patch, and go on only while the two numbers are the same.",
     "why": "The program no longer makes two lists for each comparison.",
     "learn": "One case inside another, instead of a list",
     "program": {
      "file": "steps/Steps/Semver/Compare/Fields.lean",
      "text": "import Fvdep.Semver.Version.V1_0_0\n\nnamespace Steps.Semver.Compare.Fields\n\nopen Fvdep.Semver.Version.V1_0_0\n\ndef ident : Ident → Ident → Ordering\n  | .num a, .num b => Ord.compare a b\n  | .num _, .alnum _ => .lt\n  | .alnum _, .num _ => .gt\n  | .alnum a, .alnum b => Ord.compare a b\n\ndef pre : List Ident → List Ident → Ordering\n  | [], [] => .eq\n  | [], _ => .gt\n  | _, [] => .lt\n  | a, b => List.compareLex ident a b\n\n/-- Compare the three numbers one after the other, without a list for them. -/\ndef compare (a b : Version) : Ordering :=\n  match Ord.compare a.major b.major with\n  | .eq =>\n    match Ord.compare a.minor b.minor with\n    | .eq =>\n      match Ord.compare a.patch b.patch with\n      | .eq => pre a.pre b.pre\n      | answer => answer\n    | answer => answer\n  | answer => answer\n\nend Steps.Semver.Compare.Fields\n",
      "code": "def ident : Ident → Ident → Ordering\n  | .num a, .num b => Ord.compare a b\n  | .num _, .alnum _ => .lt\n  | .alnum _, .num _ => .gt\n  | .alnum a, .alnum b => Ord.compare a b\n\ndef pre : List Ident → List Ident → Ordering\n  | [], [] => .eq\n  | [], _ => .gt\n  | _, [] => .lt\n  | a, b => List.compareLex ident a b\n\n/-- Compare the three numbers one after the other, without a list for them. -/\ndef compare (a b : Version) : Ordering :=\n  match Ord.compare a.major b.major with\n  | .eq =>\n    match Ord.compare a.minor b.minor with\n    | .eq =>\n      match Ord.compare a.patch b.patch with\n      | .eq => pre a.pre b.pre\n      | answer => answer\n    | answer => answer\n  | answer => answer",
      "lines": 20
     },
     "proof": {
      "file": "steps/StepsProof/Semver/Compare/Fields.lean",
      "text": "import Fvdep.Semver.Compare.V1_1_0\nimport Steps.Semver.Compare.Fields\n\nnamespace StepsProof.Semver.Compare.Fields\n\nopen Fvdep.Semver.Version.V1_0_0\nopen Steps.Semver.Compare.Fields (ident pre)\n\ntheorem ident_eq : ident = Fvdep.Semver.Compare.V1_1_0.ident := by\n  funext a b\n  cases a <;> cases b <;> rfl\n\ntheorem pre_eq (p q : List Ident) : pre p q = Fvdep.Semver.Compare.V1_1_0.pre p q := by\n  cases p <;> cases q <;> simp only [pre, Fvdep.Semver.Compare.V1_1_0.pre, ident_eq]\n\n/-- The comparison of two lists of three numbers, written out. -/\ntheorem numbers_eq (a b c x y z : Nat) (last : Ordering) :\n    (Ord.compare [a, b, c] [x, y, z]).then last =\n      (Ord.compare a x).then ((Ord.compare b y).then ((Ord.compare c z).then last)) := by\n  show (List.compareLex Ord.compare [a, b, c] [x, y, z]).then last = _\n  simp only [List.compareLex_cons_cons, List.compareLex_nil_nil, Ordering.then_assoc,\n    Ordering.eq_then]\n\ntheorem compare : Steps.Semver.Compare.Fields.compare = Fvdep.Semver.Compare.V1_1_0.compare := by\n  funext a b\n  rw [Fvdep.Semver.Compare.V1_1_0.compare, numbers_eq, Steps.Semver.Compare.Fields.compare, pre_eq]\n  cases Ord.compare a.major b.major <;> cases Ord.compare a.minor b.minor <;>\n    cases Ord.compare a.patch b.patch <;>\n    rfl\n\nend StepsProof.Semver.Compare.Fields\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Semver.Compare.Fields.compare",
       "module": "semver.compare",
       "proof": "StepsProof.Semver.Compare.Fields.compare",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "91955fef553b1c4a891baad591f32991e5b7366909d1c42b6e40351d23e2fe19",
       "phase1_export": "3c7820d4159af6747f7e9003c213fe56666c71e6c25d324cc42ab49e25cc6c58",
       "proof_sources": "30b6e4227045d24cf282c5e4693e9b36fe39f62a17ab5b8544fbd90df03b53bf",
       "solution_export": "435662df314c1acfd576ced885e827b3c3495212d4b10c0a215ca38592a984f7",
       "spec_closure": "5c87806c208d86375a0a15c9c1ab01a99d17d35ab807a643128e2896e7b48785"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Semver.Compare.Fields.compare = Fvdep.Semver.Compare.V1_1_0.compare",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Semver/Compare/Fields.lean",
       "StepsProof/Semver/Compare/Fields.lean"
      ],
      "text": "[modules.\"semver.compare\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Semver.Compare.Fields\"]\nproof_modules = [\"StepsProof.Semver.Compare.Fields\"]\nimpl = \"Steps.Semver.Compare.Fields.compare\"\nproof = \"StepsProof.Semver.Compare.Fields.compare\"\n"
     },
     "measured": {
      "times": {
       "releases": {
        "text": "8.06",
        "least": "7.98",
        "most": "10.5",
        "used": "8.06",
        "ns": 8.063,
        "each": [
         8.019,
         8.056,
         9.295,
         8.035,
         10.5,
         7.979,
         8.069,
         9.249
        ],
        "change": "",
        "apart": "null"
       },
       "identifiers": {
        "text": "14.8",
        "least": "14.2",
        "most": "15.2",
        "used": "14.8",
        "ns": 14.81,
        "each": [
         14.34,
         14.52,
         14.29,
         15.23,
         15.15,
         14.24,
         15.1,
         15.18
        ],
        "change": "",
        "apart": "null"
       },
       "long": {
        "text": "0.197",
        "least": "0.195",
        "most": "0.199",
        "used": "0.197",
        "ns": 197.0,
        "each": [
         197.0,
         195.5,
         197.0,
         198.7,
         194.7,
         198.6,
         198.3,
         196.8
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true
       }
      },
      "memory": {
       "long": {
        "under": "128 KiB"
       }
      }
     }
    }
   ],
   "retired": []
  },
  {
   "id": "regexp.escape",
   "version": "1.1.0",
   "current": "1.1.0",
   "older": [
    "1.0.0"
   ],
   "title": "Escape a text for a regular expression",
   "short": "An escape sequence replaces each character that can be special in a regular expression.",
   "standard": "ECMA-262, 17th edition, section 22.2.5.1",
   "link": "https://262.ecma-international.org/17.0/#sec-regexp.escape",
   "type": "List Char → List Char",
   "module": "Fvdep.Regexp.Escape.V1_1_0",
   "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
   "bytesForm": null,
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is a program correct?",
      "doc": "A correct program gives the empty text for the empty text. For any other text, it writes the characters in their order. It writes an ASCII letter or an ASCII digit at the start as its code. It writes every other character as `written` says.",
      "head": "def Correct (escape : List Char → List Char) : Prop :=",
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "line": 41,
      "rows": [
       {
        "says": "The result for the empty text is the empty text.",
        "lean": "escape [] = [] ∧",
        "needs": [
         {
          "part": "escape [] = []",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "escape",
            "kind": "name",
            "text": "emptyWrong",
            "lean": "/-- The empty text gives `x`. Every other text is escaped. -/\ndef emptyWrong : List Char → List Char\n  | [] => ['x']\n  | text => escape text"
           }
          ],
          "proof": "Statements.Regexp.empty",
          "file": "steps/Statements/Regexp.lean"
         }
        ]
       },
       {
        "says": "For any other text, when the first character is an ASCII letter or an ASCII digit, write it as its code. When it is another character, write it by the rules below.",
        "lean": "∀ first rest, escape (first :: rest) = (if first.isAlphanum then code first else written first) ++",
        "needs": []
       },
       {
        "says": "Then write all the other characters in the same order, by the rules below.",
        "lean": "rest.flatMap written",
        "needs": [
         {
          "part": "escape (first :: rest) = (if first.isAlphanum then code first else written first) ++ rest.flatMap written",
          "if": "If `=` required only the same length",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "escape",
            "kind": "name",
            "text": "allX",
            "lean": "/-- The right number of characters, each one `x`. -/\ndef allX (text : List Char) : List Char := (escape text).map fun _ => 'x'"
           }
          ],
          "proof": "Statements.Regexp.characters",
          "file": "steps/Statements/Regexp.lean"
         }
        ]
       }
      ],
      "uses": [
       "code",
       "written"
      ]
     },
     {
      "name": "code",
      "lead": "What is the code of a character?",
      "doc": "The code of a character: `\\x` for a code point below 256, else `\\u`, then the code point in lowercase hexadecimal digits. The characters that this contract writes as codes have two digits after `\\x` and four after `\\u`.",
      "head": "def code (c : Char) : List Char :=",
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "line": 27,
      "rows": [
       {
        "says": "A backslash and an x when the code point is below 256, or a backslash and a u when it is 256 or more.",
        "lean": "(if c.toNat < 256 then \"\\\\x\" else \"\\\\u\").toList ++",
        "needs": []
       },
       {
        "says": "Then the code point in lowercase hexadecimal digits. The characters that this contract writes as codes have two digits after x and four after u.",
        "lean": "Nat.toDigits 16 c.toNat",
        "needs": []
       }
      ],
      "uses": []
     },
     {
      "name": "written",
      "lead": "How is a character written? The first rule that fits decides.",
      "doc": "§22.2.5.1.1: how a character is written. The first rule that fits decides.",
      "head": "def written (c : Char) : List Char :=",
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "line": 33,
      "rows": [
       {
        "says": "One of the signs ^ $ \\ . * + ? ( ) [ ] { } | and /: a backslash, then the sign.",
        "lean": "if syntaxSigns.contains c then ['\\\\', c]",
        "needs": []
       },
       {
        "says": "A tab, a line feed, a vertical tab, a form feed or a carriage return: a backslash, then its letter (t, n, v, f or r).",
        "lean": "else match controls.lookup c with | some letter => ['\\\\', letter]",
        "needs": []
       },
       {
        "says": "One of the signs , - = < > # & ! % : ; @ ~ ' ` and \", or one of the 20 white spaces and line ends in the list: the code of the character.",
        "lean": "| none => if otherSigns.contains c || spaces.contains c.toNat then code c",
        "needs": []
       },
       {
        "says": "Every other character stays as it is.",
        "lean": "else [c]",
        "needs": []
       }
      ],
      "uses": [
       "syntaxSigns",
       "controls",
       "otherSigns",
       "spaces",
       "code"
      ]
     }
    ],
    "bytes": [],
    "words": [
     {
      "name": "syntaxSigns",
      "doc": "§22.2.1, SyntaxCharacter, and the slash.",
      "lean": "def syntaxSigns : List Char := \"^$\\\\.*+?()[]{}|/\".toList",
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "line": 12
     },
     {
      "name": "controls",
      "doc": "§22.2.1.7, \"ControlEscape Code Point Values\": the control characters that have a letter.",
      "lean": "def controls : List (Char × Char) :=\n  [('\\t', 't'), ('\\n', 'n'), ('\\x0b', 'v'), ('\\x0c', 'f'), ('\\r', 'r')]",
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "line": 15
     },
     {
      "name": "otherSigns",
      "doc": "§22.2.5.1.1, otherPunctuators: the other punctuation of ASCII, all but `_`.",
      "lean": "def otherSigns : List Char := \",-=<>#&!%:;@~'`\\\"\".toList",
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "line": 19
     },
     {
      "name": "spaces",
      "doc": "§12.2, §12.3: the other white space and line ends, by their code points.",
      "lean": "def spaces : List Nat :=\n  [0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,\n    0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF]",
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "line": 22
     }
    ]
   },
   "about": [
    "`regexp.escape@1.1.0`: ECMA-262 §22.2.5.1, `RegExp.escape` (17th edition, June 2026). The result is a copy of the text in which equivalent escape sequences replace the characters that can be special in a regular expression. `Correct` is the statement. The definitions above it are the words that it uses.",
    "The standard gives this operation as a procedure, so the program below is the statement read as a program. A text holds no lone surrogate: the standard writes one as `\\uHHHH`, and this contract leaves it out."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `escape` for every input.",
     "lean": "∀ f, Correct f ↔ f = escape",
     "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
     "line": 57,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Regexp/Escape/V1_1_0.lean",
      "line": 12
     }
    }
   ],
   "examples": [
    {
     "given": [
      {
       "kind": "text",
       "text": ""
      }
     ],
     "answer": {
      "kind": "text",
      "text": ""
     },
     "note": "The empty text stays empty."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "$5.00"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "\\$5\\.00"
     },
     "note": "A backslash comes before $ and before the dot."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "a+b"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "\\x61\\+b"
     },
     "note": "At the start, an ASCII letter or digit becomes its code."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "(a b)"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "\\(a\\x20b\\)"
     },
     "note": "A space becomes its code."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "\n"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "\\n"
     },
     "note": "A line end becomes a backslash and the letter n."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "é"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "é"
     },
     "note": "This character is not special, and it stays as it is."
    }
   ],
   "figure": {
    "kind": "characters",
    "pieces": [
     {
      "from": "$",
      "to": "\\$"
     },
     {
      "from": "5",
      "to": "5"
     },
     {
      "from": ".",
      "to": "\\."
     },
     {
      "from": "0",
      "to": "0"
     },
     {
      "from": "0",
      "to": "0"
     }
    ]
   },
   "stepsOf": null,
   "measured": {
    "per": "one call",
    "inputs": "Mixed text: one sentence, repeated, with a price, a web address, brackets, a line end and an emoji. Letters: a to z, repeated. Signs: six characters, repeated; each of them needs an escape.",
    "cases": [
     {
      "name": "prose-32",
      "group": "Mixed text",
      "label": "32 characters",
      "unit": "µs"
     },
     {
      "name": "prose-3000",
      "group": "Mixed text",
      "label": "3,000 characters",
      "unit": "µs"
     },
     {
      "name": "prose-300000",
      "group": "Mixed text",
      "label": "300,000 characters",
      "unit": "ms"
     },
     {
      "name": "letters-3000",
      "group": "Letters",
      "label": "3,000 characters",
      "unit": "µs"
     },
     {
      "name": "signs-3000",
      "group": "Signs",
      "label": "3,000 characters",
      "unit": "ms"
     }
    ],
    "memory": {
     "case": "prose-300000",
     "first": {
      "prose-300000": {
       "label": "300,000 characters",
       "of": "mixed text"
      }
     }
    }
   },
   "steps": [
    {
     "slug": "contract",
     "shape": "fn",
     "title": "Follow the statement",
     "idea": "Go through the text and write each character by the first rule that fits.",
     "why": "This is the statement as a program. It is made to be read, not to be fast.",
     "learn": "Rules in a fixed order",
     "program": {
      "file": "Fvdep/Regexp/Escape/V1_1_0.lean",
      "text": "/-! `regexp.escape@1.1.0`: ECMA-262 §22.2.5.1, `RegExp.escape` (17th edition, June 2026). The result\nis a copy of the text in which equivalent escape sequences replace the characters that can be\nspecial in a regular expression. `Correct` is the statement. The definitions above it are the words\nthat it uses.\n\nThe standard gives this operation as a procedure, so the program below is the statement read as a\nprogram. A text holds no lone surrogate: the standard writes one as `\\uHHHH`, and this contract\nleaves it out. -/\n\nnamespace Fvdep.Regexp.Escape.V1_1_0\n\n/-- §22.2.1, SyntaxCharacter, and the slash. -/\ndef syntaxSigns : List Char := \"^$\\\\.*+?()[]{}|/\".toList\n\n/-- §22.2.1.7, \"ControlEscape Code Point Values\": the control characters that have a letter. -/\ndef controls : List (Char × Char) :=\n  [('\\t', 't'), ('\\n', 'n'), ('\\x0b', 'v'), ('\\x0c', 'f'), ('\\r', 'r')]\n\n/-- §22.2.5.1.1, otherPunctuators: the other punctuation of ASCII, all but `_`. -/\ndef otherSigns : List Char := \",-=<>#&!%:;@~'`\\\"\".toList\n\n/-- §12.2, §12.3: the other white space and line ends, by their code points. -/\ndef spaces : List Nat :=\n  [0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,\n    0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF]\n\n/-- The code of a character: `\\x` for a code point below 256, else `\\u`, then the code point in\nlowercase hexadecimal digits. The characters that this contract writes as codes have two digits\nafter `\\x` and four after `\\u`. -/\ndef code (c : Char) : List Char :=\n  (if c.toNat < 256 then \"\\\\x\" else \"\\\\u\").toList ++ Nat.toDigits 16 c.toNat\n\n/-- §22.2.5.1.1: how a character is written. The first rule that fits decides. -/\ndef written (c : Char) : List Char :=\n  if syntaxSigns.contains c then ['\\\\', c]\n  else\n    match controls.lookup c with\n    | some letter => ['\\\\', letter]\n    | none => if otherSigns.contains c || spaces.contains c.toNat then code c else [c]\n\n/-- A correct program gives the empty text for the empty text. For any other text, it writes the\ncharacters in their order. It writes an ASCII letter or an ASCII digit at the start as its code. It\nwrites every other character as `written` says. -/\ndef Correct (escape : List Char → List Char) : Prop :=\n  escape [] = [] ∧\n    ∀ first rest,\n      escape (first :: rest) =\n        (if first.isAlphanum then code first else written first) ++ rest.flatMap written\n\n/-! ## The simplest program -/\n\ndef escape : List Char → List Char\n  | [] => []\n  | first :: rest =>\n    (if first.isAlphanum then code first else written first) ++ rest.flatMap written\n\n/-- A program is correct exactly when it gives the same result as `escape` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = escape\n\nend Fvdep.Regexp.Escape.V1_1_0\n",
      "code": "def escape : List Char → List Char\n  | [] => []\n  | first :: rest =>\n    (if first.isAlphanum then code first else written first) ++ rest.flatMap written",
      "lines": 4
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Regexp.Escape.escape",
       "module": "regexp.escape",
       "proof": "Simplest.Regexp.EscapeProof.escape",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "06c0cf75e24b7c3a66ec8fb6354d3b8c5d9b482ed5783abab0d25a43aacfaf3a",
       "phase1_export": "fe3df51e7801ac0f7dd1ba94708fd07d8b3f484ff32846be63da75b3b9caa99b",
       "proof_sources": "821fe6c959e5f84a9a174598a77525a76c780e1912aa0ce9f669bfb404e62457",
       "solution_export": "6e8932fe44c408f03a4ff9648c64314f8ab10081209ad38d9946880a738a81ba",
       "spec_closure": "ad02a7588efbf62628f77e48d472a74fe0971992094e765d21b7240658033dc7"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Regexp.Escape.escape = Fvdep.Regexp.Escape.V1_1_0.escape",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "times": {
       "prose-32": {
        "text": "3.16",
        "least": "3.13",
        "most": "3.26",
        "used": "3.16",
        "ns": 3163.0,
        "each": [
         3132.0,
         3143.0,
         3169.0,
         3263.0,
         3158.0,
         3133.0,
         3172.0,
         3171.0
        ],
        "change": ""
       },
       "prose-3000": {
        "text": "279",
        "least": "277",
        "most": "287",
        "used": "279",
        "ns": 278800.0,
        "each": [
         277300.0,
         277500.0,
         279800.0,
         284100.0,
         284300.0,
         287200.0,
         277900.0,
         277000.0
        ],
        "change": ""
       },
       "prose-300000": {
        "text": "28.6",
        "least": "28.3",
        "most": "29.1",
        "used": "28.6",
        "ns": 28560000.0,
        "each": [
         28680000.0,
         28660000.0,
         29080000.0,
         28630000.0,
         28450000.0,
         28430000.0,
         28300000.0,
         28490000.0
        ],
        "change": ""
       },
       "letters-3000": {
        "text": "232",
        "least": "229",
        "most": "233",
        "used": "233",
        "ns": 232500.0,
        "each": [
         229500.0,
         232500.0,
         231600.0,
         233000.0,
         233000.0,
         232500.0,
         229500.0,
         233300.0
        ],
        "change": ""
       },
       "signs-3000": {
        "text": "0.322",
        "least": "0.321",
        "most": "0.325",
        "used": "0.322",
        "ns": 322200.0,
        "each": [
         324800.0,
         321200.0,
         320900.0,
         322100.0,
         322900.0,
         323100.0,
         322300.0,
         322200.0
        ],
        "change": ""
       }
      },
      "memory": {
       "prose-300000": {
        "text": "20.3",
        "kib": 20744
       }
      }
     }
    },
    {
     "slug": "common",
     "shape": "fn",
     "title": "Letters and digits first",
     "idea": "Test for an ASCII letter or digit before all the rules.",
     "why": "Most texts have more letters and digits than signs. One test finds them, so the program does not search the lists of the rules for them.",
     "learn": "A shortcut for the common case, with the same result",
     "program": {
      "file": "steps/Steps/Regexp/Escape/Common.lean",
      "text": "import Fvdep.Regexp.Escape.V1_1_0\n\nnamespace Steps.Regexp.Escape.Common\n\nopen Fvdep.Regexp.Escape.V1_1_0\n\n/-- An ASCII letter or digit stays as it is. The rules decide about every other character. -/\ndef writtenFast (c : Char) : List Char := if c.isAlphanum then [c] else written c\n\ndef escape : List Char → List Char\n  | [] => []\n  | first :: rest =>\n    (if first.isAlphanum then code first else written first) ++ rest.flatMap writtenFast\n\nend Steps.Regexp.Escape.Common\n",
      "code": "/-- An ASCII letter or digit stays as it is. The rules decide about every other character. -/\ndef writtenFast (c : Char) : List Char := if c.isAlphanum then [c] else written c\n\ndef escape : List Char → List Char\n  | [] => []\n  | first :: rest =>\n    (if first.isAlphanum then code first else written first) ++ rest.flatMap writtenFast",
      "lines": 5
     },
     "proof": {
      "file": "steps/StepsProof/Regexp/Escape/Common.lean",
      "text": "import Fvdep.Regexp.Escape.V1_1_0\nimport Steps.Regexp.Escape.Common\n\nnamespace StepsProof.Regexp.Escape.Common\n\nopen Fvdep.Regexp.Escape.V1_1_0 (written)\nopen Steps.Regexp.Escape.Common (writtenFast)\n\ntheorem ascii {c : Char} (h : c.isAlphanum = true) : c.toNat < 128 := by\n  simp only [Char.isAlphanum, Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower,\n    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h\n  have e : c.val.toNat = c.toNat := rfl\n  simp [e] at h\n  omega\n\nset_option maxRecDepth 20000 in\n/-- The contract writes a letter and a digit as they are. -/\ntheorem written_common :\n    ∀ n : Fin 128,\n      (Char.ofNat n.val).isAlphanum = true → written (Char.ofNat n.val) = [Char.ofNat n.val] := by\n  decide\n\ntheorem writtenFast_eq : writtenFast = written := by\n  funext c\n  rw [writtenFast]\n  split\n  · rename_i h\n    have := written_common ⟨c.toNat, ascii h⟩\n    rw [Char.ofNat_toNat] at this\n    exact (this h).symm\n  · rfl\n\ntheorem escape : Steps.Regexp.Escape.Common.escape = Fvdep.Regexp.Escape.V1_1_0.escape := by\n  funext text\n  cases text with\n  | nil => rfl\n  | cons first rest =>\n    rw [Steps.Regexp.Escape.Common.escape, writtenFast_eq, Fvdep.Regexp.Escape.V1_1_0.escape]\n\nend StepsProof.Regexp.Escape.Common\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Regexp.Escape.Common.escape",
       "module": "regexp.escape",
       "proof": "StepsProof.Regexp.Escape.Common.escape",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "a0058d98ce8064f9e4f6db7cace5b2aafa0bb07ce885f03a54df5a8d63dfd576",
       "phase1_export": "cb13ca772f12c2e334674da6c5455afede397911d36fbb8af6d437488d7ba3ed",
       "proof_sources": "666b28dd699d1891baef86bc5d532a9bcbe39a105b3f7fc35675f0c3cea5fba7",
       "solution_export": "3ed70630c876f01f1cdef2d0d77dbe4280c4b4654b0263cf280f88990304a016",
       "spec_closure": "ad02a7588efbf62628f77e48d472a74fe0971992094e765d21b7240658033dc7"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Regexp.Escape.Common.escape = Fvdep.Regexp.Escape.V1_1_0.escape",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Regexp/Escape/Common.lean",
       "StepsProof/Regexp/Escape/Common.lean"
      ],
      "text": "[modules.\"regexp.escape\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Regexp.Escape.Common\"]\nproof_modules = [\"StepsProof.Regexp.Escape.Common\"]\nimpl = \"Steps.Regexp.Escape.Common.escape\"\nproof = \"StepsProof.Regexp.Escape.Common.escape\"\n"
     },
     "measured": {
      "times": {
       "prose-32": {
        "text": "2.10",
        "least": "2.08",
        "most": "2.79",
        "used": "2.10",
        "ns": 2096.0,
        "each": [
         2130.0,
         2084.0,
         2092.0,
         2789.0,
         2100.0,
         2080.0,
         2112.0,
         2086.0
        ],
        "change": "about 1.5 times as fast as the step before"
       },
       "prose-3000": {
        "text": "177",
        "least": "176",
        "most": "178",
        "used": "177",
        "ns": 177500.0,
        "each": [
         178100.0,
         178300.0,
         176800.0,
         176000.0,
         177500.0,
         177500.0,
         177700.0,
         175600.0
        ],
        "change": "about 1.6 times as fast as the step before"
       },
       "prose-300000": {
        "text": "18.7",
        "least": "18.5",
        "most": "19.1",
        "used": "18.7",
        "ns": 18710000.0,
        "each": [
         18700000.0,
         18910000.0,
         18580000.0,
         18730000.0,
         19070000.0,
         18610000.0,
         18510000.0,
         19010000.0
        ],
        "change": "about 1.5 times as fast as the step before"
       },
       "letters-3000": {
        "text": "55.1",
        "least": "54.8",
        "most": "55.4",
        "used": "55.1",
        "ns": 55110.0,
        "each": [
         55420.0,
         55350.0,
         55090.0,
         54810.0,
         54750.0,
         55270.0,
         55030.0,
         55120.0
        ],
        "change": "about 4.2 times as fast as the step before"
       },
       "signs-3000": {
        "text": "0.323",
        "least": "0.321",
        "most": "0.325",
        "used": "0.323",
        "ns": 323100.0,
        "each": [
         322700.0,
         321400.0,
         324000.0,
         324400.0,
         323000.0,
         324900.0,
         323200.0,
         323000.0
        ],
        "change": "no clear difference from the step before"
       }
      },
      "memory": {
       "prose-300000": {
        "text": "20.3",
        "kib": 20744
       }
      }
     }
    },
    {
     "slug": "table",
     "shape": "fn",
     "title": "A table for the ASCII characters",
     "idea": "Compute once what each of the 128 ASCII characters becomes. Then look up each ASCII character of the text after the first one.",
     "why": "The program applies the rules once to fill the table, and no longer to each of these characters.",
     "learn": "Work that is done once and used many times",
     "program": {
      "file": "steps/Steps/Regexp/Escape/Table.lean",
      "text": "import Fvdep.Regexp.Escape.V1_1_0\n\nnamespace Steps.Regexp.Escape.Table\n\nopen Fvdep.Regexp.Escape.V1_1_0\n\n/-- What each ASCII character becomes. The program makes it once, by the contract's rules. -/\ndef table : Vector (List Char) 128 := .ofFn fun n => written (Char.ofNat n)\n\ndef writtenFast (c : Char) : List Char := if h : c.toNat < 128 then table[c.toNat] else written c\n\ndef escape : List Char → List Char\n  | [] => []\n  | first :: rest =>\n    (if first.isAlphanum then code first else written first) ++ rest.flatMap writtenFast\n\nend Steps.Regexp.Escape.Table\n",
      "code": "/-- What each ASCII character becomes. The program makes it once, by the contract's rules. -/\ndef table : Vector (List Char) 128 := .ofFn fun n => written (Char.ofNat n)\n\ndef writtenFast (c : Char) : List Char := if h : c.toNat < 128 then table[c.toNat] else written c\n\ndef escape : List Char → List Char\n  | [] => []\n  | first :: rest =>\n    (if first.isAlphanum then code first else written first) ++ rest.flatMap writtenFast",
      "lines": 6
     },
     "proof": {
      "file": "steps/StepsProof/Regexp/Escape/Table.lean",
      "text": "import Fvdep.Regexp.Escape.V1_1_0\nimport Steps.Regexp.Escape.Table\n\nnamespace StepsProof.Regexp.Escape.Table\n\nopen Fvdep.Regexp.Escape.V1_1_0 (written)\nopen Steps.Regexp.Escape.Table (table writtenFast)\n\ntheorem writtenFast_eq : writtenFast = written := by\n  funext c\n  rw [writtenFast]\n  split\n  · rw [table, Vector.getElem_ofFn, Char.ofNat_toNat]\n  · rfl\n\ntheorem escape : Steps.Regexp.Escape.Table.escape = Fvdep.Regexp.Escape.V1_1_0.escape := by\n  funext text\n  cases text with\n  | nil => rfl\n  | cons first rest =>\n    rw [Steps.Regexp.Escape.Table.escape, writtenFast_eq, Fvdep.Regexp.Escape.V1_1_0.escape]\n\nend StepsProof.Regexp.Escape.Table\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Regexp.Escape.Table.escape",
       "module": "regexp.escape",
       "proof": "StepsProof.Regexp.Escape.Table.escape",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "679153147e3c7c98ae3bc257ece86bd386858f1f5ebde606dad269c7cd26693e",
       "phase1_export": "bb6ad9b5afb96b76dcae9a0803b213936d61a8fb36d19e08fd208223c50bb561",
       "proof_sources": "4c25058581b3ee5c7191773bfa8452bded283ade6720244e39e8eb81dbf0e5c3",
       "solution_export": "7d0c4ab92a6a90c41473d0e754deeab063efdab0b0a48811b38d60eb395fb609",
       "spec_closure": "ad02a7588efbf62628f77e48d472a74fe0971992094e765d21b7240658033dc7"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Regexp.Escape.Table.escape = Fvdep.Regexp.Escape.V1_1_0.escape",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Regexp/Escape/Table.lean",
       "StepsProof/Regexp/Escape/Table.lean"
      ],
      "text": "[modules.\"regexp.escape\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Regexp.Escape.Table\"]\nproof_modules = [\"StepsProof.Regexp.Escape.Table\"]\nimpl = \"Steps.Regexp.Escape.Table.escape\"\nproof = \"StepsProof.Regexp.Escape.Table.escape\"\n"
     },
     "measured": {
      "times": {
       "prose-32": {
        "text": "1.08",
        "least": "1.06",
        "most": "1.12",
        "used": "1.08",
        "ns": 1085.0,
        "each": [
         1073.0,
         1101.0,
         1116.0,
         1095.0,
         1070.0,
         1061.0,
         1097.0,
         1074.0
        ],
        "change": "about 1.9 times as fast as the step before"
       },
       "prose-3000": {
        "text": "92.1",
        "least": "91.6",
        "most": "94.1",
        "used": "92.1",
        "ns": 92120.0,
        "each": [
         91860.0,
         91780.0,
         94090.0,
         92960.0,
         92880.0,
         91930.0,
         91630.0,
         92310.0
        ],
        "change": "about 1.9 times as fast as the step before"
       },
       "prose-300000": {
        "text": "9.97",
        "least": "9.77",
        "most": "10.5",
        "used": "9.97",
        "ns": 9968000.0,
        "each": [
         9952000.0,
         10230000.0,
         9969000.0,
         10050000.0,
         9967000.0,
         10470000.0,
         9773000.0,
         9878000.0
        ],
        "change": "about 1.9 times as fast as the step before"
       },
       "letters-3000": {
        "text": "45.5",
        "least": "45.3",
        "most": "49.7",
        "used": "45.5",
        "ns": 45490.0,
        "each": [
         45370.0,
         49700.0,
         45390.0,
         47450.0,
         45310.0,
         45760.0,
         45410.0,
         45580.0
        ],
        "change": "about 1.2 times as fast as the step before"
       },
       "signs-3000": {
        "text": "0.197",
        "least": "0.196",
        "most": "0.199",
        "used": "0.197",
        "ns": 196900.0,
        "each": [
         197400.0,
         195900.0,
         196900.0,
         196700.0,
         195900.0,
         199100.0,
         198600.0,
         196800.0
        ],
        "change": "about 1.6 times as fast as the step before"
       }
      },
      "memory": {
       "prose-300000": {
        "text": "19.3",
        "kib": 19720,
        "less": true
       }
      }
     }
    },
    {
     "slug": "onepass",
     "shape": "fn",
     "title": "One list for the result",
     "idea": "Keep the result in one list, with the last character first. Add what each character becomes at the start of this list. Reverse the list at the end.",
     "why": "The library's flatMap collects the characters in an array first, and makes the list from it. The program no longer needs this array.",
     "learn": "A list that grows at its start",
     "program": {
      "file": "steps/Steps/Regexp/Escape/OnePass.lean",
      "text": "import Fvdep.Regexp.Escape.V1_1_0\n\nnamespace Steps.Regexp.Escape.OnePass\n\nopen Fvdep.Regexp.Escape.V1_1_0\n\n/-- What each ASCII character becomes. The program makes it once, by the contract's rules. -/\ndef table : Vector (List Char) 128 := .ofFn fun n => written (Char.ofNat n)\n\ndef writtenFast (c : Char) : List Char := if h : c.toNat < 128 then table[c.toNat] else written c\n\n/-- `done` holds the result so far, the last character first. -/\ndef loop (done : List Char) : List Char → List Char\n  | [] => done.reverse\n  | c :: text => loop ((writtenFast c).reverseAux done) text\n\ndef escape : List Char → List Char\n  | [] => []\n  | first :: rest => loop (if first.isAlphanum then code first else written first).reverse rest\n\nend Steps.Regexp.Escape.OnePass\n",
      "code": "/-- What each ASCII character becomes. The program makes it once, by the contract's rules. -/\ndef table : Vector (List Char) 128 := .ofFn fun n => written (Char.ofNat n)\n\ndef writtenFast (c : Char) : List Char := if h : c.toNat < 128 then table[c.toNat] else written c\n\n/-- `done` holds the result so far, the last character first. -/\ndef loop (done : List Char) : List Char → List Char\n  | [] => done.reverse\n  | c :: text => loop ((writtenFast c).reverseAux done) text\n\ndef escape : List Char → List Char\n  | [] => []\n  | first :: rest => loop (if first.isAlphanum then code first else written first).reverse rest",
      "lines": 8
     },
     "proof": {
      "file": "steps/StepsProof/Regexp/Escape/OnePass.lean",
      "text": "import Fvdep.Regexp.Escape.V1_1_0\nimport Steps.Regexp.Escape.OnePass\n\nnamespace StepsProof.Regexp.Escape.OnePass\n\nopen Fvdep.Regexp.Escape.V1_1_0 (written)\nopen Steps.Regexp.Escape.OnePass (loop table writtenFast)\n\ntheorem writtenFast_eq : writtenFast = written := by\n  funext c\n  rw [writtenFast]\n  split\n  · rw [table, Vector.getElem_ofFn, Char.ofNat_toNat]\n  · rfl\n\n/-- The loop writes the text of all characters after the result so far. -/\ntheorem loop_eq (text : List Char) :\n    ∀ done : List Char, loop done text = done.reverse ++ text.flatMap written := by\n  induction text with\n  | nil =>\n    intro done\n    rw [loop, List.flatMap_nil, List.append_nil]\n  | cons c text ih =>\n    intro done\n    rw [loop, ih, List.reverseAux_eq, List.reverse_append, List.reverse_reverse, writtenFast_eq,\n      List.flatMap_cons, List.append_assoc]\n\ntheorem escape : Steps.Regexp.Escape.OnePass.escape = Fvdep.Regexp.Escape.V1_1_0.escape := by\n  funext text\n  cases text with\n  | nil => rfl\n  | cons first rest =>\n    rw [Steps.Regexp.Escape.OnePass.escape, loop_eq, List.reverse_reverse,\n      Fvdep.Regexp.Escape.V1_1_0.escape]\n\nend StepsProof.Regexp.Escape.OnePass\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Regexp.Escape.OnePass.escape",
       "module": "regexp.escape",
       "proof": "StepsProof.Regexp.Escape.OnePass.escape",
       "shape": "fn",
       "version": "1.1.0"
      },
      "digests": {
       "impl_sources": "6d649c14560913d7582fc76c2fd271b1dac794dc405ae452cd8166853c7d7d17",
       "phase1_export": "29b5870721f09e111273976bd1e527175bc3aed53a987e0fc1b6a3a37b7fa708",
       "proof_sources": "c527abd9ca9aa481dd02817b97794d80996b8b8c1070c98ff838476e37f853a0",
       "solution_export": "9d02b72bb4b06d594d8ae5423efb9abd25953682f4e31aaa25ef28cc0aeb3d67",
       "spec_closure": "ad02a7588efbf62628f77e48d472a74fe0971992094e765d21b7240658033dc7"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Regexp.Escape.OnePass.escape = Fvdep.Regexp.Escape.V1_1_0.escape",
      "by": "oneResult"
     },
     "use": {
      "files": [
       "Steps/Regexp/Escape/OnePass.lean",
       "StepsProof/Regexp/Escape/OnePass.lean"
      ],
      "text": "[modules.\"regexp.escape\"]\nversion = \"1.1.0\"\nshape = \"fn\"\nimpl_modules = [\"Steps.Regexp.Escape.OnePass\"]\nproof_modules = [\"StepsProof.Regexp.Escape.OnePass\"]\nimpl = \"Steps.Regexp.Escape.OnePass.escape\"\nproof = \"StepsProof.Regexp.Escape.OnePass.escape\"\n"
     },
     "measured": {
      "times": {
       "prose-32": {
        "text": "0.873",
        "least": "0.861",
        "most": "0.888",
        "used": "0.873",
        "ns": 873.1,
        "each": [
         879.1,
         861.1,
         883.0,
         887.6,
         869.4,
         868.0,
         869.2,
         876.9
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true
       },
       "prose-3000": {
        "text": "77.2",
        "least": "76.6",
        "most": "81.2",
        "used": "77.1",
        "ns": 77160.0,
        "each": [
         76710.0,
         78290.0,
         81230.0,
         78620.0,
         76570.0,
         77420.0,
         76890.0,
         76630.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true
       },
       "prose-300000": {
        "text": "8.34",
        "least": "7.96",
        "most": "13.0",
        "used": "8.33",
        "ns": 8336000.0,
        "each": [
         8388000.0,
         8283000.0,
         7964000.0,
         8070000.0,
         8520000.0,
         8441000.0,
         13000000.0,
         7981000.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "letters-3000": {
        "text": "36.8",
        "least": "36.2",
        "most": "37.2",
        "used": "36.8",
        "ns": 36830.0,
        "each": [
         36810.0,
         37090.0,
         36940.0,
         36240.0,
         36660.0,
         36810.0,
         36840.0,
         37160.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true
       },
       "signs-3000": {
        "text": "0.158",
        "least": "0.157",
        "most": "0.161",
        "used": "0.158",
        "ns": 157700.0,
        "each": [
         158000.0,
         157200.0,
         160700.0,
         157500.0,
         157800.0,
         157700.0,
         158900.0,
         156900.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true
       }
      },
      "memory": {
       "prose-300000": {
        "text": "13.0",
        "kib": 13320,
        "less": true
       }
      }
     }
    }
   ],
   "retired": []
  }
 ]
};
