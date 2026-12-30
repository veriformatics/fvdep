window.STEPS = {
 "schema": 1,
 "repository": "https://github.com/veriformatics/fvdep",
 "run": {
  "id": "52780846720",
  "url": "https://github.com/veriformatics/fvdep/actions/runs/52780846720",
  "date": "2026-12-30",
  "processor": "INTEL(R) XEON(R) PLATINUM 8573C",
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
        "text": "11.3",
        "least": "10.6",
        "most": "11.6",
        "used": "11.3",
        "ns": 11260.0,
        "each": [
         11280.0,
         11090.0,
         11320.0,
         11250.0,
         11130.0,
         11440.0,
         10560.0,
         11640.0
        ],
        "change": ""
       },
       "3000": {
        "text": "1,080",
        "least": "1,040",
        "most": "1,160",
        "used": "1,080",
        "ns": 1084000.0,
        "each": [
         1135000.0,
         1048000.0,
         1039000.0,
         1073000.0,
         1095000.0,
         1123000.0,
         1157000.0,
         1073000.0
        ],
        "change": ""
       },
       "300001": {
        "text": "120",
        "least": "115",
        "most": "130",
        "used": "120",
        "ns": 119800000.0,
        "each": [
         119500000.0,
         114500000.0,
         123600000.0,
         125100000.0,
         117800000.0,
         120200000.0,
         130200000.0,
         116900000.0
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
        "kib": 139204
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
        "text": "0.665",
        "least": "0.615",
        "most": "0.722",
        "used": "0.665",
        "ns": 665.1,
        "each": [
         722.2,
         653.1,
         673.1,
         662.5,
         663.4,
         667.2,
         615.1,
         666.8
        ],
        "change": "about 17 times as fast as the step before"
       },
       "3000": {
        "text": "55.5",
        "least": "52.6",
        "most": "57.2",
        "used": "55.5",
        "ns": 55490.0,
        "each": [
         56080.0,
         55810.0,
         53710.0,
         55610.0,
         52550.0,
         55380.0,
         57170.0,
         54560.0
        ],
        "change": "about 20 times as fast as the step before"
       },
       "300001": {
        "text": "6.45",
        "least": "5.77",
        "most": "6.79",
        "used": "6.45",
        "ns": 6454000.0,
        "each": [
         6408000.0,
         6536000.0,
         6294000.0,
         6794000.0,
         5772000.0,
         6468000.0,
         6454000.0,
         6454000.0
        ],
        "change": "about 19 times as fast as the step before"
       },
       "12000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       }
      },
      "memory": {
       "300001": {
        "text": "20.4",
        "kib": 20920,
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
        "text": "0.213",
        "least": "0.204",
        "most": "0.218",
        "used": "0.213",
        "ns": 213.2,
        "each": [
         208.5,
         213.0,
         213.4,
         205.2,
         217.5,
         216.8,
         203.5,
         214.4
        ],
        "change": "about 3.1 times as fast as the step before"
       },
       "3000": {
        "text": "11.6",
        "least": "11.2",
        "most": "12.1",
        "used": "11.6",
        "ns": 11620.0,
        "each": [
         11890.0,
         11750.0,
         11200.0,
         11440.0,
         11740.0,
         11420.0,
         11500.0,
         12120.0
        ],
        "change": "about 4.8 times as fast as the step before"
       },
       "300001": {
        "text": "1.19",
        "least": "1.12",
        "most": "1.26",
        "used": "1.19",
        "ns": 1186000.0,
        "each": [
         1150000.0,
         1203000.0,
         1161000.0,
         1255000.0,
         1169000.0,
         1239000.0,
         1224000.0,
         1120000.0
        ],
        "change": "about 5.4 times as fast as the step before"
       },
       "12000000": {
        "text": "48.8",
        "least": "47.7",
        "most": "53.9",
        "used": "48.8",
        "ns": 48760000.0,
        "each": [
         47870000.0,
         49300000.0,
         53910000.0,
         48780000.0,
         49940000.0,
         47660000.0,
         48720000.0,
         48740000.0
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
        "text": "0.144",
        "least": "0.143",
        "most": "0.153",
        "used": "0.144",
        "ns": 144.1,
        "each": [
         146.0,
         145.7,
         143.6,
         144.6,
         142.8,
         142.5,
         142.6,
         152.9
        ],
        "change": "about 1.5 times as fast as the step before"
       },
       "3000": {
        "text": "11.3",
        "least": "10.8",
        "most": "12.2",
        "used": "11.3",
        "ns": 11280.0,
        "each": [
         10930.0,
         11540.0,
         10880.0,
         11110.0,
         11460.0,
         11680.0,
         12190.0,
         10810.0
        ],
        "change": "no clear difference from the step before"
       },
       "300001": {
        "text": "1.20",
        "least": "1.10",
        "most": "1.25",
        "used": "1.20",
        "ns": 1202000.0,
        "each": [
         1211000.0,
         1165000.0,
         1229000.0,
         1198000.0,
         1205000.0,
         1245000.0,
         1173000.0,
         1097000.0
        ],
        "change": "no clear difference from the step before"
       },
       "12000000": {
        "text": "47.1",
        "least": "45.7",
        "most": "49.8",
        "used": "47.1",
        "ns": 47120000.0,
        "each": [
         45720000.0,
         46520000.0,
         49220000.0,
         46630000.0,
         46030000.0,
         47610000.0,
         49800000.0,
         47780000.0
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
        "text": "0.175",
        "least": "0.170",
        "most": "0.179",
        "used": "0.175",
        "ns": 174.8,
        "each": [
         172.1,
         174.8,
         174.9,
         175.2,
         170.4,
         177.4,
         171.8,
         178.8
        ],
        "change": "about 1.2 times as long as the step before"
       },
       "3000": {
        "text": "10.4",
        "least": "9.60",
        "most": "10.7",
        "used": "10.4",
        "ns": 10450.0,
        "each": [
         10670.0,
         10080.0,
         10420.0,
         9602.0,
         10350.0,
         10540.0,
         10600.0,
         10480.0
        ],
        "change": "no clear difference from the step before"
       },
       "300001": {
        "text": "1.07",
        "least": "1.00",
        "most": "1.12",
        "used": "1.07",
        "ns": 1067000.0,
        "each": [
         1005000.0,
         1003000.0,
         1117000.0,
         1061000.0,
         1094000.0,
         1068000.0,
         1121000.0,
         1066000.0
        ],
        "change": "no clear difference from the step before"
       },
       "12000000": {
        "text": "42.7",
        "least": "41.0",
        "most": "43.4",
        "used": "42.7",
        "ns": 42700000.0,
        "each": [
         42800000.0,
         42990000.0,
         42600000.0,
         40960000.0,
         42870000.0,
         43360000.0,
         41150000.0,
         41090000.0
        ],
        "change": "no clear difference from the step before"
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
        "text": "0.114",
        "least": "0.106",
        "most": "0.119",
        "used": "0.114",
        "ns": 113.5,
        "each": [
         115.0,
         118.8,
         117.9,
         108.9,
         119.3,
         107.6,
         106.0,
         112.0
        ],
        "change": "about 1.5 times as fast as the step before",
        "near": true
       },
       "3000": {
        "text": "2.42",
        "least": "2.25",
        "most": "2.57",
        "used": "2.42",
        "ns": 2419.0,
        "each": [
         2473.0,
         2267.0,
         2343.0,
         2532.0,
         2383.0,
         2454.0,
         2567.0,
         2247.0
        ],
        "change": "about 4.3 times as fast as the step before",
        "near": true
       },
       "300001": {
        "text": "0.246",
        "least": "0.236",
        "most": "0.262",
        "used": "0.246",
        "ns": 245800.0,
        "each": [
         246100.0,
         238100.0,
         250600.0,
         243600.0,
         245500.0,
         262000.0,
         247400.0,
         236300.0
        ],
        "change": "about 4.3 times as fast as the step before"
       },
       "12000000": {
        "text": "10.5",
        "least": "9.63",
        "most": "11.1",
        "used": "10.5",
        "ns": 10470000.0,
        "each": [
         10120000.0,
         10580000.0,
         11090000.0,
         10370000.0,
         11050000.0,
         10770000.0,
         10110000.0,
         9626000.0
        ],
        "change": "about 4.1 times as fast as the step before"
       }
      },
      "memory": {
       "300001": {
        "text": "0.516",
        "kib": 528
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
        "text": "0.118",
        "least": "0.116",
        "most": "0.121",
        "used": "0.118",
        "ns": 117.7,
        "each": [
         115.8,
         117.4,
         116.3,
         116.0,
         118.9,
         118.2,
         118.0,
         121.2
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "3000": {
        "text": "2.21",
        "least": "2.13",
        "most": "2.35",
        "used": "2.21",
        "ns": 2205.0,
        "each": [
         2251.0,
         2199.0,
         2202.0,
         2130.0,
         2241.0,
         2208.0,
         2351.0,
         2188.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "300001": {
        "text": "0.229",
        "least": "0.210",
        "most": "0.234",
        "used": "0.229",
        "ns": 228500.0,
        "each": [
         233300.0,
         218500.0,
         225000.0,
         232200.0,
         230000.0,
         227000.0,
         233500.0,
         210000.0
        ],
        "change": "no clear difference from the step before"
       },
       "12000000": {
        "text": "9.46",
        "least": "9.00",
        "most": "10.1",
        "used": "9.46",
        "ns": 9459000.0,
        "each": [
         9327000.0,
         9002000.0,
         9324000.0,
         9591000.0,
         10120000.0,
         9194000.0,
         9868000.0,
         9740000.0
        ],
        "change": "no clear difference from the step before"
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
        "text": "0.108",
        "least": "0.104",
        "most": "0.122",
        "used": "0.108",
        "ns": 108.3,
        "each": [
         104.2,
         106.0,
         122.4,
         110.2,
         104.7,
         106.4,
         110.7,
         117.7
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "3000": {
        "text": "2.23",
        "least": "2.09",
        "most": "2.28",
        "used": "2.23",
        "ns": 2230.0,
        "each": [
         2178.0,
         2094.0,
         2220.0,
         2243.0,
         2240.0,
         2284.0,
         2194.0,
         2260.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "300001": {
        "text": "0.189",
        "least": "0.181",
        "most": "0.199",
        "used": "0.470",
        "ns": 188700.0,
        "each": [
         188500.0,
         194600.0,
         181400.0,
         188900.0,
         189100.0,
         199400.0,
         182300.0,
         181000.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       },
       "12000000": {
        "text": "4.97",
        "least": "4.59",
        "most": "5.31",
        "used": "18.8",
        "ns": 4975000.0,
        "each": [
         4594000.0,
         5024000.0,
         5185000.0,
         4866000.0,
         4751000.0,
         5307000.0,
         4926000.0,
         5228000.0
        ],
        "change": "about 1.9 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       }
      },
      "memory": {
       "300001": {
        "text": "1.05",
        "kib": 1080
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
      "loop": "7.87"
     },
     {
      "name": "first-131072",
      "group": "Refused: the first symbol is wrong",
      "label": "131,072 bytes",
      "unit": "ns",
      "loop": "7.80"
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
        "text": "51.4",
        "least": "48.4",
        "most": "53.1",
        "used": "51.4",
        "ns": 51400.0,
        "each": [
         48720.0,
         48540.0,
         52110.0,
         51650.0,
         51150.0,
         52870.0,
         48400.0,
         53060.0
        ],
        "change": ""
       },
       "valid-4000": {
        "text": "4,700",
        "least": "4,630",
        "most": "5,030",
        "used": "4,700",
        "ns": 4697000.0,
        "each": [
         4733000.0,
         4660000.0,
         4820000.0,
         4647000.0,
         4765000.0,
         5027000.0,
         4649000.0,
         4627000.0
        ],
        "change": ""
       },
       "valid-400004": {
        "text": "507",
        "least": "494",
        "most": "516",
        "used": "507",
        "ns": 506900000.0,
        "each": [
         505900000.0,
         508000000.0,
         505000000.0,
         494500000.0,
         496400000.0,
         515600000.0,
         516200000.0,
         511400000.0
        ],
        "change": ""
       },
       "valid-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "last-44": {
        "text": "52.6",
        "least": "49.9",
        "most": "54.7",
        "used": "52.6",
        "ns": 52600.0,
        "each": [
         49930.0,
         52120.0,
         53080.0,
         52030.0,
         54680.0,
         50900.0,
         53350.0,
         53170.0
        ],
        "change": ""
       },
       "last-4000": {
        "text": "4,980",
        "least": "4,850",
        "most": "5,070",
        "used": "4,980",
        "ns": 4978000.0,
        "each": [
         4846000.0,
         4911000.0,
         4995000.0,
         5073000.0,
         5069000.0,
         4961000.0,
         5054000.0,
         4915000.0
        ],
        "change": ""
       },
       "last-400004": {
        "text": "506",
        "least": "502",
        "most": "520",
        "used": "506",
        "ns": 506400000.0,
        "each": [
         511500000.0,
         507000000.0,
         515500000.0,
         505800000.0,
         503800000.0,
         520300000.0,
         502900000.0,
         502200000.0
        ],
        "change": ""
       },
       "last-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "first-4000": {
        "text": "4,790,000",
        "least": "4,460,000",
        "most": "5,650,000",
        "used": "4,790,000",
        "ns": 4791000.0,
        "each": [
         5075000.0,
         4682000.0,
         4765000.0,
         5646000.0,
         4817000.0,
         4819000.0,
         4455000.0,
         4712000.0
        ],
        "change": ""
       },
       "first-131072": {
        "text": "160,000,000",
        "least": "156,000,000",
        "most": "169,000,000",
        "used": "160,000,000",
        "ns": 159900000.0,
        "each": [
         161400000.0,
         156400000.0,
         162500000.0,
         157000000.0,
         158500000.0,
         169000000.0,
         157700000.0,
         162900000.0
        ],
        "change": ""
       }
      },
      "memory": {
       "valid-400004": {
        "text": "157",
        "kib": 161160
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
        "text": "25.4",
        "least": "24.3",
        "most": "26.9",
        "used": "25.4",
        "ns": 25370.0,
        "each": [
         25430.0,
         25020.0,
         25580.0,
         24310.0,
         25020.0,
         25610.0,
         25320.0,
         26850.0
        ],
        "change": "about 2.0 times as fast as the step before"
       },
       "valid-4000": {
        "text": "2,370",
        "least": "2,220",
        "most": "2,610",
        "used": "2,370",
        "ns": 2369000.0,
        "each": [
         2327000.0,
         2368000.0,
         2360000.0,
         2371000.0,
         2401000.0,
         2607000.0,
         2603000.0,
         2224000.0
        ],
        "change": "about 2.0 times as fast as the step before"
       },
       "valid-400004": {
        "text": "246",
        "least": "237",
        "most": "250",
        "used": "246",
        "ns": 246000000.0,
        "each": [
         243500000.0,
         242000000.0,
         248500000.0,
         238600000.0,
         237100000.0,
         248500000.0,
         249700000.0,
         249700000.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "valid-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "last-44": {
        "text": "25.3",
        "least": "23.0",
        "most": "26.8",
        "used": "25.3",
        "ns": 25320.0,
        "each": [
         25340.0,
         26820.0,
         24280.0,
         26560.0,
         25930.0,
         25300.0,
         23820.0,
         23030.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "last-4000": {
        "text": "2,390",
        "least": "2,330",
        "most": "2,480",
        "used": "2,390",
        "ns": 2393000.0,
        "each": [
         2378000.0,
         2401000.0,
         2420000.0,
         2348000.0,
         2476000.0,
         2480000.0,
         2327000.0,
         2386000.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "last-400004": {
        "text": "244",
        "least": "232",
        "most": "249",
        "used": "244",
        "ns": 243600000.0,
        "each": [
         244600000.0,
         248800000.0,
         242700000.0,
         236000000.0,
         245700000.0,
         247500000.0,
         231800000.0,
         234500000.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "last-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "first-4000": {
        "text": "47,800",
        "least": "44,400",
        "most": "49,500",
        "used": "47,800",
        "ns": 47810.0,
        "each": [
         49460.0,
         48000.0,
         44640.0,
         47680.0,
         47950.0,
         48270.0,
         46480.0,
         44440.0
        ],
        "change": "about 100 times as fast as the step before"
       },
       "first-131072": {
        "text": "1,640,000",
        "least": "1,570,000",
        "most": "1,680,000",
        "used": "1,640,000",
        "ns": 1637000.0,
        "each": [
         1657000.0,
         1570000.0,
         1638000.0,
         1636000.0,
         1630000.0,
         1677000.0,
         1613000.0,
         1642000.0
        ],
        "change": "about 98 times as fast as the step before"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "22.5",
        "kib": 23004,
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
        "text": "1.44",
        "least": "1.39",
        "most": "1.49",
        "used": "1.44",
        "ns": 1443.0,
        "each": [
         1484.0,
         1388.0,
         1443.0,
         1489.0,
         1433.0,
         1396.0,
         1495.0,
         1443.0
        ],
        "change": "about 18 times as fast as the step before"
       },
       "valid-4000": {
        "text": "122",
        "least": "116",
        "most": "134",
        "used": "122",
        "ns": 122400.0,
        "each": [
         120200.0,
         119200.0,
         118300.0,
         127100.0,
         124500.0,
         134000.0,
         116400.0,
         125000.0
        ],
        "change": "about 19 times as fast as the step before"
       },
       "valid-400004": {
        "text": "12.2",
        "least": "11.6",
        "most": "13.4",
        "used": "12.2",
        "ns": 12180000.0,
        "each": [
         13350000.0,
         12010000.0,
         12480000.0,
         12020000.0,
         12200000.0,
         11580000.0,
         12270000.0,
         12160000.0
        ],
        "change": "about 20 times as fast as the step before"
       },
       "valid-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "last-44": {
        "text": "1.18",
        "least": "1.06",
        "most": "1.23",
        "used": "1.18",
        "ns": 1181.0,
        "each": [
         1060.0,
         1202.0,
         1217.0,
         1137.0,
         1228.0,
         1189.0,
         1174.0,
         1157.0
        ],
        "change": "about 21 times as fast as the step before"
       },
       "last-4000": {
        "text": "102",
        "least": "96.6",
        "most": "109",
        "used": "102",
        "ns": 102400.0,
        "each": [
         106700.0,
         101800.0,
         96620.0,
         102500.0,
         103700.0,
         102300.0,
         101400.0,
         108600.0
        ],
        "change": "about 23 times as fast as the step before"
       },
       "last-400004": {
        "text": "10.4",
        "least": "9.64",
        "most": "11.1",
        "used": "10.4",
        "ns": 10410000.0,
        "each": [
         10410000.0,
         10450000.0,
         10420000.0,
         9758000.0,
         10680000.0,
         11090000.0,
         9642000.0,
         9883000.0
        ],
        "change": "about 23 times as fast as the step before"
       },
       "last-16000000": {
        "why": "At this size, a program over lists is very slow or runs out of stack memory.",
        "left": true
       },
       "first-4000": {
        "text": "47,800",
        "least": "45,300",
        "most": "54,800",
        "used": "47,800",
        "ns": 47810.0,
        "each": [
         47670.0,
         47960.0,
         47940.0,
         49630.0,
         47600.0,
         54780.0,
         45280.0,
         45430.0
        ],
        "change": "no clear difference from the step before"
       },
       "first-131072": {
        "text": "1,650,000",
        "least": "1,530,000",
        "most": "1,760,000",
        "used": "1,650,000",
        "ns": 1650000.0,
        "each": [
         1714000.0,
         1633000.0,
         1527000.0,
         1755000.0,
         1670000.0,
         1654000.0,
         1570000.0,
         1645000.0
        ],
        "change": "no clear difference from the step before"
       }
      },
      "memory": {
       "valid-400004": {
        "text": "22.5",
        "kib": 23008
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
        "text": "0.197",
        "least": "0.186",
        "most": "0.205",
        "used": "0.197",
        "ns": 197.5,
        "each": [
         195.2,
         200.3,
         197.4,
         193.1,
         205.2,
         203.3,
         197.5,
         186.4
        ],
        "change": "about 7.3 times as fast as the step before"
       },
       "valid-4000": {
        "text": "10.6",
        "least": "9.95",
        "most": "10.9",
        "used": "10.6",
        "ns": 10600.0,
        "each": [
         10730.0,
         10490.0,
         10810.0,
         10720.0,
         10070.0,
         10910.0,
         10250.0,
         9954.0
        ],
        "change": "about 12 times as fast as the step before"
       },
       "valid-400004": {
        "text": "1.06",
        "least": "1.02",
        "most": "1.10",
        "used": "1.06",
        "ns": 1061000.0,
        "each": [
         1074000.0,
         1068000.0,
         1096000.0,
         1062000.0,
         1032000.0,
         1060000.0,
         1029000.0,
         1022000.0
        ],
        "change": "about 11 times as fast as the step before"
       },
       "valid-16000000": {
        "text": "44.0",
        "least": "42.1",
        "most": "48.3",
        "used": "44.0",
        "ns": 43970000.0,
        "each": [
         43730000.0,
         43150000.0,
         44800000.0,
         44790000.0,
         44030000.0,
         48260000.0,
         42120000.0,
         43910000.0
        ],
        "change": ""
       },
       "last-44": {
        "text": "0.175",
        "least": "0.159",
        "most": "0.180",
        "used": "0.175",
        "ns": 175.1,
        "each": [
         171.9,
         176.6,
         177.5,
         173.6,
         168.6,
         180.4,
         177.2,
         158.7
        ],
        "change": "about 6.7 times as fast as the step before"
       },
       "last-4000": {
        "text": "10.6",
        "least": "9.73",
        "most": "10.8",
        "used": "10.6",
        "ns": 10580.0,
        "each": [
         10570.0,
         10590.0,
         10620.0,
         10160.0,
         10820.0,
         10680.0,
         9727.0,
         10540.0
        ],
        "change": "about 9.7 times as fast as the step before"
       },
       "last-400004": {
        "text": "1.05",
        "least": "1.02",
        "most": "1.13",
        "used": "1.05",
        "ns": 1051000.0,
        "each": [
         1016000.0,
         1028000.0,
         1116000.0,
         1134000.0,
         1017000.0,
         1071000.0,
         1040000.0,
         1062000.0
        ],
        "change": "about 9.9 times as fast as the step before"
       },
       "last-16000000": {
        "text": "45.4",
        "least": "43.2",
        "most": "47.1",
        "used": "45.4",
        "ns": 45420000.0,
        "each": [
         44750000.0,
         44800000.0,
         46750000.0,
         47090000.0,
         46620000.0,
         46050000.0,
         44620000.0,
         43180000.0
        ],
        "change": ""
       },
       "first-4000": {
        "text": "16.2",
        "least": "15.6",
        "most": "17.2",
        "used": "16.2",
        "ns": 16.16,
        "each": [
         16.38,
         16.98,
         15.58,
         16.5,
         15.79,
         15.82,
         15.94,
         17.16
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "16.3",
        "least": "15.9",
        "most": "17.5",
        "used": "16.3",
        "ns": 16.35,
        "each": [
         16.98,
         16.06,
         17.53,
         16.34,
         17.08,
         15.99,
         16.35,
         15.87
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
        "kib": 28184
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
        "text": "0.148",
        "least": "0.135",
        "most": "0.155",
        "used": "0.148",
        "ns": 148.1,
        "each": [
         154.8,
         135.2,
         143.7,
         142.6,
         146.6,
         154.9,
         150.1,
         149.7
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "valid-4000": {
        "text": "11.1",
        "least": "10.8",
        "most": "11.9",
        "used": "11.1",
        "ns": 11080.0,
        "each": [
         10830.0,
         11020.0,
         11030.0,
         11030.0,
         11630.0,
         11880.0,
         11320.0,
         11130.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-400004": {
        "text": "1.21",
        "least": "1.13",
        "most": "1.30",
        "used": "1.21",
        "ns": 1206000.0,
        "each": [
         1220000.0,
         1140000.0,
         1197000.0,
         1258000.0,
         1304000.0,
         1215000.0,
         1186000.0,
         1130000.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-16000000": {
        "text": "48.9",
        "least": "46.6",
        "most": "51.8",
        "used": "48.8",
        "ns": 48850000.0,
        "each": [
         51840000.0,
         48120000.0,
         51440000.0,
         46620000.0,
         49700000.0,
         49580000.0,
         47730000.0,
         48090000.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-44": {
        "text": "0.141",
        "least": "0.132",
        "most": "0.146",
        "used": "0.141",
        "ns": 140.9,
        "each": [
         141.0,
         143.5,
         146.0,
         132.7,
         136.1,
         143.4,
         140.8,
         132.1
        ],
        "change": "about 1.2 times as fast as the step before"
       },
       "last-4000": {
        "text": "11.1",
        "least": "9.82",
        "most": "11.6",
        "used": "11.1",
        "ns": 11140.0,
        "each": [
         11370.0,
         9818.0,
         11240.0,
         11040.0,
         10620.0,
         11620.0,
         10260.0,
         11370.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-400004": {
        "text": "1.23",
        "least": "1.17",
        "most": "1.32",
        "used": "1.23",
        "ns": 1229000.0,
        "each": [
         1202000.0,
         1226000.0,
         1203000.0,
         1272000.0,
         1232000.0,
         1324000.0,
         1173000.0,
         1242000.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-16000000": {
        "text": "48.8",
        "least": "47.7",
        "most": "50.3",
        "used": "48.8",
        "ns": 48810000.0,
        "each": [
         48650000.0,
         50260000.0,
         47680000.0,
         48970000.0,
         48570000.0,
         49050000.0,
         50180000.0,
         48010000.0
        ],
        "change": "no clear difference from the step before"
       },
       "first-4000": {
        "text": "34.5",
        "least": "33.1",
        "most": "36.3",
        "used": "34.5",
        "ns": 34.49,
        "each": [
         33.05,
         34.5,
         34.12,
         36.32,
         34.48,
         34.8,
         34.8,
         33.37
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "34.5",
        "least": "33.2",
        "most": "36.0",
        "used": "34.5",
        "ns": 34.55,
        "each": [
         35.99,
         35.12,
         34.86,
         34.05,
         34.24,
         33.99,
         33.21,
         35.06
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
        "text": "0.135",
        "least": "0.129",
        "most": "0.146",
        "used": "0.135",
        "ns": 134.9,
        "each": [
         136.7,
         128.8,
         133.4,
         137.0,
         132.8,
         136.4,
         131.8,
         145.5
        ],
        "change": "no clear difference from the step before"
       },
       "valid-4000": {
        "text": "9.38",
        "least": "8.81",
        "most": "10.3",
        "used": "9.38",
        "ns": 9377.0,
        "each": [
         9778.0,
         10290.0,
         9322.0,
         9431.0,
         8807.0,
         10170.0,
         9021.0,
         9161.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-400004": {
        "text": "1.08",
        "least": "0.987",
        "most": "1.14",
        "used": "1.08",
        "ns": 1079000.0,
        "each": [
         1081000.0,
         1069000.0,
         1092000.0,
         1092000.0,
         1032000.0,
         1140000.0,
         986700.0,
         1078000.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-16000000": {
        "text": "42.7",
        "least": "41.0",
        "most": "45.0",
        "used": "42.7",
        "ns": 42670000.0,
        "each": [
         44280000.0,
         42320000.0,
         44980000.0,
         43800000.0,
         41610000.0,
         42100000.0,
         41040000.0,
         43020000.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-44": {
        "text": "0.128",
        "least": "0.123",
        "most": "0.133",
        "used": "0.128",
        "ns": 128.4,
        "each": [
         123.1,
         129.4,
         129.0,
         127.3,
         129.5,
         132.9,
         125.6,
         127.8
        ],
        "change": "no clear difference from the step before"
       },
       "last-4000": {
        "text": "10.7",
        "least": "10.3",
        "most": "11.3",
        "used": "10.7",
        "ns": 10700.0,
        "each": [
         11020.0,
         11340.0,
         10260.0,
         11240.0,
         10470.0,
         10690.0,
         10340.0,
         10700.0
        ],
        "change": "no clear difference from the step before"
       },
       "last-400004": {
        "text": "1.05",
        "least": "1.01",
        "most": "1.08",
        "used": "1.05",
        "ns": 1054000.0,
        "each": [
         1057000.0,
         1083000.0,
         1052000.0,
         1014000.0,
         1076000.0,
         1025000.0,
         1034000.0,
         1067000.0
        ],
        "change": "about 1.2 times as fast as the step before"
       },
       "last-16000000": {
        "text": "42.2",
        "least": "40.6",
        "most": "44.3",
        "used": "42.2",
        "ns": 42230000.0,
        "each": [
         41960000.0,
         42480000.0,
         42720000.0,
         43680000.0,
         41980000.0,
         44320000.0,
         40570000.0,
         41640000.0
        ],
        "change": "about 1.2 times as fast as the step before"
       },
       "first-4000": {
        "text": "34.0",
        "least": "31.7",
        "most": "36.7",
        "used": "34.0",
        "ns": 34.04,
        "each": [
         33.96,
         34.78,
         34.0,
         36.68,
         34.3,
         34.09,
         31.74,
         33.23
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "33.8",
        "least": "32.5",
        "most": "36.1",
        "used": "33.8",
        "ns": 33.78,
        "each": [
         32.51,
         33.77,
         33.38,
         35.99,
         32.93,
         36.07,
         34.97,
         33.79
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
        "text": "0.160",
        "least": "0.155",
        "most": "0.168",
        "used": "0.160",
        "ns": 159.5,
        "each": [
         164.7,
         165.3,
         161.7,
         168.1,
         155.3,
         155.6,
         157.4,
         157.3
        ],
        "change": "no clear difference from the step before"
       },
       "valid-4000": {
        "text": "8.68",
        "least": "7.96",
        "most": "9.12",
        "used": "8.68",
        "ns": 8676.0,
        "each": [
         9125.0,
         8195.0,
         9010.0,
         8783.0,
         8569.0,
         9074.0,
         8398.0,
         7962.0
        ],
        "change": "no clear difference from the step before"
       },
       "valid-400004": {
        "text": "0.816",
        "least": "0.775",
        "most": "0.915",
        "used": "0.816",
        "ns": 816000.0,
        "each": [
         801300.0,
         805000.0,
         774800.0,
         860700.0,
         805600.0,
         915300.0,
         826500.0,
         848500.0
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "valid-16000000": {
        "text": "32.5",
        "least": "31.6",
        "most": "33.7",
        "used": "32.5",
        "ns": 32530000.0,
        "each": [
         32100000.0,
         33660000.0,
         32930000.0,
         31780000.0,
         33030000.0,
         32410000.0,
         32650000.0,
         31590000.0
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "last-44": {
        "text": "0.156",
        "least": "0.148",
        "most": "0.166",
        "used": "0.156",
        "ns": 156.2,
        "each": [
         163.4,
         164.2,
         154.2,
         149.0,
         148.3,
         165.7,
         148.7,
         158.1
        ],
        "change": "about 1.2 times as long as the step before"
       },
       "last-4000": {
        "text": "8.77",
        "least": "8.20",
        "most": "9.08",
        "used": "8.77",
        "ns": 8774.0,
        "each": [
         8942.0,
         8541.0,
         8518.0,
         8656.0,
         9069.0,
         9081.0,
         8195.0,
         8892.0
        ],
        "change": "about 1.2 times as fast as the step before"
       },
       "last-400004": {
        "text": "0.802",
        "least": "0.751",
        "most": "0.848",
        "used": "0.802",
        "ns": 802200.0,
        "each": [
         784200.0,
         793400.0,
         848300.0,
         750800.0,
         811000.0,
         817300.0,
         772500.0,
         830900.0
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "last-16000000": {
        "text": "32.6",
        "least": "30.3",
        "most": "34.4",
        "used": "32.7",
        "ns": 32650000.0,
        "each": [
         30310000.0,
         33070000.0,
         30730000.0,
         32230000.0,
         31640000.0,
         34370000.0,
         33080000.0,
         33480000.0
        ],
        "change": "about 1.3 times as fast as the step before"
       },
       "first-4000": {
        "text": "100",
        "least": "97.4",
        "most": "105",
        "used": "100",
        "ns": 100.3,
        "each": [
         99.84,
         104.6,
         102.1,
         100.7,
         97.39,
         97.74,
         100.9,
         99.53
        ],
        "change": "",
        "apart": "null"
       },
       "first-131072": {
        "text": "1,690",
        "least": "1,560",
        "most": "1,740",
        "used": "1,690",
        "ns": 1687.0,
        "each": [
         1739.0,
         1679.0,
         1667.0,
         1714.0,
         1555.0,
         1689.0,
         1685.0,
         1696.0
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
        "text": "0.135",
        "least": "0.127",
        "most": "0.141",
        "used": "0.135",
        "ns": 134.7,
        "each": [
         135.0,
         140.6,
         134.4,
         130.8,
         127.4,
         129.7,
         138.2,
         136.3
        ],
        "change": "about 1.2 times as fast as the step before"
       },
       "valid-4000": {
        "text": "2.40",
        "least": "2.25",
        "most": "2.53",
        "used": "2.40",
        "ns": 2404.0,
        "each": [
         2501.0,
         2370.0,
         2438.0,
         2366.0,
         2524.0,
         2533.0,
         2302.0,
         2253.0
        ],
        "change": "about 3.6 times as fast as the step before",
        "near": true
       },
       "valid-400004": {
        "text": "0.239",
        "least": "0.224",
        "most": "0.256",
        "used": "0.239",
        "ns": 238900.0,
        "each": [
         254800.0,
         238500.0,
         223800.0,
         231400.0,
         239300.0,
         255500.0,
         239500.0,
         233600.0
        ],
        "change": "about 3.4 times as fast as the step before"
       },
       "valid-16000000": {
        "text": "10.1",
        "least": "9.54",
        "most": "10.7",
        "used": "10.1",
        "ns": 10050000.0,
        "each": [
         10370000.0,
         10200000.0,
         10050000.0,
         10040000.0,
         9946000.0,
         10650000.0,
         10050000.0,
         9542000.0
        ],
        "change": "about 3.2 times as fast as the step before"
       },
       "last-44": {
        "text": "0.125",
        "least": "0.116",
        "most": "0.135",
        "used": "0.125",
        "ns": 125.2,
        "each": [
         128.7,
         125.5,
         124.8,
         131.9,
         124.6,
         134.6,
         115.5,
         116.8
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true
       },
       "last-4000": {
        "text": "2.34",
        "least": "2.15",
        "most": "2.45",
        "used": "2.34",
        "ns": 2336.0,
        "each": [
         2330.0,
         2377.0,
         2448.0,
         2277.0,
         2341.0,
         2387.0,
         2153.0,
         2324.0
        ],
        "change": "about 3.8 times as fast as the step before",
        "near": true
       },
       "last-400004": {
        "text": "0.241",
        "least": "0.222",
        "most": "0.252",
        "used": "0.241",
        "ns": 240500.0,
        "each": [
         242400.0,
         250500.0,
         238200.0,
         226000.0,
         252300.0,
         240600.0,
         240500.0,
         221500.0
        ],
        "change": "about 3.3 times as fast as the step before"
       },
       "last-16000000": {
        "text": "10.0",
        "least": "9.30",
        "most": "10.7",
        "used": "10.0",
        "ns": 9999000.0,
        "each": [
         9906000.0,
         9301000.0,
         9657000.0,
         10450000.0,
         10090000.0,
         10750000.0,
         9783000.0,
         10680000.0
        ],
        "change": "about 3.3 times as fast as the step before"
       },
       "first-4000": {
        "text": "153",
        "least": "144",
        "most": "163",
        "used": "153",
        "ns": 153.2,
        "each": [
         152.8,
         157.4,
         154.4,
         152.5,
         143.7,
         163.3,
         143.9,
         153.5
        ],
        "change": "about 1.5 times as long as the step before"
       },
       "first-131072": {
        "text": "2,740",
        "least": "2,590",
        "most": "2,890",
        "used": "2,740",
        "ns": 2744.0,
        "each": [
         2851.0,
         2589.0,
         2820.0,
         2706.0,
         2726.0,
         2892.0,
         2713.0,
         2762.0
        ],
        "change": "about 1.6 times as long as the step before"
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
        "text": "0.120",
        "least": "0.112",
        "most": "0.128",
        "used": "0.120",
        "ns": 119.9,
        "each": [
         119.9,
         127.8,
         124.6,
         119.9,
         113.7,
         124.0,
         112.8,
         111.7
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "valid-4000": {
        "text": "2.38",
        "least": "2.24",
        "most": "2.54",
        "used": "2.38",
        "ns": 2378.0,
        "each": [
         2537.0,
         2439.0,
         2238.0,
         2376.0,
         2327.0,
         2522.0,
         2380.0,
         2240.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "valid-400004": {
        "text": "0.200",
        "least": "0.184",
        "most": "0.211",
        "used": "0.485",
        "ns": 199900.0,
        "each": [
         196100.0,
         190700.0,
         205400.0,
         195100.0,
         211000.0,
         203800.0,
         183700.0,
         210100.0
        ],
        "change": "no clear difference from the step before",
        "near": true,
        "several": true
       },
       "valid-16000000": {
        "text": "5.12",
        "least": "4.78",
        "most": "5.35",
        "used": "19.6",
        "ns": 5116000.0,
        "each": [
         5039000.0,
         5273000.0,
         5348000.0,
         5019000.0,
         5285000.0,
         4775000.0,
         4834000.0,
         5192000.0
        ],
        "change": "about 2.0 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       },
       "last-44": {
        "text": "0.115",
        "least": "0.108",
        "most": "0.120",
        "used": "0.115",
        "ns": 114.9,
        "each": [
         110.2,
         114.5,
         117.4,
         115.4,
         108.8,
         120.4,
         116.3,
         108.4
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "last-4000": {
        "text": "2.36",
        "least": "2.23",
        "most": "2.52",
        "used": "2.36",
        "ns": 2363.0,
        "each": [
         2340.0,
         2358.0,
         2368.0,
         2376.0,
         2518.0,
         2384.0,
         2229.0,
         2263.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "last-400004": {
        "text": "0.198",
        "least": "0.188",
        "most": "0.206",
        "used": "0.488",
        "ns": 197600.0,
        "each": [
         197900.0,
         206300.0,
         202300.0,
         197400.0,
         187800.0,
         199000.0,
         195400.0,
         187500.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       },
       "last-16000000": {
        "text": "5.10",
        "least": "4.68",
        "most": "5.71",
        "used": "19.9",
        "ns": 5104000.0,
        "each": [
         5712000.0,
         5653000.0,
         4685000.0,
         5012000.0,
         5093000.0,
         5364000.0,
         5115000.0,
         5090000.0
        ],
        "change": "about 2.0 times as fast as the step before",
        "near": true,
        "best": true,
        "several": true
       },
       "first-4000": {
        "text": "153",
        "least": "142",
        "most": "160",
        "used": "153",
        "ns": 153.0,
        "each": [
         152.6,
         158.5,
         153.4,
         156.6,
         160.3,
         151.2,
         142.4,
         144.3
        ],
        "change": "no clear difference from the step before"
       },
       "first-131072": {
        "text": "27,100",
        "least": "22,900",
        "most": "31,600",
        "used": "15,500",
        "ns": 27070.0,
        "each": [
         24300.0,
         31250.0,
         26450.0,
         22910.0,
         29330.0,
         31610.0,
         27700.0,
         25960.0
        ],
        "change": "",
        "apart": "this",
        "unsteady": true
       }
      },
      "memory": {
       "valid-400004": {
        "text": "0.746",
        "kib": 764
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
        "text": "555",
        "least": "523",
        "most": "613",
        "used": "555",
        "ns": 555.2,
        "each": [
         560.6,
         548.5,
         568.1,
         535.4,
         522.6,
         570.5,
         549.7,
         612.8
        ],
        "change": ""
       },
       "identifiers": {
        "text": "1.02",
        "least": "0.947",
        "most": "1.07",
        "used": "1.02",
        "ns": 1020.0,
        "each": [
         1002.0,
         1041.0,
         1038.0,
         946.8,
         1048.0,
         980.2,
         992.7,
         1072.0
        ],
        "change": ""
       },
       "long": {
        "text": "12.3",
        "least": "12.1",
        "most": "13.3",
        "used": "12.3",
        "ns": 12310.0,
        "each": [
         12140.0,
         12260.0,
         12360.0,
         12990.0,
         12500.0,
         13250.0,
         12060.0,
         12260.0
        ],
        "change": ""
       },
       "refused": {
        "text": "1.08",
        "least": "1.00",
        "most": "1.12",
        "used": "1.08",
        "ns": 1084.0,
        "each": [
         1086.0,
         1115.0,
         1058.0,
         1083.0,
         1120.0,
         1122.0,
         999.5,
         1077.0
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
        "text": "258",
        "least": "242",
        "most": "263",
        "used": "258",
        "ns": 258.4,
        "each": [
         253.9,
         245.9,
         261.5,
         258.7,
         242.1,
         262.7,
         258.0,
         259.2
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "identifiers": {
        "text": "0.513",
        "least": "0.477",
        "most": "0.539",
        "used": "0.512",
        "ns": 512.5,
        "each": [
         511.7,
         501.3,
         513.4,
         538.6,
         534.7,
         476.8,
         516.2,
         509.9
        ],
        "change": "about 2.0 times as fast as the step before"
       },
       "long": {
        "text": "5.30",
        "least": "4.94",
        "most": "5.58",
        "used": "5.30",
        "ns": 5304.0,
        "each": [
         5372.0,
         5278.0,
         5113.0,
         5575.0,
         4942.0,
         5304.0,
         5304.0,
         5556.0
        ],
        "change": "about 2.3 times as fast as the step before"
       },
       "refused": {
        "text": "0.501",
        "least": "0.468",
        "most": "0.536",
        "used": "0.501",
        "ns": 501.5,
        "each": [
         536.1,
         504.7,
         498.3,
         523.3,
         476.5,
         511.7,
         478.0,
         467.7
        ],
        "change": "about 2.2 times as fast as the step before"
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
        "text": "92.9",
        "least": "86.2",
        "most": "97.8",
        "used": "92.9",
        "ns": 92.89,
        "each": [
         91.99,
         97.82,
         93.98,
         93.08,
         94.01,
         92.71,
         86.21,
         87.64
        ],
        "change": "about 2.8 times as fast as the step before"
       },
       "identifiers": {
        "text": "0.206",
        "least": "0.188",
        "most": "0.214",
        "used": "0.206",
        "ns": 205.7,
        "each": [
         200.1,
         214.0,
         202.7,
         208.8,
         209.1,
         211.6,
         188.1,
         200.5
        ],
        "change": "about 2.5 times as fast as the step before"
       },
       "long": {
        "text": "4.25",
        "least": "4.00",
        "most": "4.53",
        "used": "4.25",
        "ns": 4246.0,
        "each": [
         4202.0,
         4254.0,
         4522.0,
         4525.0,
         4238.0,
         4457.0,
         3995.0,
         4047.0
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true
       },
       "refused": {
        "text": "0.191",
        "least": "0.181",
        "most": "0.198",
        "used": "0.191",
        "ns": 191.4,
        "each": [
         195.8,
         181.8,
         192.7,
         198.0,
         195.0,
         181.4,
         188.1,
         190.0
        ],
        "change": "about 2.6 times as fast as the step before"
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
        "text": "34.6",
        "least": "32.9",
        "most": "37.3",
        "used": "34.6",
        "ns": 34.61,
        "each": [
         34.47,
         34.76,
         37.34,
         33.69,
         35.97,
         35.61,
         33.65,
         32.92
        ],
        "change": "about 2.7 times as fast as the step before",
        "near": true,
        "best": true
       },
       "identifiers": {
        "text": "0.123",
        "least": "0.116",
        "most": "0.125",
        "used": "0.123",
        "ns": 123.3,
        "each": [
         121.9,
         118.4,
         124.4,
         124.8,
         115.6,
         125.4,
         123.8,
         122.9
        ],
        "change": "about 1.7 times as fast as the step before",
        "near": true,
        "best": true
       },
       "long": {
        "text": "4.16",
        "least": "4.11",
        "most": "4.44",
        "used": "4.16",
        "ns": 4162.0,
        "each": [
         4177.0,
         4112.0,
         4410.0,
         4135.0,
         4148.0,
         4442.0,
         4121.0,
         4240.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "refused": {
        "text": "0.147",
        "least": "0.136",
        "most": "0.158",
        "used": "0.147",
        "ns": 147.2,
        "each": [
         148.6,
         154.5,
         147.2,
         145.2,
         147.3,
         157.6,
         136.2,
         141.1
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
      "loop": "4.87"
     },
     {
      "name": "identifiers",
      "group": "Pairs",
      "label": "With identifiers",
      "unit": "ns",
      "loop": "4.60"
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
        "text": "61.8",
        "least": "57.5",
        "most": "65.2",
        "used": "61.8",
        "ns": 61.78,
        "each": [
         57.8,
         59.75,
         63.51,
         61.41,
         62.14,
         65.2,
         63.06,
         57.48
        ],
        "change": ""
       },
       "identifiers": {
        "text": "68.3",
        "least": "64.8",
        "most": "72.2",
        "used": "68.3",
        "ns": 68.27,
        "each": [
         67.83,
         68.0,
         72.14,
         68.55,
         72.16,
         71.6,
         67.9,
         64.78
        ],
        "change": ""
       },
       "long": {
        "text": "0.269",
        "least": "0.262",
        "most": "0.278",
        "used": "0.269",
        "ns": 268.9,
        "each": [
         263.6,
         264.8,
         269.3,
         262.3,
         273.6,
         268.4,
         270.9,
         278.0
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
        "text": "6.67",
        "least": "6.00",
        "most": "6.99",
        "used": "6.67",
        "ns": 6.669,
        "each": [
         6.436,
         5.996,
         6.666,
         6.818,
         6.673,
         6.777,
         6.991,
         6.416
        ],
        "change": "",
        "apart": "null"
       },
       "identifiers": {
        "text": "11.8",
        "least": "11.0",
        "most": "12.4",
        "used": "11.8",
        "ns": 11.77,
        "each": [
         11.76,
         11.55,
         11.98,
         12.36,
         11.21,
         12.29,
         11.79,
         10.99
        ],
        "change": "",
        "apart": "null"
       },
       "long": {
        "text": "0.219",
        "least": "0.212",
        "most": "0.225",
        "used": "0.219",
        "ns": 219.3,
        "each": [
         221.1,
         217.0,
         225.3,
         218.0,
         220.5,
         214.3,
         212.2,
         222.3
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
   "current": "2.0.0",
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
        "says": "One of the signs , - = < > # & ! % : ; @ ~ ' ` and \", or a space or a line end (U+0020, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F, U+205F, U+3000 or U+FEFF): the code of the character.",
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
     "note": "A line feed becomes a backslash and the letter n."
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
        "text": "2.95",
        "least": "2.82",
        "most": "3.08",
        "used": "2.95",
        "ns": 2946.0,
        "each": [
         2842.0,
         2824.0,
         2940.0,
         2817.0,
         2952.0,
         3084.0,
         3005.0,
         2984.0
        ],
        "change": ""
       },
       "prose-3000": {
        "text": "270",
        "least": "242",
        "most": "278",
        "used": "270",
        "ns": 270100.0,
        "each": [
         254500.0,
         272300.0,
         267800.0,
         276900.0,
         273500.0,
         277700.0,
         258600.0,
         241600.0
        ],
        "change": ""
       },
       "prose-300000": {
        "text": "26.1",
        "least": "24.9",
        "most": "28.1",
        "used": "26.1",
        "ns": 26100000.0,
        "each": [
         27010000.0,
         25990000.0,
         28100000.0,
         26210000.0,
         25770000.0,
         26690000.0,
         24930000.0,
         24890000.0
        ],
        "change": ""
       },
       "letters-3000": {
        "text": "201",
        "least": "193",
        "most": "213",
        "used": "201",
        "ns": 201200.0,
        "each": [
         210000.0,
         203900.0,
         192900.0,
         207400.0,
         198400.0,
         212900.0,
         195100.0,
         198300.0
        ],
        "change": ""
       },
       "signs-3000": {
        "text": "0.303",
        "least": "0.290",
        "most": "0.327",
        "used": "0.303",
        "ns": 303000.0,
        "each": [
         300600.0,
         290300.0,
         303400.0,
         309000.0,
         302300.0,
         302600.0,
         327000.0,
         304800.0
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
        "text": "2.09",
        "least": "1.87",
        "most": "2.11",
        "used": "2.09",
        "ns": 2093.0,
        "each": [
         2091.0,
         2109.0,
         2095.0,
         2097.0,
         2040.0,
         2104.0,
         1969.0,
         1875.0
        ],
        "change": "about 1.4 times as fast as the step before"
       },
       "prose-3000": {
        "text": "172",
        "least": "158",
        "most": "182",
        "used": "172",
        "ns": 172100.0,
        "each": [
         174500.0,
         171500.0,
         182200.0,
         180900.0,
         169400.0,
         172700.0,
         157800.0,
         161700.0
        ],
        "change": "about 1.6 times as fast as the step before"
       },
       "prose-300000": {
        "text": "17.2",
        "least": "16.3",
        "most": "18.5",
        "used": "17.2",
        "ns": 17200000.0,
        "each": [
         17760000.0,
         16890000.0,
         18290000.0,
         18480000.0,
         16480000.0,
         17510000.0,
         16510000.0,
         16340000.0
        ],
        "change": "about 1.5 times as fast as the step before"
       },
       "letters-3000": {
        "text": "55.0",
        "least": "54.2",
        "most": "59.1",
        "used": "55.0",
        "ns": 55010.0,
        "each": [
         54170.0,
         54380.0,
         55710.0,
         54810.0,
         55040.0,
         58910.0,
         54980.0,
         59090.0
        ],
        "change": "about 3.7 times as fast as the step before"
       },
       "signs-3000": {
        "text": "0.299",
        "least": "0.280",
        "most": "0.313",
        "used": "0.299",
        "ns": 299400.0,
        "each": [
         280000.0,
         302400.0,
         312500.0,
         293300.0,
         296400.0,
         313400.0,
         303500.0,
         295400.0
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
        "text": "1.03",
        "least": "1.00",
        "most": "1.13",
        "used": "1.03",
        "ns": 1034.0,
        "each": [
         999.6,
         1001.0,
         1022.0,
         1125.0,
         1045.0,
         1054.0,
         1044.0,
         1024.0
        ],
        "change": "about 2.0 times as fast as the step before"
       },
       "prose-3000": {
        "text": "88.4",
        "least": "84.4",
        "most": "91.6",
        "used": "88.4",
        "ns": 88420.0,
        "each": [
         91610.0,
         87900.0,
         88830.0,
         88010.0,
         89070.0,
         90400.0,
         86470.0,
         84400.0
        ],
        "change": "about 1.9 times as fast as the step before"
       },
       "prose-300000": {
        "text": "9.13",
        "least": "8.67",
        "most": "9.73",
        "used": "9.13",
        "ns": 9135000.0,
        "each": [
         9119000.0,
         9210000.0,
         9733000.0,
         9150000.0,
         8998000.0,
         9341000.0,
         8668000.0,
         8853000.0
        ],
        "change": "about 1.9 times as fast as the step before"
       },
       "letters-3000": {
        "text": "42.6",
        "least": "38.1",
        "most": "45.6",
        "used": "42.6",
        "ns": 42600.0,
        "each": [
         43160.0,
         42040.0,
         44210.0,
         45140.0,
         39410.0,
         38150.0,
         39010.0,
         45600.0
        ],
        "change": "",
        "apart": "this",
        "unsteady": true
       },
       "signs-3000": {
        "text": "0.198",
        "least": "0.183",
        "most": "0.205",
        "used": "0.198",
        "ns": 197600.0,
        "each": [
         182500.0,
         199000.0,
         198400.0,
         194400.0,
         196800.0,
         204400.0,
         205300.0,
         193300.0
        ],
        "change": "about 1.5 times as fast as the step before"
       }
      },
      "memory": {
       "prose-300000": {
        "text": "19.3",
        "kib": 19724,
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
        "text": "0.838",
        "least": "0.768",
        "most": "0.897",
        "used": "0.838",
        "ns": 838.0,
        "each": [
         897.1,
         812.4,
         803.1,
         767.6,
         876.9,
         867.5,
         834.2,
         841.7
        ],
        "change": "about 1.2 times as fast as the step before",
        "near": true,
        "best": true
       },
       "prose-3000": {
        "text": "75.3",
        "least": "71.5",
        "most": "80.1",
        "used": "75.3",
        "ns": 75320.0,
        "each": [
         71460.0,
         80060.0,
         76330.0,
         74740.0,
         72700.0,
         75900.0,
         74100.0,
         75940.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "prose-300000": {
        "text": "7.81",
        "least": "7.18",
        "most": "8.10",
        "used": "7.81",
        "ns": 7811000.0,
        "each": [
         7810000.0,
         7416000.0,
         7996000.0,
         8019000.0,
         7811000.0,
         7736000.0,
         8101000.0,
         7179000.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "letters-3000": {
        "text": "33.5",
        "least": "31.9",
        "most": "35.5",
        "used": "33.5",
        "ns": 33460.0,
        "each": [
         34850.0,
         31900.0,
         32760.0,
         35500.0,
         33290.0,
         34680.0,
         33640.0,
         33100.0
        ],
        "change": "",
        "apart": "before"
       },
       "signs-3000": {
        "text": "0.156",
        "least": "0.151",
        "most": "0.163",
        "used": "0.156",
        "ns": 156200.0,
        "each": [
         162500.0,
         154100.0,
         158800.0,
         152800.0,
         159200.0,
         152300.0,
         158200.0,
         151100.0
        ],
        "change": "about 1.3 times as fast as the step before",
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
  },
  {
   "id": "regexp.escape",
   "version": "2.0.0",
   "current": "2.0.0",
   "older": [
    "1.0.0"
   ],
   "title": "Escape a JavaScript string for a regular expression",
   "short": "An escape sequence replaces each character that can be special in a regular expression.",
   "standard": "ECMA-262, 17th edition, section 22.2.5.1",
   "link": "https://262.ecma-international.org/17.0/#sec-regexp.escape",
   "type": "List UInt16 → List UInt16",
   "module": "Fvdep.Regexp.Escape.V2_0_0",
   "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
   "bytesForm": "Fvdep.Abi.V1_1_0.utf16le",
   "notice": null,
   "statement": {
    "blocks": [
     {
      "name": "Correct",
      "lead": "When is a program correct?",
      "doc": "A correct program gives the empty string for the empty string. For any other string, it writes the characters in their order. It writes an ASCII letter or an ASCII digit at the start as its `code`. It writes every other character as `written` says.",
      "head": "def Correct (escape : List UInt16 → List UInt16) : Prop :=",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 88,
      "rows": [
       {
        "says": "The result for the empty string is the empty string.",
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
            "lean": "/-- The empty string gives `x`. Every other string is escaped. -/\ndef emptyWrong : List UInt16 → List UInt16\n  | [] => ascii ['x']\n  | string => escape string"
           }
          ],
          "proof": "Statements.Regexp.Units.empty",
          "file": "steps/Statements/Regexp/Units.lean"
         }
        ]
       },
       {
        "says": "For any other string, when the first code unit is an ASCII letter or an ASCII digit, write it as its code. Then write all the other characters in the same order, by the rules below.",
        "lean": "∀ first rest, escape (first :: rest) = if isAsciiLetterOrDigit first then code first ++ (characters rest).flatMap written",
        "needs": []
       },
       {
        "says": "Otherwise, write all the characters in the same order, by the rules below.",
        "lean": "else (characters (first :: rest)).flatMap written",
        "needs": [
         {
          "part": "escape (first :: rest) = if isAsciiLetterOrDigit first then code first ++ (characters rest).flatMap written else (characters (first :: rest)).flatMap written",
          "if": "If `=` required only the same length",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "escape",
            "kind": "name",
            "text": "allX",
            "lean": "/-- The right number of code units, each one `x`. -/\ndef allX (string : List UInt16) : List UInt16 := (escape string).map fun _ => 0x78"
           }
          ],
          "proof": "Statements.Regexp.Units.characters",
          "file": "steps/Statements/Regexp/Units.lean"
         }
        ]
       }
      ],
      "uses": [
       "isAsciiLetterOrDigit",
       "code",
       "characters",
       "written"
      ]
     },
     {
      "name": "code",
      "lead": "What is the code of a code unit?",
      "doc": "§22.2.5.1, §22.2.5.1.1, §25.5.4.4: the code of a code unit. It is `\\x` for a value below 256, else `\\u`, then the value in lowercase hexadecimal digits. The standard adds zeros before them, up to two digits after `\\x` and four after `\\u`. No zeros are needed here: each code unit that this contract writes as its code has two digits after `\\x` or four after `\\u`.",
      "head": "def code (unit : UInt16) : List UInt16 :=",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 67,
      "rows": [
       {
        "says": "A backslash and an x when the value is below 256, or a backslash and a u when it is 256 or more.",
        "lean": "ascii ((if unit < 256 then \"\\\\x\" else \"\\\\u\").toList ++",
        "needs": []
       },
       {
        "says": "Then the value in lowercase hexadecimal digits. The code units that this contract writes as codes have two digits after x and four after u.",
        "lean": "Nat.toDigits 16 unit.toNat)",
        "needs": []
       }
      ],
      "uses": [
       "ascii"
      ]
     },
     {
      "name": "characters",
      "lead": "What are the characters of a string?",
      "doc": "§11.1.4, §11.1.5, StringToCodePoints: the characters of a string, each one as its code units. A leading surrogate and a trailing surrogate right after it are one character. Every other code unit is a character by itself.",
      "head": "def characters : List UInt16 → List (List UInt16)",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 57,
      "rows": [
       {
        "says": "When the first code unit is a leading surrogate and the second one is a trailing surrogate, the two are one character. The characters of the rest come next.",
        "lean": "| first :: second :: rest => if isLeading first && isTrailing second then [first, second] :: characters rest",
        "needs": []
       },
       {
        "says": "Otherwise, the first code unit is a character by itself. The characters of all the code units after it come next.",
        "lean": "else [first] :: characters (second :: rest)",
        "needs": []
       },
       {
        "says": "A single code unit is a character by itself.",
        "lean": "| [last] => [[last]]",
        "needs": []
       },
       {
        "says": "The empty string has no characters.",
        "lean": "| [] => []",
        "needs": []
       }
      ],
      "uses": [
       "isLeading",
       "isTrailing"
      ]
     },
     {
      "name": "written",
      "lead": "How is a character written? The first rule that fits decides.",
      "doc": "§22.2.5.1.1, EncodeForRegExpEscape: how a character is written. The first rule that fits decides. No rule fits a character of two code units, so it stays as it is: every sign is an ASCII character, and no white space of Unicode 18.0 is above U+FFFF.",
      "head": "def written : List UInt16 → List UInt16",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 74,
      "rows": [
       {
        "says": "One of the signs ^ $ \\ . * + ? ( ) [ ] { } | and /: a backslash, then the sign.",
        "lean": "| [unit] => if syntaxSigns.contains unit then ascii ['\\\\'] ++ [unit]",
        "needs": []
       },
       {
        "says": "A tab, a line feed, a vertical tab, a form feed or a carriage return: a backslash, then its letter (t, n, v, f or r).",
        "lean": "else match controls.lookup unit with | some letter => ascii ['\\\\', letter]",
        "needs": []
       },
       {
        "says": "One of the signs , - = < > # & ! % : ; @ ~ ' ` and \", a space or a line end (U+0020, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F, U+205F, U+3000 or U+FEFF), or a surrogate without its partner: the code of the code unit.",
        "lean": "| none => if otherSigns.contains unit || spaces.contains unit || isSurrogate unit then code unit",
        "needs": []
       },
       {
        "says": "Every other character of one code unit stays as it is.",
        "lean": "else [unit]",
        "needs": []
       },
       {
        "says": "A character of two code units stays as it is.",
        "lean": "| pair => pair",
        "needs": []
       }
      ],
      "uses": [
       "syntaxSigns",
       "ascii",
       "controls",
       "otherSigns",
       "spaces",
       "isSurrogate",
       "code"
      ]
     }
    ],
    "bytes": [
     {
      "name": "CorrectBytes",
      "lead": "When is a program over byte arrays correct?",
      "doc": "The same statement for a program over byte arrays: for the bytes of a string it gives the bytes of the string that a correct program gives. It refuses an odd number of bytes.",
      "head": "def CorrectBytes (escape : ByteArray → Option ByteArray) : Prop :=",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 98,
      "rows": [
       {
        "says": "There is a correct program over strings, and the next sentence compares the two programs.",
        "lean": "(∃ program, Correct program ∧",
        "needs": [
         {
          "part": "∃ program, Correct program",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "escape",
            "kind": "name",
            "text": "unchanged",
            "lean": "/-- Each string stays as it is. An odd number of bytes is refused. -/\ndef unchanged : ByteArray → Option ByteArray := utf16le id"
           }
          ],
          "proof": "Statements.Regexp.Units.bytes_program",
          "file": "steps/Statements/Regexp/Units.lean"
         }
        ]
       },
       {
        "says": "For the bytes of each string, the program over byte arrays gives the bytes of the string that the correct program gives. The bytes of a string are two for each code unit, the low byte first.",
        "lean": "∀ string, escape (Fvdep.Abi.V1_1_0.bytesOf string) = some (Fvdep.Abi.V1_1_0.bytesOf (program string))) ∧",
        "needs": [
         {
          "part": "escape (Fvdep.Abi.V1_1_0.bytesOf string) = some (Fvdep.Abi.V1_1_0.bytesOf (program string))",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "escape",
            "kind": "name",
            "text": "allRefused",
            "lean": "/-- Every input is refused. -/\ndef allRefused (_ : ByteArray) : Option ByteArray := none"
           }
          ],
          "proof": "Statements.Regexp.Units.bytes_result",
          "file": "steps/Statements/Regexp/Units.lean"
         }
        ]
       },
       {
        "says": "It refuses each input with an odd number of bytes.",
        "lean": "∀ input, input.size % 2 = 1 → escape input = none",
        "needs": [
         {
          "part": "input.size % 2 = 1 → escape input = none",
          "if": "Without this part",
          "then": "this program would count as correct",
          "at": [
           {
            "name": "escape",
            "kind": "name",
            "text": "oddTaken",
            "lean": "/-- An odd number of bytes is not refused. It gives the empty string. -/\ndef oddTaken (input : ByteArray) : Option ByteArray :=\n  some ((utf16le escape input).getD ByteArray.empty)"
           }
          ],
          "proof": "Statements.Regexp.Units.bytes_refused",
          "file": "steps/Statements/Regexp/Units.lean"
         }
        ]
       }
      ],
      "uses": [
       "Correct",
       "bytesOf"
      ]
     }
    ],
    "words": [
     {
      "name": "bytesOf",
      "doc": "The bytes of a string: two for each code unit, the low byte first.",
      "lean": "def bytesOf (string : List UInt16) : ByteArray :=\n  ⟨(string.flatMap fun (unit : UInt16) => [(unit % 256).toUInt8, (unit / 256).toUInt8]).toArray⟩",
      "file": "Fvdep/Abi/V1_1_0.lean",
      "line": 12
     },
     {
      "name": "ascii",
      "doc": "ASCII characters as code units.",
      "lean": "def ascii (text : List Char) : List UInt16 := text.map fun c => c.toNat.toUInt16",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 25
     },
     {
      "name": "syntaxSigns",
      "doc": "§22.2.1, SyntaxCharacter, and the slash.",
      "lean": "def syntaxSigns : List UInt16 := ascii \"^$\\\\.*+?()[]{}|/\".toList",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 28
     },
     {
      "name": "controls",
      "doc": "§22.2.1.7, \"ControlEscape Code Point Values\": the control characters that have a letter.",
      "lean": "def controls : List (UInt16 × Char) :=\n  [(0x09, 't'), (0x0A, 'n'), (0x0B, 'v'), (0x0C, 'f'), (0x0D, 'r')]",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 31
     },
     {
      "name": "otherSigns",
      "doc": "§22.2.5.1.1, otherPunctuators: the other punctuation of ASCII, all but `_`.",
      "lean": "def otherSigns : List UInt16 := ascii \",-=<>#&!%:;@~'`\\\"\".toList",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 35
     },
     {
      "name": "spaces",
      "doc": "§12.2, §12.3: the white space and the line ends that have no letter in `controls`. They are U+FEFF, U+2028, U+2029 and the category Space_Separator of Unicode 18.0.",
      "lean": "def spaces : List UInt16 :=\n  [0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,\n    0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF]",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 38
     },
     {
      "name": "isLeading",
      "doc": "§6.1.4: a leading surrogate. A character above U+FFFF starts with one.",
      "lean": "def isLeading (unit : UInt16) : Bool := 0xD800 ≤ unit && unit ≤ 0xDBFF",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 44
     },
     {
      "name": "isTrailing",
      "doc": "§6.1.4: a trailing surrogate. A character above U+FFFF ends with one.",
      "lean": "def isTrailing (unit : UInt16) : Bool := 0xDC00 ≤ unit && unit ≤ 0xDFFF",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 47
     },
     {
      "name": "isSurrogate",
      "doc": "A leading surrogate or a trailing surrogate.",
      "lean": "def isSurrogate (unit : UInt16) : Bool := isLeading unit || isTrailing unit",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 50
     },
     {
      "name": "isAsciiLetterOrDigit",
      "doc": "§12.7, §12.9.3: an ASCII letter or an ASCII digit.",
      "lean": "def isAsciiLetterOrDigit (unit : UInt16) : Bool :=\n  (0x30 ≤ unit && unit ≤ 0x39) || (0x41 ≤ unit && unit ≤ 0x5A) || (0x61 ≤ unit && unit ≤ 0x7A)",
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "line": 53
     }
    ]
   },
   "about": [
    "`regexp.escape@2.0.0`: ECMA-262 §22.2.5.1, `RegExp.escape` (17th edition, June 2026), for every JavaScript string. The result is a copy of the string in which equivalent escape sequences replace the characters that can be special in a regular expression. `Correct` is the statement, and `CorrectBytes` is the same statement for a program over byte arrays. The definitions above them, and `bytesOf` of `Fvdep.Abi.V1_1_0`, are the words that they use.",
    "A JavaScript string is a list of 16-bit code units (§6.1.4). A character (the standard says code point) above U+FFFF is two code units, a leading surrogate and a trailing surrogate after it. A surrogate without its partner is a character by itself, and the standard writes it as its code.",
    "The standard gives this operation as a procedure, so the program below is the statement read as a program. This contract differs from the standard in these points. The standard takes white space from the latest Unicode Standard (§2): this contract takes it from Unicode 18.0. The standard says nothing about bytes: here, a byte array holds a string as two bytes for each code unit, the low byte first. The standard's error for a value that is not a string and its limit for the length of a string are not part of this contract.",
    "Version 1.1.0 is the same operation for texts. A text has no surrogate without its partner. For every text, both versions give the same result.",
    "The byte form of a program over strings of 16-bit code units. It adds to the shapes of `Fvdep.Abi.V1_0_0` (`docs/library.md`). An implementation of shape `abi` proves `@impl = Fvdep.Abi.V1_1_0.utf16le @spec`.",
    "A byte array holds a string as two bytes for each code unit, the low byte first (little-endian): the code unit 0xD83D is the bytes 3D D8. Every string has its bytes, and every even number of bytes holds one string. A surrogate without its partner stays as it is. There is no byte order mark and no end mark: 0xFEFF and 0 are code units like all others."
   ],
   "only": [
    {
     "name": "oneResult",
     "says": "A program is correct exactly when it gives the same result as `escape` for every input.",
     "lean": "∀ f, Correct f ↔ f = escape",
     "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
     "line": 116,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Regexp/Escape/V2_0_0.lean",
      "line": 14
     }
    },
    {
     "name": "oneResultBytes",
     "says": "A program over byte arrays is correct exactly when it gives the same result as `Fvdep.Abi.V1_1_0.utf16le escape` for every input. For the bytes of a string, it gives the bytes of the result of `escape`. It refuses an odd number of bytes.",
     "lean": "∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_1_0.utf16le escape",
     "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
     "line": 119,
     "proven": true,
     "proof": {
      "file": "FvdepProofs/Regexp/Escape/V2_0_0.lean",
      "line": 76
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
     "note": "The empty string stays empty."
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
     "note": "A line feed becomes a backslash and the letter n."
    },
    {
     "given": [
      {
       "kind": "text",
       "text": "😀"
      }
     ],
     "answer": {
      "kind": "text",
      "text": "😀"
     },
     "note": "A character of two code units is not special, and it stays as it is."
    },
    {
     "given": [
      {
       "kind": "units",
       "parts": [
        {
         "text": "+"
        },
        {
         "unit": "D83D"
        }
       ]
      }
     ],
     "answer": {
      "kind": "text",
      "text": "\\+\\ud83d"
     },
     "note": "After the plus sign comes the first half of such a character, without its second half. It becomes its code."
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
    "inputs": "Mixed text: one sentence, repeated, with a price, a web address, brackets, a line end and an emoji. Letters: a to z, repeated. Signs: six characters, repeated; each of them needs an escape. Japanese: two short sentences, repeated; none of their characters needs an escape.",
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
      "name": "japanese-3000",
      "group": "Japanese",
      "label": "3,000 characters",
      "unit": "µs"
     },
     {
      "name": "signs-3000",
      "group": "Signs",
      "label": "3,000 characters",
      "unit": "µs"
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
     "idea": "Split the string into its characters. Write each character by the first rule that fits.",
     "why": "This is the statement as a program. It is made to be read, not to be fast.",
     "learn": "Rules in a fixed order",
     "program": {
      "file": "Fvdep/Regexp/Escape/V2_0_0.lean",
      "text": "import Fvdep.Abi.V1_1_0\n\n/-! `regexp.escape@2.0.0`: ECMA-262 §22.2.5.1, `RegExp.escape` (17th edition, June 2026), for every\nJavaScript string. The result is a copy of the string in which equivalent escape sequences replace\nthe characters that can be special in a regular expression. `Correct` is the statement, and\n`CorrectBytes` is the same statement for a program over byte arrays. The definitions above them, and\n`bytesOf` of `Fvdep.Abi.V1_1_0`, are the words that they use.\n\nA JavaScript string is a list of 16-bit code units (§6.1.4). A character (the standard says code\npoint) above U+FFFF is two code units, a leading surrogate and a trailing surrogate after it. A\nsurrogate without its partner is a character by itself, and the standard writes it as its code.\n\nThe standard gives this operation as a procedure, so the program below is the statement read as a\nprogram. This contract differs from the standard in these points. The standard takes white space\nfrom the latest Unicode Standard (§2): this contract takes it from Unicode 18.0. The standard says\nnothing about bytes: here, a byte array holds a string as two bytes for each code unit, the low byte\nfirst. The standard's error for a value that is not a string and its limit for the length of a\nstring are not part of this contract.\n\nVersion 1.1.0 is the same operation for texts. A text has no surrogate without its partner. For\nevery text, both versions give the same result. -/\n\nnamespace Fvdep.Regexp.Escape.V2_0_0\n\n/-- ASCII characters as code units. -/\ndef ascii (text : List Char) : List UInt16 := text.map fun c => c.toNat.toUInt16\n\n/-- §22.2.1, SyntaxCharacter, and the slash. -/\ndef syntaxSigns : List UInt16 := ascii \"^$\\\\.*+?()[]{}|/\".toList\n\n/-- §22.2.1.7, \"ControlEscape Code Point Values\": the control characters that have a letter. -/\ndef controls : List (UInt16 × Char) :=\n  [(0x09, 't'), (0x0A, 'n'), (0x0B, 'v'), (0x0C, 'f'), (0x0D, 'r')]\n\n/-- §22.2.5.1.1, otherPunctuators: the other punctuation of ASCII, all but `_`. -/\ndef otherSigns : List UInt16 := ascii \",-=<>#&!%:;@~'`\\\"\".toList\n\n/-- §12.2, §12.3: the white space and the line ends that have no letter in `controls`. They are\nU+FEFF, U+2028, U+2029 and the category Space_Separator of Unicode 18.0. -/\ndef spaces : List UInt16 :=\n  [0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,\n    0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF]\n\n/-- §6.1.4: a leading surrogate. A character above U+FFFF starts with one. -/\ndef isLeading (unit : UInt16) : Bool := 0xD800 ≤ unit && unit ≤ 0xDBFF\n\n/-- §6.1.4: a trailing surrogate. A character above U+FFFF ends with one. -/\ndef isTrailing (unit : UInt16) : Bool := 0xDC00 ≤ unit && unit ≤ 0xDFFF\n\n/-- A leading surrogate or a trailing surrogate. -/\ndef isSurrogate (unit : UInt16) : Bool := isLeading unit || isTrailing unit\n\n/-- §12.7, §12.9.3: an ASCII letter or an ASCII digit. -/\ndef isAsciiLetterOrDigit (unit : UInt16) : Bool :=\n  (0x30 ≤ unit && unit ≤ 0x39) || (0x41 ≤ unit && unit ≤ 0x5A) || (0x61 ≤ unit && unit ≤ 0x7A)\n\n/-- §11.1.4, §11.1.5, StringToCodePoints: the characters of a string, each one as its code units. A\nleading surrogate and a trailing surrogate right after it are one character. Every other code unit\nis a character by itself. -/\ndef characters : List UInt16 → List (List UInt16)\n  | first :: second :: rest =>\n    if isLeading first && isTrailing second then [first, second] :: characters rest\n    else [first] :: characters (second :: rest)\n  | [last] => [[last]]\n  | [] => []\n\n/-- §22.2.5.1, §22.2.5.1.1, §25.5.4.4: the code of a code unit. It is `\\x` for a value below 256,\nelse `\\u`, then the value in lowercase hexadecimal digits. The standard adds zeros before them, up\nto two digits after `\\x` and four after `\\u`. No zeros are needed here: each code unit that this\ncontract writes as its code has two digits after `\\x` or four after `\\u`. -/\ndef code (unit : UInt16) : List UInt16 :=\n  ascii ((if unit < 256 then \"\\\\x\" else \"\\\\u\").toList ++ Nat.toDigits 16 unit.toNat)\n\n/-- §22.2.5.1.1, EncodeForRegExpEscape: how a character is written. The first rule that fits\ndecides. No rule fits a character of two code units, so it stays as it is: every sign is an ASCII\ncharacter, and no white space of Unicode 18.0 is above U+FFFF. -/\ndef written : List UInt16 → List UInt16\n  | [unit] =>\n    if syntaxSigns.contains unit then ascii ['\\\\'] ++ [unit]\n    else\n      match controls.lookup unit with\n      | some letter => ascii ['\\\\', letter]\n      | none =>\n        if otherSigns.contains unit || spaces.contains unit || isSurrogate unit then code unit\n        else [unit]\n  | pair => pair\n\n/-- A correct program gives the empty string for the empty string. For any other string, it writes\nthe characters in their order. It writes an ASCII letter or an ASCII digit at the start as its\n`code`. It writes every other character as `written` says. -/\ndef Correct (escape : List UInt16 → List UInt16) : Prop :=\n  escape [] = [] ∧\n    ∀ first rest,\n      escape (first :: rest) =\n        if isAsciiLetterOrDigit first then code first ++ (characters rest).flatMap written\n        else (characters (first :: rest)).flatMap written\n\n/-- The same statement for a program over byte arrays: for the bytes of a string it gives the bytes\nof the string that a correct program gives. It refuses an odd number of bytes. -/\ndef CorrectBytes (escape : ByteArray → Option ByteArray) : Prop :=\n  (∃ program,\n      Correct program ∧\n        ∀ string,\n          escape (Fvdep.Abi.V1_1_0.bytesOf string) =\n            some (Fvdep.Abi.V1_1_0.bytesOf (program string))) ∧\n    ∀ input, input.size % 2 = 1 → escape input = none\n\n/-! ## The simplest program -/\n\ndef escape : List UInt16 → List UInt16\n  | [] => []\n  | first :: rest =>\n    if isAsciiLetterOrDigit first then code first ++ (characters rest).flatMap written\n    else (characters (first :: rest)).flatMap written\n\n/-- A program is correct exactly when it gives the same result as `escape` for every input. -/\ndef oneResult : Prop := ∀ f, Correct f ↔ f = escape\n\n/-- A program over byte arrays is correct exactly when it gives the same result as\n`Fvdep.Abi.V1_1_0.utf16le escape` for every input. For the bytes of a string, it gives the bytes of\nthe result of `escape`. It refuses an odd number of bytes. -/\ndef oneResultBytes : Prop := ∀ f, CorrectBytes f ↔ f = Fvdep.Abi.V1_1_0.utf16le escape\n\nend Fvdep.Regexp.Escape.V2_0_0\n",
      "code": "def escape : List UInt16 → List UInt16\n  | [] => []\n  | first :: rest =>\n    if isAsciiLetterOrDigit first then code first ++ (characters rest).flatMap written\n    else (characters (first :: rest)).flatMap written",
      "lines": 5
     },
     "proof": null,
     "proven": {
      "request": {
       "impl": "Simplest.Regexp.Escape.escape",
       "module": "regexp.escape",
       "proof": "Simplest.Regexp.EscapeProof.escape",
       "shape": "fn",
       "version": "2.0.0"
      },
      "digests": {
       "impl_sources": "7d38b1ba90d93e7343d5dda1ec577c41c2a8569afa00af2c3cd2de04c414718e",
       "phase1_export": "634f3227492dcdb9f05849f6e94dc5212c0ce5122363ef793ffbf512d049ae98",
       "proof_sources": "aabcc3e38e2760a3db4454452651ddc9d3f8562ccfbfc483f6f4fe0519021828",
       "solution_export": "9ef17fc5cdb007d9255cd348515465e01389651a5971b4d8369d412f140b0ce1",
       "spec_closure": "0ca53991220f472ec173b80658e0cba5d49794f713e0c16f596fb171b3cc61fb"
      },
      "profile": "fvdep/verification/6",
      "equation": "Simplest.Regexp.Escape.escape = Fvdep.Regexp.Escape.V2_0_0.escape",
      "by": "oneResult"
     },
     "use": null,
     "measured": {
      "times": {
       "prose-32": {
        "text": "6.58",
        "least": "6.15",
        "most": "6.88",
        "used": "6.58",
        "ns": 6577.0,
        "each": [
         6513.0,
         6641.0,
         6788.0,
         6219.0,
         6233.0,
         6875.0,
         6811.0,
         6146.0
        ],
        "change": ""
       },
       "prose-3000": {
        "text": "580",
        "least": "562",
        "most": "602",
        "used": "580",
        "ns": 580200.0,
        "each": [
         590300.0,
         562000.0,
         577600.0,
         577600.0,
         582800.0,
         564400.0,
         598100.0,
         602400.0
        ],
        "change": ""
       },
       "prose-300000": {
        "text": "59.3",
        "least": "56.8",
        "most": "63.7",
        "used": "59.3",
        "ns": 59310000.0,
        "each": [
         60520000.0,
         59990000.0,
         63690000.0,
         56750000.0,
         57880000.0,
         58630000.0,
         57860000.0,
         61830000.0
        ],
        "change": ""
       },
       "letters-3000": {
        "text": "415",
        "least": "391",
        "most": "442",
        "used": "415",
        "ns": 414800.0,
        "each": [
         391100.0,
         430800.0,
         420900.0,
         409900.0,
         419700.0,
         442400.0,
         391600.0,
         409300.0
        ],
        "change": ""
       },
       "japanese-3000": {
        "text": "426",
        "least": "398",
        "most": "446",
        "used": "426",
        "ns": 426300.0,
        "each": [
         428100.0,
         445600.0,
         425400.0,
         399900.0,
         402700.0,
         427200.0,
         397800.0,
         428000.0
        ],
        "change": ""
       },
       "signs-3000": {
        "text": "778",
        "least": "739",
        "most": "827",
        "used": "778",
        "ns": 778000.0,
        "each": [
         774900.0,
         781100.0,
         781800.0,
         742700.0,
         757800.0,
         827200.0,
         738800.0,
         819300.0
        ],
        "change": ""
       }
      },
      "memory": {
       "prose-300000": {
        "text": "63.8",
        "kib": 65380
       }
      }
     }
    },
    {
     "slug": "arrays",
     "shape": "abi",
     "title": "Byte arrays instead of lists",
     "idea": "Read the code units from one byte array, and add the bytes of each written character to the end of another one. The rules are still the ones of the contract.",
     "why": "The program no longer makes lists of the whole string, of its characters and of the result. In Lean, a list stores each item in a memory cell of its own. A byte array keeps all its bytes side by side.",
     "learn": "A place that moves through the input, and a proof that it reaches the end",
     "program": {
      "file": "steps/Steps/Regexp/Escape/V2_0_0/Arrays.lean",
      "text": "import Fvdep.Regexp.Escape.V2_0_0\n\nnamespace Steps.Regexp.Escape.V2_0_0.Arrays\n\nopen Fvdep.Regexp.Escape.V2_0_0\n\n/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- Write the characters from place `i` on, and add them to `out`. -/\ndef escapeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if isLeading unit && trailingAt input (i + 2) then\n      escapeFrom input (i + 4) (out ++ input.extract i (i + 4))\n    else escapeFrom input (i + 2) ((written [unit]).foldl push out)\n  else out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.empty\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if isAsciiLetterOrDigit first then some (escapeFrom input 2 ((code first).foldl push out))\n      else some (escapeFrom input 0 out)\n    else some out\n\nend Steps.Regexp.Escape.V2_0_0.Arrays\n",
      "code": "/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- Write the characters from place `i` on, and add them to `out`. -/\ndef escapeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if isLeading unit && trailingAt input (i + 2) then\n      escapeFrom input (i + 4) (out ++ input.extract i (i + 4))\n    else escapeFrom input (i + 2) ((written [unit]).foldl push out)\n  else out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.empty\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if isAsciiLetterOrDigit first then some (escapeFrom input 2 ((code first).foldl push out))\n      else some (escapeFrom input 0 out)\n    else some out",
      "lines": 24
     },
     "proof": {
      "file": "steps/StepsProof/Regexp/Escape/V2_0_0/Arrays.lean",
      "text": "import Steps.Regexp.Escape.V2_0_0.Arrays\nimport StepsProof.Regexp.Units\n\nnamespace StepsProof.Regexp.Escape.V2_0_0.Arrays\n\nopen Steps.Regexp.Escape.V2_0_0.Arrays (escapeFrom)\n\ntheorem pushes (units : List UInt16) (out : ByteArray) :\n    (units.foldl Steps.Regexp.Escape.V2_0_0.Arrays.push out).data.toList =\n      out.data.toList ++ bytes units := pushes_eq units out\n\n/-- The loop writes the characters from place `i` on after `out`. -/\ntheorem escapeFrom_eq (input : ByteArray) (i : Nat) (out : ByteArray) :\n    (escapeFrom input i out).data.toList = out.data.toList ++ rest input i := by\n  fun_induction escapeFrom input i out with\n  | case1 i out h unit pair ih =>\n    rw [ih, append_eq, extract_eq, next_pair h pair, List.append_assoc]\n  | case2 i out h unit one\n    ih =>\n    rw [ih, pushes, next_one h (Bool.eq_false_iff.mpr one), List.append_assoc]\n    rfl\n  | case3 i out h => rw [rest_end h, List.append_nil]\n\ntheorem escape :\n    Steps.Regexp.Escape.V2_0_0.Arrays.escape =\n      Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape := by\n  apply utf16le_of\n  · intro input odd\n    rw [Steps.Regexp.Escape.V2_0_0.Arrays.escape, ite_eq_left odd]\n  · intro input even\n    rw [Steps.Regexp.Escape.V2_0_0.Arrays.escape, ite_eq_right (by omega)]\n    dsimp only\n    split\n    · rename_i h\n      split\n      · rename_i letter\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq, start_letter h letter, pushes, empty_eq, List.nil_append]\n        rfl\n      · rename_i other\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq, start_other fun _ => Bool.eq_false_iff.mpr other, empty_eq,\n          List.nil_append]\n    · rename_i h\n      refine ⟨_, rfl, ?_⟩\n      rw [start_other fun h' => absurd h' h, rest_end h, empty_eq]\n\nend StepsProof.Regexp.Escape.V2_0_0.Arrays\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Regexp.Escape.V2_0_0.Arrays.escape",
       "module": "regexp.escape",
       "proof": "StepsProof.Regexp.Escape.V2_0_0.Arrays.escape",
       "shape": "abi",
       "version": "2.0.0"
      },
      "digests": {
       "impl_sources": "133e39b4a9a5b03d786fe3b03aa56a7bed7c152c77db7d69fc012168be4c5910",
       "phase1_export": "25494380960dfd6920a5fe641909214e468994049d775da388a9754069315449",
       "proof_sources": "9198303ac26506af7041df6acb09407ce4e84f606e94844f26298a66077a59d0",
       "solution_export": "b89174ba547b355b91db101e2dcfe4c3edf8ddf8db9256d155dff3e5d8baaf5f",
       "spec_closure": "0ca53991220f472ec173b80658e0cba5d49794f713e0c16f596fb171b3cc61fb"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Regexp.Escape.V2_0_0.Arrays.escape = Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Regexp/Escape/V2_0_0/Arrays.lean",
       "StepsProof/Regexp/Units.lean",
       "StepsProof/Regexp/Escape/V2_0_0/Arrays.lean"
      ],
      "text": "[modules.\"regexp.escape\"]\nversion = \"2.0.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Regexp.Escape.V2_0_0.Arrays\"]\nproof_modules = [\n  \"StepsProof.Regexp.Units\",\n  \"StepsProof.Regexp.Escape.V2_0_0.Arrays\",\n]\nimpl = \"Steps.Regexp.Escape.V2_0_0.Arrays.escape\"\nproof = \"StepsProof.Regexp.Escape.V2_0_0.Arrays.escape\"\n"
     },
     "measured": {
      "times": {
       "prose-32": {
        "text": "3.18",
        "least": "2.96",
        "most": "3.39",
        "used": "3.18",
        "ns": 3177.0,
        "each": [
         3182.0,
         3266.0,
         3184.0,
         2958.0,
         3171.0,
         3386.0,
         3121.0,
         3089.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "prose-3000": {
        "text": "260",
        "least": "235",
        "most": "278",
        "used": "260",
        "ns": 259800.0,
        "each": [
         262000.0,
         266100.0,
         257600.0,
         278300.0,
         248200.0,
         264000.0,
         257600.0,
         234500.0
        ],
        "change": "about 2.2 times as fast as the step before"
       },
       "prose-300000": {
        "text": "25.9",
        "least": "25.3",
        "most": "26.3",
        "used": "25.9",
        "ns": 25910000.0,
        "each": [
         25850000.0,
         25980000.0,
         25830000.0,
         25260000.0,
         25800000.0,
         26020000.0,
         26180000.0,
         26320000.0
        ],
        "change": "about 2.3 times as fast as the step before"
       },
       "letters-3000": {
        "text": "206",
        "least": "195",
        "most": "213",
        "used": "206",
        "ns": 206300.0,
        "each": [
         209600.0,
         202900.0,
         208200.0,
         213200.0,
         195200.0,
         212400.0,
         204500.0,
         197100.0
        ],
        "change": "about 2.0 times as fast as the step before"
       },
       "japanese-3000": {
        "text": "202",
        "least": "193",
        "most": "213",
        "used": "202",
        "ns": 201900.0,
        "each": [
         212900.0,
         193400.0,
         200200.0,
         205400.0,
         197300.0,
         209900.0,
         203600.0,
         196200.0
        ],
        "change": "about 2.1 times as fast as the step before"
       },
       "signs-3000": {
        "text": "318",
        "least": "308",
        "most": "333",
        "used": "318",
        "ns": 318300.0,
        "each": [
         318700.0,
         318700.0,
         315600.0,
         307600.0,
         310200.0,
         333100.0,
         317900.0,
         330800.0
        ],
        "change": "about 2.4 times as fast as the step before"
       }
      },
      "memory": {
       "prose-300000": {
        "text": "3.03",
        "kib": 3100,
        "less": true
       }
      }
     }
    },
    {
     "slug": "table",
     "shape": "abi",
     "title": "Tables for the ASCII characters",
     "idea": "Compute once what each of the 128 ASCII characters becomes, and what its code is. Then look it up. For every other character, a few comparisons show if it becomes its code.",
     "why": "The program no longer searches the lists of the rules for each character.",
     "learn": "Work that is done once and used many times",
     "program": {
      "file": "steps/Steps/Regexp/Escape/V2_0_0/Table.lean",
      "text": "import Fvdep.Regexp.Escape.V2_0_0\n\nnamespace Steps.Regexp.Escape.V2_0_0.Table\n\nopen Fvdep.Abi.V1_1_0 (bytesOf)\nopen Fvdep.Regexp.Escape.V2_0_0\n\n/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- What each ASCII character becomes, as bytes. The program makes this table once, by the\ncontract's rules. -/\ndef texts : Vector ByteArray 128 := .ofFn fun n => bytesOf (written [n.val.toUInt16])\n\n/-- The code of each ASCII character, as bytes. An ASCII letter or an ASCII digit at the start of\nthe string becomes this. The program makes this table once too. -/\ndef codes : Vector ByteArray 128 := .ofFn fun n => bytesOf (code n.val.toUInt16)\n\n/-- The white space and the line ends of `spaces` that are not ASCII characters. -/\ndef isWideSpace (unit : UInt16) : Bool :=\n  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||\n    unit == 0x2029 ||\n    unit == 0x202F ||\n    unit == 0x205F ||\n    unit == 0x3000 ||\n    unit == 0xFEFF\n\n/-- Write the characters from place `i` on, and add them to `out`. -/\ndef escapeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if ascii : unit.toNat < 128 then escapeFrom input (i + 2) (out ++ texts[unit.toNat])\n    else\n      if isLeading unit && trailingAt input (i + 2) then\n        escapeFrom input (i + 4) (out ++ input.extract i (i + 4))\n      else\n        if isWideSpace unit || isSurrogate unit then\n          escapeFrom input (i + 2) ((code unit).foldl push out)\n        else escapeFrom input (i + 2) (push out unit)\n  else out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.empty\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if ascii : isAsciiLetterOrDigit first ∧ first.toNat < 128 then\n        some (escapeFrom input 2 (out ++ codes[first.toNat]))\n      else some (escapeFrom input 0 out)\n    else some out\n\nend Steps.Regexp.Escape.V2_0_0.Table\n",
      "code": "/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- What each ASCII character becomes, as bytes. The program makes this table once, by the\ncontract's rules. -/\ndef texts : Vector ByteArray 128 := .ofFn fun n => bytesOf (written [n.val.toUInt16])\n\n/-- The code of each ASCII character, as bytes. An ASCII letter or an ASCII digit at the start of\nthe string becomes this. The program makes this table once too. -/\ndef codes : Vector ByteArray 128 := .ofFn fun n => bytesOf (code n.val.toUInt16)\n\n/-- The white space and the line ends of `spaces` that are not ASCII characters. -/\ndef isWideSpace (unit : UInt16) : Bool :=\n  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||\n    unit == 0x2029 ||\n    unit == 0x202F ||\n    unit == 0x205F ||\n    unit == 0x3000 ||\n    unit == 0xFEFF\n\n/-- Write the characters from place `i` on, and add them to `out`. -/\ndef escapeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if ascii : unit.toNat < 128 then escapeFrom input (i + 2) (out ++ texts[unit.toNat])\n    else\n      if isLeading unit && trailingAt input (i + 2) then\n        escapeFrom input (i + 4) (out ++ input.extract i (i + 4))\n      else\n        if isWideSpace unit || isSurrogate unit then\n          escapeFrom input (i + 2) ((code unit).foldl push out)\n        else escapeFrom input (i + 2) (push out unit)\n  else out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.empty\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if ascii : isAsciiLetterOrDigit first ∧ first.toNat < 128 then\n        some (escapeFrom input 2 (out ++ codes[first.toNat]))\n      else some (escapeFrom input 0 out)\n    else some out",
      "lines": 39
     },
     "proof": {
      "file": "steps/StepsProof/Regexp/Escape/V2_0_0/Table.lean",
      "text": "import Steps.Regexp.Escape.V2_0_0.Table\nimport StepsProof.Regexp.Units\n\nnamespace StepsProof.Regexp.Escape.V2_0_0.Table\n\nopen Fvdep.Abi.V1_1_0 (bytesOf)\nopen Fvdep.Regexp.Escape.V2_0_0 (code isLeading written)\nopen Steps.Regexp.Escape.V2_0_0.Table (codes escapeFrom texts)\n\ntheorem texts_eq {unit : UInt16} (small : unit.toNat < 128) :\n    texts[unit.toNat].data.toList = bytes (written [unit]) :=\n  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (written [unit])) small)\n\ntheorem codes_eq {unit : UInt16} (small : unit.toNat < 128) :\n    codes[unit.toNat].data.toList = bytes (code unit) :=\n  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (code unit)) small)\n\ntheorem pushes (units : List UInt16) (out : ByteArray) :\n    (units.foldl Steps.Regexp.Escape.V2_0_0.Table.push out).data.toList =\n      out.data.toList ++ bytes units := pushes_eq units out\n\n/-- The loop writes the characters from place `i` on after `out`. -/\ntheorem escapeFrom_eq (input : ByteArray) (i : Nat) (out : ByteArray) :\n    (escapeFrom input i out).data.toList = out.data.toList ++ rest input i := by\n  fun_induction escapeFrom input i out with\n  | case1 i out h unit small\n    ih =>\n    have one : (isLeading unit && trailingAt input (i + 2)) = false := by\n      rw [ascii_leading small, Bool.false_and]\n    rw [ih, append_eq, texts_eq small, next_one h one, List.append_assoc]\n    rfl\n  | case2 i out h unit large pair ih =>\n    rw [ih, append_eq, extract_eq, next_pair h pair, List.append_assoc]\n  | case3 i out h unit large one coded\n    ih =>\n    have same : written [unitAt input i h] = code (unitAt input i h) :=\n      written_code (not_small large) coded\n    rw [ih, pushes, next_one h (Bool.eq_false_iff.mpr one), same, List.append_assoc]\n    rfl\n  | case4 i out h unit large one plain\n    ih =>\n    have same : written [unitAt input i h] = [unitAt input i h] :=\n      written_same (not_small large) (Bool.eq_false_iff.mpr plain)\n    have added := pushes [unitAt input i h] out\n    rw [List.foldl_cons, List.foldl_nil] at added\n    rw [ih, next_one h (Bool.eq_false_iff.mpr one), same, ← List.append_assoc, ← added]\n    rfl\n  | case5 i out h => rw [rest_end h, List.append_nil]\n\ntheorem escape :\n    Steps.Regexp.Escape.V2_0_0.Table.escape =\n      Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape := by\n  apply utf16le_of\n  · intro input odd\n    rw [Steps.Regexp.Escape.V2_0_0.Table.escape, ite_eq_left odd]\n  · intro input even\n    rw [Steps.Regexp.Escape.V2_0_0.Table.escape, ite_eq_right (by omega)]\n    dsimp only\n    split\n    · rename_i h\n      split\n      · rename_i letter\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq, start_letter h letter.1, append_eq, codes_eq letter.2, empty_eq,\n          List.nil_append]\n        rfl\n      · rename_i other\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq,\n          start_other fun _ =>\n            Bool.eq_false_iff.mpr fun letter => other ⟨letter, letter_ascii letter⟩,\n          empty_eq, List.nil_append]\n    · rename_i h\n      refine ⟨_, rfl, ?_⟩\n      rw [start_other fun h' => absurd h' h, rest_end h, empty_eq]\n\nend StepsProof.Regexp.Escape.V2_0_0.Table\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Regexp.Escape.V2_0_0.Table.escape",
       "module": "regexp.escape",
       "proof": "StepsProof.Regexp.Escape.V2_0_0.Table.escape",
       "shape": "abi",
       "version": "2.0.0"
      },
      "digests": {
       "impl_sources": "eeed96ba1d7e683d17529e40db187bff8eeff70fa30a68b9c8bc1d6afbabfb73",
       "phase1_export": "ae413f4b2ff22e24d8a03d2a9bc8ec89ed51d74a28fd8c67697c8b3aa6aba676",
       "proof_sources": "f65ae458cfd1b831142e1a7f10b5f24d8c2eee64b99eb0b759ec6935860dc7f0",
       "solution_export": "0105638480881096ba4f1e9bf1b95b88a2625360ec22cbd853c214df2bfc4b9d",
       "spec_closure": "0ca53991220f472ec173b80658e0cba5d49794f713e0c16f596fb171b3cc61fb"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Regexp.Escape.V2_0_0.Table.escape = Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Regexp/Escape/V2_0_0/Table.lean",
       "StepsProof/Regexp/Units.lean",
       "StepsProof/Regexp/Escape/V2_0_0/Table.lean"
      ],
      "text": "[modules.\"regexp.escape\"]\nversion = \"2.0.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Regexp.Escape.V2_0_0.Table\"]\nproof_modules = [\n  \"StepsProof.Regexp.Units\",\n  \"StepsProof.Regexp.Escape.V2_0_0.Table\",\n]\nimpl = \"Steps.Regexp.Escape.V2_0_0.Table.escape\"\nproof = \"StepsProof.Regexp.Escape.V2_0_0.Table.escape\"\n"
     },
     "measured": {
      "times": {
       "prose-32": {
        "text": "0.334",
        "least": "0.302",
        "most": "0.362",
        "used": "0.334",
        "ns": 333.6,
        "each": [
         332.3,
         302.0,
         319.9,
         318.5,
         337.2,
         354.0,
         362.4,
         335.0
        ],
        "change": "about 9.5 times as fast as the step before"
       },
       "prose-3000": {
        "text": "27.0",
        "least": "26.5",
        "most": "28.7",
        "used": "27.0",
        "ns": 27010.0,
        "each": [
         26910.0,
         27120.0,
         26550.0,
         28500.0,
         26470.0,
         27420.0,
         28720.0,
         26620.0
        ],
        "change": "about 9.6 times as fast as the step before"
       },
       "prose-300000": {
        "text": "2.68",
        "least": "2.59",
        "most": "2.86",
        "used": "2.68",
        "ns": 2682000.0,
        "each": [
         2593000.0,
         2666000.0,
         2756000.0,
         2661000.0,
         2864000.0,
         2677000.0,
         2686000.0,
         2768000.0
        ],
        "change": "about 9.7 times as fast as the step before"
       },
       "letters-3000": {
        "text": "26.0",
        "least": "24.4",
        "most": "26.9",
        "used": "26.0",
        "ns": 25970.0,
        "each": [
         25860.0,
         26890.0,
         26080.0,
         25800.0,
         24510.0,
         26330.0,
         26250.0,
         24370.0
        ],
        "change": "about 7.9 times as fast as the step before"
       },
       "japanese-3000": {
        "text": "26.0",
        "least": "24.1",
        "most": "27.4",
        "used": "26.0",
        "ns": 26030.0,
        "each": [
         27420.0,
         26340.0,
         26130.0,
         25960.0,
         26090.0,
         25890.0,
         24100.0,
         24690.0
        ],
        "change": "about 7.8 times as fast as the step before"
       },
       "signs-3000": {
        "text": "86.8",
        "least": "82.9",
        "most": "89.5",
        "used": "86.8",
        "ns": 86780.0,
        "each": [
         83340.0,
         82920.0,
         89470.0,
         88570.0,
         86410.0,
         89020.0,
         84980.0,
         87150.0
        ],
        "change": "about 3.7 times as fast as the step before",
        "near": true
       }
      },
      "memory": {
       "prose-300000": {
        "text": "2.56",
        "kib": 2620,
        "less": true
       }
      }
     }
    },
    {
     "slug": "reserve",
     "shape": "abi",
     "title": "Ask for memory at the start",
     "idea": "Before the first character, ask for twice as much memory as the input has.",
     "why": "An array that grows moves to a larger block of memory each time it is full. During the copy, both blocks are in use. A result that is at most twice as large as the input never moves.",
     "learn": "A good guess for the size of the result, before there is a result",
     "program": {
      "file": "steps/Steps/Regexp/Escape/V2_0_0/Reserve.lean",
      "text": "import Fvdep.Regexp.Escape.V2_0_0\n\nnamespace Steps.Regexp.Escape.V2_0_0.Reserve\n\nopen Fvdep.Abi.V1_1_0 (bytesOf)\nopen Fvdep.Regexp.Escape.V2_0_0\n\n/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- What each ASCII character becomes, as bytes. The program makes this table once, by the\ncontract's rules. -/\ndef texts : Vector ByteArray 128 := .ofFn fun n => bytesOf (written [n.val.toUInt16])\n\n/-- The code of each ASCII character, as bytes. An ASCII letter or an ASCII digit at the start of\nthe string becomes this. The program makes this table once too. -/\ndef codes : Vector ByteArray 128 := .ofFn fun n => bytesOf (code n.val.toUInt16)\n\n/-- The white space and the line ends of `spaces` that are not ASCII characters. -/\ndef isWideSpace (unit : UInt16) : Bool :=\n  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||\n    unit == 0x2029 ||\n    unit == 0x202F ||\n    unit == 0x205F ||\n    unit == 0x3000 ||\n    unit == 0xFEFF\n\n/-- Write the characters from place `i` on, and add them to `out`. -/\ndef escapeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if ascii : unit.toNat < 128 then escapeFrom input (i + 2) (out ++ texts[unit.toNat])\n    else\n      if isLeading unit && trailingAt input (i + 2) then\n        escapeFrom input (i + 4) (out ++ input.extract i (i + 4))\n      else\n        if isWideSpace unit || isSurrogate unit then\n          escapeFrom input (i + 2) ((code unit).foldl push out)\n        else escapeFrom input (i + 2) (push out unit)\n  else out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.emptyWithCapacity (2 * input.size)\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if ascii : isAsciiLetterOrDigit first ∧ first.toNat < 128 then\n        some (escapeFrom input 2 (out ++ codes[first.toNat]))\n      else some (escapeFrom input 0 out)\n    else some out\n\nend Steps.Regexp.Escape.V2_0_0.Reserve\n",
      "code": "/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- What each ASCII character becomes, as bytes. The program makes this table once, by the\ncontract's rules. -/\ndef texts : Vector ByteArray 128 := .ofFn fun n => bytesOf (written [n.val.toUInt16])\n\n/-- The code of each ASCII character, as bytes. An ASCII letter or an ASCII digit at the start of\nthe string becomes this. The program makes this table once too. -/\ndef codes : Vector ByteArray 128 := .ofFn fun n => bytesOf (code n.val.toUInt16)\n\n/-- The white space and the line ends of `spaces` that are not ASCII characters. -/\ndef isWideSpace (unit : UInt16) : Bool :=\n  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||\n    unit == 0x2029 ||\n    unit == 0x202F ||\n    unit == 0x205F ||\n    unit == 0x3000 ||\n    unit == 0xFEFF\n\n/-- Write the characters from place `i` on, and add them to `out`. -/\ndef escapeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if ascii : unit.toNat < 128 then escapeFrom input (i + 2) (out ++ texts[unit.toNat])\n    else\n      if isLeading unit && trailingAt input (i + 2) then\n        escapeFrom input (i + 4) (out ++ input.extract i (i + 4))\n      else\n        if isWideSpace unit || isSurrogate unit then\n          escapeFrom input (i + 2) ((code unit).foldl push out)\n        else escapeFrom input (i + 2) (push out unit)\n  else out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.emptyWithCapacity (2 * input.size)\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if ascii : isAsciiLetterOrDigit first ∧ first.toNat < 128 then\n        some (escapeFrom input 2 (out ++ codes[first.toNat]))\n      else some (escapeFrom input 0 out)\n    else some out",
      "lines": 39
     },
     "proof": {
      "file": "steps/StepsProof/Regexp/Escape/V2_0_0/Reserve.lean",
      "text": "import Steps.Regexp.Escape.V2_0_0.Reserve\nimport StepsProof.Regexp.Units\n\nnamespace StepsProof.Regexp.Escape.V2_0_0.Reserve\n\nopen Fvdep.Abi.V1_1_0 (bytesOf)\nopen Fvdep.Regexp.Escape.V2_0_0 (code isLeading written)\nopen Steps.Regexp.Escape.V2_0_0.Reserve (codes escapeFrom texts)\n\ntheorem texts_eq {unit : UInt16} (small : unit.toNat < 128) :\n    texts[unit.toNat].data.toList = bytes (written [unit]) :=\n  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (written [unit])) small)\n\ntheorem codes_eq {unit : UInt16} (small : unit.toNat < 128) :\n    codes[unit.toNat].data.toList = bytes (code unit) :=\n  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (code unit)) small)\n\ntheorem pushes (units : List UInt16) (out : ByteArray) :\n    (units.foldl Steps.Regexp.Escape.V2_0_0.Reserve.push out).data.toList =\n      out.data.toList ++ bytes units := pushes_eq units out\n\n/-- The loop writes the characters from place `i` on after `out`. -/\ntheorem escapeFrom_eq (input : ByteArray) (i : Nat) (out : ByteArray) :\n    (escapeFrom input i out).data.toList = out.data.toList ++ rest input i := by\n  fun_induction escapeFrom input i out with\n  | case1 i out h unit small\n    ih =>\n    have one : (isLeading unit && trailingAt input (i + 2)) = false := by\n      rw [ascii_leading small, Bool.false_and]\n    rw [ih, append_eq, texts_eq small, next_one h one, List.append_assoc]\n    rfl\n  | case2 i out h unit large pair ih =>\n    rw [ih, append_eq, extract_eq, next_pair h pair, List.append_assoc]\n  | case3 i out h unit large one coded\n    ih =>\n    have same : written [unitAt input i h] = code (unitAt input i h) :=\n      written_code (not_small large) coded\n    rw [ih, pushes, next_one h (Bool.eq_false_iff.mpr one), same, List.append_assoc]\n    rfl\n  | case4 i out h unit large one plain\n    ih =>\n    have same : written [unitAt input i h] = [unitAt input i h] :=\n      written_same (not_small large) (Bool.eq_false_iff.mpr plain)\n    have added := pushes [unitAt input i h] out\n    rw [List.foldl_cons, List.foldl_nil] at added\n    rw [ih, next_one h (Bool.eq_false_iff.mpr one), same, ← List.append_assoc, ← added]\n    rfl\n  | case5 i out h => rw [rest_end h, List.append_nil]\n\ntheorem escape :\n    Steps.Regexp.Escape.V2_0_0.Reserve.escape =\n      Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape := by\n  apply utf16le_of\n  · intro input odd\n    rw [Steps.Regexp.Escape.V2_0_0.Reserve.escape, ite_eq_left odd]\n  · intro input even\n    rw [Steps.Regexp.Escape.V2_0_0.Reserve.escape, ite_eq_right (by omega)]\n    dsimp only\n    split\n    · rename_i h\n      split\n      · rename_i letter\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq, start_letter h letter.1, append_eq, codes_eq letter.2, reserved_eq,\n          List.nil_append]\n        rfl\n      · rename_i other\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq,\n          start_other fun _ =>\n            Bool.eq_false_iff.mpr fun letter => other ⟨letter, letter_ascii letter⟩,\n          reserved_eq, List.nil_append]\n    · rename_i h\n      refine ⟨_, rfl, ?_⟩\n      rw [start_other fun h' => absurd h' h, rest_end h, reserved_eq]\n\nend StepsProof.Regexp.Escape.V2_0_0.Reserve\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Regexp.Escape.V2_0_0.Reserve.escape",
       "module": "regexp.escape",
       "proof": "StepsProof.Regexp.Escape.V2_0_0.Reserve.escape",
       "shape": "abi",
       "version": "2.0.0"
      },
      "digests": {
       "impl_sources": "a9aade61714d5a5babbd2346244dc630acd430a531ddc6ef7ea0dbd53e29497b",
       "phase1_export": "bf056a78c6980b89b01deaf7bbf67aa045126f58a47668ad7087ae813146a4a9",
       "proof_sources": "9981e842c87902d4299aa61189f07aaddcb1c49e96ae5ab4793122ecccda6d87",
       "solution_export": "46ac679982862ac16f4dd4974b3a723891be928c68542d092e9e559baee68885",
       "spec_closure": "0ca53991220f472ec173b80658e0cba5d49794f713e0c16f596fb171b3cc61fb"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Regexp.Escape.V2_0_0.Reserve.escape = Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Regexp/Escape/V2_0_0/Reserve.lean",
       "StepsProof/Regexp/Units.lean",
       "StepsProof/Regexp/Escape/V2_0_0/Reserve.lean"
      ],
      "text": "[modules.\"regexp.escape\"]\nversion = \"2.0.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Regexp.Escape.V2_0_0.Reserve\"]\nproof_modules = [\n  \"StepsProof.Regexp.Units\",\n  \"StepsProof.Regexp.Escape.V2_0_0.Reserve\",\n]\nimpl = \"Steps.Regexp.Escape.V2_0_0.Reserve.escape\"\nproof = \"StepsProof.Regexp.Escape.V2_0_0.Reserve.escape\"\n"
     },
     "measured": {
      "times": {
       "prose-32": {
        "text": "0.299",
        "least": "0.268",
        "most": "0.323",
        "used": "0.299",
        "ns": 299.1,
        "each": [
         268.3,
         290.8,
         298.5,
         293.4,
         308.3,
         322.6,
         299.8,
         313.3
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "prose-3000": {
        "text": "26.9",
        "least": "25.2",
        "most": "27.7",
        "used": "26.9",
        "ns": 26860.0,
        "each": [
         25170.0,
         26970.0,
         26290.0,
         27130.0,
         26560.0,
         26760.0,
         27710.0,
         27360.0
        ],
        "change": "no clear difference from the step before"
       },
       "prose-300000": {
        "text": "3.24",
        "least": "3.03",
        "most": "3.37",
        "used": "3.24",
        "ns": 3241000.0,
        "each": [
         3247000.0,
         3027000.0,
         3160000.0,
         3367000.0,
         3264000.0,
         3235000.0,
         3194000.0,
         3276000.0
        ],
        "change": "about 1.2 times as long as the step before"
       },
       "letters-3000": {
        "text": "27.5",
        "least": "27.0",
        "most": "29.0",
        "used": "27.5",
        "ns": 27460.0,
        "each": [
         27520.0,
         29010.0,
         27170.0,
         27390.0,
         27260.0,
         28010.0,
         28780.0,
         27050.0
        ],
        "change": "no clear difference from the step before"
       },
       "japanese-3000": {
        "text": "26.1",
        "least": "23.1",
        "most": "27.6",
        "used": "26.1",
        "ns": 26080.0,
        "each": [
         25180.0,
         27030.0,
         26010.0,
         26150.0,
         25720.0,
         27570.0,
         27430.0,
         23130.0
        ],
        "change": "no clear difference from the step before"
       },
       "signs-3000": {
        "text": "84.3",
        "least": "81.1",
        "most": "90.3",
        "used": "84.3",
        "ns": 84300.0,
        "each": [
         83520.0,
         86710.0,
         81280.0,
         84350.0,
         81080.0,
         90310.0,
         84250.0,
         87070.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       }
      },
      "memory": {
       "prose-300000": {
        "text": "1.09",
        "kib": 1120,
        "less": true
       }
      }
     }
    },
    {
     "slug": "runs",
     "shape": "abi",
     "title": "Copy what stays in one piece",
     "idea": "Go past each run of characters that stay as they are, and remember where it started. Before a character that changes, and at the end, copy the whole run at once.",
     "why": "The program no longer adds these characters one by one. A table says which ASCII characters stay as they are.",
     "learn": "A second place that waits at the start of what is still to be copied",
     "program": {
      "file": "steps/Steps/Regexp/Escape/V2_0_0/Runs.lean",
      "text": "import Fvdep.Regexp.Escape.V2_0_0\n\nnamespace Steps.Regexp.Escape.V2_0_0.Runs\n\nopen Fvdep.Abi.V1_1_0 (bytesOf)\nopen Fvdep.Regexp.Escape.V2_0_0\n\n/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- What each ASCII character becomes, as bytes. The program makes this table once, by the\ncontract's rules. -/\ndef texts : Vector ByteArray 128 := .ofFn fun n => bytesOf (written [n.val.toUInt16])\n\n/-- The code of each ASCII character, as bytes. An ASCII letter or an ASCII digit at the start of\nthe string becomes this. The program makes this table once too. -/\ndef codes : Vector ByteArray 128 := .ofFn fun n => bytesOf (code n.val.toUInt16)\n\n/-- For each ASCII character: 1 when it stays as it is, else 0. -/\ndef stays : { bytes : ByteArray // bytes.size = 128 } :=\n  ⟨⟨Array.ofFn fun n : Fin 128 => if written [n.val.toUInt16] = [n.val.toUInt16] then 1 else 0⟩,\n    Array.size_ofFn⟩\n\n/-- The white space and the line ends of `spaces` that are not ASCII characters. -/\ndef isWideSpace (unit : UInt16) : Bool :=\n  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||\n    unit == 0x2029 ||\n    unit == 0x202F ||\n    unit == 0x205F ||\n    unit == 0x3000 ||\n    unit == 0xFEFF\n\n/-- Add the bytes of the input from place `start` to place `i` to `out`, all at once. -/\ndef copy (input : ByteArray) (start i : Nat) (out : ByteArray) : ByteArray :=\n  if start < i then input.copySlice start out out.size (i - start) false else out\n\n/-- Write the characters from place `i` on, and add them to `out`. The characters from place\n`start` to place `i` stay as they are, and they are not in `out` yet. -/\ndef escapeFrom (input : ByteArray) (start i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if ascii : unit.toNat < 128 then\n      if stays.val[unit.toNat]'(Nat.lt_of_lt_of_eq ascii stays.property.symm) = 1 then\n        escapeFrom input start (i + 2) out\n      else escapeFrom input (i + 2) (i + 2) (copy input start i out ++ texts[unit.toNat])\n    else\n      if isLeading unit && trailingAt input (i + 2) then escapeFrom input start (i + 4) out\n      else\n        if isWideSpace unit || isSurrogate unit then\n          escapeFrom input (i + 2) (i + 2) ((code unit).foldl push (copy input start i out))\n        else escapeFrom input start (i + 2) out\n  else copy input start i out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.emptyWithCapacity (2 * input.size)\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if ascii : isAsciiLetterOrDigit first ∧ first.toNat < 128 then\n        some (escapeFrom input 2 2 (out ++ codes[first.toNat]))\n      else some (escapeFrom input 0 0 out)\n    else some out\n\nend Steps.Regexp.Escape.V2_0_0.Runs\n",
      "code": "/-- The code unit at place `i` of the input, the low byte first. -/\ndef unitAt (input : ByteArray) (i : Nat) (h : i + 1 < input.size) : UInt16 :=\n  input[i].toUInt16 + 256 * input[i + 1].toUInt16\n\n/-- A trailing surrogate stands at place `i`. -/\ndef trailingAt (input : ByteArray) (i : Nat) : Bool :=\n  if h : i + 1 < input.size then isTrailing (unitAt input i h) else false\n\n/-- Add a code unit to `out`, the low byte first. -/\ndef push (out : ByteArray) (unit : UInt16) : ByteArray :=\n  let out := out.push (unit % 256).toUInt8\n  out.push (unit / 256).toUInt8\n\n/-- What each ASCII character becomes, as bytes. The program makes this table once, by the\ncontract's rules. -/\ndef texts : Vector ByteArray 128 := .ofFn fun n => bytesOf (written [n.val.toUInt16])\n\n/-- The code of each ASCII character, as bytes. An ASCII letter or an ASCII digit at the start of\nthe string becomes this. The program makes this table once too. -/\ndef codes : Vector ByteArray 128 := .ofFn fun n => bytesOf (code n.val.toUInt16)\n\n/-- For each ASCII character: 1 when it stays as it is, else 0. -/\ndef stays : { bytes : ByteArray // bytes.size = 128 } :=\n  ⟨⟨Array.ofFn fun n : Fin 128 => if written [n.val.toUInt16] = [n.val.toUInt16] then 1 else 0⟩,\n    Array.size_ofFn⟩\n\n/-- The white space and the line ends of `spaces` that are not ASCII characters. -/\ndef isWideSpace (unit : UInt16) : Bool :=\n  unit == 0xA0 || unit == 0x1680 || (0x2000 ≤ unit && unit ≤ 0x200A) || unit == 0x2028 ||\n    unit == 0x2029 ||\n    unit == 0x202F ||\n    unit == 0x205F ||\n    unit == 0x3000 ||\n    unit == 0xFEFF\n\n/-- Add the bytes of the input from place `start` to place `i` to `out`, all at once. -/\ndef copy (input : ByteArray) (start i : Nat) (out : ByteArray) : ByteArray :=\n  if start < i then input.copySlice start out out.size (i - start) false else out\n\n/-- Write the characters from place `i` on, and add them to `out`. The characters from place\n`start` to place `i` stay as they are, and they are not in `out` yet. -/\ndef escapeFrom (input : ByteArray) (start i : Nat) (out : ByteArray) : ByteArray :=\n  if h : i + 1 < input.size then\n    let unit := unitAt input i h\n    if ascii : unit.toNat < 128 then\n      if stays.val[unit.toNat]'(Nat.lt_of_lt_of_eq ascii stays.property.symm) = 1 then\n        escapeFrom input start (i + 2) out\n      else escapeFrom input (i + 2) (i + 2) (copy input start i out ++ texts[unit.toNat])\n    else\n      if isLeading unit && trailingAt input (i + 2) then escapeFrom input start (i + 4) out\n      else\n        if isWideSpace unit || isSurrogate unit then\n          escapeFrom input (i + 2) (i + 2) ((code unit).foldl push (copy input start i out))\n        else escapeFrom input start (i + 2) out\n  else copy input start i out\ntermination_by input.size - i\n\ndef escape (input : ByteArray) : Option ByteArray :=\n  if input.size % 2 = 1 then none\n  else\n    let out := ByteArray.emptyWithCapacity (2 * input.size)\n    if h : 0 + 1 < input.size then\n      let first := unitAt input 0 h\n      if ascii : isAsciiLetterOrDigit first ∧ first.toNat < 128 then\n        some (escapeFrom input 2 2 (out ++ codes[first.toNat]))\n      else some (escapeFrom input 0 0 out)\n    else some out",
      "lines": 46
     },
     "proof": {
      "file": "steps/StepsProof/Regexp/Escape/V2_0_0/Runs.lean",
      "text": "import Steps.Regexp.Escape.V2_0_0.Runs\nimport StepsProof.Regexp.Units\n\nnamespace StepsProof.Regexp.Escape.V2_0_0.Runs\n\nopen Fvdep.Abi.V1_1_0 (bytesOf)\nopen Fvdep.Regexp.Escape.V2_0_0 (code isLeading written)\nopen Steps.Regexp.Escape.V2_0_0.Runs (codes copy escapeFrom stays texts)\n\ntheorem texts_eq {unit : UInt16} (small : unit.toNat < 128) :\n    texts[unit.toNat].data.toList = bytes (written [unit]) :=\n  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (written [unit])) small)\n\ntheorem codes_eq {unit : UInt16} (small : unit.toNat < 128) :\n    codes[unit.toNat].data.toList = bytes (code unit) :=\n  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (code unit)) small)\n\n/-- An ASCII character with a 1 in the table stays as it is. -/\ntheorem stays_eq {unit : UInt16} (small : unit.toNat < 128)\n    (one : stays.val[unit.toNat]'(Nat.lt_of_lt_of_eq small stays.property.symm) = 1) :\n    written [unit] = [unit] := by\n  have entry :\n    stays.val[unit.toNat]'(Nat.lt_of_lt_of_eq small stays.property.symm) =\n      if written [unit.toNat.toUInt16] = [unit.toNat.toUInt16] then 1 else 0 := by\n    unfold stays\n    exact read_ofFn _ _ small\n  have same : unit.toNat.toUInt16 = unit := UInt16.ofNat_toNat\n  rw [entry, same] at one\n  split at one\n  · assumption\n  · cases one\n\n/-- The bytes that stay come after `out`. -/\ntheorem copy_eq (input : ByteArray) (start i : Nat) (out : ByteArray) :\n    (copy input start i out).data.toList = out.data.toList ++ slice input start (i - start) := by\n  rw [copy]\n  split\n  · rw [ByteArray.copySlice_eq_append]\n    have size : out.data.size = out.size := rfl\n    simp [slice, ByteArray.data_extract, List.extract_eq_take_drop, size]\n  · rename_i h\n    rw [show i - start = 0 by omega, slice_zero, List.append_nil]\n\ntheorem pushes (units : List UInt16) (out : ByteArray) :\n    (units.foldl Steps.Regexp.Escape.V2_0_0.Runs.push out).data.toList =\n      out.data.toList ++ bytes units := pushes_eq units out\n\n/-- The loop writes the bytes from place `start` to place `i`, and the characters from place `i`\non, after `out`. -/\ntheorem escapeFrom_eq (input : ByteArray) (start i : Nat) (out : ByteArray) (h : start ≤ i) :\n    (escapeFrom input start i out).data.toList =\n      out.data.toList ++ slice input start (i - start) ++ rest input i := by\n  fun_induction escapeFrom input start i out with\n  | case1 start i out h' unit small one\n    ih =>\n    have single : (isLeading unit && trailingAt input (i + 2)) = false := by\n      rw [ascii_leading small, Bool.false_and]\n    have same : written [unitAt input i h'] = [unitAt input i h'] := stays_eq small one\n    rw [ih (by omega), next_one h' single, same, bytes_unitAt, slice_more input h]\n    simp only [List.append_assoc]\n  | case2 start i out h' unit small other\n    ih =>\n    have single : (isLeading unit && trailingAt input (i + 2)) = false := by\n      rw [ascii_leading small, Bool.false_and]\n    rw [ih (Nat.le_refl _), next_one h' single, append_eq, copy_eq, texts_eq small, Nat.sub_self,\n      slice_zero]\n    simp only [List.append_assoc, List.nil_append]\n    rfl\n  | case3 start i out h' unit large pair\n    ih =>\n    rw [ih (by omega), next_pair h' pair, slice_more input h]\n    simp only [List.append_assoc]\n  | case4 start i out h' unit large one coded\n    ih =>\n    have same : written [unitAt input i h'] = code (unitAt input i h') :=\n      written_code (not_small large) coded\n    rw [ih (Nat.le_refl _), pushes, next_one h' (Bool.eq_false_iff.mpr one), same, copy_eq,\n      Nat.sub_self, slice_zero, List.append_nil, List.append_assoc _ _ (rest input (i + 2))]\n    rfl\n  | case5 start i out h' unit large one plain\n    ih =>\n    have same : written [unitAt input i h'] = [unitAt input i h'] :=\n      written_same (not_small large) (Bool.eq_false_iff.mpr plain)\n    rw [ih (by omega), next_one h' (Bool.eq_false_iff.mpr one), same, bytes_unitAt,\n      slice_more input h]\n    simp only [List.append_assoc]\n  | case6 start i out h' => rw [copy_eq, rest_end h', List.append_nil]\n\ntheorem escape :\n    Steps.Regexp.Escape.V2_0_0.Runs.escape =\n      Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape := by\n  apply utf16le_of\n  · intro input odd\n    rw [Steps.Regexp.Escape.V2_0_0.Runs.escape, ite_eq_left odd]\n  · intro input even\n    rw [Steps.Regexp.Escape.V2_0_0.Runs.escape, ite_eq_right (by omega)]\n    dsimp only\n    split\n    · rename_i h\n      split\n      · rename_i letter\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq _ _ _ _ (Nat.le_refl _), Nat.sub_self, slice_zero, List.append_nil,\n          start_letter h letter.1, append_eq, codes_eq letter.2, reserved_eq, List.nil_append]\n        rfl\n      · rename_i other\n        refine ⟨_, rfl, ?_⟩\n        rw [escapeFrom_eq _ _ _ _ (Nat.le_refl _), Nat.sub_self, slice_zero, List.append_nil,\n          start_other fun _ =>\n            Bool.eq_false_iff.mpr fun letter => other ⟨letter, letter_ascii letter⟩,\n          reserved_eq, List.nil_append]\n    · rename_i h\n      refine ⟨_, rfl, ?_⟩\n      rw [start_other fun h' => absurd h' h, rest_end h, reserved_eq]\n\nend StepsProof.Regexp.Escape.V2_0_0.Runs\n"
     },
     "proven": {
      "request": {
       "impl": "Steps.Regexp.Escape.V2_0_0.Runs.escape",
       "module": "regexp.escape",
       "proof": "StepsProof.Regexp.Escape.V2_0_0.Runs.escape",
       "shape": "abi",
       "version": "2.0.0"
      },
      "digests": {
       "impl_sources": "1bdb9566a2b8d6c12303f76a3e3a7a73a82c1c5095eeb58a2a13223fcb73097a",
       "phase1_export": "4aef0b0d8b129341da46648925be5b9646e341aed44c25103bffe9eb5b0b61d8",
       "proof_sources": "516b361b592c5447ecad1eba3ebe5546c531e4ae6718161961ae48683e3f53e4",
       "solution_export": "d2daff0df58e1aec1732a6fd6b1b5b098f6747485c22e68d8fd85a2b7005ddee",
       "spec_closure": "0ca53991220f472ec173b80658e0cba5d49794f713e0c16f596fb171b3cc61fb"
      },
      "profile": "fvdep/verification/6",
      "equation": "Steps.Regexp.Escape.V2_0_0.Runs.escape = Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape",
      "by": "oneResultBytes"
     },
     "use": {
      "files": [
       "Steps/Regexp/Escape/V2_0_0/Runs.lean",
       "StepsProof/Regexp/Units.lean",
       "StepsProof/Regexp/Escape/V2_0_0/Runs.lean"
      ],
      "text": "[modules.\"regexp.escape\"]\nversion = \"2.0.0\"\nshape = \"abi\"\nimpl_modules = [\"Steps.Regexp.Escape.V2_0_0.Runs\"]\nproof_modules = [\n  \"StepsProof.Regexp.Units\",\n  \"StepsProof.Regexp.Escape.V2_0_0.Runs\",\n]\nimpl = \"Steps.Regexp.Escape.V2_0_0.Runs.escape\"\nproof = \"StepsProof.Regexp.Escape.V2_0_0.Runs.escape\"\n"
     },
     "measured": {
      "times": {
       "prose-32": {
        "text": "0.273",
        "least": "0.252",
        "most": "0.295",
        "used": "0.273",
        "ns": 273.3,
        "each": [
         268.4,
         251.7,
         281.4,
         264.7,
         272.8,
         295.2,
         282.2,
         273.9
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "prose-3000": {
        "text": "22.5",
        "least": "21.3",
        "most": "24.0",
        "used": "22.5",
        "ns": 22550.0,
        "each": [
         23160.0,
         22850.0,
         21560.0,
         23380.0,
         22180.0,
         24030.0,
         22250.0,
         21340.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       },
       "prose-300000": {
        "text": "2.33",
        "least": "2.18",
        "most": "2.43",
        "used": "2.33",
        "ns": 2332000.0,
        "each": [
         2364000.0,
         2178000.0,
         2291000.0,
         2312000.0,
         2391000.0,
         2351000.0,
         2279000.0,
         2426000.0
        ],
        "change": "about 1.4 times as fast as the step before",
        "near": true
       },
       "letters-3000": {
        "text": "8.36",
        "least": "7.78",
        "most": "8.90",
        "used": "8.36",
        "ns": 8359.0,
        "each": [
         8900.0,
         8059.0,
         8422.0,
         8297.0,
         8522.0,
         8557.0,
         7780.0,
         8163.0
        ],
        "change": "about 3.3 times as fast as the step before",
        "near": true,
        "best": true
       },
       "japanese-3000": {
        "text": "13.3",
        "least": "12.6",
        "most": "13.9",
        "used": "13.3",
        "ns": 13290.0,
        "each": [
         13050.0,
         12590.0,
         13850.0,
         13030.0,
         13290.0,
         13690.0,
         13610.0,
         13290.0
        ],
        "change": "about 2.0 times as fast as the step before",
        "near": true,
        "best": true
       },
       "signs-3000": {
        "text": "91.1",
        "least": "85.4",
        "most": "97.8",
        "used": "91.1",
        "ns": 91100.0,
        "each": [
         91540.0,
         91960.0,
         86130.0,
         90660.0,
         86800.0,
         97840.0,
         85440.0,
         95500.0
        ],
        "change": "no clear difference from the step before",
        "near": true
       }
      },
      "memory": {
       "prose-300000": {
        "text": "1.09",
        "kib": 1120
       }
      }
     }
    }
   ],
   "retired": []
  }
 ]
};
