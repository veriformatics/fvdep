# @veriformatics/base64

This package turns bytes into base64 text and back, exactly as [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648)
says. It is strict: the decoder accepts a text only when it is the base64 text of some bytes.

The programs are written in Lean. Machine-checked proofs show that they give the result of the standard
for every input. The package holds the programs as WebAssembly, and it has no dependencies.

## Install

```sh
npm install @veriformatics/base64
```

## Use

```js
import { encode, decode, encodeUrl, decodeUrl } from "@veriformatics/base64";

const text = encode(new Uint8Array([77, 97, 110]));
console.log(text); // TWFu

console.log(decode(text)); // the bytes 77, 97, 110
console.log(decode("not base64")); // null

console.log(encode(new Uint8Array([251, 255]))); // +/8=
console.log(encodeUrl(new Uint8Array([251, 255]))); // -_8=
console.log(decodeUrl("-_8=")); // the bytes 251, 255
```

A CommonJS module gets the same functions with `require`:

```js
const { encode, decode } = require("@veriformatics/base64");
```

A page without a bundler imports the file `index.mjs` of this package by its address:

```html
<script type="module">
  import { encode } from "/node_modules/@veriformatics/base64/index.mjs";

  document.body.append(encode(new TextEncoder().encode("Hello"))); // SGVsbG8=
</script>
```

| Function | Takes | Returns |
| --- | --- | --- |
| `encode` | a `Uint8Array` | the base64 text (RFC 4648, section 4) |
| `decode` | a string | a new `Uint8Array`, or `null` |
| `encodeUrl` | a `Uint8Array` | the base64 text for web addresses and file names (section 5) |
| `decodeUrl` | a string | a new `Uint8Array`, or `null` |

- For a value of another type, each function throws a `TypeError`.
- Each call is synchronous. The first call also compiles the WebAssembly module.
- Each call copies its input into the module and its result out of it. For large inputs in a page, use a
  worker.
- When the memory is not enough, a call throws an error that names the operation. The next call starts
  with fresh memory.

## What the decoder refuses

Many decoders accept more than the standard. For example, `Buffer.from(text, "base64")` of Node.js
ignores spaces and does not need the padding. `decode` and `decodeUrl` return `null` for:

- a character outside the alphabet, also a space or a line end;
- a text without its padding: `decode("TQ")` is `null`, and `decode("TQ==")` gives one byte;
- padding that is too long or in the wrong place;
- bits at the end that are not 0: `decode("TR==")` is `null`.

Two different texts never give the same bytes.

The form for web addresses has padding too, as RFC 4648 says. JSON Web Tokens use a form without padding.
This package does not read or write that form.

## Where it runs

The package runs in Node.js 22.12 or later, and in browsers that have WebAssembly. fvdep tests it in
Node.js, in Chrome and in Firefox. The types need TypeScript 5.7 or later.

If your page has a content security policy, its `script-src` must allow `'wasm-unsafe-eval'`. A worker
with a policy of its own must allow it too. Without it, the import works, and each call throws a
`WebAssembly.CompileError`.

## What is proven, and what is trusted

- Proven: for every input, the Lean programs give the results of their specifications: `base64.encode`,
  `base64.decode`, `base64.encode_url` and `base64.decode_url`, each in version 1.1.0.
- Trusted without a proof: Lean's compiler, the C compiler and the linker that come with Lean, fvdep's
  WebAssembly runtime, the JavaScript of this package, and the engine that runs it.

Lean proofs cover the results of the runtime's arithmetic on big numbers. Tests check the C code
around it. The proofs do not cover the compiled WebAssembly file, the rest of the runtime or its
limits. A proof does not cover speed or memory. The time of a call can depend on the bytes: do not use
these functions where that time must stay secret.

## Check the proofs and the module

The directory `proof` of this package is a project of [fvdep](https://github.com/veriformatics/fvdep). It
holds the programs and their proofs. To check them, you need fvdep and Lean: the README of fvdep says
how to get them. fvdep downloads the library that the project names. To get the same module in step 3,
use fvdep from the commit that the page of this package on npm shows.

1. Copy the directory, and go to the copy:

   ```sh
   cp -r node_modules/@veriformatics/base64/proof base64-proof
   cd base64-proof
   ```

2. Check the proofs with three independent proof checkers:

   ```sh
   fvdep check
   ```

3. Build the module again:

   ```sh
   fvdep build-wasm base64.decode base64.decode_url base64.encode base64.encode_url --name base64
   ```

4. Compare the field `wasm` in `fvdep-build/base64.wasm.json` with the same field in the file
   `base64.wasm.json` of this package. It is the SHA-256 of the module. This package holds the module as
   base64 text in `index.mjs` and in `index.cjs`.

The fields `loader` and `types` of that file are about the JavaScript files that `fvdep build-wasm`
writes. The code of this package comes from the first of them.

## Licence

Apache-2.0 with LLVM exceptions, and Apache-2.0 for the parts of Lean's library in the module. The files
`LICENSE` and `NOTICE.md` give the details.
