# Use a proven implementation in JavaScript

`fvdep build-wasm` makes one WebAssembly module from proven implementations. The module runs in
browsers and in Node.js 22.12 or later. It needs no Lean runtime and no other package.

fvdep makes two npm packages in this way: [`regexp-escape`](../packages/regexp-escape/README.md) and
[`base64`](../packages/base64/README.md).

## Build the module

1. Make sure that `fvdep status` shows each implementation as `DELIVERED`. Each one must have the
   shape `abi` in `fvdep.toml`. The guide [`implementing.md`](implementing.md) explains the shapes.
2. Name the operations that you want, and give the build a name:

   ```sh
   fvdep build-wasm base64.encode base64.decode --name base64 --out web
   ```

   For one operation, you can leave out `--name`. Without `--out`, fvdep writes to `fvdep-build`
   in the project directory. If you give `--out`, its parent directory must exist.

The output directory then holds four files:

- `base64.wasm`: the module.
- `base64.mjs`: the loader. It gives you JavaScript functions, and it imports nothing.
- `base64.d.mts`: the types of the loader, for TypeScript.
- `base64.wasm.json`: the build record. It names the proofs and holds the SHA-256 of the other three
  files.

The build uses only the compilers that come with Lean. The same project and the same version of
fvdep give the same module, byte for byte.

## Call the functions in Node.js

```js
import { readFileSync } from "node:fs";
import { instantiate } from "./base64.mjs";

const programs = instantiate(readFileSync(new URL("base64.wasm", import.meta.url)));

const text = programs["base64.encode"](new Uint8Array([77, 97, 110]));
console.log(text); // TWFu

const bytes = programs["base64.decode"](text);
console.log(bytes.length); // 3

console.log(programs["base64.decode"]("not base64")); // null
```

## Call the functions in a browser

```js
import { instantiate } from "./base64.mjs";

const module = await WebAssembly.compileStreaming(fetch("base64.wasm"));
const programs = instantiate(module);
```

- Your server must send `base64.wasm` with the type `application/wasm`.
- If your page has a content security policy, its `script-src` must allow `'wasm-unsafe-eval'`.
- Each call is synchronous: the page cannot react until the call ends. For a large input, call the
  function in a worker.

The tests of fvdep run such files in Node.js, in Chrome and in Firefox. Other browsers and other
JavaScript runtimes that have WebAssembly should work, but fvdep does not test them.

## What a function takes and returns

The shape of the operation decides. The file `base64.d.mts` shows the shape of each function.

- `encoder`: takes a `Uint8Array` and returns a string.
- `decoder`: takes a string and returns a `Uint8Array`. It returns `null` when the specification
  refuses the string.
- `utf16le`: takes a string and returns a string. It accepts every JavaScript string, also one that
  holds half of a character pair.

An argument of another type gives a `TypeError`. Each result is a new value: you can change it. Each
call copies its input into the module and its result out of it.

## When a call cannot finish

A call can need more memory than the engine gives, or the engine's stack can be full. An input can
also be too large: the limit is 2,147,483,647 bytes, and the module uses at most 2 GiB of memory.
The function then throws an error that names the operation. The `cause` of the error is the error of
the engine. The next call starts with fresh memory.

## What is proven, and what is trusted

- Proven: for every input, the Lean implementation gives the result of its specification. The build
  starts from exactly the implementation whose proof `fvdep.lock` records.
- Trusted without a proof: Lean's compiler, the C compiler and the linker that come with Lean,
  fvdep's own WebAssembly runtime, the loader, and the engine that runs the module.

The tests of fvdep check its runtime and its loader. They compare each function of the runtime with
Lean's runtime, and they compare files built from fvdep's own examples with the specification.
`fvdep build-wasm` does not run the module that it makes for you: test your module in the engine that
you use. The command `fvdep oracle` gives the answers of the specification for your inputs
([`interface.md`](interface.md), section 8). `fvdep trust` gives the reason for each trusted part. A
proof does not cover speed or memory.

Lean proofs cover the results of the runtime's arithmetic on big numbers. Tests check the C code
around it. The proofs do not cover the compiled WebAssembly file, the rest of the runtime or its
limits.

The module imports nothing. Under the rules of WebAssembly, it can reach no file, no network, no
clock and no source of random numbers.

## Check the files

The build record lists each operation with its version. It also holds the SHA-256 of the receipt that
`fvdep.lock` holds for the proof. To check the files that you got from someone, compare their SHA-256
with the record. To check the record itself, build the module again from the same project with the
version of fvdep that the record names, and compare the two modules.

## Call the module without the loader

Another host can call the module directly. The module exports its memory and these functions. Every
number is an unsigned 32-bit number.

- `fvdep_alloc(size)` starts a call. It returns the place in the memory for an input of `size` bytes,
  or 0 when the memory cannot hold it. It ends every earlier call: do not read an old result after it.
- `fvdep_call_base64_encode(place, size)` runs the program on the `size` bytes that you wrote to
  `place`. Each operation has one such function: its name ends with the id, with `_` for `.`.

The function returns the place of three 32-bit numbers, the low byte first: the status, the place of
the answer and its size. Status 0 means an answer, status 1 means that the specification refuses the
input. The input and the answer are the bytes of the shape: UTF-8 for a text of `encoder` and
`decoder`, two bytes for each code unit, the low byte first, for `utf16le`.

```js
import { readFileSync } from "node:fs";

const module = new WebAssembly.Module(readFileSync(new URL("base64.wasm", import.meta.url)));
const { memory, fvdep_alloc, fvdep_call_base64_encode } = new WebAssembly.Instance(module).exports;

const input = new Uint8Array([77, 97, 110]);
const place = fvdep_alloc(input.length) >>> 0;
if (place === 0) throw new Error("the memory cannot hold the input");
new Uint8Array(memory.buffer).set(input, place);

const result = fvdep_call_base64_encode(place, input.length) >>> 0;
const numbers = new DataView(memory.buffer, result, 12);
const [status, answer, size] = [0, 4, 8].map((at) => numbers.getUint32(at, true));
console.log(status, new TextDecoder().decode(new Uint8Array(memory.buffer, answer, size))); // 0 TWFu
```

- Read `memory.buffer` again after each call. The memory can grow, and the old buffer is then empty.
- When a call throws, drop the instance and make a new one.
