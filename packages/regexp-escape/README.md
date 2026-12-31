# @veriformatics/regexp-escape

This package escapes a string for a regular expression. The result is the text that the standard
function [`RegExp.escape`](https://262.ecma-international.org/17.0/#sec-regexp.escape) returns
(ECMA-262, 17th edition). As a pattern, that text matches the string and nothing else.

The program is written in Lean. A machine-checked proof shows that it gives the result of the standard
for every JavaScript string. The package holds the program as WebAssembly, and it has no dependencies.

## Install

```sh
npm install @veriformatics/regexp-escape
```

## Use

```js
import escapeStringRegexp from "@veriformatics/regexp-escape";

const pattern = escapeStringRegexp("$5.00 (sale)");
console.log(pattern); // \$5\.00\x20\(sale\)

console.log(new RegExp(pattern).test("Now $5.00 (sale)!")); // true
```

A CommonJS module gets the same function with `require`:

```js
const escapeStringRegexp = require("@veriformatics/regexp-escape");
```

A page without a bundler imports the file `index.mjs` of this package by its address:

```html
<script type="module">
  import escapeStringRegexp from "/node_modules/@veriformatics/regexp-escape/index.mjs";

  const wanted = new RegExp(escapeStringRegexp("(sale)"));
  document.body.append(wanted.test("Now $5.00 (sale)!") ? "found" : "not found"); // found
</script>
```

- The function takes a string. For a value of another type, it throws a `TypeError`.
- The call is synchronous. The first call also compiles the WebAssembly module.
- Each call copies the string into the module and the result out of it.

## Change from escape-string-regexp

You call the function as you call `escape-string-regexp` 5. Only the name in your `import` changes. The
result is another text for many strings, because the standard escapes more characters:

| String | `escape-string-regexp` 5 | This package |
| --- | --- | --- |
| `$5.00` | `\$5\.00` | `\$5\.00` |
| `a.b` | `a\.b` | `\x61\.b` |
| `2` | `2` | `\x32` |
| `x y` | `x y` | `\x78\x20y` |
| `/` | `/` | `\/` |
| `#` | `#` | `\x23` |
| a line feed | the line feed | `\n` |
| a no-break space (`"\u00a0"`) | that space | `\xa0` |
| half of a character pair (`"\ud83d"`) | that half | `\ud83d` |

The standard treats `,` `=` `<` `>` `&` `!` `%` `:` `;` `@` `~`, the quotes and the backtick as it treats
`#`.

As a whole pattern, both texts match the same string. A difference can show in these places:

- You compare the text with a stored one, for example in a snapshot of a test.
- You put the text behind other text of a pattern. The standard's text keeps its meaning there. For
  example, `(x)\1` and then the old text for `2` make `(x)\12`, and `\12` is not the group 1 and a `2`.

## Build a larger pattern

- Use the result only in a pattern of a JavaScript regular expression. Other engines, JSON, HTML, web
  addresses and the replacement text of `replace` have other rules.
- Join the pieces of a string first. Then escape the whole string once.
- Put the result in a group before a quantifier: ``new RegExp(`(?:${pattern})+`)``.
- In a character class, the result stands for its single characters, not for the string.
- The flags of your expression still apply. With the flag `i`, for example, the pattern also matches
  the string in capital letters.

## Where it runs

The package runs in Node.js 22.12 or later, and in browsers that have WebAssembly. fvdep tests it in
Node.js, in Chrome and in Firefox.

If your page has a content security policy, its `script-src` must allow `'wasm-unsafe-eval'`. A worker
with a policy of its own must allow it too. Without it, the import works, and each call throws a
`WebAssembly.CompileError`.

## What is proven, and what is trusted

- Proven: for every JavaScript string, the Lean program gives the result of its specification,
  `regexp.escape` 2.0.0. The specification states the rules of ECMA-262.
- Trusted without a proof: Lean's compiler, the C compiler and the linker that come with Lean, fvdep's
  WebAssembly runtime, the JavaScript of this package, and the engine that runs it.

Lean proofs cover the results of the runtime's arithmetic on big numbers. Tests check the C code
around it. The proofs do not cover the compiled WebAssembly file, the rest of the runtime or its
limits. A proof does not cover speed or memory.

## Check the proof and the module

The directory `proof` of this package is a project of [fvdep](https://github.com/veriformatics/fvdep). It
holds the program and its proof. To check them, you need fvdep and Lean: the README of fvdep says how to
get them. fvdep downloads the library that the project names. To get the same module in step 3, use
fvdep from the commit that the page of this package on npm shows.

1. Copy the directory, and go to the copy:

   ```sh
   cp -r node_modules/@veriformatics/regexp-escape/proof regexp-escape-proof
   cd regexp-escape-proof
   ```

2. Check the proof with three independent proof checkers:

   ```sh
   fvdep check
   ```

3. Build the module again:

   ```sh
   fvdep build-wasm regexp.escape --name regexp-escape
   ```

4. Compare the field `wasm` in `fvdep-build/regexp-escape.wasm.json` with the same field in the file
   `regexp-escape.wasm.json` of this package. It is the SHA-256 of the module. This package holds the
   module as base64 text in `index.mjs` and in `index.cjs`.

The fields `loader` and `types` of that file are about the JavaScript files that `fvdep build-wasm`
writes. The code of this package comes from the first of them.

## Licence

Apache-2.0 with LLVM exceptions, and Apache-2.0 for the parts of Lean's library in the module. The files
`LICENSE` and `NOTICE.md` give the details.
