# Write an implementation and its proof

This guide is for you when you want your own implementation of a library operation, and for a coding
agent that does the work for you. The [README](../README.md) shows how to install fvdep and how to
create a project.

## The idea

A module of the library is one operation, for example `base64.encode`. Its specification is a Lean
file with two parts:

1. The statement, `Correct`, says what a correct result is. The words that it uses stand above it,
   each with a sentence that explains it. Read this part first.
2. The simplest program follows the statement. It is written to be read, not to be fast. The
   library proves that a program is correct exactly when it gives the same result as this one for
   every input.

Your implementation is another Lean function of the same type. fvdep accepts it when your proof
shows that it equals the simplest program. You can prove this equation, or you can prove the
statement: a theorem of the library then gives the equation.

You choose the algorithm and the data structures. fvdep does not look at how the implementation
works. It looks only at the proof of the equation.

The repository already holds proven programs for each operation. To use one of them, see
[Start from a proven program](#start-from-a-proven-program).

## Start from the specification

Run `fvdep brief <id>`. The output holds what you need for one operation:

- the name of the specification and its type;
- the rules for the implementation;
- a template for the proof file, for each shape;
- the entry for `fvdep.toml`, for each shape.

The name leads to the text. For example, `Fvdep.Base64.Encode.V1_1_0.encode` stands in the file
[`Fvdep/Base64/Encode/V1_1_0.lean`](../Fvdep/Base64/Encode/V1_1_0.lean) of the library.

The simplest program is a function that runs, so the shortest implementation uses it. This is a good
first step, because it shows that your setup works.

`Impl.lean`:

```lean
import Fvdep.Base64.Encode.V1_1_0

namespace Impl

def encode : List UInt8 → List Char := Fvdep.Base64.Encode.V1_1_0.encode

end Impl
```

`Proof.lean`:

```lean
import Impl
import Fvdep.Base64.Encode.V1_1_0

theorem Proof.encode_eq :
    @Eq (type_of% @Fvdep.Base64.Encode.V1_1_0.encode) @Impl.encode
      @Fvdep.Base64.Encode.V1_1_0.encode := by
  rfl
```

`fvdep.toml`, after the lines that `fvdep init` wrote:

```toml
[modules."base64.encode"]
version = "1.1.0"
shape = "fn"
impl_modules = ["Impl"]
proof_modules = ["Proof"]
impl = "Impl.encode"
proof = "Proof.encode_eq"
```

`fvdep check base64.encode` then prints `PROVEN`. Now replace the body of `Impl.encode` with your
own algorithm, and replace `rfl` with a proof.

## Prove the statement

A proof of the statement does not mention the simplest program. It is often shorter, because the
statement says only what must be true of the result. This example is `regexp.escape`, whose
statement is in [`Fvdep/Regexp/Escape/V1_1_0.lean`](../Fvdep/Regexp/Escape/V1_1_0.lean).

`Escape.lean` goes through the text from its end:

```lean
import Fvdep.Regexp.Escape.V1_1_0

namespace Escape

open Fvdep.Regexp.Escape.V1_1_0

def escape : List Char → List Char
  | [] => []
  | first :: rest =>
    (if first.isAlphanum then code first else written first) ++
      rest.foldr (fun c done => written c ++ done) []

end Escape
```

In `EscapeProof.lean`, `correct` proves the two parts of the statement: the empty text, and every
other text. The library's theorem `oneResult` then gives the equation that `fvdep check` asks for:

```lean
import Escape
import FvdepProofs.Regexp.Escape.V1_1_0

namespace EscapeProof

open Fvdep.Regexp.Escape.V1_1_0

theorem fromEnd (text : List Char) :
    text.foldr (fun c done => written c ++ done) [] = text.flatMap written := by
  induction text with
  | nil => rfl
  | cons c rest ih => rw [List.foldr_cons, ih, List.flatMap_cons]

theorem correct : Correct Escape.escape :=
  ⟨rfl, fun first rest => by rw [Escape.escape, fromEnd]⟩

theorem escape_eq :
    @Eq (type_of% @Fvdep.Regexp.Escape.V1_1_0.escape) @Escape.escape
      @Fvdep.Regexp.Escape.V1_1_0.escape :=
  (FvdepProofs.Regexp.Escape.V1_1_0.oneResult _).mp correct

end EscapeProof
```

The entry for `fvdep.toml`:

```toml
[modules."regexp.escape"]
version = "1.1.0"
shape = "fn"
impl_modules = ["Escape"]
proof_modules = ["EscapeProof"]
impl = "Escape.escape"
proof = "EscapeProof.escape_eq"
```

A proof file can import the library's proofs, in the modules `FvdepProofs`. An implementation file
cannot. An operation that has shape `abi` has a second statement, `CorrectBytes`, for a program over
byte arrays, and its theorem is `oneResultBytes`.

The versions 1.0.0 of the library's first seven operations are older than this form. They have no
statement `Correct`. Version 1.1.0 of each of them gives the same results.

## Start from a proven program

The page `steps/page/index.html` of the repository shows programs for each operation. The first
program is the simplest. Each later program adds one idea. Each program has a proof that
`fvdep check` accepts for the version of the operation that the page shows. You can use such a
program as it is, or change it together with its proof.

1. On the page, open a program after step 1. Below its proof, open "Use this program in your
   project". This part lists the files and the entry for `fvdep.toml`. The files are the program, its
   proof, and each file that the proof needs. Step 1 is the specification's own program: for that
   one, see [Start from the specification](#start-from-the-specification).
2. Copy the files into your project. `cp --parents` keeps their paths. For example, this command
   copies the last program of `semver.parse`. Run it in the directory `steps` of your clone, with
   your own project directory at the end:

   ```sh
   cp --parents Steps/Semver/Parse/Fused.lean Steps/Semver/Parse/OnePass.lean \
     StepsProof/Semver/Parse/OnePass.lean StepsProof/Semver/Parse/Fused.lean ~/my-project
   ```

3. Add the entry to `fvdep.toml`. When your project has no such file, `fvdep init` makes it:

   ```toml
   [modules."semver.parse"]
   version = "1.1.0"
   shape = "fn"
   impl_modules = ["Steps.Semver.Parse.Fused"]
   proof_modules = [
     "Steps.Semver.Parse.OnePass",
     "StepsProof.Semver.Parse.OnePass",
     "StepsProof.Semver.Parse.Fused",
   ]
   impl = "Steps.Semver.Parse.Fused.parse"
   proof = "StepsProof.Semver.Parse.Fused.parse"
   ```

   `Steps.Semver.Parse.OnePass` is an earlier program. Only the proof uses it, so it is a proof
   module here.
4. In your project directory, run `fvdep check semver.parse`. It prints `PROVEN`. Then record the
   result with `fvdep lock`, as for every module.

These programs are files in the repository, not versions of the library. When the repository changes
a program, `fvdep outdated` does not tell you. Your copy and its proof stay as they are.

To change a program in an editor, list `Steps` and `StepsProof` as libraries in `lakefile.toml`: see
[Find the proof](#find-the-proof).

## Complete examples

The directory [`examples/launch`](../examples/launch) holds complete examples for version 1.0.0: the
four base64 operations and the two semver operations. They show the method. They are not fast: in our
measurements each of them is slower than its specification. The directory
[`examples/arrays`](../examples/arrays) holds the four base64 operations again, written for speed:
they read and write byte arrays, and they build no list. When speed or memory is important, start from
them. For version 1.1.0, choose a program on the page, which shows measured times and memory.

## Rules for the implementation

`fvdep brief` prints the full list. The most important rules are:

- The implementation uses ordinary Lean definitions. It has no attributes, no macros, no `unsafe`
  or `partial` code and no calls to foreign code. This makes sure that the code that runs is the
  code that the proof is about.
- It imports only `Init`, `Std`, the fvdep library and your own implementation modules.
- A function that calls itself must end for every input, and Lean must accept the reason. When Lean
  does not find the reason, write `termination_by` and `decreasing_by`.

The proof has more freedom. It can use all of Lean's tactics and your own macros. It cannot use
another package, and it cannot use `sorry` or `native_decide`.

A file can be in the list of implementation modules or in the list of proof modules, but not in
both. Put each helper function of the implementation in an implementation module, and each lemma in a
proof module.

## Find the proof

An equation between two functions is an equation for every input: `funext x` changes the goal to one
input `x`. A statement starts with "for all" in most cases: `intro x` does the same. After that, three
steps solve many cases:

1. State what each helper function does for every value of its arguments. When a helper collects its
   result in an extra argument, this must hold for every value of that argument.
   `encodeAcc_eq` in [`examples/launch/Launch/Proof/Base64.lean`](../examples/launch/Launch/Proof/Base64.lean)
   is an example.
2. Prove it by recursion in the same pattern as the helper function.
3. Use the result to change the implementation into the specification.

The library also holds proofs about each specification that your own proof can use. For example, the
file [`FvdepProofs/Base64/Rfc4648/V1_1_0.lean`](../FvdepProofs/Base64/Rfc4648/V1_1_0.lean) proves
which text is the base64 text of a list of bytes.

To work in an editor, make the project a Lake package that uses the library at the commit of
`fvdep.toml`. For example, `lakefile.toml`:

```toml
name = "my-project"

[[require]]
name = "fvdep"
git = "https://github.com/veriformatics/fvdep"
rev = "<the commit in fvdep.toml>"

[[lean_lib]]
name = "Impl"

[[lean_lib]]
name = "Proof"
```

Use the same Lean version as the library, in the file `lean-toolchain`. The Lake package is only for
your own work: `fvdep check` reads your source files and never uses the results of your build. When
the two commits differ, `fvdep check` prints a warning.

## Read the result

`fvdep check` builds the implementation and the proof in a sandbox without a network. Then three
independent proof checkers examine the proof. The first line for a module gives the result:

- `PROVEN`: the implementation gives the result of the specification for every input.
- `NOT PROVEN`: a step failed. The line names the first reason, and the lines below it give the
  others.

Frequent reasons and what to do:

| Reason | What to do |
|---|---|
| `implementation uses … (Impl.lean:12)` | The implementation uses a construct that the rules do not allow. Change that line. |
| `the proof depends on axiom «sorryAx»` | The proof still contains `sorry`. Complete it. |
| `the proof depends on axiom …` | The proof uses something that Lean does not check, for example `native_decide`. Prove that part in another way. |
| `the proof does not prove the required statement` | The theorem does not state the equation. Copy the equation from `fvdep brief`. |
| `proof build failed (Proof.lean:7: …)` | Lean reports an error in the proof. The text is Lean's first error. |
| `kernel … rejected the proof` | A proof checker does not accept the proof. Look for code that changes Lean's checks. |
| `kernel … timed out after … s` | A proof checker did not finish in time. Run the check again when the computer is less busy. If the result is the same, the proof is too large: divide it into smaller lemmas. |

A line that starts with `infra` is different. It means that fvdep could not finish the check, for
example because a tool is missing. It says nothing about your proof.

## Give the work to a coding agent

A coding agent can write both the implementation and the proof. You do not need to read or trust the
code that it writes, because the check does not depend on how the code was made. You must be sure of
only three things: the operation, its version, and that the last check was yours. The last check
must run with your own copy of fvdep, in a place where the agent cannot write.

1. Run `fvdep init`.
2. Give the agent the output of `fvdep brief <id>`, this guide and your own requirements, for example
   speed or memory use. fvdep does not check these requirements: test them yourself.
3. Tell the agent to run `fvdep check` until it prints `PROVEN`.
4. Look at `fvdep.toml`. Make sure that it lists the operation and the version that you want, and
   that `proof` is `"required"`. You do not need to examine the library commit: fvdep accepts only a
   commit of the library's main branch.
5. Do the last check yourself. Use a computer or an account where the agent cannot write, for example
   your CI. An agent that works in your account can also change fvdep itself or its stored files.
   Run `fvdep fetch` to get the retraction notices. Then run `fvdep lock`, which checks every module
   again and records the results.

## Use the implementation from another language

Shape `fn` is for Lean programs. Shape `abi` is for code that other languages call. Its
implementation takes and returns bytes, and its specification is the same operation over bytes.
`fvdep brief` prints the template and the `fvdep.toml` entry for both shapes. A module of shape
`abi` becomes a C library with `fvdep build-lib` (see the README), or a WebAssembly module for
browsers and Node.js with `fvdep build-wasm` (see [`webassembly.md`](webassembly.md)).

You can have one entry for each operation in one project. When you need both shapes of an operation,
use two projects.

## Test an implementation that has no proof

During development, you can compare a program in any language with the specification. This finds
errors early, but it is not a proof: fvdep prints `MATCHED` and never calls the module delivered.

1. Write an adapter. An adapter is a program that reads one JSON request from each input line and
   writes one JSON reply line for each request. This one is for `base64.decode`:

   ```python
   import base64, binascii, json, sys

   for line in sys.stdin:
       request = json.loads(line)
       if request["op"] != "decode":
           print(json.dumps({"unsupported": True}))
           continue
       try:
           result = base64.b64decode(request["args"][0], validate=True)
           print(json.dumps({"ok": result.hex()}))
       except (binascii.Error, ValueError) as error:
           print(json.dumps({"err": str(error)}))
   ```

   Section 8 of [`interface.md`](interface.md) gives the format of every value.
2. Add the entry to `fvdep.toml`:

   ```toml
   [modules."base64.decode"]
   version = "1.1.0"
   evidence = "differential"
   adapter = ["python3", "decode.py"]
   ```

3. Run `fvdep check base64.decode`. `MISMATCH` names an input for which the two results differ.

For this adapter, fvdep prints `MISMATCH`. Python's decoder accepts some text that the standard does
not allow, and the specification rejects it. The profile `cpython:base64@3.14` describes these
differences.

The default policy accepts only proven modules, so `fvdep check` also gives exit code 1 for a
`MATCHED` module. Create the project with `fvdep init --development` to accept test evidence.
