# fvdep

fvdep is a library of formal specifications for popular dependencies, and a tool that checks an
implementation against one of them. A module is delivered only when a machine-checked proof shows
that the implementation equals its specification.

The library holds the specifications in Lean 4. You write the implementation and its proof in Lean.

## What you need

- Linux on x86-64.
- Lean 4.37.1, installed with [elan](https://github.com/leanprover/elan). The release includes the
  three proof checkers that fvdep runs on every proof.
- bubblewrap 0.8.0 or later. Your system must let it create user namespaces, because fvdep builds
  and checks each proof in a sandbox.
- git.
- The C library's development headers (on Debian and Ubuntu, the `libc6-dev` package). The build
  compiles fvdep's C code with the compiler that comes with Lean, which has no C library headers of
  its own.

## Build fvdep

Run these commands in a clone of this repository:

```sh
cd tool
lake build
.lake/build/bin/fvdep --version
```

The last command prints `fvdep 0.1.0`. The build puts `fvdep` and its two helper programs,
`fvdep-step` and `fvdep-parse`, in `tool/.lake/build/bin/`. Keep the three in the same directory. To
run `fvdep` from anywhere, add that directory to your `PATH`. The build also makes `fvdep-grow`,
which adds packages to the library: see [`docs/growth.md`](docs/growth.md).

## Look at the specifications

Open the file `steps/page/index.html` of your clone in a browser. The page needs no server and no
network. For each operation, it shows:

- The statement: what a correct result is. Each sentence stands beside the Lean text that it
  explains.
- Examples: inputs with their results.
- Programs: the first program is the simplest. Each later program adds one idea.

Open an operation. Then press the right arrow key to see how one program becomes the next.

Each program has a proof that `fvdep check` accepted: for every input, the program gives the result
that the statement describes. The proof does not cover time or memory. For measured programs, the
page also shows time and memory. The numbers come from one test on one machine. Another machine
gives other numbers.

You can use these programs in your own project: see
[Start from a proven program](docs/implementing.md#start-from-a-proven-program).

## Check an implementation

1. In your project directory, create the manifest `fvdep.toml`:

   ```sh
   fvdep init
   ```

   The manifest pins the newest library commit. It requires a proof for every module.
2. Find the operation that you want to implement, and read its specification:

   ```sh
   fvdep list
   fvdep show base64.encode
   ```

   `fvdep show` prints the name of the specification, and the name leads to its text. For example,
   `Fvdep.Base64.Encode.V1_1_0` is the file
   [`Fvdep/Base64/Encode/V1_1_0.lean`](Fvdep/Base64/Encode/V1_1_0.lean). The file opens with a
   statement that says what a correct result is. Below it stands the simplest program that follows
   the statement. The library proves that every correct program gives the same results as this one.
   The page `steps/page/index.html` shows the same statement in sentences, with examples.

   `fvdep list` also lists the package profiles. A package profile describes one version of a real
   package, for example an npm package, and the places where it differs from the specification. To
   read one, run `fvdep show` with a profile id from the list.

3. Get the starting files for that operation:

   ```sh
   fvdep brief base64.encode
   ```

   The output gives the rules for implementation files, a template for `Proof.lean` and the entry
   to add to `fvdep.toml`.
4. Write the implementation and the proof, and add the entry to `fvdep.toml`. The guide
   [`docs/implementing.md`](docs/implementing.md) explains this step in detail. It also tells you
   how to give the work to a coding agent.
5. Check the module:

   ```sh
   fvdep check
   ```

   `PROVEN` means that the proof passed every check. `NOT PROVEN` gives the reason, and the lines
   below it give the details.
6. Record the result in `fvdep.lock`:

   ```sh
   fvdep lock
   ```

7. See which modules are delivered:

   ```sh
   fvdep status
   ```

   A proven module is delivered while its lock entry is current and the library has not retracted
   it.

`fvdep trust` lists the parts that fvdep trusts without a proof, such as the Lean compiler and the
operating system, with the reason for each. Each command prints its options with `--help`.

## Follow library updates

The library changes over time. A published version never changes: a correction is a new version, and
a version with a defect gets a retraction notice. Your project stays on the library commit that
`fvdep.toml` pins until you change it.

1. See which of your modules have a newer version, and which ones the library retracted:

   ```sh
   fvdep outdated
   ```

   `same behaviour (proven)` means that the library holds a proof that the two versions behave the
   same. Your proof then carries over to the new version. For each other result, you must prove your
   implementation again. The last line gives the time of the status. When the download fails, fvdep
   says so, and it never reports an old status as up to date.
2. See what changed between two versions. Run this command outside your project, because inside it
   fvdep reads only the library commit that the project pins:

   ```sh
   fvdep diff base64.encode 1.0.0 1.1.0
   ```

3. Move to the new version:

   ```sh
   fvdep upgrade base64.encode
   ```

   fvdep checks every module of the project again. It changes `fvdep.toml` and `fvdep.lock` only
   when every module meets the proof policy.

   A new fvdep version can check a new Lean version. The library commit that your project pins then
   uses the old one, and `fvdep upgrade` moves the pin to the latest library commit. If that commit
   removed the versions of more than one of your modules, name all these modules in one command,
   for example `fvdep upgrade base64.encode base64.decode`.

`fvdep fetch` downloads the retraction notices without a report. `fvdep status` then uses them.

## Find covered dependencies in a project

```sh
fvdep scan path/to/project
```

`fvdep scan` reads the lock files in that directory: `pnpm-lock.yaml`, `package-lock.json`,
`Cargo.lock`, `uv.lock` and `lake-manifest.json`. It lists each dependency and tells you whether
the library has a profile for its exact version.

- `covered`: the library has a published profile for this version, and the lock file confirms every
  condition of the profile.
- `conditional`: the library has a published profile, but the lock file does not record some of its
  conditions, for example the version of Node.js. fvdep prints them after `assumes:`.
- `not covered`: the library has no profile for this version. If it has one for another version,
  fvdep suggests it.

The two numbers after `covered` or `conditional` count the proven operations and the size of the
package API that the profile lists. The scan does not change the directory and does not run code
from it.

To compare a profile with the real package on your machine, run `fvdep profile <profile> --check`
with an adapter. An adapter is a small program that calls the package. The directory `profiles` holds
one for each profile of the library. This comparison is test evidence, not a proof.

## Build a C library

A delivered module of shape `abi` can become a C library. Programs in other languages, for
example Rust, Python or Node.js, can then call the proven code.

1. Make sure that `fvdep status` shows the module as `DELIVERED`.
2. Build the library:

   ```sh
   fvdep build-lib base64.encode --out encode-lib
   ```

   Without `--out`, fvdep writes to `fvdep-build` in the project directory. If you give `--out`,
   its parent directory must exist.

The output directory then holds the header `fvdep_base64_encode.h`, the library
`libfvdep_base64_encode.so`, the shared helper `libfvdep_shim.so.1` and the build record
`fvdep-build.json`. Use one output directory for each module. The library needs the Lean runtime
`libleanshared.so` from your Lean installation: put that file beside the library, or add its
directory to the loader path. Load the library with the normal loader. Use the helper from the
output directory and the runtime file that the command names, and do not replace either file. Use
no other Lean runtime, and no Lean code in the same process except fvdep C libraries. The command
prints the path of the runtime, these host conditions and the parts that the C library trusts in
addition to the proof, such as the C build tools.

### Use the library from another language

The directory `examples/bindings` holds an example binding for Python, Node.js and Rust. Each
binding loads the four base64 libraries of `examples/launch` and gives one call for each library.
The call takes bytes and returns bytes. For a decoder, it returns no result when the input is not
valid base64. The libraries of `examples/arrays` have the same calls and work with the same
bindings. They need much less time and memory for large inputs. Each binding also holds a test
program and an adapter for `fvdep check`.

- Python (`examples/bindings/python`) needs Python 3.14 or later. In `fvdep_base64.py`,
  `Module(path).call(data)` calls one library.
- Node.js (`examples/bindings/node`) needs Node.js 26 or later and the Koffi package. Run
  `pnpm install` in that directory first. In `fvdep_base64.mjs`, `load(path).call(bytes)` calls
  one library.
- Rust (`examples/bindings/rust`) is a crate without dependencies that links the four libraries.
  Before you run `cargo build`, set `FVDEP_LIB_DIRS` to the output directories, separated by `:`,
  and `FVDEP_RUNTIME_DIR` to the directory of `libleanshared.so`. `call(op, input)` calls one
  library. The first call also starts the four libraries.

A binding is glue code. The proof covers the Lean implementation. fvdep trusts the C shim, the C
build and the binding without a proof. fvdep's own tests compare each binding with an independent
base64 reference and with the specification.

## Build a WebAssembly module

Delivered modules of shape `abi` can also become one WebAssembly module. It runs in browsers and in
Node.js, and it needs no Lean runtime.

1. Make sure that `fvdep status` shows each module as `DELIVERED`.
2. Build the module. Give the build a name when it holds more than one operation:

   ```sh
   fvdep build-wasm base64.encode base64.decode --name base64 --out web
   ```

The directory `web` then holds the module `base64.wasm`, the JavaScript loader `base64.mjs`, its
types `base64.d.mts` and the build record `base64.wasm.json`. In Node.js:

```js
import { readFileSync } from "node:fs";
import { instantiate } from "./web/base64.mjs";

const programs = instantiate(readFileSync("web/base64.wasm"));
console.log(programs["base64.encode"](new Uint8Array([77, 97, 110]))); // TWFu
```

The module imports nothing, so it reaches no file, no network and no clock. The proof covers the Lean
implementation. fvdep trusts the compilers, its own WebAssembly runtime, the loader and the engine
without a proof. The guide [`docs/webassembly.md`](docs/webassembly.md) shows the use in a browser,
the limits and the trusted parts.

## Free npm packages

fvdep makes free npm packages from proven programs of this library. The directory
[`packages`](packages) holds them:

- [`@veriformatics/regexp-escape`](packages/regexp-escape/README.md) escapes a string for a regular
  expression, as the standard function `RegExp.escape` does. You call it as you call the package
  `escape-string-regexp`.
- [`@veriformatics/base64`](packages/base64/README.md) encodes and decodes strict base64. It also
  has the form for web addresses.

These packages are not on npm yet: `@veriformatics/regexp-escape` and `@veriformatics/base64`.
`npm install` finds a package after its first release.

Each package holds its programs, their proofs and the build record. With them, you can check the
proofs and build the WebAssembly module again.

## Settings

- `FVDEP_LIBRARY_URL`: the library repository. The default is
  `https://github.com/veriformatics/fvdep`. A local repository path also works, for example when
  you work offline.
- `FVDEP_CACHE`: the directory for library snapshots and builds. The default is
  `$XDG_CACHE_HOME/fvdep`, or `~/.cache/fvdep` when `XDG_CACHE_HOME` is not set.
- The proof policy, in `fvdep.toml`: `proof = "required"` accepts only proven modules, and it is
  the default. `proof = "development"` also accepts a module that passed tests against its
  specification. fvdep never calls such a module delivered. `fvdep init --development` creates a
  project with this policy.
- `--project <dir>`: use the project in `<dir>`. Without it, fvdep uses the working directory, or
  the nearest directory above it, that holds `fvdep.toml`.

## Exit codes

- 0: the command did what you asked, and every module meets the proof policy.
- 1: a negative result, for example `NOT PROVEN` or a module that is not delivered.
- 2: the command could not run as asked, for example a usage error, a missing tool or a failed
  download.

## More documents

- [`docs/implementing.md`](docs/implementing.md): how to write an implementation and its proof.
- [`docs/adopting.md`](docs/adopting.md): how to use fvdep in the checks of your own repository.
- [`docs/webassembly.md`](docs/webassembly.md): how to use a proven implementation in JavaScript.
- [`docs/library.md`](docs/library.md): the names, types and versions in the library.
- [`docs/interface.md`](docs/interface.md): the exact behaviour of every command, the `--json` output
  and the file formats.
- [`docs/verification.md`](docs/verification.md): what is proven about fvdep itself, and what is not.
- [`docs/growth.md`](docs/growth.md): how new packages enter the library.

## Licence

Apache License 2.0 with LLVM exceptions. See `LICENSE`.
