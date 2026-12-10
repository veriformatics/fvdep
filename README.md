# fvdep

fvdep is a library of formal specifications for popular dependencies, and a tool that checks an
implementation against one of them. A module is delivered only when a machine-checked proof shows
that the implementation equals its specification.

The library holds the specifications in Lean 4. You write the implementation and its proof in Lean.

## What you need

- Linux on x86-64.
- Lean 4.35.0, installed with [elan](https://github.com/leanprover/elan). The release includes the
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

The last command prints `fvdep 0.1.0`. The build puts three programs in `tool/.lake/build/bin/`:
`fvdep`, `fvdep-step` and `fvdep-parse`. Keep them in the same directory. To run `fvdep` from
anywhere, add that directory to your `PATH`.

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

   `fvdep list` also lists the package profiles. A package profile describes one version of a real
   package, for example an npm package, and the places where it differs from the specification. To
   read one, run `fvdep show` with a profile id from the list.

3. Get the starting files for that operation:

   ```sh
   fvdep brief base64.encode
   ```

   The output gives the rules for implementation files, a template for `Proof.lean` and the entry
   to add to `fvdep.toml`.
4. Write the implementation and the proof, and add the entry to `fvdep.toml`.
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
valid base64. Each binding also holds a test program and an adapter for `fvdep check`.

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

## Settings

- `FVDEP_LIBRARY_URL`: the library repository. The default is
  `https://github.com/veriformatics/fvdep`. A local repository path also works, for example when
  you work offline.
- `FVDEP_CACHE`: the directory for library snapshots and builds. The default is
  `$XDG_CACHE_HOME/fvdep`, or `~/.cache/fvdep` when `XDG_CACHE_HOME` is not set.
- `--project <dir>`: use the project in `<dir>`. Without it, fvdep uses the working directory, or
  the nearest directory above it, that holds `fvdep.toml`. `build-lib` does not take this option.

## Exit codes

- 0: the command did what you asked, and every module meets the proof policy.
- 1: a negative result, for example `NOT PROVEN` or a module that is not delivered.
- 2: the command could not run as asked, for example a usage error, a missing tool or a failed
  download.

## Licence

Apache License 2.0 with LLVM exceptions. See `LICENSE`.
