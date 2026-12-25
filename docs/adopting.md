# Use fvdep in the checks of your repository

This guide shows how a repository can run fvdep in its own checks, for example in continuous
integration. There are three ways to use fvdep there. You can use one of them alone.

| What your repository holds | What the check does | Section |
|---|---|---|
| A lock file | Tells you which dependencies fvdep covers, and when an update changes that | [Watch your dependencies](#watch-your-dependencies) |
| Your own implementation of an operation from the library | Proves it again after each change | [Check your implementation](#check-your-implementation) |
| Lean code that runs a specification | Confirms that your copy is the published one | [Keep a copy of a specification](#keep-a-copy-of-a-specification) |

The first two ways need the program `fvdep`. The third way needs no fvdep program.

## Get fvdep on the check machine

The check machine needs the programs that the [README](../README.md#what-you-need) lists. Only
`fvdep check` needs bubblewrap: `fvdep scan` and `fvdep outdated` run without it. The commands of
this guide also use `jq`.

Choose one commit of this repository and write it in your script. A fixed commit makes sure that
two runs of your check use the same fvdep.

```sh
FVDEP_COMMIT="<commit>"
git init -q fvdep
git -C fvdep fetch -q --depth 1 https://github.com/veriformatics/fvdep "$FVDEP_COMMIT"
git -C fvdep checkout -q FETCH_HEAD
(cd fvdep/tool && lake build)
export PATH="$PWD/fvdep/tool/.lake/build/bin:$PATH"
```

The first `lake` command installs the correct Lean version when `elan` is on the machine. The build
takes several minutes. Keep these directories in the cache of your check system, and use the commit
as the cache key:

- `~/.elan`: the Lean installation.
- `fvdep`: the program and its build.
- `~/.cache/fvdep`: the library snapshots and the results of builds that `fvdep check` can use again.

## Watch your dependencies

`fvdep scan` reads the lock files of one directory and tells you which dependencies have a profile
in the library. A profile tells you how one version of a package differs from its specification.

1. Record the covered dependencies in a file of your repository. If your lock files are in more than
   one directory, use one file for each directory.

   ```sh
   fvdep scan . --json > scan.json
   jq -r '.result.dependencies[]
     | select(.coverage == "covered" or .coverage == "conditional")
     | "\(.ecosystem):\(.package)@\(.resolved) \(.coverage) \(.operations.proven)/\(.operations.total)"' \
     scan.json | sort > fvdep-covered.txt
   ```

2. Read the profile of each dependency in the list. For example:

   ```sh
   fvdep show npm:base64-js@1.5.1
   ```

   The output names the operations that are proven, each place where the package differs from the
   specification, and the parts of the package that the profile does not cover. Make sure that your
   code does not depend on a difference.
3. In your check, make the list again and compare it with the file:

   ```sh
   fvdep scan . --json > scan.json
   jq -r '.result.dependencies[]
     | select(.coverage == "covered" or .coverage == "conditional")
     | "\(.ecosystem):\(.package)@\(.resolved) \(.coverage) \(.operations.proven)/\(.operations.total)"' \
     scan.json | sort | diff -u fvdep-covered.txt -
   ```

   `diff` returns 1 when the list changed. This occurs when you update a dependency to a version
   that has no profile, and when the library adds a profile for a version that you use. Read the
   changed lines, then record the new list.

`fvdep scan` returns 0 also when it finds no covered dependency. It returns 2 when it cannot read a
lock file or cannot get the library. A profile is about the package on its own. It says nothing about
how your program uses the package.

## Check your implementation

Use this way when your repository holds an implementation and its proof. The guide
[`implementing.md`](implementing.md) tells you how to write them.

1. Commit `fvdep.toml` and `fvdep.lock`. The first file pins the library commit. The second file
   records the last result for each module.
2. In your check, run:

   ```sh
   fvdep check
   ```

   The command proves each module again from your source files. It returns 0 only when every module
   meets the proof policy and 1 when a module does not. It does not change a file.
3. Run this command in a check that starts each day or each week, not for every change:

   ```sh
   fvdep outdated
   ```

   It tells you about new versions and about versions that the library retracted.

When a change does not touch the implementation, you can run `fvdep status` instead of
`fvdep check`. It compares your source files with `fvdep.lock` in less than one second, and it
builds nothing.

## Keep a copy of a specification

A specification is an ordinary Lean definition that you can run. If speed is not important, your
Lean program can use the specification itself. Then there is no second implementation to prove.

1. Copy the file of the specification and each library file that it imports. Keep their paths. For
   `base64.encode` 1.0.0, copy `Fvdep/Base64/Encode/V1_0_0.lean` and
   `Fvdep/Base64/Rfc4648/V1_0_0.lean`.
2. Record the SHA-256 checksum of each file and the commit that you copied from:

   ```sh
   sha256sum Fvdep/Base64/Encode/V1_0_0.lean Fvdep/Base64/Rfc4648/V1_0_0.lean > fvdep-copy.sha256
   ```

3. In your check, confirm that nobody changed the copies:

   ```sh
   sha256sum --check --quiet fvdep-copy.sha256
   ```

4. In a check that starts each day or each week, look for a notice about the version that you use:

   ```sh
   curl -sSf https://raw.githubusercontent.com/veriformatics/fvdep/main/lifecycle-v1.json -o lifecycle.json
   jq -e '.schema == 1 and (.operations | length) > 0' lifecycle.json
   jq -e '[.notices[] | select(.id == "base64.encode" and .version == "1.0.0")] == []' lifecycle.json
   ```

   The second command confirms that you received a complete document. The third command returns 1
   when the library retracted the version.

A published version never changes, so the checksum of its files stays the same. Your own Lean
version compiles the copy. The library's proofs about the specification hold for the Lean version
that the library uses.
