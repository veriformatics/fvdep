import FvdepCore.Doc.Answer
import FvdepCore.Judge.Profile

/-! U7 Part B B·T: `fvdep trust` — T1's lines, rendered from the compiled-in verification profile
(never a live pin check, never `docs/verification-profile.json`), then each trusted residue with its
reason in plain words, in the ledger's order (T2: stage `coverage`'s `--trust` holds the ids = the
ledger's residue registry, in order, each reason one line of printable ASCII). Pure. -/

namespace FvdepCore.Trust

open FvdepCore.Judge FvdepCore.Evidence

/-- T2: each trusted residue (the ledger registry's id order) + its user-facing reason. -/
def residues : List (String × String) :=
  [("interpreter",
      "The layer that turns each planned step of a command into real file, process and stream " ++
        "operations. The proofs cover the plan; tests check these operations."),
    ("profile-table",
      "The implementation profile's table of allowed Lean syntax. It is reviewed data, not " ++
        "code: tests with accepted and refused modules check it, and a recorded digest detects " ++
        "a change."),
    ("lean-parser",
      "Lean's parser, and the fvdep helper program that runs it and converts its output for " ++
        "the profile check. fvdep trusts that the syntax it checks is the syntax Lean builds; " ++
        "tests cover the parse step and its limits."),
    ("runtime",
      "The Lean compiler and runtime. fvdep trusts that compiled code behaves as the checked " ++
        "definitions say."),
    ("os", "The operating system: its filesystem and its process semantics."),
    ("sha",
      "SHA-256 and SHA-512 from HACL*, whose C code is verified upstream for memory safety " ++
        "and correctness. fvdep's FFI wrappers around them are tested."),
    ("toml-parse",
      "The TOML parser of Lake, Lean's build tool, which reads project manifests. It is part " ++
        "of the Lean toolchain."),
    ("sys-shim",
      "The small C shim that makes fvdep's filesystem calls when it reads and writes project " ++
        "files, and its one-writer guard. Fault-injection and sanitizer tests check them."),
    ("lean-env",
      "The part of fvdep index that builds the library and reads its facts from Lean's " ++
        "environment. Tests check it."),
    ("literal",
      "The version string and the reasons on these lines. Build checks compare the version " ++
        "with the package metadata and these lines with fvdep's own ledger."),
    ("bwrap",
      "bubblewrap (bwrap), the sandbox that runs every build and check step. fvdep trusts how " ++
        "it reads its arguments and what each sandbox option does."),
    ("lean-toolchain",
      "Lean's parser, elaborator and exporter, run as processes for builds and exports. fvdep " ++
        "trusts their results as Lean reports them."),
    ("cache-fs",
      "The filesystem operations of fvdep's build cache: published entries, locks, pins and " ++
        "eviction. Tests check them."),
    ("kernels",
      "The three proof checkers: the Lean kernel, con-leche and NanoDa. A proof counts only " ++
        "when all three accept it, so one faulty checker cannot pass a proof alone."),
    ("export-parse",
      "How con-leche and NanoDa read the proof export. fvdep's own reader matches Lean's " ++
        "reader in tests; the readers of the other two checkers are trusted."),
    ("toolchain-install",
      "The installed Lean toolchain has not changed since fvdep last hashed all of its files, " ++
        "and it does not change during a command. Later commands check a file stamp, not the " ++
        "content; fvdep hashes the three checker binaries in each command that runs them."),
    ("kernel-steps",
      "The code that stages a proof export and runs the three checkers in the sandbox. Tests " ++
        "check it."),
    ("recheck-runner",
      "The code of fvaRecheck, a package that fvdep shares with fva. It stages the proof " ++
        "export, compares the pinned digests and starts the three checkers in turn. Tests " ++
        "check it; fvdep proves how it reads each checker's answer."),
    ("sandbox-spawn",
      "The C code that starts each sandbox process and closes inherited files, and fvdep's " ++
        "code that enforces the time limit. Tests check them."),
    ("step-helper",
      "fvdep-step, the small helper that runs inside each sandbox step, applies its limits and " ++
        "returns its outputs. Tests check it."),
    ("project-snapshot",
      "The code that reads a project's or a library's files once, without following links, " ++
        "before any build. Tests check it."),
    ("failure-bundle",
      "The code that picks the first error of a failed build step, with its file and line when " ++
        "it has them, or the tool's exit code when it reports no error, for the report. No " ++
        "verdict depends on it. Tests check it."),
    ("git",
      "git, which fetches library snapshots, reads earlier revisions, and reads, updates and " ++
        "clones fvdep-grow's repository, and fvdep's code that runs it under a time limit and " ++
        "stops it when fvdep is interrupted. fvdep trusts git's answers about a repository."),
    ("library-store",
      "The filesystem operations of fvdep's local library store: fetched snapshots, locks, " ++
        "the recorded head and the record of the update feed: the retraction notices seen and " ++
        "the time of the last successful fetch. Tests check them."),
    ("oracle-driver",
      "The generated programs that evaluate a spec or a profile's model in the sandbox: one " ++
        "answers the requests of fvdep oracle and of the differential checks of fvdep check, " ++
        "fvdep lock and fvdep upgrade; the other writes the sample inputs and model results of " ++
        "fvdep profile --check. Lean compiles and runs them; their answers are development " ++
        "evidence, not proof."),
    ("observe-driver",
      "The generated program that reads facts about a library from Lean's environment in the " ++
        "sandbox during admission. fvdep trusts the facts that Lean reports."),
    ("workflow-io",
      "The layer that turns each planned step of the project commands (fvdep init, check, " ++
        "lock, status, upgrade, outdated, fetch, list, show, brief, diff, build-lib, " ++
        "build-wasm, " ++
        "profile --check and scan) into real file, sandbox and process operations, the writer " ++
        "lock included. The proofs cover the plan; tests check these operations. fvdep trusts " ++
        "that the operating system releases the library store's lock when fvdep closes the " ++
        "lock file."),
    ("lock-receipts",
      "The receipts in fvdep.lock. fvdep status, fvdep build-lib and fvdep build-wasm trust " ++
        "that " ++
        "fvdep lock or fvdep upgrade wrote them after a passing check. The file format does " ++
        "not show where a receipt came from. fvdep check checks the modules again."),
    ("adapter-step",
      "The sandbox that runs your adapter program for differential evidence (fvdep check, fvdep " ++
        "lock, fvdep upgrade and fvdep profile --check). fvdep trusts that the project files do " ++
        "not change while it runs. Tests check the sandbox. Differential evidence is test " ++
        "evidence, never a delivery."),
    ("c-shim",
      "The small C layer that fvdep build-lib puts in each C library. It runs every call into " ++
        "Lean on one thread, copies the bytes in and out and turns errors into status codes. " ++
        "Tests check it; no proof covers it."),
    ("c-build",
      "The C compiler and linker of the Lean toolchain (leanc, clang and ld.lld) that fvdep " ++
        "build-lib runs on the proven code. fvdep checks their files against pinned digests " ++
        "and trusts that the library they build behaves as the C code says."),
    ("bindings",
      "The code that calls a C library from fvdep build-lib in another language: the Python, " ++
        "Node and Rust example bindings, and any binding that you write. It converts values to " ++
        "bytes and back. fvdep tests its example bindings against the spec; no proof covers a " ++
        "binding."),
    ("growth-io",
      "The layer that turns each planned step of fvdep-grow into real operations on its growth " ++
        "state directory: the state root, its lock files, the clocks, the free space, the " ++
        "staging and admission directories, the snapshot files, the files and the listings of " ++
        "its attempt directories, and the replace of state.json. Tests check it; no proof " ++
        "covers it."),
    ("http",
      "The program curl that fvdep-grow runs for each download from npm, ecosyste.ms, GitHub " ++
        "and the addresses that its user gives, and the servers that answer. fvdep-grow checks " ++
        "the status and the size of each answer and reads it as data; tests check the " ++
        "requests; no proof covers curl or the servers."),
    ("verdict-store",
      "The files in which fvdep admit keeps the accepted answers of the three checkers for " ++
        "later runs on this machine. fvdep proves that a file answers only for the same proof " ++
        "export, checker and settings; it trusts that nobody else wrote the file. fvdep check " ++
        "and fvdep lock do not read these files. Tests check it."),
    ("wasm-build",
      "The step in fvdep build-wasm from the proven code to a WebAssembly file. fvdep makes the " ++
        "C code of the parts of Lean's library that your programs use, takes from all the C " ++
        "code the definitions that your programs name, directly or through others, and " ++
        "compiles them with clang and wasm-ld of the Lean " ++
        "toolchain. fvdep checks the files of clang and wasm-ld against pinned digests. It " ++
        "trusts that the WebAssembly file behaves as the C code says. Proofs cover which code " ++
        "fvdep takes. The tests of fvdep run files built from its own examples, not your file."),
    ("wasm-runtime",
      "The small runtime that fvdep build-wasm puts in each WebAssembly file: memory, numbers, " ++
        "strings and arrays for compiled Lean code. Tests compare each function that your " ++
        "programs can call with Lean's own runtime. Lean proofs cover the results of the " ++
        "runtime's arithmetic on big numbers. Tests check the C code around it. The proofs do " ++
        "not cover the compiled WebAssembly file, the rest of the runtime or its limits."),
    ("wasm-loader",
      "The JavaScript file that fvdep build-wasm writes beside each WebAssembly file, and the " ++
        "browser or other engine that runs both files. The JavaScript file turns strings and " ++
        "bytes into the memory of the WebAssembly file and back. Tests check it in Node.js and " ++
        "in browsers; no proof covers it.")]

/-- T1: one kernel's line — its name, its command, its pinned SHA-256, deadline + threads. -/
def kernelLine (p : VProfile) (k : Kernel) : String :=
  let v := p.kernel k
  s!"kernel {kernelName k} {" ".intercalate (kernelArgv v.threads k)} sha256 {v.sha256} " ++
    s!"deadline {v.deadline} threads {v.threads}"

/-- T1: `fvdep trust`'s output for profile `p` (each line LF-ended). -/
def text (p : VProfile) : String :=
  String.join
    (([s!"Verification profile {p.id}",
            s!"toolchain {p.toolchain} {p.githash} fingerprint {p.fingerprint}"] ++
          kernels.map (kernelLine p) ++
          [s!"package fvaRecheck {p.recheck.tag} {p.recheck.commit}",
            s!"axioms {" ".intercalate p.allowlist}", s!"export format {p.exportFormat}",
            s!"implementation profile {FvdepCore.Profile.profileId} {p.implementationFreeze}",
            s!"opaques {" ".intercalate (p.opaques.map toString)}", s!"canaries {p.canaries}",
            s!"work {p.work}", "Trusted residue:"] ++
          residues.map fun r => r.1 ++ ": " ++ r.2).map
      (· ++ "\n"))

/-- Interface §6's `trust` result: the profile's persisted form (`docs/verification-profile.json`'s
object, U7 V2) + each trusted residue with its reason. -/
def result (p : VProfile) : List (String × FvdepCore.Json.Value) :=
  [("profile", p.toJson),
    ("residues", .arr (residues.map fun r => .obj [("id", .str r.1), ("reason", .str r.2)]))]

/-- J2's default `trust` result (the layout check's fallback). -/
def emptyResult : List (String × FvdepCore.Json.Value) :=
  [("profile", .null), ("residues", .arr [])]

/-- J2: `trust`'s envelope (no library snapshot read), behind the layout check. -/
def envelope (p : VProfile) : FvdepCore.Doc.Envelope :=
  FvdepCore.Doc.Answer.sealed emptyResult (FvdepCore.Doc.Answer.answerOf .trust .ok none (result p))

/-- `fvdep trust --json`. -/
def jsonPlan (p : VProfile) : Plan UInt32 := FvdepCore.Doc.Answer.document [] (envelope p)

/-- Human-facing usage text of `fvdep trust`. -/
def usage : String :=
  "Usage: fvdep trust [--json]\n\n" ++
    "Shows what fvdep trusts when it reports a result. First the verification profile:\n" ++
    "the Lean toolchain, the three proof checkers with their pinned digests, and the\n" ++
    "allowed axioms. Then each part of the system that fvdep does not prove, with the\n" ++
    "reason it is trusted.\n\n" ++
    "Options:\n" ++
    "  --json  Print the result as one JSON document (schema 1).\n" ++
    "  --help  Show this help.\n"

end FvdepCore.Trust
