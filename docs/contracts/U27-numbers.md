# U27 — The runtime's big numbers, proven in Lean (contract; agent-read)

On wasm32 every natural number above 2^31 - 1 + every integer outside -2^30 … 2^30 - 1 is a big number: the inline code of `lean.h` hands it to the runtime. Until here that arithmetic = C of fvdep's own (`c/wasm/number.c`), tested. This unit: written in Lean, proven, compiled by Lean like a program, its C kept in `c/wasm/`. Binding: `.agent/spec.md` Decisions (WebAssembly runtime, Self-verification scope), contract U21 W, S, T, contract U2 L; rulings `docs/rulings/U27.md`. Before the packages (U28): one runtime identity reaches a release.

Tiers: kernel = the functions + their claims (F, N, Z), the ledger's new entry (L), the maker of the C text (C); tested residue = the thin C layer (G: part of `wasm-runtime`); data = mutant table, pins, texts.

## F Form

- F1 A big number = an object of the runtime: tag `LeanMPZ`, a sign, one child = a byte array (`LeanScalarArray` of bytes): the amount in base 256, the lowest byte first. Lean's code sees byte arrays alone, never the object: `lean.h` asserts the array's tag in the lane that keeps its assertions.
- F2 `number b` = the sum of b[i] · 256^i. `Plain b` = the highest byte is not 0 (an empty array = 0 is plain).
- F3 Every live number object holds a plain array; its value is outside the small range of its type (natural: 0 … 2^31 - 1; integer: -2^30 … 2^30 - 1; on this machine's lane `lean.h`'s 64-bit ranges); a natural number has no sign; 0 is never an object. A sign on the amount 0 between two steps means nothing: the packing drops it. `==` + `<` of `lean.h` rest on this.
- F4 `Big` = an array with two proofs: plain, at most 2^31 - 16 bytes. The proofs vanish in the C → the function gets the array itself. The bound holds for every array in a memory of 2^31 bytes (its header + size word take 20). It bounds places, not counts of bits: those run to 2^34 → a count = a 64-bit word.

## N Functions over bytes (module `FvdepCore.Wasm.Number`; every argument a `Big`)

| function | result | premise beside the type |
| --- | --- | --- |
| `of room n` | plain, number = n | |
| `low a` | number a mod 2^64 | |
| `compare a b` | the `Ordering` of the numbers (in C: 0, 1, 2) | |
| `add a b` | plain, the sum | |
| `sub a b` | plain, the difference, 0 where b is larger | |
| `mul a b` | plain, the product | |
| `divide a b` | plain quotient + plain rest = `/` + `%` of `Nat` (a / 0 = 0, a % 0 = a) | |
| `up a s` | plain, number a · 2^s | s < 2^34 |
| `down a t` | plain, number a / 2^(number t), whatever the size of t | |
| `land`, `lor`, `xor` | plain, `&&&`, `|||`, `^^^` of `Nat` | |
| `log2 a`, `trailing a` | `Nat.log2`, `Nat.trailingZeros`, as a 64-bit word | |

- N1 A claim = one closed theorem per function, no other premise, the size of a machine word left open (32 or 64 bits), so that it covers the module + the lane of this machine.
- N2 A long division takes in each round a positive multiple of the divisor away, at most what is left, + adds the same multiple to the quotient; the multiple is guessed from the highest bytes, never above the true one (proven), and is 1 where the guess is 0. The loop's invariant travels as an argument without code → every function is total. How many rounds it takes = measured.
- N3 No constant that outlives a call, no function of Lean's library, + a closed list of the runtime's functions that each level may use: N = machine words, byte arrays, allocation, objects; Z = those + `Nat`'s `+ - * / % = <` (never its power, gcd, shifts: they come back to Z). A name outside the list → the maker refuses the module. A size handed to an allocation is a small number, or the allocation traps.

## Z Functions over numbers (same module; over `Nat`)

- Z1 `power a e m` = a ^ number e % m for every `Big` e, bits from the highest byte down (m = 0: a ^ number e; e = 0: 1 % m). `gcd a b` = `Nat.gcd a b`. `decimal s` for at most 2^31 - 16 bytes, each a digit `0` … `9`: the number that they spell, zeros in front + the empty text included.
- Z2 `signed x a` = -a where x, else a. For every sign + amount, both signs of 0 included: `iadd`, `isub`, `ineg`, `imul`, `itdiv`, `itmod`, `iediv`, `iemod` = `+`, `-`, `-`, `*`, `Int.tdiv`, `Int.tmod`, `Int.ediv`, `Int.emod` on the values, whatever sign the divisor has; `icompare` = their `Ordering`; `ilow x d` = the value mod 2^64.
- Z3 One function serves several of `lean.h`'s: the successor = `add`, an exact quotient = `divide` | `itdiv`, `Nat` → a narrow word = `low`, `Int` → a narrow word = `ilow`, an integer's trailing zeros = its amount's. The table in `docs/rulings/U27.md` names each of the 51 functions, its Lean function + who owns what.

## G The thin C layer (`c/wasm/number.c`; residue `wasm-runtime`: tested, not proven)

- G1 It owns the object's form, tag + sign, a machine word → bytes, small or object, packing, ownership, the traps. No arithmetic on digits, no sign rule, no decision on a value beside F3's.
- G2 Resource rules, no claims on numbers: a number shifted up by 2^34 or more → out of memory (0: `lean.h` answers itself); an ordinary power (modulus 0 included) whose exponent is an object: base 0 or 1 = itself, a larger one → out of memory; with a modulus every exponent runs. Out of memory = the trap of U21 W3.
- G3 Ownership as U21 W: arguments borrowed or owned as `lean.h` declares, a result owned; two objects may share a child (an integer + its negation), no one writes to a shared one.

## C The C text

- C1 `c/wasm/digits.c` = made, never edited, by `fvdep-dev wasm numbers` from the C that this build's Lake wrote for the module: U21's slicer picks what the listed functions reach, functions alone (a constant, a variable, a name outside N3's list = a refusal). Each definition keeps its bytes but for the names in the map (Lean name → its C name → `fv_num_<name>`, one to one, whole words alone); internal linkage by a macro that is put back after it; the hard diagnostics of U21 C2 stay on. It stands once, between `string.c` + `number.c`, in the product + in every lane.
- C2 `lake test`: the text made anew = the file; + a check of its own that reads the file back, undoes the names + finds each definition byte for byte in Lean's C. The lane `functions`: the `fv_num_` functions that the rest of the runtime names after preprocessing, addresses included, = the entries, for both word sizes.
- C3 The runtime's identity covers the text (U21 W6). A new Lean release: made anew, its difference read, every lane.

## L Ledger (contract U2, amended)

- L1 A third way to run: `CompiledSource` = {`text` = the shipped definition that holds the C, `module` = its Lean module}; its entries = the names in the text's own line `Entries: … .`, which C1 writes + C2 holds against the C that calls them, below the module's name. Checked (code `emitted`): a root reaches `text`; it names an entry; each entry is an owned definition + stands in a proven statement of a compiled row of that module (another entry that calls it does not stand in for that). The entries' closure = executed code, covered by those rows.
- L2 A row of such a module: `noCaller := "compiled"`, an empty path; its subject inside the closure, reached by no root, else a finding; a unit named for a subject that runs already = a finding too. It answers for its subject + for each entry that its statements name: coverage + L5's marks run over all of them.
- L3 The source rule (U2 L5) reads the module + what it imports like a shipped one: a compiler attribute there changes the code without a mark.
- L4 What no theorem says: that the text is Lean's C of the module (C2 tests it), that Lean's compiler + clang keep the meaning.

## W Lanes (contract U21 W7, unchanged in what they compare)

- W1 Every operation of the driver against Lean's own runtime, as before: the claims do not cover G, Lean's compiler, clang. The old C arithmetic goes: that runtime is the better oracle.
- W2 Mutants: one-line faults of the thin layer (one entry in the place of another among them), each found by a lane. A changed byte of the made text = C2's to find.
- W3 The checked lane looks at every number object where it is made: F3, tag, sign. Cases of their own: equal arguments, a shared child, a constant, both signs of 0, the bounds of G2, exponent 0, modulus 0 + 1, a shift down by an object.
- W4 Growth: none of the five trial modules (encode, decode, escape, semver, breadth) is more than 5 % larger than with the C arithmetic (commit `595e9475`), same recipe, same toolchain. Sizes + times = a record in `docs/rulings/U27.md`, no claim anywhere.

## O Words

- O1 `fvdep trust` + the guide: "Lean proofs cover the results of the runtime's arithmetic on big numbers. Tests check the C code around it. The proofs do not cover the compiled WebAssembly file, the rest of the runtime or its limits." No word of speed.
