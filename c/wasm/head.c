/* fvdep's runtime for proven Lean programs in one WebAssembly module (contract
   docs/contracts/U21-wasm.md, W; residue `wasm-runtime`: tested, not proven).

   One text is compiled: head, memory, object, array, string, digits, number, then the C of the
   programs, then entry. digits = Lean's C of proven code. It defines what <lean/lean.h> declares +
   what Lean's C emitter writes, as far as a program that `fvdep check` accepts reaches it; a program
   that needs more is refused by name before anything is compiled. Its results + ownership = those of Lean's own runtime (src/runtime of the
   toolchain's commit): tests/wasm-runtime compares every function. Freestanding: no C library, no
   host function, no output. File-scope names start with `fv_`: none meets a name of the programs. */
#include <lean/config.h>
#undef LEAN_MIMALLOC
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wbuiltin-macro-redefined"
#undef __SIZEOF_INT128__ /* its arithmetic calls functions of a compiler library; lean.h has a way without */
#pragma clang diagnostic pop
#include <lean/lean.h>

typedef lean_object fv_obj;

#define FV_STOP() __builtin_trap()

/* With the bulk-memory instructions each of the first three bodies = one instruction. */
void *memcpy(void *restrict to, const void *restrict from, size_t n) {
  return __builtin_memcpy(to, from, n);
}
void *memmove(void *to, const void *from, size_t n) { return __builtin_memmove(to, from, n); }
void *memset(void *to, int byte, size_t n) { return __builtin_memset(to, byte, n); }
int memcmp(const void *a, const void *b, size_t n) {
  const unsigned char *x = a, *y = b;
  for (size_t i = 0; i < n; i++)
    if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
  return 0;
}
