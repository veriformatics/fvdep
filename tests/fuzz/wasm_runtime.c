/* Target wasm-runtime (contract docs/contracts/U21-wasm.md W7): one byte = the operation, the rest = what
 * it reads; the runtime of c/wasm + Lean's own (a shared object beside this binary) must write the same
 * transcript. The gate replays the corpus under gcc's sanitizers: tests/wasm-runtime/run.py. */
#include "../wasm-runtime/both.c"
#include <limits.h>
#include <unistd.h>

int LLVMFuzzerInitialize(int *argc, char ***argv) {
  char path[PATH_MAX + 32];
  ssize_t n = readlink("/proc/self/exe", path, PATH_MAX);
  (void)argc, (void)argv;
  if (n < 0) both_die("this binary has no path");
  path[n] = 0;
  strcpy(strrchr(path, '/') + 1, "wasm-runtime-reference.so");
  unsetenv("LEAN_ABORT_ON_PANIC"); /* set for the targets in Lean; here a panic goes on with a value */
  both_open(path);
  return 0;
}
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  if (size == 0) return -1;
  unsigned at = data[0] % driver_count();
  if (driver_heavy(at)) return -1;
  if (!both_equal(at, data + 1, size - 1)) abort();
  return 0;
}
