/* Which functions of c/wasm ran: the module is compiled with -finstrument-functions, which calls the
   hook below at the start of every function, + run.py writes one row for each of them. */
#define COVER_ROW(function) {#function, (void *)function},
static const struct {
  const char *name;
  void *code;
} cover_rows[] = {
#include "cover-rows.h"
};
static uint8_t cover_seen[1 << 13]; /* by the function's place in the module's table */

#define COVER(name) __attribute__((export_name(#name), no_instrument_function))
/* Never inlined: this clang would add a function's place to an address of data at link time, a sum
   that a WebAssembly object cannot hold (it stores to another place). */
__attribute__((no_instrument_function, noinline)) void __cyg_profile_func_enter(void *function,
                                                                                void *from) {
  (void)from;
  if ((size_t)function < sizeof cover_seen) cover_seen[(size_t)function] = 1;
}
__attribute__((no_instrument_function)) void __cyg_profile_func_exit(void *function, void *from) {
  (void)function, (void)from;
}
COVER(cover_count) uint32_t cover_count(void) { return sizeof cover_rows / sizeof *cover_rows; }
COVER(cover_name) const char *cover_name(uint32_t at) { return cover_rows[at].name; }
COVER(cover_ran) uint32_t cover_ran(uint32_t at) { return cover_seen[(size_t)cover_rows[at].code]; }
