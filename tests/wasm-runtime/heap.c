/* The C library's memory in the place of c/wasm/memory.c, so that the sanitizers see every block of
   the runtime. A block is freed with the size that was asked for, or the lane ends. */
#include <malloc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __SANITIZE_ADDRESS__
#include <sanitizer/common_interface_defs.h>
#else
#define __sanitizer_print_stack_trace() (void)0
#endif
#define free_sized fv_heap_free
#include <lean/config.h>
#undef LEAN_MIMALLOC
#include <lean/lean.h>

typedef lean_object fv_obj;

static _Noreturn void fv_heap_stop(const char *what, const char *file, int line) {
  fprintf(stderr, "%s:%d: %s\n", file, line, what);
  __sanitizer_print_stack_trace();
  abort();
}
#define FV_STOP() fv_heap_stop("the runtime stopped", __FILE__, __LINE__)

void fv_heap_free(void *block, size_t n) {
#ifdef __SANITIZE_ADDRESS__ /* it knows the size that was asked for */
  if (malloc_usable_size(block) != n)
    fv_heap_stop("a block is freed with another size", __FILE__, __LINE__);
#else
  (void)n;
#endif
  free(block);
}
/* lean.h's own checks of its arguments: on here, off in what is shipped. */
void lean_notify_assert(const char *file, int line, const char *condition) {
  fv_heap_stop(condition, file, line);
}
static void fv_constant_begin(void) {}
static void fv_constant_end(void) {}
