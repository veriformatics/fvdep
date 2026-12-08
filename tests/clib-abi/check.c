/* Gate stage `clib-abi` (contract docs/contracts/U9-clib.md S8): c/clib/fvdep_glibc.h's hand-written
   glibc ABI vs the system headers under the host gcc. A storage size or alignment, a prototype or a
   constant that differs fails the compile, naming its row; a static initializer the shim relies on
   (its mutex, condition + once objects start zero) that is not all zero bytes exits 1, named. */
#define _GNU_SOURCE
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

#define FVDEP_GLIBC_SYSTEM
#include "fvdep_glibc.h"

#define STORAGE(fvdep, sys)                                                                  \
  _Static_assert(sizeof(fvdep) == sizeof(sys), "clib-abi: size of " #fvdep " != " #sys);     \
  _Static_assert(_Alignof(fvdep) == _Alignof(sys), "clib-abi: alignment of " #fvdep " != " #sys);
FVDEP_GLIBC_STORAGE(STORAGE)

#define FUNCTION(result, name, params)                                       \
  _Static_assert(__builtin_types_compatible_p(__typeof__(&name), result(*) params), \
                 "clib-abi: prototype of " #name);
FVDEP_GLIBC_FUNCTIONS(FUNCTION)

#define CONSTANT(fvdep, sys, value) \
  _Static_assert(fvdep == (value) && sys == (value), "clib-abi: constant " #fvdep " != " #sys);
FVDEP_GLIBC_CONSTANTS(CONSTANT)

#define ONE2(a, b) +1
#define ONE3(a, b, c) +1
enum {
  STORAGE_ROWS = 0 FVDEP_GLIBC_STORAGE(ONE2),
  FUNCTION_ROWS = 0 FVDEP_GLIBC_FUNCTIONS(ONE3),
  CONSTANT_ROWS = 0 FVDEP_GLIBC_CONSTANTS(ONE3)
};

static int zero(const void *p, size_t n, const char *what) {
  const unsigned char *b = p;
  for (size_t i = 0; i < n; i++) {
    if (b[i] != 0) {
      printf("clib-abi: %s is not all zero bytes (byte %zu)\n", what, i);
      return 1;
    }
  }
  return 0;
}

int main(void) {
  static const pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
  static const pthread_cond_t cond = PTHREAD_COND_INITIALIZER;
  static const pthread_once_t once = PTHREAD_ONCE_INIT;
  int bad = zero(&mutex, sizeof mutex, "PTHREAD_MUTEX_INITIALIZER") +
            zero(&cond, sizeof cond, "PTHREAD_COND_INITIALIZER") +
            zero(&once, sizeof once, "PTHREAD_ONCE_INIT");
  if (bad) return 1;
  printf("clib-abi: %d storage types, %d prototypes, %d constants, 3 initializers hold\n",
         STORAGE_ROWS, FUNCTION_ROWS, CONSTANT_ROWS);
  return 0;
}
