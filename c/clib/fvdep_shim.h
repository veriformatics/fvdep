/* The shared helper's interface for the per-module stub (contract docs/contracts/U9-clib.md S1,
   S3): fixed for SONAME libfvdep_shim.so.1. */
#ifndef FVDEP_SHIM_H
#define FVDEP_SHIM_H

#include <lean/lean.h>

#define FVDEP_OK 0
#define FVDEP_REJECTED 1
#define FVDEP_ERR_INIT 2
#define FVDEP_ERR_ARG 3
#define FVDEP_ERR_NOMEM 4
#define FVDEP_ERR_FORKED 5

/* One module, owned by its stub: the initializer, the bound function (its argument owned), the
   result class (0 = ByteArray, 1 = Option ByteArray) + the helper's flag (the dispatcher's
   alone). */
struct fvdep_module {
  lean_object *(*init)(uint8_t);
  lean_object *(*fn)(lean_object *);
  int option;
  int initialized;
};

int fvdep_shim_init(const char *id, struct fvdep_module *m);
int fvdep_shim_call(const char *id, struct fvdep_module *m, const uint8_t *in, size_t in_len,
                    uint8_t **out, size_t *out_len);
void fvdep_shim_free(uint8_t *p);

#endif
