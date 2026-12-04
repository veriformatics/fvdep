/* The per-module stub (contract docs/contracts/U9-clib.md S1, S3, S6, S7; residue `c-shim`):
   the module library's three exports, each a call into the shared helper with this module's
   initializer, bound function + result class. Parameters: -DFVDEP_M=<m> -DFVDEP_FN=<bound symbol>
   -DFVDEP_INIT=<initializer> -DFVDEP_OPTION=<0 | 1> -DFVDEP_SHIM_ID="<id>". */
#include "fvdep_shim.h"

#if !defined(FVDEP_M) || !defined(FVDEP_FN) || !defined(FVDEP_INIT) || \
    !defined(FVDEP_OPTION) || !defined(FVDEP_SHIM_ID)
#error "fvdep_stub.c needs FVDEP_M, FVDEP_FN, FVDEP_INIT, FVDEP_OPTION + FVDEP_SHIM_ID"
#endif

#define FVDEP_API __attribute__((visibility("default")))
#define FVDEP_CAT2(a, b) a##b
#define FVDEP_CAT(a, b) FVDEP_CAT2(a, b)

lean_object *FVDEP_FN(lean_object *);
lean_object *FVDEP_INIT(uint8_t);

static struct fvdep_module module = {FVDEP_INIT, FVDEP_FN, FVDEP_OPTION, 0};

FVDEP_API int FVDEP_CAT(fvdep_call_, FVDEP_M)(const uint8_t *in, size_t in_len, uint8_t **out,
                                              size_t *out_len) {
  return fvdep_shim_call(FVDEP_SHIM_ID, &module, in, in_len, out, out_len);
}

FVDEP_API int FVDEP_CAT(fvdep_init_, FVDEP_M)(void) {
  return fvdep_shim_init(FVDEP_SHIM_ID, &module);
}

FVDEP_API void FVDEP_CAT(fvdep_free_, FVDEP_M)(uint8_t *p) { fvdep_shim_free(p); }
