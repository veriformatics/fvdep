/* Lean FFI glue over c/fvdep_sha512_core.c (docs/contracts/U13-growth.md I3; residue `sha`): a
 * Lean byte array in, a 64-byte Lean byte array out; nothing allocates but the result. */
#include <lean/lean.h>

#include "fvdep_sha512_core.h"

/* sha512 : @& ByteArray → ByteArray */
LEAN_EXPORT lean_obj_res fvdep_sha512(b_lean_obj_arg input) {
    lean_object *out = lean_alloc_sarray(1, 64, 64);
    fvdep_sha512_raw(lean_sarray_cptr(out), lean_sarray_cptr(input), lean_sarray_size(input));
    return out;
}
