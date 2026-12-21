/* Fuzz target `sha512` (contract docs/contracts/U13-growth.md I3; residue `sha`): the Lean-free C
 * core over HACL* (c/fvdep_sha512_core.c), built with lowered limits (tools/fuzz.sh) so small inputs
 * reach the chunk loop. One input = a message: the core's digest equals HACL's own one-shot
 * composition (Hacl_Hash_SHA2_hash_512) over the same bytes; a mismatch aborts. */
#include "fvdep_sha512_core.h"

#include "Hacl_Hash_SHA2.h"

#include <stdlib.h>
#include <string.h>

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size > UINT32_MAX) return 0;
    uint8_t core[64], ref[64];
    fvdep_sha512_raw(core, data, size);
    Hacl_Hash_SHA2_hash_512(ref, (uint8_t *)data, (uint32_t)size);
    if (memcmp(core, ref, sizeof core) != 0) abort();
    return 0;
}
