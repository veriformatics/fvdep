#include "fvdep_sha512_core.h"

#include "Hacl_Hash_SHA2.h"
#include "internal/Hacl_Hash_SHA2.h"

_Static_assert(FVDEP_SHA512_CHUNK % 128 == 0 && FVDEP_SHA512_CHUNK > 0,
               "chunks hand HACL whole blocks");
_Static_assert(FVDEP_SHA512_CHUNK <= UINT32_MAX && FVDEP_SHA512_ONESHOT_MAX <= UINT32_MAX,
               "HACL lengths are uint32_t");

/* Past the one-shot limit: Hacl_Hash_SHA2_hash_512's own steps (init, whole blocks, the last
 * partial block with the byte count as a 128-bit value, finish), the blocks fed in chunks. */
void fvdep_sha512_raw(uint8_t out[64], const uint8_t *in, size_t n) {
    if (n <= FVDEP_SHA512_ONESHOT_MAX) {
        Hacl_Hash_SHA2_hash_512(out, (uint8_t *)in, (uint32_t)n);
        return;
    }
    uint64_t st[8] = {0};
    size_t whole = n - n % 128;
    Hacl_Hash_SHA2_sha512_init(st);
    for (size_t off = 0; off < whole;) {
        size_t k = whole - off < FVDEP_SHA512_CHUNK ? whole - off : FVDEP_SHA512_CHUNK;
        Hacl_Hash_SHA2_sha512_update_nblocks((uint32_t)k, (uint8_t *)in + off, st);
        off += k;
    }
    Hacl_Hash_SHA2_sha512_update_last(FStar_UInt128_uint64_to_uint128((uint64_t)n),
                                      (uint32_t)(n % 128), (uint8_t *)in + whole, st);
    Hacl_Hash_SHA2_sha512_finish(st, out);
}
