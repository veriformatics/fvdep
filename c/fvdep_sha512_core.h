/* SHA-512 over HACL*'s verified C, free of the Lean runtime so a sanitizer harness can drive it
 * (docs/contracts/U13-growth.md I3 + A5: an npm archive's integrity; residue `sha`). The Lean
 * glue is c/fvdep_sha512.c. */
#ifndef FVDEP_SHA512_CORE_H
#define FVDEP_SHA512_CORE_H

#include <stddef.h>
#include <stdint.h>

/* Every HACL length is a uint32_t: up to the one-shot limit an input takes HACL's own composition
 * (Hacl_Hash_SHA2_hash_512), above it block-aligned chunks below 2^32 bytes. SHA-512 counts the
 * length in 128 bits, so no input size is refused. Test builds lower both limits to drive the
 * chunk loop with small inputs. */
#ifndef FVDEP_SHA512_ONESHOT_MAX
#define FVDEP_SHA512_ONESHOT_MAX ((size_t)UINT32_MAX)
#endif
#ifndef FVDEP_SHA512_CHUNK
#define FVDEP_SHA512_CHUNK ((size_t)UINT32_MAX - 127) /* largest multiple of 128 below 2^32 */
#endif

/* SHA-512 of `in[0, n)` into `out`. */
void fvdep_sha512_raw(uint8_t out[64], const uint8_t *in, size_t n);

#endif
