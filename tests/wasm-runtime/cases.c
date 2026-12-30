/* Case k of an operation: its bytes under a seed + what is kept of its transcript. The same in every
   build, so that a build of another word size or compiler can be held against the reference by
   numbers alone. */
#include <stddef.h>
#include <stdint.h>

enum { CASE_MOST = 1200, TEXT_ROOM = 1 << 18 };

static uint64_t case_mix(uint64_t x) { /* splitmix64 */
  x += 0x9e3779b97f4a7c15u;
  x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9u;
  x = (x ^ x >> 27) * 0x94d049bb133111ebu;
  return x ^ x >> 31;
}
/* Mostly more bytes than an operation reads; one case in eight runs out of them. */
static size_t case_bytes(uint32_t seed, unsigned operation, unsigned k, uint8_t *to) {
  uint64_t s = case_mix(case_mix(seed) ^ ((uint64_t)operation << 32 | k));
  size_t n = s % 8 ? 200 + (s >> 8) % (CASE_MOST - 200) : (s >> 8) % 40;
  for (size_t i = 0; i < n; i++) {
    if (i % 8 == 0) s = case_mix(s);
    to[i] = (uint8_t)(s >> 8 * (i % 8));
  }
  return n;
}
static uint32_t case_hash(const char *text, size_t n) { /* FNV-1a, folded */
  uint64_t h = 0xcbf29ce484222325u;
  for (size_t i = 0; i < n; i++) h = (h ^ (unsigned char)text[i]) * 0x100000001b3u;
  return (uint32_t)(h ^ h >> 32);
}
