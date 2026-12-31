/* c/wasm/memory.c behind a checker: every block stands between marks, is filled when it is made + when
   it is freed, and is not used again before the case ends; then all of them are looked at. */
#define malloc fv_heap_malloc
#define free_sized fv_heap_free
#include "memory.c"
#undef malloc
#undef free_sized

typedef struct fv_mark {
  struct fv_mark *before; /* the block that was made before this one */
  uint32_t size, state, sign;
} fv_mark;
enum { FV_USED = 0x55736564, FV_FREED = 0x46726565, FV_SIGN = 0x5369676e, FV_TAIL = 8 };
static fv_mark *fv_all;
static uint32_t fv_faults;

/* Each number object where it is made (contract docs/contracts/U27-numbers.md F3): an array of bytes, the
   highest not 0, a value outside the small range (that of integers, the narrower one). */
#define FV_MADE_NUMBER(digits, negative) fv_look_at_number(digits, negative)
static void fv_look_at_number(lean_object *digits, bool negative) {
  size_t n = lean_sarray_size(digits);
  const uint8_t *p = lean_sarray_cptr(digits);
  uint64_t value = 0;
  if (lean_ptr_tag(digits) != LeanScalarArray || lean_ptr_other(digits) != 1 || n == 0 || p[n - 1] == 0)
    FV_STOP();
  for (size_t i = n < 8 ? n : 8; i > 0; i--) value = value << 8 | p[i - 1];
  uint64_t most = negative ? 0 - (uint64_t)LEAN_MIN_SMALL_INT : (uint64_t)LEAN_MAX_SMALL_INT;
  if (n <= 8 && value <= most) FV_STOP();
}

static unsigned char *fv_tail(fv_mark *m) { return (unsigned char *)(m + 1) + m->size; }
void *malloc(size_t n) {
  if (n > FV_LARGEST - 64) return 0;
  fv_mark *m = fv_heap_malloc(sizeof(fv_mark) + n + FV_TAIL);
  if (!m) return 0;
  if ((size_t)m % 8 != 4) FV_STOP();
  *m = (fv_mark){fv_all, (uint32_t)n, FV_USED, FV_SIGN};
  fv_all = m;
  memset(m + 1, 0xa5, n);
  memset(fv_tail(m), 0x7e, FV_TAIL);
  return m + 1;
}
void free_sized(void *block, size_t n) {
  fv_mark *m = (fv_mark *)block - 1;
  if (m->sign != FV_SIGN || m->state != FV_USED || m->size != n) FV_STOP();
  m->state = FV_FREED;
  memset(block, 0xdd, n);
}
/* 0 = nothing wrong; 1 = a mark is overwritten, 2 = a freed block is written, 4 = a block is lost
   (counted where no constant holds one). */
static uint32_t fv_look(bool constants) {
  uint32_t found = 0;
  for (fv_mark *m = fv_all; m; m = m->before) {
    if (m->sign != FV_SIGN) return 1;
    for (unsigned i = 0; i < FV_TAIL; i++)
      if (fv_tail(m)[i] != 0x7e) found |= 1;
    if (m->state == FV_USED && !constants) found |= 4;
    if (m->state == FV_FREED)
      for (uint32_t i = 0; i < m->size; i++)
        if (((unsigned char *)(m + 1))[i] != 0xdd) found |= 2;
  }
  fv_all = 0;
  return found;
}
