/* Programs that stand in the place of proven ones, to try c/wasm/memory.c + entry.c from outside
   (`face.mjs`). It goes between the runtime + entry.c, as the C of the programs does. */

static fv_obj *face_bytes(size_t n, uint8_t first) { /* first, first + 1, … */
  fv_obj *a = lean_alloc_sarray(1, n, n);
  for (size_t i = 0; i < n; i++) lean_sarray_cptr(a)[i] = (uint8_t)(first + i);
  return a;
}
static size_t face_number(b_lean_obj_arg bytes) { /* four bytes, the low one first */
  size_t n = 0;
  for (size_t i = lean_sarray_size(bytes); i > 0; i--) n = n << 8 | lean_sarray_cptr(bytes)[i - 1];
  return n;
}
static fv_obj *face_some(fv_obj *value) {
  fv_obj *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, value);
  return some;
}

static fv_obj *face_echo(fv_obj *bytes) { return bytes; }
/* Refuses what starts with 'n'. */
static fv_obj *face_maybe(fv_obj *bytes) {
  if (lean_sarray_size(bytes) && lean_sarray_cptr(bytes)[0] == 'n') {
    lean_dec(bytes);
    return lean_box(0);
  }
  return face_some(bytes);
}

/* A constant of the start, + one that the first call makes, out of some work of its own. */
static fv_obj *face_fixed;
static uint32_t face_started; /* how often */
static void fv_start_constants(void) {
  fv_obj *waste = face_bytes(5000, 0);
  face_started++;
  face_fixed = face_bytes(300, 7);
  lean_dec(waste);
  lean_mark_persistent(face_fixed);
}
static fv_obj *face_constant(fv_obj *bytes) {
  lean_dec(bytes);
  return face_fixed;
}
static fv_obj *face_starts(fv_obj *bytes) {
  lean_dec(bytes);
  return face_bytes(1, (uint8_t)face_started);
}
/* Lets go of its input, then takes the same room again. */
static fv_obj *face_replace(fv_obj *bytes) {
  size_t n = lean_sarray_size(bytes);
  uint8_t first = lean_sarray_cptr(bytes)[0];
  lean_dec(bytes);
  return face_bytes(n, first);
}
static fv_obj *face_make(void) {
  fv_obj *list = lean_box(0);
  for (size_t i = 0; i < 2000; i++) { /* a constant of many blocks; half of the work is thrown away */
    lean_dec(face_bytes(24, (uint8_t)i));
    fv_obj *cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, face_bytes(8, (uint8_t)i));
    lean_ctor_set(cell, 1, list);
    list = cell;
  }
  return list;
}
static fv_obj *face_lazy;
static lean_once_cell_t face_cell = LEAN_ONCE_CELL_INITIALIZER;
/* The sum of all bytes of the lazy constant: 2,000 rows of 8. */
static fv_obj *face_once(fv_obj *bytes) {
  uint32_t sum = 0;
  lean_dec(bytes);
  for (fv_obj *l = lean_obj_once(&face_lazy, &face_cell, face_make); !lean_is_scalar(l); l = lean_ctor_get(l, 1))
    for (size_t i = 0; i < 8; i++) sum = sum * 31 + lean_sarray_cptr(lean_ctor_get(l, 0))[i];
  fv_obj *result = lean_alloc_sarray(1, 4, 4);
  memcpy(lean_sarray_cptr(result), &sum, 4);
  return result;
}

static fv_obj *face_stop(fv_obj *bytes) {
  (void)bytes;
  lean_internal_panic_unreachable();
}
static fv_obj *face_panic(fv_obj *bytes) {
  (void)bytes;
  lean_internal_panic("no");
}
static fv_obj *face_overflow(fv_obj *bytes) { /* a size past the machine's words */
  return lean_alloc_sarray(1, lean_sarray_size(bytes), SIZE_MAX);
}
/* Calls itself four billion times, with something to do after each call. */
__attribute__((noinline)) static uint32_t face_down(volatile uint32_t *above, uint32_t n) {
  volatile uint32_t here[16];
  if (n == UINT32_MAX) return n;
  for (size_t i = 0; i < 16; i++) here[i] = n + above[i & 7];
  return face_down(here, n + 1) + here[n & 15];
}
static fv_obj *face_deep(fv_obj *bytes) {
  volatile uint32_t top[16] = {0};
  return lean_box(face_down(top, (uint32_t)lean_sarray_size(bytes)));
}
static fv_obj *face_eat(fv_obj *bytes) { /* memory without end */
  (void)bytes;
  fv_obj *list = lean_box(0);
  for (;;) {
    fv_obj *cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, lean_alloc_sarray(1, 0, 1 << 24));
    lean_ctor_set(cell, 1, list);
    list = cell;
  }
}
/* One block of so many bytes, thrown away again. */
static fv_obj *face_take(fv_obj *bytes) {
  size_t n = face_number(bytes);
  lean_dec(lean_alloc_sarray(1, 0, n));
  return bytes;
}
/* Numbers at the end of the memory: 0 = 1 * 2^(2^40), 1 = 2^(2^31), 2 = the same modulo 0; 3 = the same
   modulo 5, 4 = 0 * 2^(2^34), 5 = 7 / 2^(2^34): these three have an answer, one byte. */
static fv_obj *face_far(fv_obj *bytes) {
  size_t which = face_number(bytes);
  fv_obj *shift = lean_uint64_to_nat((uint64_t)1 << (which ? 34 : 40)), *power = lean_uint64_to_nat((uint64_t)1 << 31);
  fv_obj *made = 0;
  lean_dec(bytes);
  switch (which) {
  case 0: made = lean_nat_shiftl(lean_box(1), shift); break;
  case 1: made = lean_nat_pow(lean_box(2), power); break;
  case 2: made = lean_nat_powmod(lean_box(2), power, lean_box(0)); break;
  case 3: made = lean_nat_powmod(lean_box(2), power, lean_box(5)); break;
  case 4: made = lean_nat_shiftl(lean_box(0), shift); break;
  default: made = lean_nat_shiftr(lean_box(7), shift);
  }
  fv_obj *answer = lean_byte_array_push(lean_alloc_sarray(1, 0, 1), lean_uint8_of_nat(made));
  lean_dec(made);
  lean_dec(shift);
  lean_dec(power);
  return answer;
}
/* A row of bytes, a text + an array of objects, each made longer one by one. */
static fv_obj *face_grow(fv_obj *bytes) {
  size_t n = face_number(bytes);
  fv_obj *a = lean_alloc_sarray(1, 0, 0), *b = lean_mk_empty_array_with_capacity(lean_box(0));
  fv_obj *s = lean_mk_string_unchecked("", 0, 0);
  for (size_t i = 0; i < n; i++) {
    a = lean_byte_array_push(a, (uint8_t)i);
    b = lean_array_push(b, lean_box(i));
    s = lean_string_push(s, 'a' + i % 26);
  }
  size_t whole = lean_sarray_size(a) + lean_array_size(b) + lean_string_len(s);
  lean_dec(a);
  lean_dec(b);
  lean_dec(s);
  memcpy(lean_sarray_cptr(bytes), &whole, lean_sarray_size(bytes));
  return bytes;
}
/* The memory asked for small blocks over + over: freed ones come back. */
static fv_obj *face_reuse(fv_obj *bytes) {
  size_t n = face_number(bytes);
  for (size_t i = 0; i < n; i++) lean_dec(face_bytes(i % 700, 1));
  return bytes;
}

/* The memory alone, for a model of it in JavaScript. */
#define FACE(name) __attribute__((export_name(#name)))
FACE(face_start) void face_start(void) { fv_memory_start(); }
FACE(face_malloc) void *face_malloc(size_t n) { return malloc(n); }
FACE(face_free) void face_free(void *block, size_t n) { free_sized(block, n); }
FACE(face_begin) void face_begin(void) { fv_constant_begin(); }
FACE(face_end) void face_end(void) { fv_constant_end(); }
FACE(face_forget) void face_forget(void) { fv_forget(); }
/* The four functions that a compiler may call by itself, reached as functions. */
static void *(*volatile face_copy)(void *restrict, const void *restrict, size_t) = memcpy;
static void *(*volatile face_move)(void *, const void *, size_t) = memmove;
static void *(*volatile face_set)(void *, int, size_t) = memset;
static int (*volatile face_compare)(const void *, const void *, size_t) = memcmp;
FACE(face_memcpy) void *face_memcpy(void *to, const void *from, size_t n) { return face_copy(to, from, n); }
FACE(face_memmove) void *face_memmove(void *to, const void *from, size_t n) { return face_move(to, from, n); }
FACE(face_memset) void *face_memset(void *to, int byte, size_t n) { return face_set(to, byte, n); }
FACE(face_memcmp) int face_memcmp(const void *a, const void *b, size_t n) { return face_compare(a, b, n); }
