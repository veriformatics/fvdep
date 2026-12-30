/* Strings: UTF-8 bytes with a zero byte after them; `m_size` counts it, `m_length` = the characters.
   A place in a string = a number of bytes. A place that is no start of a character has a result too:
   Lean's definitions fix it, + the functions here follow them. */

static inline unsigned char *fv_chars(b_lean_obj_arg s) {
  return (unsigned char *)lean_to_string(s)->m_data;
}
static inline size_t fv_size(b_lean_obj_arg s) { return lean_string_size(s) - 1; }

/* The width of a character by its first byte (1 for a byte that starts none). */
static inline unsigned fv_width(unsigned char first) {
  if ((first & 0xe0) == 0xc0) return 2;
  if ((first & 0xf0) == 0xe0) return 3;
  if ((first & 0xf8) == 0xf0) return 4;
  return 1;
}
static inline bool fv_starts(unsigned char byte) { return (byte & 0xc0) != 0x80; }

/* The character at p, n > 0 bytes left: its width, 0 = no character in UTF-8 stands there. */
static unsigned fv_decode(const unsigned char *p, size_t n, uint32_t *c) {
  unsigned width = fv_width(p[0]);
  if (width == 1) {
    *c = p[0];
    return p[0] < 0x80;
  }
  if (width > n) return 0;
  uint32_t value = p[0] & (0x7fu >> width);
  for (unsigned i = 1; i < width; i++) {
    if ((p[i] & 0xc0) != 0x80) return 0;
    value = value << 6 | (p[i] & 0x3f);
  }
  *c = value;
  if (width == 2) return value >= 0x80 ? 2 : 0;
  if (width == 3) return value >= 0x800 && (value < 0xd800 || value > 0xdfff) ? 3 : 0;
  return value >= 0x10000 && value <= 0x10ffff ? 4 : 0;
}
static unsigned fv_encode(uint32_t c, unsigned char *p) {
  if (c < 0x80) {
    p[0] = (unsigned char)c;
    return 1;
  }
  unsigned width = c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
  for (unsigned i = width - 1; i > 0; i--, c >>= 6) p[i] = (unsigned char)(0x80 | (c & 0x3f));
  p[0] = (unsigned char)((0xf00u >> width & 0xf0) | c);
  return width;
}

/* ---- Making strings. */

LEAN_EXPORT lean_obj_res lean_mk_string_unchecked(char const *p, size_t n, size_t length) {
  fv_obj *s = lean_alloc_string(n + 1, n + 1, length);
  memcpy(fv_chars(s), p, n);
  fv_chars(s)[n] = 0;
  return s;
}
static fv_obj *fv_string_of(const unsigned char *p, size_t n) {
  size_t length = 0;
  for (size_t i = 0; i < n; i += fv_width(p[i])) length++;
  return lean_mk_string_unchecked((char const *)p, n, length);
}
LEAN_EXPORT lean_obj_res lean_string_from_utf8_unchecked(lean_obj_arg bytes) {
  fv_obj *s = fv_string_of(lean_sarray_cptr(bytes), lean_sarray_size(bytes));
  lean_dec(bytes);
  return s;
}
LEAN_EXPORT uint8_t lean_string_validate_utf8(b_lean_obj_arg bytes) {
  const unsigned char *p = lean_sarray_cptr(bytes);
  uint32_t c;
  for (size_t left = lean_sarray_size(bytes); left > 0;) {
    unsigned width = fv_decode(p, left, &c);
    if (width == 0) return 0;
    p += width;
    left -= width;
  }
  return 1;
}
LEAN_EXPORT lean_obj_res lean_string_to_utf8(lean_obj_arg s) {
  size_t n = fv_size(s);
  fv_obj *bytes = lean_alloc_sarray(1, n, n);
  memcpy(lean_sarray_cptr(bytes), fv_chars(s), n);
  lean_dec(s);
  return bytes;
}
LEAN_EXPORT lean_obj_res lean_string_mk(lean_obj_arg list) {
  unsigned char spelled[4];
  size_t n = 0, length = 0;
  for (fv_obj *l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1), length++)
    n += fv_encode(lean_unbox_uint32(lean_ctor_get(l, 0)), spelled);
  fv_obj *s = lean_alloc_string(n + 1, n + 1, length);
  unsigned char *to = fv_chars(s);
  for (fv_obj *l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1))
    to += fv_encode(lean_unbox_uint32(lean_ctor_get(l, 0)), to);
  *to = 0;
  lean_dec(list);
  return s;
}
LEAN_EXPORT lean_obj_res lean_string_of_usize(size_t value) {
  char digits[20], *p = digits + sizeof digits;
  do *--p = (char)('0' + value % 10);
  while (value /= 10);
  size_t n = (size_t)(digits + sizeof digits - p);
  return lean_mk_string_unchecked(p, n, n);
}

/* ---- Growing. */

static fv_obj *fv_copy_string(lean_obj_arg s, size_t room) {
  fv_obj *copy = lean_alloc_string(lean_string_size(s), room, lean_string_len(s));
  memcpy(fv_chars(copy), fv_chars(s), lean_string_size(s));
  lean_dec(s);
  return copy;
}
LEAN_EXPORT lean_obj_res lean_copy_string_nonlinear(lean_obj_arg s, size_t room) {
  return fv_copy_string(s, room);
}
/* s itself where nobody else holds it + `size` bytes fit, else a copy with twice the room. */
static fv_obj *fv_own_string(lean_obj_arg s, size_t size) {
  size_t room = lean_string_capacity(s);
  if (size > room) return fv_copy_string(s, lean_usize_mul_checked(size, 2));
  return lean_is_exclusive(s) ? s : fv_copy_string(s, room);
}
LEAN_EXPORT lean_obj_res lean_string_push_cold(lean_obj_arg s, uint32_t c) {
  size_t n = fv_size(s);
  s = fv_own_string(s, lean_usize_add_checked(n, 5));
  n += fv_encode(c, fv_chars(s) + n);
  fv_chars(s)[n] = 0;
  lean_to_string(s)->m_size = n + 1;
  lean_to_string(s)->m_length++;
  return s;
}
LEAN_EXPORT lean_obj_res lean_string_append(lean_obj_arg s, b_lean_obj_arg t) {
  size_t n = fv_size(s), m = fv_size(t), length = lean_string_len(s) + lean_string_len(t);
  size_t size = lean_usize_add_checked(n, m + 1);
  s = fv_own_string(s, size); /* t = s is no trouble: s is shared then */
  memcpy(fv_chars(s) + n, fv_chars(t), m);
  fv_chars(s)[n + m] = 0;
  lean_to_string(s)->m_size = size;
  lean_to_string(s)->m_length = length;
  return s;
}

/* ---- Comparing: by bytes, which is the order by characters. */

LEAN_EXPORT bool lean_string_eq_cold(b_lean_obj_arg s, b_lean_obj_arg t) {
  return memcmp(fv_chars(s), fv_chars(t), fv_size(s)) == 0;
}
LEAN_EXPORT uint8_t lean_string_compare(b_lean_obj_arg s, b_lean_obj_arg t) {
  return fv_order(fv_chars(s), fv_size(s), fv_chars(t), fv_size(t));
}
LEAN_EXPORT bool lean_string_lt(b_lean_obj_arg s, b_lean_obj_arg t) {
  return lean_string_compare(s, t) == 0;
}
/* n bytes of s from i on against n bytes of t from j on; the callers prove that they are there. */
static uint8_t fv_order_at(b_lean_obj_arg s, b_lean_obj_arg t, b_lean_obj_arg i, b_lean_obj_arg j,
                           b_lean_obj_arg n) {
  return fv_order(fv_chars(s) + lean_unbox(i), lean_unbox(n), fv_chars(t) + lean_unbox(j),
                  lean_unbox(n));
}
LEAN_EXPORT uint8_t lean_string_memcmp(b_lean_obj_arg s, b_lean_obj_arg t, b_lean_obj_arg i,
                                       b_lean_obj_arg j, b_lean_obj_arg n) {
  return fv_order_at(s, t, i, j, n) == 1;
}
LEAN_EXPORT uint8_t lean_string_memcmp_lt(b_lean_obj_arg s, b_lean_obj_arg t, b_lean_obj_arg i,
                                          b_lean_obj_arg j, b_lean_obj_arg n) {
  return fv_order_at(s, t, i, j, n) == 0;
}
LEAN_EXPORT uint8_t lean_string_memcmp_compare(b_lean_obj_arg s, b_lean_obj_arg t, b_lean_obj_arg i,
                                               b_lean_obj_arg j, b_lean_obj_arg n) {
  return fv_order_at(s, t, i, j, n);
}

/* ---- Places. */

/* The character at a place; false = none starts there. */
static bool fv_char_at(b_lean_obj_arg s, b_lean_obj_arg place, uint32_t *c) {
  size_t i = fv_word(place), n = fv_size(s);
  return i < n && fv_decode(fv_chars(s) + i, n - i, c) != 0;
}
LEAN_EXPORT uint32_t lean_string_utf8_get(b_lean_obj_arg s, b_lean_obj_arg place) {
  uint32_t c;
  return fv_char_at(s, place, &c) ? c : lean_char_default_value();
}
LEAN_EXPORT uint32_t lean_string_utf8_get_bang(b_lean_obj_arg s, b_lean_obj_arg place) {
  return lean_string_utf8_get(s, place); /* a panic gives the default character */
}
LEAN_EXPORT lean_obj_res lean_string_utf8_get_opt(b_lean_obj_arg s, b_lean_obj_arg place) {
  uint32_t c;
  if (!fv_char_at(s, place, &c)) return lean_box(0);
  fv_obj *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, lean_box_uint32(c));
  return some;
}
LEAN_EXPORT uint32_t lean_string_utf8_get_fast_cold(char const *p, size_t i, size_t n,
                                                    unsigned char first) {
  uint32_t c;
  (void)first;
  return fv_decode((const unsigned char *)p + i, n - i, &c) ? c : lean_char_default_value();
}
LEAN_EXPORT lean_obj_res lean_string_utf8_next(b_lean_obj_arg s, b_lean_obj_arg place) {
  size_t i = fv_word(place);
  unsigned width = i < fv_size(s) ? fv_width(fv_chars(s)[i]) : 1;
  return lean_nat_add(place, lean_box(width));
}
LEAN_EXPORT lean_obj_res lean_string_utf8_next_fast_cold(size_t i, unsigned char first) {
  return lean_box(i + fv_width(first));
}
LEAN_EXPORT lean_obj_res lean_string_utf8_prev(b_lean_obj_arg s, b_lean_obj_arg place) {
  size_t i = fv_word(place);
  if (i == 0 || i > fv_size(s)) return lean_nat_sub(place, lean_box(1));
  do i--;
  while (i > 0 && !fv_starts(fv_chars(s)[i]));
  return lean_box(i);
}
static bool fv_valid_place(b_lean_obj_arg s, size_t i) {
  size_t n = fv_size(s);
  return i == n || (i < n && fv_starts(fv_chars(s)[i]));
}
LEAN_EXPORT uint8_t lean_string_is_valid_pos(b_lean_obj_arg s, b_lean_obj_arg place) {
  return fv_valid_place(s, fv_word(place));
}
/* The part from `from` to `to`: empty where `from` starts no character, up to the end where `to`
   starts none. */
LEAN_EXPORT lean_obj_res lean_string_utf8_extract(b_lean_obj_arg s, b_lean_obj_arg from,
                                                  b_lean_obj_arg to) {
  size_t first = fv_word(from), end = fv_word(to), n = fv_size(s);
  if (first >= end || first >= n || !fv_starts(fv_chars(s)[first])) return fv_string_of(fv_chars(s), 0);
  if (!fv_valid_place(s, end)) end = n;
  return fv_string_of(fv_chars(s) + first, end - first);
}
LEAN_EXPORT lean_obj_res lean_string_utf8_extract_fast(b_lean_obj_arg s, b_lean_obj_arg from,
                                                       b_lean_obj_arg to) {
  size_t first = lean_unbox(from), end = lean_unbox(to);
  return fv_string_of(fv_chars(s) + first, first < end ? end - first : 0);
}
LEAN_EXPORT lean_obj_res lean_string_utf8_set(lean_obj_arg s, b_lean_obj_arg place, uint32_t c) {
  size_t i = fv_word(place), n = fv_size(s);
  if (i >= n || !fv_starts(fv_chars(s)[i])) return s;
  size_t after = i + fv_min(fv_width(fv_chars(s)[i]), n - i);
  unsigned char spelled[4];
  unsigned width = fv_encode(c, spelled);
  if (after - i == width && lean_is_exclusive(s)) {
    memcpy(fv_chars(s) + i, spelled, width);
    return s;
  }
  size_t size = i + width + (n - after) + 1;
  fv_obj *result = lean_alloc_string(size, size, lean_string_len(s));
  memcpy(fv_chars(result), fv_chars(s), i);
  memcpy(fv_chars(result) + i, spelled, width);
  memcpy(fv_chars(result) + i + width, fv_chars(s) + after, n - after + 1);
  lean_dec(s);
  return result;
}

/* MurmurHash2 for 64 bits (Austin Appleby, public domain) as Lean uses it. */
LEAN_EXPORT uint64_t lean_string_hash(b_lean_obj_arg s) {
  const uint64_t m = 0xc6a4a7935bd1e995u;
  const unsigned char *p = fv_chars(s);
  size_t n = fv_size(s);
  uint64_t hash = 11 ^ (n * m), part;
  for (; n >= 8; n -= 8, p += 8) {
    memcpy(&part, p, 8);
    part *= m;
    part ^= part >> 47;
    hash = (hash ^ part * m) * m;
  }
  if (n > 0) {
    part = 0;
    memcpy(&part, p, n);
    hash = (hash ^ part) * m;
  }
  hash = (hash ^ hash >> 47) * m;
  return hash ^ hash >> 47;
}
