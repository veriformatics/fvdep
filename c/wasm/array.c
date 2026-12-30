/* Arrays of objects, arrays of bytes. An owned array that nobody else holds is changed in place. */

/* A natural number as a machine word; a bigger one = the largest word: no array is that long. */
static size_t fv_word(b_lean_obj_arg n) { return lean_is_scalar(n) ? lean_unbox(n) : SIZE_MAX; }
static size_t fv_word_own(lean_obj_arg n) {
  size_t word = fv_word(n);
  lean_dec(n);
  return word;
}
static inline size_t fv_min(size_t a, size_t b) { return a < b ? a : b; }

/* An index out of bounds is a panic: the default value, the array as it was. */
LEAN_EXPORT lean_obj_res lean_array_get_panic(lean_obj_arg value) { return value; }
LEAN_EXPORT lean_obj_res lean_array_set_panic(lean_obj_arg a, lean_obj_arg value) {
  lean_dec(value);
  return a;
}

LEAN_EXPORT fv_obj *lean_array_mk(lean_obj_arg list) {
  size_t n = 0;
  for (fv_obj *l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) n++;
  fv_obj *a = lean_alloc_array(n, n), **to = lean_array_cptr(a);
  for (fv_obj *l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
    *to = lean_ctor_get(l, 0);
    lean_inc(*to++);
  }
  lean_dec(list);
  return a;
}
LEAN_EXPORT fv_obj *lean_array_to_list(lean_obj_arg a) {
  fv_obj *list = lean_box(0);
  for (size_t i = lean_array_size(a); i > 0; i--) {
    fv_obj *head = lean_array_cptr(a)[i - 1], *cell = lean_alloc_ctor(1, 2, 0);
    lean_inc(head);
    lean_ctor_set(cell, 0, head);
    lean_ctor_set(cell, 1, list);
    list = cell;
  }
  lean_dec(a);
  return list;
}
LEAN_EXPORT fv_obj *lean_mk_array(lean_obj_arg count, lean_obj_arg value) {
  size_t n = fv_word_own(count);
  fv_obj *a = lean_alloc_array(n, n), **to = lean_array_cptr(a);
  for (size_t i = 0; i < n; i++) to[i] = value;
  if (n == 0) lean_dec(value);
  else if (n > 1) lean_inc_n(value, n - 1);
  return a;
}
static fv_obj *fv_copy_array(lean_obj_arg a, size_t room) {
  size_t n = lean_array_size(a);
  fv_obj *copy = lean_alloc_array(n, room);
  fv_obj **from = lean_array_cptr(a), **to = lean_array_cptr(copy);
  if (lean_is_exclusive(a)) { /* its elements move */
    memcpy(to, from, n * sizeof *to);
    lean_free_object(a);
  } else {
    for (size_t i = 0; i < n; i++) {
      to[i] = from[i];
      lean_inc(to[i]);
    }
    lean_dec(a);
  }
  return copy;
}
static size_t fv_more_room(size_t room) {
  return lean_usize_mul_checked(lean_usize_add_checked(room, 1), 2);
}
LEAN_EXPORT lean_obj_res lean_copy_expand_array_nonlinear(lean_obj_arg a, bool expand) {
  size_t room = lean_array_capacity(a);
  return fv_copy_array(a, expand ? fv_more_room(room) : room);
}
LEAN_EXPORT fv_obj *lean_array_push(lean_obj_arg a, lean_obj_arg value) {
  size_t n = lean_array_size(a), room = lean_array_capacity(a);
  if (n == room) a = fv_copy_array(a, fv_more_room(room));
  else if (!lean_is_exclusive(a)) a = fv_copy_array(a, room);
  lean_array_cptr(a)[n] = value;
  lean_to_array(a)->m_size = n + 1;
  return a;
}

/* ---- Arrays of bytes. */

static fv_obj *fv_copy_bytes(lean_obj_arg a, size_t room) {
  unsigned each = lean_sarray_elem_size(a);
  size_t n = lean_sarray_size(a);
  fv_obj *copy = lean_alloc_sarray(each, n, room);
  memcpy(lean_sarray_cptr(copy), lean_sarray_cptr(a), each * n);
  lean_dec(a);
  return copy;
}
LEAN_EXPORT lean_obj_res lean_copy_sarray_nonlinear(lean_obj_arg a, size_t room) {
  return fv_copy_bytes(a, room);
}
/* a itself where nobody else holds it + n elements fit, else a copy, with twice the room unless
   `exact`. */
static fv_obj *fv_own_bytes(lean_obj_arg a, size_t n, bool exact) {
  size_t room = lean_sarray_capacity(a);
  if (n > room) return fv_copy_bytes(a, exact ? n : lean_usize_mul_checked(n, 2));
  return lean_is_exclusive(a) ? a : fv_copy_bytes(a, room);
}
LEAN_EXPORT lean_obj_res lean_byte_array_mk(lean_obj_arg a) {
  size_t n = lean_array_size(a);
  fv_obj *bytes = lean_alloc_sarray(1, n, n);
  for (size_t i = 0; i < n; i++)
    lean_sarray_cptr(bytes)[i] = (uint8_t)lean_unbox(lean_array_cptr(a)[i]);
  lean_dec(a);
  return bytes;
}
LEAN_EXPORT lean_obj_res lean_byte_array_data(lean_obj_arg bytes) {
  size_t n = lean_sarray_size(bytes);
  fv_obj *a = lean_alloc_array(n, n);
  for (size_t i = 0; i < n; i++) lean_array_cptr(a)[i] = lean_box(lean_sarray_cptr(bytes)[i]);
  lean_dec(bytes);
  return a;
}
LEAN_EXPORT lean_obj_res lean_byte_array_push(lean_obj_arg a, uint8_t byte) {
  size_t n = lean_sarray_size(a);
  a = fv_own_bytes(a, n + 1, false);
  lean_sarray_cptr(a)[n] = byte;
  lean_to_sarray(a)->m_size = n + 1;
  return a;
}
/* `count` bytes of `source` from `from` on, written over `target` from `at` on + past its end;
   what `source` does not have is left out, + `at` past the end of `target` = its end. */
LEAN_EXPORT lean_obj_res lean_byte_array_copy_slice(b_lean_obj_arg source, lean_obj_arg from,
                                                    lean_obj_arg target, lean_obj_arg at,
                                                    lean_obj_arg count, uint8_t exact) {
  size_t have = lean_sarray_size(source), old = lean_sarray_size(target);
  size_t first = fv_word_own(from), place = fv_min(fv_word_own(at), old), n = fv_word_own(count);
  if (first >= have) return target;
  n = fv_min(n, have - first);
  size_t end = lean_usize_add_checked(place, n), size = end > old ? end : old;
  fv_obj *result = fv_own_bytes(target, size, exact);
  memcpy(lean_sarray_cptr(result) + place, lean_sarray_cptr(source) + first, n);
  lean_to_sarray(result)->m_size = size;
  return result;
}
LEAN_EXPORT bool lean_sarray_eq_cold(b_lean_obj_arg a, b_lean_obj_arg b) {
  size_t n = lean_sarray_elem_size(a) * lean_sarray_size(a);
  return memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), n) == 0;
}

/* The order of two rows of bytes as Lean's `Ordering`: 0 = less, 1 = equal, 2 = greater. */
static uint8_t fv_order(const void *a, size_t n, const void *b, size_t m) {
  int first = memcmp(a, b, fv_min(n, m));
  if (first != 0) return first < 0 ? 0 : 2;
  return n < m ? 0 : n == m ? 1 : 2;
}
LEAN_EXPORT uint8_t lean_byte_array_compare(b_lean_obj_arg a, b_lean_obj_arg b) {
  return fv_order(lean_sarray_cptr(a), lean_sarray_size(a), lean_sarray_cptr(b),
                  lean_sarray_size(b));
}
LEAN_EXPORT bool lean_byte_array_lt(b_lean_obj_arg a, b_lean_obj_arg b) {
  return lean_byte_array_compare(a, b) == 0;
}

/* The bytes of a `ByteSlice`: the whole, the first place, the place after the last. */
typedef struct {
  const unsigned char *p;
  size_t n;
} fv_slice;

static fv_slice fv_slice_of(b_lean_obj_arg slice, const unsigned char *whole) {
  size_t first = lean_unbox(lean_ctor_get(slice, 1)), end = lean_unbox(lean_ctor_get(slice, 2));
  return (fv_slice){whole + first, end - first};
}
LEAN_EXPORT uint8_t lean_byteslice_beq(b_lean_obj_arg a, b_lean_obj_arg b) {
  fv_slice x = fv_slice_of(a, lean_sarray_cptr(lean_ctor_get(a, 0)));
  fv_slice y = fv_slice_of(b, lean_sarray_cptr(lean_ctor_get(b, 0)));
  return x.n == y.n && memcmp(x.p, y.p, x.n) == 0;
}
