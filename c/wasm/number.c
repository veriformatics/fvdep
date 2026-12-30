/* Natural numbers + integers past the small range (above 2^31 - 1 | outside -2^30 … 2^30 - 1): digits
   of 32 bits, the lowest first, the highest never 0. A number that fits the small range is never
   kept in this form: `==` on numbers rests on that. */

typedef uint32_t fv_digit;
typedef struct {
  fv_obj head;
  uint32_t negative, n;
  fv_digit digits[];
} fv_big;

/* What an operation reads. n = 0 is the number 0. */
typedef struct {
  const fv_digit *digits;
  size_t n;
  bool negative;
} fv_num;

/* A small number, spelled into `space`. */
static fv_num fv_small(uint64_t value, bool negative, fv_digit space[2]) {
  space[0] = (fv_digit)value;
  space[1] = (fv_digit)(value >> 32);
  return (fv_num){space, space[1] ? 2 : space[0] ? 1 : 0, negative};
}
static uint64_t fv_magnitude(int64_t value) {
  return value < 0 ? 0 - (uint64_t)value : (uint64_t)value;
}
static fv_num fv_num_of(const fv_big *a) { return (fv_num){a->digits, a->n, a->negative}; }
static fv_num fv_nat(b_lean_obj_arg a, fv_digit space[2]) {
  if (lean_is_scalar(a)) return fv_small(lean_unbox(a), false, space);
  return fv_num_of((fv_big *)a);
}
static fv_num fv_int(b_lean_obj_arg a, fv_digit space[2]) {
  if (!lean_is_scalar(a)) return fv_num_of((fv_big *)a);
  int64_t value = lean_scalar_to_int(a);
  return fv_small(fv_magnitude(value), value < 0, space);
}

/* Room for n digits, their values not set. Below 2^27 digits a number of bits fits 32 bits; a longer
   number ends the module, as one that finds no memory. */
static fv_big *fv_room(size_t n) {
  if (n >= (size_t)1 << 27) lean_internal_panic_out_of_memory();
  fv_big *a = (fv_big *)lean_alloc_small_object((unsigned)(sizeof(fv_big) + n * sizeof(fv_digit)));
  lean_set_st_header((fv_obj *)a, LeanMPZ, 0);
  a->negative = 0;
  a->n = (uint32_t)n;
  return a;
}
static void fv_free_big_number(fv_big *a) { lean_free_small_object((fv_obj *)a); }
static fv_big *fv_copy_of(fv_num a, bool negative) {
  fv_big *copy = fv_room(a.n);
  memcpy(copy->digits, a.digits, a.n * sizeof(fv_digit));
  copy->negative = negative;
  return copy;
}
static uint64_t fv_low(fv_num a) {
  return (a.n > 0 ? a.digits[0] : 0) | (uint64_t)(a.n > 1 ? a.digits[1] : 0) << 32;
}
static void fv_trim(fv_big *a) {
  while (a->n > 0 && a->digits[a->n - 1] == 0) a->n--;
}
/* The one form of a result: small where it fits. */
static fv_obj *fv_as_nat(fv_big *a) {
  fv_trim(a);
  uint64_t value = fv_low(fv_num_of(a));
  if (a->n > 2 || value > LEAN_MAX_SMALL_NAT) return (fv_obj *)a;
  fv_free_big_number(a);
  return lean_box((size_t)value);
}
static fv_obj *fv_as_int(fv_big *a) {
  fv_trim(a);
  uint64_t value = fv_low(fv_num_of(a));
  uint64_t most = a->negative ? 0 - (uint64_t)LEAN_MIN_SMALL_INT : (uint64_t)LEAN_MAX_SMALL_INT;
  if (a->n > 2 || value > most) return (fv_obj *)a;
  int small = a->negative ? (int)-(int64_t)value : (int)value;
  fv_free_big_number(a);
  return lean_int64_to_int(small);
}

/* ---- Digits. */

/* The amounts, without a sign. */
static int fv_compare(fv_num a, fv_num b) {
  if (a.n != b.n) return a.n < b.n ? -1 : 1;
  for (size_t i = a.n; i > 0; i--)
    if (a.digits[i - 1] != b.digits[i - 1]) return a.digits[i - 1] < b.digits[i - 1] ? -1 : 1;
  return 0;
}
static int fv_compare_signed(fv_num a, fv_num b) {
  if (a.negative != b.negative) return a.negative ? -1 : 1;
  return a.negative ? fv_compare(b, a) : fv_compare(a, b);
}
static fv_big *fv_sum(fv_num a, fv_num b) {
  if (a.n < b.n) {
    fv_num t = a;
    a = b;
    b = t;
  }
  fv_big *sum = fv_room(a.n + 1);
  uint64_t carry = 0;
  for (size_t i = 0; i < a.n; i++) {
    carry += (uint64_t)a.digits[i] + (i < b.n ? b.digits[i] : 0);
    sum->digits[i] = (fv_digit)carry;
    carry >>= 32;
  }
  sum->digits[a.n] = (fv_digit)carry;
  return sum;
}
/* a - b on the amounts, where a is not below b. */
static fv_big *fv_difference(fv_num a, fv_num b) {
  fv_big *difference = fv_room(a.n);
  uint64_t borrow = 0;
  for (size_t i = 0; i < a.n; i++) {
    uint64_t digit = (uint64_t)a.digits[i] - (i < b.n ? b.digits[i] : 0) - borrow;
    difference->digits[i] = (fv_digit)digit;
    borrow = digit >> 63;
  }
  return difference;
}
static fv_big *fv_sum_signed(fv_num a, fv_num b) {
  bool negative = a.negative;
  fv_big *result;
  if (a.negative == b.negative) {
    result = fv_sum(a, b);
  } else if (fv_compare(a, b) >= 0) {
    result = fv_difference(a, b);
  } else {
    result = fv_difference(b, a);
    negative = b.negative;
  }
  result->negative = negative;
  return result;
}
static fv_big *fv_product(fv_num a, fv_num b) {
  fv_big *product = fv_room(a.n + b.n);
  memset(product->digits, 0, (a.n + b.n) * sizeof(fv_digit));
  for (size_t j = 0; j < b.n; j++) {
    fv_digit *row = product->digits + j;
    uint64_t carry = 0;
    for (size_t i = 0; i < a.n; i++) {
      carry += (uint64_t)a.digits[i] * b.digits[j] + row[i];
      row[i] = (fv_digit)carry;
      carry >>= 32;
    }
    row[a.n] = (fv_digit)carry;
  }
  product->negative = a.negative != b.negative;
  return product;
}
static fv_big *fv_shift_up(fv_num a, size_t by) {
  size_t whole = by / 32;
  unsigned part = by % 32;
  fv_big *result = fv_room(a.n + whole + 1);
  memset(result->digits, 0, whole * sizeof(fv_digit));
  uint64_t carry = 0;
  for (size_t i = 0; i < a.n; i++) {
    carry |= (uint64_t)a.digits[i] << part;
    result->digits[whole + i] = (fv_digit)carry;
    carry >>= 32;
  }
  result->digits[whole + a.n] = (fv_digit)carry;
  return result;
}
static fv_big *fv_shift_down(fv_num a, size_t by) {
  size_t whole = by / 32;
  unsigned part = by % 32;
  if (whole >= a.n) return fv_room(0);
  fv_big *result = fv_room(a.n - whole);
  for (size_t i = whole; i < a.n; i++) {
    uint64_t two = a.digits[i] | (uint64_t)(i + 1 < a.n ? a.digits[i + 1] : 0) << 32;
    result->digits[i - whole] = (fv_digit)(two >> part);
  }
  return result;
}

typedef struct {
  fv_big *quotient, *rest;
} fv_division;

/* The amounts: a = quotient * b + rest, rest below b, b not 0 (Knuth, The Art of Computer
   Programming, volume 2, section 4.3.1, algorithm D). */
static fv_division fv_divide(fv_num a, fv_num b) {
  if (fv_compare(a, b) < 0) return (fv_division){fv_room(0), fv_copy_of(a, false)};
  if (b.n == 1) {
    fv_big *quotient = fv_room(a.n);
    uint64_t rest = 0;
    for (size_t i = a.n; i > 0; i--) {
      rest = rest << 32 | a.digits[i - 1];
      quotient->digits[i - 1] = (fv_digit)(rest / b.digits[0]);
      rest %= b.digits[0];
    }
    fv_digit space[2];
    return (fv_division){quotient, fv_copy_of(fv_small(rest, false, space), false)};
  }
  /* Both times a power of two, so that the highest bit of b is set. */
  unsigned by = (unsigned)__builtin_clz(b.digits[b.n - 1]);
  size_t n = b.n, places = a.n - b.n + 1;
  fv_big *over = fv_shift_up(a, by), *under = fv_shift_up(b, by), *quotient = fv_room(places);
  const fv_digit *y = under->digits;
  for (size_t j = places; j > 0; j--) {
    fv_digit *x = over->digits + (j - 1);
    uint64_t two = (uint64_t)x[n] << 32 | x[n - 1];
    uint64_t guess = two / y[n - 1], left = two % y[n - 1];
    while (guess >> 32 || guess * y[n - 2] > (left << 32 | x[n - 2])) {
      guess--;
      left += y[n - 1];
      if (left >> 32) break;
    }
    uint64_t borrow = 0; /* x = x - guess * y */
    for (size_t i = 0; i < n; i++) {
      borrow += guess * y[i];
      uint64_t digit = (uint64_t)x[i] - (fv_digit)borrow;
      x[i] = (fv_digit)digit;
      borrow = (borrow >> 32) + (digit >> 63);
    }
    uint64_t highest = (uint64_t)x[n] - borrow;
    x[n] = (fv_digit)highest;
    if (highest >> 63) { /* the guess was one too large: x = x + y */
      guess--;
      uint64_t carry = 0;
      for (size_t i = 0; i < n; i++) {
        carry += (uint64_t)x[i] + y[i];
        x[i] = (fv_digit)carry;
        carry >>= 32;
      }
      x[n] += (fv_digit)carry;
    }
    quotient->digits[j - 1] = (fv_digit)guess;
  }
  fv_big *rest = fv_shift_down((fv_num){over->digits, n, false}, by);
  fv_free_big_number(over);
  fv_free_big_number(under);
  return (fv_division){quotient, rest};
}
static fv_big *fv_quotient_of(fv_division d) {
  fv_free_big_number(d.rest);
  return d.quotient;
}
static fv_big *fv_rest_of(fv_division d) {
  fv_free_big_number(d.quotient);
  return d.rest;
}

/* The number of bits up to the highest one + the number of zeros below the lowest one. */
static size_t fv_bits(fv_num a) {
  return a.n ? 32 * a.n - (size_t)__builtin_clz(a.digits[a.n - 1]) : 0;
}
static fv_obj *fv_zeros(fv_num a) {
  if (a.n == 0) return lean_box(0);
  size_t i = 0;
  while (a.digits[i] == 0) i++;
  return lean_usize_to_nat(32 * i + (size_t)__builtin_ctz(a.digits[i]));
}

/* ---- Natural numbers. lean.h calls these where an operand or the result is not small. */

LEAN_EXPORT fv_obj *lean_big_uint64_to_nat(uint64_t value) {
  fv_digit space[2];
  return fv_as_nat(fv_copy_of(fv_small(value, false, space), false));
}
LEAN_EXPORT fv_obj *lean_big_usize_to_nat(size_t value) { return lean_big_uint64_to_nat(value); }

#define FV_NATS fv_digit space_a[2], space_b[2]; \
  fv_num x = fv_nat(a, space_a), y = fv_nat(b, space_b)

LEAN_EXPORT fv_obj *lean_nat_big_succ(fv_obj *a) { return lean_nat_big_add(a, lean_box(1)); }
LEAN_EXPORT fv_obj *lean_nat_big_add(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return fv_as_nat(fv_sum(x, y));
}
LEAN_EXPORT fv_obj *lean_nat_big_sub(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return fv_compare(x, y) < 0 ? lean_box(0) : fv_as_nat(fv_difference(x, y));
}
LEAN_EXPORT fv_obj *lean_nat_big_mul(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return fv_as_nat(fv_product(x, y));
}
LEAN_EXPORT fv_obj *lean_nat_overflow_mul(size_t a, size_t b) {
  fv_digit space_a[2], space_b[2];
  return fv_as_nat(fv_product(fv_small(a, false, space_a), fv_small(b, false, space_b)));
}
LEAN_EXPORT fv_obj *lean_nat_big_div(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return y.n == 0 ? lean_box(0) : fv_as_nat(fv_quotient_of(fv_divide(x, y)));
}
LEAN_EXPORT fv_obj *lean_nat_big_div_exact(fv_obj *a, fv_obj *b) { return lean_nat_big_div(a, b); }
LEAN_EXPORT fv_obj *lean_nat_big_mod(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return fv_as_nat(y.n == 0 ? fv_copy_of(x, false) : fv_rest_of(fv_divide(x, y)));
}
LEAN_EXPORT bool lean_nat_big_eq(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return fv_compare(x, y) == 0;
}
LEAN_EXPORT bool lean_nat_big_le(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return fv_compare(x, y) <= 0;
}
LEAN_EXPORT bool lean_nat_big_lt(fv_obj *a, fv_obj *b) {
  FV_NATS;
  return fv_compare(x, y) < 0;
}
#define FV_BITWISE(name, op) \
  LEAN_EXPORT fv_obj *name(fv_obj *a, fv_obj *b) { \
    FV_NATS; \
    size_t n = x.n > y.n ? x.n : y.n; \
    fv_big *result = fv_room(n); \
    for (size_t i = 0; i < n; i++) \
      result->digits[i] = (i < x.n ? x.digits[i] : 0) op (i < y.n ? y.digits[i] : 0); \
    return fv_as_nat(result); \
  }
FV_BITWISE(lean_nat_big_land, &)
FV_BITWISE(lean_nat_big_lor, |)
FV_BITWISE(lean_nat_big_xor, ^)
LEAN_EXPORT lean_obj_res lean_nat_big_shiftl(b_lean_obj_arg a, b_lean_obj_arg by) {
  fv_digit space[2];
  fv_num x = fv_nat(a, space);
  if (x.n == 0) return lean_box(0);
  if (!lean_is_scalar(by)) lean_internal_panic_out_of_memory();
  return fv_as_nat(fv_shift_up(x, lean_unbox(by)));
}
LEAN_EXPORT lean_obj_res lean_nat_big_shiftr(b_lean_obj_arg a, b_lean_obj_arg by) {
  fv_digit space[2];
  if (!lean_is_scalar(by)) return lean_box(0); /* no number has so many bits */
  return fv_as_nat(fv_shift_down(fv_nat(a, space), lean_unbox(by)));
}
LEAN_EXPORT lean_obj_res lean_nat_log2(b_lean_obj_arg a) {
  fv_digit space[2];
  size_t bits = fv_bits(fv_nat(a, space));
  return lean_usize_to_nat(bits ? bits - 1 : 0);
}
LEAN_EXPORT lean_obj_res lean_nat_trailing_zeros(b_lean_obj_arg a) {
  fv_digit space[2];
  return fv_zeros(fv_nat(a, space));
}

/* An owned number, replaced by the result of one more operation. */
static void fv_step(fv_obj **a, fv_obj *result) {
  lean_dec(*a);
  *a = result;
}
/* a ^ e by squaring, from the highest bit of e down; modulo m where m is given. */
static fv_obj *fv_power(b_lean_obj_arg a, b_lean_obj_arg e, fv_obj *m) {
  fv_digit space[2];
  fv_num x = fv_nat(e, space);
  fv_obj *result = lean_box(1);
  if (m) fv_step(&result, lean_nat_mod(result, m));
  for (size_t i = fv_bits(x); i > 0; i--) {
    fv_step(&result, lean_nat_mul(result, result));
    if (m) fv_step(&result, lean_nat_mod(result, m));
    if (x.digits[(i - 1) / 32] >> (i - 1) % 32 & 1) {
      fv_step(&result, lean_nat_mul(result, a));
      if (m) fv_step(&result, lean_nat_mod(result, m));
    }
  }
  return result;
}
LEAN_EXPORT lean_obj_res lean_nat_pow(b_lean_obj_arg a, b_lean_obj_arg e) {
  if (!lean_is_scalar(e)) {
    if (a == lean_box(0) || a == lean_box(1)) return a;
    lean_internal_panic_out_of_memory();
  }
  return fv_power(a, e, 0);
}
LEAN_EXPORT lean_obj_res lean_nat_powmod(b_lean_obj_arg a, b_lean_obj_arg e, b_lean_obj_arg m) {
  return m == lean_box(0) ? lean_nat_pow(a, e) : fv_power(a, e, m);
}
LEAN_EXPORT lean_obj_res lean_nat_gcd(b_lean_obj_arg a, b_lean_obj_arg b) {
  fv_obj *x = a, *y = b;
  lean_inc(x);
  lean_inc(y);
  while (y != lean_box(0)) {
    fv_obj *rest = lean_nat_mod(x, y);
    lean_dec(x);
    x = y;
    y = rest;
  }
  return x;
}
/* A number of the program's text, in decimal digits. */
LEAN_EXPORT lean_obj_res lean_cstr_to_nat(char const *p) {
  fv_obj *result = lean_box(0);
  while (*p) {
    size_t part = 0, unit = 1;
    for (; *p && unit < 1000000000; p++, unit *= 10) part = 10 * part + (size_t)(*p - '0');
    fv_step(&result, lean_nat_mul(result, lean_box(unit)));
    fv_step(&result, lean_nat_add(result, lean_box(part)));
  }
  return result;
}
#define FV_NAT_TO(name, type) \
  LEAN_EXPORT type name(b_lean_obj_arg a) { return (type)fv_low(fv_num_of((fv_big *)a)); }
FV_NAT_TO(lean_uint8_of_big_nat, uint8_t)
FV_NAT_TO(lean_uint16_of_big_nat, uint16_t)
FV_NAT_TO(lean_uint32_of_big_nat, uint32_t)
FV_NAT_TO(lean_uint64_of_big_nat, uint64_t)
FV_NAT_TO(lean_usize_of_big_nat, size_t)

/* ---- Integers. */

LEAN_EXPORT fv_obj *lean_big_int64_to_int(int64_t value) {
  fv_digit space[2];
  return fv_as_int(fv_copy_of(fv_small(fv_magnitude(value), false, space), value < 0));
}
LEAN_EXPORT fv_obj *lean_big_int_to_int(int value) { return lean_big_int64_to_int(value); }
LEAN_EXPORT fv_obj *lean_big_size_t_to_int(size_t value) {
  fv_digit space[2];
  return fv_as_int(fv_copy_of(fv_small(value, false, space), false));
}
LEAN_EXPORT lean_obj_res lean_big_int_to_nat(lean_obj_arg a) {
  fv_digit space[2];
  fv_obj *result = fv_as_nat(fv_copy_of(fv_int(a, space), false));
  lean_dec(a);
  return result;
}

#define FV_INTS fv_digit space_a[2], space_b[2]; \
  fv_num x = fv_int(a, space_a), y = fv_int(b, space_b)

LEAN_EXPORT fv_obj *lean_int_big_neg(fv_obj *a) {
  fv_digit space[2];
  fv_num x = fv_int(a, space);
  return fv_as_int(fv_copy_of(x, !x.negative));
}
LEAN_EXPORT fv_obj *lean_int_big_add(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_as_int(fv_sum_signed(x, y));
}
LEAN_EXPORT fv_obj *lean_int_big_sub(fv_obj *a, fv_obj *b) {
  FV_INTS;
  y.negative = !y.negative;
  return fv_as_int(fv_sum_signed(x, y));
}
LEAN_EXPORT fv_obj *lean_int_big_mul(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_as_int(fv_product(x, y));
}

/* Two roundings: the quotient towards 0, the rest with the sign of a | `euclid`: the rest from 0 to
   |b| - 1. */
static fv_obj *fv_int_div(fv_num x, fv_num y, bool euclid) {
  if (y.n == 0) return lean_box(0);
  fv_division d = fv_divide(x, y);
  fv_trim(d.rest);
  if (euclid && x.negative && d.rest->n > 0) { /* one step further from 0 */
    fv_digit space[2];
    fv_trim(d.quotient);
    fv_big *further = fv_sum(fv_num_of(d.quotient), fv_small(1, false, space));
    fv_free_big_number(d.quotient);
    d.quotient = further;
  }
  d.quotient->negative = x.negative != y.negative;
  return fv_as_int(fv_quotient_of(d));
}
static fv_obj *fv_int_mod(fv_num x, fv_num y, bool euclid) {
  if (y.n == 0) return fv_as_int(fv_copy_of(x, x.negative));
  fv_big *rest = fv_rest_of(fv_divide(x, y));
  fv_trim(rest);
  if (euclid && x.negative && rest->n > 0) {
    fv_big *up = fv_difference(y, fv_num_of(rest));
    fv_free_big_number(rest);
    return fv_as_int(up);
  }
  rest->negative = !euclid && x.negative;
  return fv_as_int(rest);
}
LEAN_EXPORT fv_obj *lean_int_big_div(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_int_div(x, y, false);
}
LEAN_EXPORT fv_obj *lean_int_big_div_exact(fv_obj *a, fv_obj *b) { return lean_int_big_div(a, b); }
LEAN_EXPORT fv_obj *lean_int_big_ediv(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_int_div(x, y, true);
}
LEAN_EXPORT fv_obj *lean_int_big_mod(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_int_mod(x, y, false);
}
LEAN_EXPORT fv_obj *lean_int_big_emod(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_int_mod(x, y, true);
}
LEAN_EXPORT bool lean_int_big_eq(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_compare_signed(x, y) == 0;
}
LEAN_EXPORT bool lean_int_big_le(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_compare_signed(x, y) <= 0;
}
LEAN_EXPORT bool lean_int_big_lt(fv_obj *a, fv_obj *b) {
  FV_INTS;
  return fv_compare_signed(x, y) < 0;
}
LEAN_EXPORT bool lean_int_big_nonneg(fv_obj *a) { return !((fv_big *)a)->negative; }
LEAN_EXPORT lean_obj_res lean_int_trailing_zeros(b_lean_obj_arg a) {
  fv_digit space[2];
  return fv_zeros(fv_int(a, space));
}
/* The lowest bits of a negative number are those of 2^64 + it. */
static uint64_t fv_wrap(b_lean_obj_arg a) {
  uint64_t low = fv_low(fv_num_of((fv_big *)a));
  return ((fv_big *)a)->negative ? 0 - low : low;
}
#define FV_INT_TO(name, type) \
  LEAN_EXPORT type name(b_lean_obj_arg a) { return (type)fv_wrap(a); }
FV_INT_TO(lean_int8_of_big_int, int8_t)
FV_INT_TO(lean_int16_of_big_int, int16_t)
FV_INT_TO(lean_int32_of_big_int, int32_t)
FV_INT_TO(lean_int64_of_big_int, int64_t)
