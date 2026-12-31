/* Numbers past the small range (natural numbers above 2^31 - 1, integers outside -2^30 … 2^30 - 1):
   an object with a sign + the digits of the amount, a byte array (base 256, the lowest first, the
   highest never 0). The arithmetic = Lean, proven, compiled: digits.c, the `fv_num_` functions
   (contract docs/contracts/U27-numbers.md). Here, tested: the object, small or not, who owns what, the
   end of the memory. A number that fits the small range is never an object: `==` rests on that. */

#ifndef FV_MADE_NUMBER
#define FV_MADE_NUMBER(digits, negative) ((void)0)
#endif

static fv_obj *fv_big_of(lean_obj_arg digits, bool negative) {
  FV_MADE_NUMBER(digits, negative);
  fv_big *a = (fv_big *)lean_alloc_small_object(sizeof(fv_big));
  lean_set_st_header((fv_obj *)a, LeanMPZ, 0);
  a->digits = digits;
  a->negative = negative;
  return (fv_obj *)a;
}
static fv_obj *fv_digits_of(b_lean_obj_arg a) { return ((fv_big *)a)->digits; }
/* The value of at most eight bytes; more = the largest word. */
static uint64_t fv_value(b_lean_obj_arg digits) {
  return lean_sarray_size(digits) > 8 ? UINT64_MAX : fv_num_low(digits);
}

/* ---- Natural numbers. lean.h calls these where an operand or the result is not small. */

static fv_obj *fv_as_nat(lean_obj_arg digits) {
  uint64_t value = fv_value(digits);
  if (value > LEAN_MAX_SMALL_NAT) return fv_big_of(digits, false);
  lean_dec_ref(digits);
  return lean_box((size_t)value);
}
static fv_obj *fv_digits(b_lean_obj_arg a) {
  if (lean_is_scalar(a)) return fv_num_of(sizeof(size_t), lean_unbox(a));
  fv_obj *digits = fv_digits_of(a);
  lean_inc_ref(digits);
  return digits;
}
typedef fv_obj *(*fv_binary)(fv_obj *, fv_obj *);
static fv_obj *fv_apart(fv_binary f, b_lean_obj_arg a, b_lean_obj_arg b) {
  fv_obj *x = fv_digits(a), *y = fv_digits(b), *result = f(x, y);
  lean_dec_ref(x);
  lean_dec_ref(y);
  return result;
}
#define FV_NAT(name, f) \
  LEAN_EXPORT fv_obj *name(fv_obj *a, fv_obj *b) { return fv_as_nat(fv_apart(f, a, b)); }
FV_NAT(lean_nat_big_add, fv_num_add)
FV_NAT(lean_nat_big_sub, fv_num_sub)
FV_NAT(lean_nat_big_mul, fv_num_mul)
FV_NAT(lean_nat_big_land, fv_num_land)
FV_NAT(lean_nat_big_lor, fv_num_lor)
FV_NAT(lean_nat_big_xor, fv_num_xor)
LEAN_EXPORT fv_obj *lean_nat_big_succ(fv_obj *a) { return lean_nat_big_add(a, lean_box(1)); }
LEAN_EXPORT fv_obj *lean_nat_overflow_mul(size_t a, size_t b) {
  return lean_nat_big_mul(lean_box(a), lean_box(b));
}
LEAN_EXPORT fv_obj *lean_big_uint64_to_nat(uint64_t value) {
  return fv_as_nat(fv_num_of(sizeof value, value));
}
LEAN_EXPORT fv_obj *lean_big_usize_to_nat(size_t value) { return lean_big_uint64_to_nat(value); }

/* Quotient + rest are made at once: field 0 + field 1. */
static fv_obj *fv_divided(b_lean_obj_arg a, b_lean_obj_arg b, unsigned field) {
  fv_obj *both = fv_apart(fv_num_divide, a, b), *part = lean_ctor_get(both, field);
  lean_inc_ref(part);
  lean_dec_ref(both);
  return fv_as_nat(part);
}
LEAN_EXPORT fv_obj *lean_nat_big_div(fv_obj *a, fv_obj *b) { return fv_divided(a, b, 0); }
LEAN_EXPORT fv_obj *lean_nat_big_div_exact(fv_obj *a, fv_obj *b) { return fv_divided(a, b, 0); }
LEAN_EXPORT fv_obj *lean_nat_big_mod(fv_obj *a, fv_obj *b) { return fv_divided(a, b, 1); }

/* An `Ordering` of Lean: 0 = less, 1 = equal, 2 = greater. */
static uint8_t fv_nat_order(b_lean_obj_arg a, b_lean_obj_arg b) {
  fv_obj *x = fv_digits(a), *y = fv_digits(b);
  uint8_t order = fv_num_compare(x, y);
  lean_dec_ref(x);
  lean_dec_ref(y);
  return order;
}
LEAN_EXPORT bool lean_nat_big_eq(fv_obj *a, fv_obj *b) { return fv_nat_order(a, b) == 1; }
LEAN_EXPORT bool lean_nat_big_le(fv_obj *a, fv_obj *b) { return fv_nat_order(a, b) <= 1; }
LEAN_EXPORT bool lean_nat_big_lt(fv_obj *a, fv_obj *b) { return fv_nat_order(a, b) == 0; }

LEAN_EXPORT lean_obj_res lean_nat_big_shiftl(b_lean_obj_arg a, b_lean_obj_arg by) {
  uint64_t bits = lean_is_scalar(by) ? lean_unbox(by) : fv_value(fv_digits_of(by));
  if (bits >> 34) lean_internal_panic_out_of_memory(); /* 2^34 bits = the whole memory */
  fv_obj *digits = fv_digits(a), *result = fv_num_up(digits, bits);
  lean_dec_ref(digits);
  return fv_as_nat(result);
}
FV_NAT(lean_nat_big_shiftr, fv_num_down)

static fv_obj *fv_count(uint64_t (*f)(fv_obj *), b_lean_obj_arg a) {
  fv_obj *digits = fv_digits(a);
  uint64_t count = f(digits);
  lean_dec_ref(digits);
  return lean_uint64_to_nat(count);
}
LEAN_EXPORT lean_obj_res lean_nat_log2(b_lean_obj_arg a) { return fv_count(fv_num_log2, a); }
LEAN_EXPORT lean_obj_res lean_nat_trailing_zeros(b_lean_obj_arg a) {
  return fv_count(fv_num_trailing, a);
}

/* a ^ e modulo m, a ^ e where m = 0: that one ends for an exponent past the small range, as Lean's own
   runtime does, unless a is 0 or 1. */
LEAN_EXPORT lean_obj_res lean_nat_powmod(b_lean_obj_arg a, b_lean_obj_arg e, b_lean_obj_arg m) {
  if (m == lean_box(0) && !lean_is_scalar(e)) {
    if (a == lean_box(0) || a == lean_box(1)) return a;
    lean_internal_panic_out_of_memory();
  }
  fv_obj *digits = fv_digits(e), *result = fv_num_power(a, digits, m);
  lean_dec_ref(digits);
  return result;
}
LEAN_EXPORT lean_obj_res lean_nat_pow(b_lean_obj_arg a, b_lean_obj_arg e) {
  return lean_nat_powmod(a, e, lean_box(0));
}
LEAN_EXPORT lean_obj_res lean_nat_gcd(b_lean_obj_arg a, b_lean_obj_arg b) {
  lean_inc(a);
  lean_inc(b);
  return fv_num_gcd(a, b);
}
/* A number of the program's text, in decimal digits. */
LEAN_EXPORT lean_obj_res lean_cstr_to_nat(char const *text) {
  fv_obj *bytes = lean_alloc_sarray(1, 0, 20);
  for (; *text; text++) bytes = lean_byte_array_push(bytes, (uint8_t)*text);
  fv_obj *result = fv_num_decimal(bytes);
  lean_dec_ref(bytes);
  return result;
}
#define FV_NAT_TO(name, type) \
  LEAN_EXPORT type name(b_lean_obj_arg a) { return (type)fv_num_low(fv_digits_of(a)); }
FV_NAT_TO(lean_uint8_of_big_nat, uint8_t)
FV_NAT_TO(lean_uint16_of_big_nat, uint16_t)
FV_NAT_TO(lean_uint32_of_big_nat, uint32_t)
FV_NAT_TO(lean_uint64_of_big_nat, uint64_t)
FV_NAT_TO(lean_usize_of_big_nat, size_t)

/* ---- Integers: a sign + an amount, which is a natural number. */

static bool fv_negative(b_lean_obj_arg a) {
  return lean_is_scalar(a) ? lean_scalar_to_int64(a) < 0 : ((fv_big *)a)->negative;
}
static fv_obj *fv_amount(b_lean_obj_arg a) {
  if (!lean_is_scalar(a)) return fv_as_nat(fv_digits(a));
  int64_t value = lean_scalar_to_int64(a);
  return lean_box((size_t)(value < 0 ? -value : value));
}
static fv_obj *fv_as_int(bool negative, lean_obj_arg amount) {
  if (lean_is_scalar(amount)) {
    int64_t value = (int64_t)lean_unbox(amount);
    return lean_int64_to_int(negative ? -value : value);
  }
  if (!negative) return amount;
  fv_obj *result = fv_big_of(fv_digits(amount), true);
  lean_dec_ref(amount);
  return result;
}
/* What digits.c answers: field 0 = the amount, the byte behind it = the sign. */
static fv_obj *fv_signed(lean_obj_arg s) {
  fv_obj *amount = lean_ctor_get(s, 0);
  bool negative = lean_ctor_get_uint8(s, sizeof(void *));
  lean_inc(amount);
  lean_dec_ref(s);
  return fv_as_int(negative, amount);
}
LEAN_EXPORT fv_obj *lean_big_int64_to_int(int64_t value) {
  uint64_t amount = value < 0 ? 0 - (uint64_t)value : (uint64_t)value;
  return fv_big_of(fv_num_of(sizeof amount, amount), value < 0);
}
LEAN_EXPORT fv_obj *lean_big_int_to_int(int value) { return lean_big_int64_to_int(value); }
LEAN_EXPORT fv_obj *lean_big_size_t_to_int(size_t value) {
  return fv_big_of(fv_num_of(sizeof value, value), false);
}
LEAN_EXPORT lean_obj_res lean_big_int_to_nat(lean_obj_arg a) {
  fv_obj *amount = fv_amount(a);
  lean_dec_ref(a);
  return amount;
}

#define FV_INT(name, call) \
  LEAN_EXPORT fv_obj *name(fv_obj *a, fv_obj *b) { \
    fv_obj *x = fv_amount(a), *y = fv_amount(b), *result = call; \
    lean_dec(x); \
    lean_dec(y); \
    return fv_signed(result); \
  }
FV_INT(lean_int_big_add, fv_num_iadd(fv_negative(a), x, fv_negative(b), y))
FV_INT(lean_int_big_sub, fv_num_isub(fv_negative(a), x, fv_negative(b), y))
FV_INT(lean_int_big_mul, fv_num_imul(fv_negative(a), x, fv_negative(b), y))
FV_INT(lean_int_big_div, fv_num_itdiv(fv_negative(a), x, fv_negative(b), y))
FV_INT(lean_int_big_div_exact, fv_num_itdiv(fv_negative(a), x, fv_negative(b), y))
FV_INT(lean_int_big_mod, fv_num_itmod(fv_negative(a), x, y))
FV_INT(lean_int_big_ediv, fv_num_iediv(fv_negative(a), x, fv_negative(b), y))
FV_INT(lean_int_big_emod, fv_num_iemod(fv_negative(a), x, y))
LEAN_EXPORT fv_obj *lean_int_big_neg(fv_obj *a) {
  return fv_signed(fv_num_ineg(fv_negative(a), fv_amount(a)));
}
static uint8_t fv_int_order(b_lean_obj_arg a, b_lean_obj_arg b) {
  fv_obj *x = fv_amount(a), *y = fv_amount(b);
  uint8_t order = fv_num_icompare(fv_negative(a), x, fv_negative(b), y);
  lean_dec(x);
  lean_dec(y);
  return order;
}
LEAN_EXPORT bool lean_int_big_eq(fv_obj *a, fv_obj *b) { return fv_int_order(a, b) == 1; }
LEAN_EXPORT bool lean_int_big_le(fv_obj *a, fv_obj *b) { return fv_int_order(a, b) <= 1; }
LEAN_EXPORT bool lean_int_big_lt(fv_obj *a, fv_obj *b) { return fv_int_order(a, b) == 0; }
LEAN_EXPORT bool lean_int_big_nonneg(fv_obj *a) { return !fv_negative(a); }
LEAN_EXPORT lean_obj_res lean_int_trailing_zeros(b_lean_obj_arg a) {
  fv_obj *amount = fv_amount(a), *zeros = lean_nat_trailing_zeros(amount);
  lean_dec(amount);
  return zeros;
}
#define FV_INT_TO(name, type) \
  LEAN_EXPORT type name(b_lean_obj_arg a) { \
    return (type)fv_num_ilow(fv_negative(a), fv_digits_of(a)); \
  }
FV_INT_TO(lean_int8_of_big_int, int8_t)
FV_INT_TO(lean_int16_of_big_int, int16_t)
FV_INT_TO(lean_int32_of_big_int, int32_t)
FV_INT_TO(lean_int64_of_big_int, int64_t)
