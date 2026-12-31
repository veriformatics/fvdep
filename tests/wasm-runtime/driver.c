/* One program over the functions that Lean's compiled C calls (contract docs/contracts/U21-wasm.md
   W7), built twice: with Lean's own runtime (the reference) + behind the text of c/wasm. A case = an
   operation + bytes; the bytes choose its arguments, how they are held (by the call alone, by
   somebody else too, as constants) + it writes down arguments, result + what the others still hold.
   Both builds, at 64 + at 32 bits, must write the same. It takes nothing from a C library. */
#include <lean/lean.h>

/* In the toolchain's runtime, not in its header. */
lean_object *lean_byte_array_copy_slice(lean_object *, lean_object *, lean_object *, lean_object *,
                                        lean_object *, uint8_t);
lean_object *lean_string_from_utf8_unchecked(lean_object *);
uint8_t lean_string_is_valid_pos(lean_object *, lean_object *);
lean_object *lean_string_to_utf8(lean_object *);
lean_object *lean_string_utf8_extract_fast(lean_object *, lean_object *, lean_object *);
uint32_t lean_string_utf8_get_bang(lean_object *, lean_object *);
lean_object *lean_string_utf8_get_opt(lean_object *, lean_object *);
uint8_t lean_string_validate_utf8(lean_object *);
uint8_t lean_byteslice_beq(lean_object *, lean_object *);
lean_object *lean_system_platform_nbits(lean_object *);

typedef lean_object *obj;

/* ---- What a case reads + writes. */

static const uint8_t *in;
static size_t in_n;
static char *out;
static size_t out_n, out_room;

/* C leaves open which operand comes first → no expression reads bytes at two places. */
static unsigned byte(void) { return in_n ? (in_n--, *in++) : 0; }
static uint64_t bytes(int n) {
  uint64_t w = 0;
  for (int i = 0; i < n; i++) w = w << 8 | byte();
  return w;
}
static uint32_t word(void) { return (uint32_t)bytes(4); }
static unsigned below(unsigned n) { return (unsigned)bytes(2) % n; }
static bool rarely(void) { return byte() % 16 == 0; }

static void say(const char *s) {
  for (; *s; s++)
    if (out_n < out_room) out[out_n++] = *s;
}
static void say_hex(uint64_t v) {
  char s[17], *p = s + 16;
  *p = 0;
  do *--p = "0123456789abcdef"[v & 15];
  while (v >>= 4);
  say(p);
}
static void say_bytes(const uint8_t *p, size_t n) {
  char two[3] = {0};
  for (size_t i = 0; i < n; i++) {
    two[0] = "0123456789abcdef"[p[i] >> 4];
    two[1] = "0123456789abcdef"[p[i] & 15];
    say(two);
  }
}

/* ---- Constants are never freed: a list of them keeps a leak checker quiet. */
static obj constants[1 << 20];
static size_t constants_n;
static obj constant(obj o) {
  if (!lean_is_scalar(o)) constants[constants_n++ % (1 << 20)] = o;
  return o;
}

/* ---- Showing values. A number = its parts of 64 bits, the lowest first; `!small` = it stands in the
   form of big numbers though it is small. */

static void show_nat(obj o) {
  obj x = o;
  lean_inc(x);
  for (unsigned parts = 1;; parts++) {
    uint64_t low = lean_uint64_of_nat(x);
    obj up = lean_nat_shiftr(x, lean_box(64));
    lean_dec(x);
    x = up;
    say_hex(low);
    if (x == lean_box(0)) {
      if (parts == 1 && !lean_is_scalar(o) && low <= LEAN_MAX_SMALL_NAT) say("!small");
      return;
    }
    say("_");
  }
}
static void show_int(obj o) {
  bool negative = lean_int_lt(o, lean_int64_to_int(0));
  size_t small = negative ? 0 - (size_t)LEAN_MIN_SMALL_INT : (size_t)LEAN_MAX_SMALL_INT;
  if (negative) say("-");
  obj amount = lean_nat_abs(o);
  show_nat(amount);
  if (!lean_is_scalar(o) && lean_nat_le(amount, lean_box(small))) say("!small");
  lean_dec(amount);
}
static void show_bytes(obj o) {
  size_t n = lean_sarray_size(o);
  say("b");
  say_hex(n);
  say(":");
  say_bytes(lean_sarray_cptr(o), n);
  if (lean_sarray_elem_size(o) != 1 || lean_sarray_capacity(o) < n) say("!room");
}
static void show_text(obj o) {
  size_t n = lean_string_size(o);
  say("t");
  say_hex(lean_string_len(o));
  say(":");
  say_bytes((const uint8_t *)lean_string_cstr(o), n - 1);
  if (lean_string_cstr(o)[n - 1] != 0 || lean_string_capacity(o) < n) say("!room");
}
static void show(obj o);
static void show_row(const char *open, obj *p, size_t n) {
  say(open);
  for (size_t i = 0; i < n; i++) {
    say(" ");
    show(p[i]);
  }
  say(")");
}
static bool fixed; /* a constant is shown: each of its parts is one */
static void show(obj o) {
  if (lean_is_scalar(o)) {
    say("#");
    say_hex(lean_unbox(o));
    return;
  }
  if (fixed && !lean_is_persistent(o)) say("!counted");
  switch (lean_ptr_tag(o)) {
  case LeanMPZ: say("#"); show_nat(o); break;
  case LeanScalarArray: show_bytes(o); break;
  case LeanString: show_text(o); break;
  case LeanArray:
    show_row("(array", lean_array_cptr(o), lean_array_size(o));
    if (lean_array_capacity(o) < lean_array_size(o)) say("!room");
    break;
  case LeanClosure:
    say("(closure ");
    say_hex(lean_closure_arity(o));
    show_row("", lean_closure_arg_cptr(o), lean_closure_num_fixed(o));
    break;
  case LeanThunk:
    say("(thunk ");
    if (lean_to_thunk(o)->m_value) show(lean_to_thunk(o)->m_value);
    if (lean_to_thunk(o)->m_closure) show(lean_to_thunk(o)->m_closure);
    say(")");
    break;
  case LeanTask: {
    obj value = lean_task_get(o);
    show_row("(task", &value, 1);
    break;
  }
  default:
    say("(");
    say_hex(lean_ptr_tag(o));
    show_row("", lean_ctor_obj_cptr(o), lean_ctor_num_objs(o));
  }
}

/* A list of characters: a boxed one is an object at 32 bits, none at 64. */
static void show_chars(obj o) {
  say("(chars");
  for (; !lean_is_scalar(o); o = lean_ctor_get(o, 1)) {
    say(" ");
    say_hex(lean_unbox_uint32(lean_ctor_get(o, 0)));
  }
  say(")");
}

/* ---- Making values. */

/* A number with an eye on the borders of the small range, of the words + of long division. */
static obj make_nat(void) {
  static const uint32_t edges[] = {0, 1, 2, 0x7ffffffe, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff};
  static const unsigned powers[] = {8, 16, 30, 31, 32, 33, 62, 63, 64, 65, 96, 128};
  unsigned kind = below(12), parts = 1;
  if (kind < 3) return lean_unsigned_to_nat(kind == 0 ? below(10) : kind == 1 ? byte() : word() >> 1);
  if (kind < 7) { /* a power of two, a little below | above it */
    unsigned by = kind == 6 ? below(420) : powers[below(12)], off = below(4);
    obj power = lean_nat_shiftl(lean_box(1), lean_box(by));
    obj n = byte() & 1 ? lean_nat_add(power, lean_box(off)) : lean_nat_sub(power, lean_box(off));
    lean_dec(power);
    return n;
  }
  if (kind == 7) parts = 1;
  else if (kind == 8) parts = 2;
  else parts = 1 + below(rarely() ? 40 : 6);
  obj n = lean_box(0);
  for (unsigned i = 0; i < parts; i++) {
    obj up = lean_nat_shiftl(n, lean_box(32));
    obj digit = lean_unsigned_to_nat(kind < 10 ? word() : edges[below(8)]);
    lean_dec(n);
    n = lean_nat_add(up, digit);
    lean_dec(up);
    lean_dec(digit);
  }
  return n;
}
static obj make_int(void) {
  obj n = make_nat();
  if (!(byte() & 1)) return lean_nat_to_int(n);
  return lean_int_neg_succ_of_nat(n);
}
static obj make_bytes(void) {
  size_t n = below(rarely() ? 300 : 20), more = byte() & 1 ? below(30) : 0;
  obj a = lean_alloc_sarray(1, n, n + more);
  for (size_t i = 0; i < n; i++) lean_sarray_cptr(a)[i] = (uint8_t)byte();
  return a;
}
static uint32_t make_char(void) {
  static const uint32_t edges[] = {0,      0x7f,   0x80,   0x7ff,  0x800,   0xd7ff,
                                   0xe000, 0xfeff, 0xffff, 0x10000, 0x10ffff};
  unsigned kind = byte() % 8;
  if (kind < 3) return byte() & 0x7f;
  if (kind < 5) return edges[below(11)];
  uint32_t c = word() % 0x110000;
  return c >= 0xd800 && c < 0xe000 ? c - 0x800 : c;
}
static size_t spell(uint32_t c, uint8_t *p) {
  if (c < 0x80) return p[0] = (uint8_t)c, 1;
  if (c < 0x800) return p[0] = (uint8_t)(0xc0 | c >> 6), p[1] = (uint8_t)(0x80 | (c & 63)), 2;
  if (c < 0x10000)
    return p[0] = (uint8_t)(0xe0 | c >> 12), p[1] = (uint8_t)(0x80 | (c >> 6 & 63)),
           p[2] = (uint8_t)(0x80 | (c & 63)), 3;
  return p[0] = (uint8_t)(0xf0 | c >> 18), p[1] = (uint8_t)(0x80 | (c >> 12 & 63)),
         p[2] = (uint8_t)(0x80 | (c >> 6 & 63)), p[3] = (uint8_t)(0x80 | (c & 63)), 4;
}
static obj make_text(void) {
  uint8_t buffer[400];
  size_t n = 0, length = below(rarely() ? 90 : 9), more = byte() & 1 ? below(30) : 0;
  for (size_t i = 0; i < length; i++) n += spell(make_char(), buffer + n);
  obj s = lean_alloc_string(n + 1, n + 1 + more, length);
  char *p = lean_to_string(s)->m_data;
  for (size_t i = 0; i < n; i++) p[i] = (char)buffer[i];
  p[n] = 0;
  return s;
}
static obj make_item(void) { return byte() & 1 ? make_nat() : make_text(); }
static obj make_objects(void) {
  size_t n = below(rarely() ? 40 : 8), more = byte() & 1 ? below(8) : 0;
  obj a = lean_alloc_array(n, n + more);
  for (size_t i = 0; i < n; i++) lean_array_cptr(a)[i] = make_item();
  return a;
}
static obj make_list_of(obj (*item)(void)) {
  obj list = lean_box(0);
  for (size_t n = below(rarely() ? 40 : 8); n > 0; n--) {
    obj cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, item());
    lean_ctor_set(cell, 1, list);
    list = cell;
  }
  return list;
}
static obj make_list(void) { return make_list_of(make_item); }
static obj make_boxed_char(void) { return lean_box_uint32(make_char()); }
static obj make_chars(void) { return make_list_of(make_boxed_char); }
static obj make_boxed_byte(void) { return lean_box(byte()); }
static obj make_boxed_bytes(void) {
  obj list = make_list_of(make_boxed_byte);
  return lean_array_mk(list);
}
/* A place in something of n parts: in it, at its end, past it, far past it. */
static obj make_place(size_t n) { return rarely() ? make_nat() : lean_box(below((unsigned)n + 4)); }
/* The same below 2^62: where Lean's own runtime takes no number past 64 bits. */
static obj make_count(size_t n) {
  if (!rarely()) return lean_box(below((unsigned)n + 4));
  uint64_t v = bytes(8);
  return lean_uint64_to_nat(v >> (2 + below(40)));
}
static obj make_slice(void) {
  obj a = make_bytes(), slice = lean_alloc_ctor(0, 3, 0);
  size_t end = below((unsigned)lean_sarray_size(a) + 1), first = below((unsigned)end + 1);
  lean_ctor_set(slice, 0, a);
  lean_ctor_set(slice, 1, lean_box(first));
  lean_ctor_set(slice, 2, lean_box(end));
  return slice;
}
static obj make_name(void) {
  obj name = lean_box(0);
  for (unsigned n = below(4); n > 0; n--) {
    bool text = byte() & 1;
    obj part = lean_alloc_ctor(text ? 1 : 2, 2, 8);
    lean_ctor_set(part, 0, name);
    lean_ctor_set(part, 1, text ? lean_mk_string_unchecked(byte() & 1 ? "a" : "b", 1, 1) : lean_box(byte() % 3));
    lean_ctor_set_uint64(part, 2 * sizeof(void *), 7);
    name = part;
  }
  return name;
}

/* ---- Functions behind closures. `row` puts its arguments into a closure of `more`, which takes
   one argument after the other for ever: no number of arguments is too many. */

static obj more(obj held, obj next) {
  obj pair = lean_alloc_ctor(0, 2, 0), f = lean_alloc_closure((void *)more, 2, 1);
  lean_ctor_set(pair, 0, held);
  lean_ctor_set(pair, 1, next);
  lean_closure_set(f, 0, pair);
  return f;
}
static obj row(unsigned n, obj *a) {
  obj all = lean_alloc_ctor(1, n, 0), f = lean_alloc_closure((void *)more, 2, 1);
  for (unsigned i = 0; i < n; i++) lean_ctor_set(all, i, a[i]);
  lean_closure_set(f, 0, all);
  return f;
}
static obj f1(obj a) { return row(1, (obj[]){a}); }
static obj f2(obj a, obj b) { return row(2, (obj[]){a, b}); }
static obj f3(obj a, obj b, obj c) { return row(3, (obj[]){a, b, c}); }
static obj f4(obj a, obj b, obj c, obj d) { return row(4, (obj[]){a, b, c, d}); }
static obj f5(obj a, obj b, obj c, obj d, obj e) { return row(5, (obj[]){a, b, c, d, e}); }
static obj f6(obj a, obj b, obj c, obj d, obj e, obj f) { return row(6, (obj[]){a, b, c, d, e, f}); }
static obj f7(obj a, obj b, obj c, obj d, obj e, obj f, obj g) {
  return row(7, (obj[]){a, b, c, d, e, f, g});
}
static obj f8(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h) {
  return row(8, (obj[]){a, b, c, d, e, f, g, h});
}
static obj f9(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i) {
  return row(9, (obj[]){a, b, c, d, e, f, g, h, i});
}
static obj f10(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j) {
  return row(10, (obj[]){a, b, c, d, e, f, g, h, i, j});
}
static obj f11(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k) {
  return row(11, (obj[]){a, b, c, d, e, f, g, h, i, j, k});
}
static obj f12(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l) {
  return row(12, (obj[]){a, b, c, d, e, f, g, h, i, j, k, l});
}
static obj f13(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l,
               obj m) {
  return row(13, (obj[]){a, b, c, d, e, f, g, h, i, j, k, l, m});
}
static obj f14(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l,
               obj m, obj n) {
  return row(14, (obj[]){a, b, c, d, e, f, g, h, i, j, k, l, m, n});
}
static obj f15(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l,
               obj m, obj n, obj o) {
  return row(15, (obj[]){a, b, c, d, e, f, g, h, i, j, k, l, m, n, o});
}
static obj f16(obj a, obj b, obj c, obj d, obj e, obj f, obj g, obj h, obj i, obj j, obj k, obj l,
               obj m, obj n, obj o, obj p) {
  return row(16, (obj[]){a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p});
}
static obj f17(obj *a) { return row(17, a); }
static obj f20(obj *a) { return row(20, a); }
static const struct {
  void *code;
  unsigned arity;
} functions[] = {{(void *)f1, 1},   {(void *)f2, 2},   {(void *)f3, 3},   {(void *)f4, 4},
                 {(void *)f5, 5},   {(void *)f6, 6},   {(void *)f7, 7},   {(void *)f8, 8},
                 {(void *)f9, 9},   {(void *)f10, 10}, {(void *)f11, 11}, {(void *)f12, 12},
                 {(void *)f13, 13}, {(void *)f14, 14}, {(void *)f15, 15}, {(void *)f16, 16},
                 {(void *)f17, 17}, {(void *)f20, 20}, {(void *)more, 2}};
static obj make_closure_of(unsigned at, unsigned held) {
  obj f = lean_alloc_closure(functions[at].code, functions[at].arity, held);
  for (unsigned i = 0; i < held; i++) lean_closure_set(f, i, make_item());
  return f;
}
static obj make_closure(void) {
  if (rarely()) return lean_box(0); /* a proof */
  unsigned at = below(19);
  return make_closure_of(at, below(functions[at].arity));
}
static obj make_call(void) { return make_closure_of(rarely() ? 18 : 0, 0); }
static obj make_unit_call(void) { /* one argument is missing: the unit */
  unsigned at = below(8);
  return make_closure_of(at, functions[at].arity - 1);
}

/* ---- Arguments. Each is shown before the call; what the others hold is shown again after it. */

typedef void (*shower)(obj);
static struct {
  obj o;
  shower show;
  unsigned left; /* references that are still ours after the call */
} args[8];
static unsigned args_n;

static obj give(obj o, shower how, bool owned) {
  unsigned hold = byte() % 4;
  if (hold == 2) lean_inc(o);
  if (hold == 3) lean_mark_persistent(constant(o));
  say(" ");
  fixed = hold == 3;
  how(o);
  fixed = false;
  args[args_n].o = o;
  args[args_n].show = how;
  args[args_n++].left = (hold >= 2) + !owned;
  return o;
}
#define OWN(kind) give(make_##kind(), show_##kind, true)
#define SEE(kind) give(make_##kind(), show_##kind, false)
#define show_objects show
#define show_list show
#define show_boxed_bytes show
#define show_slice show
#define show_name show
#define show_closure show
#define show_call show
#define show_unit_call show
#define show_item show

static void result(obj o, shower how) {
  say(" = ");
  how(o);
  lean_dec(o);
}
static void number(uint64_t v) {
  say(" = ");
  say_hex(v);
}
static void after(void) {
  for (unsigned i = 0; i < args_n; i++) {
    if (args[i].left == 0) continue;
    say(" / ");
    args[i].show(args[i].o);
    while (args[i].left-- > 0) lean_dec(args[i].o);
  }
  args_n = 0;
}

/* ---- The operations. */

#define NAT2(name, call) \
  static void do_##name(void) { \
    obj a = SEE(nat), b = SEE(nat); \
    result(call(a, b), show_nat); \
  }
#define NAT2_BOOL(name, call) \
  static void do_##name(void) { \
    obj a = SEE(nat), b = SEE(nat); \
    number(call(a, b)); \
    number(call(a, a)); \
  }
#define INT2(name, call) \
  static void do_##name(void) { \
    obj a = SEE(int), b = SEE(int); \
    result(call(a, b), show_int); \
  }
#define INT2_BOOL(name, call) \
  static void do_##name(void) { \
    obj a = SEE(int), b = SEE(int); \
    number(call(a, b)); \
    number(call(a, a)); \
  }
#define ONE(name, from, call, to) \
  static void do_##name(void) { \
    obj a = SEE(from); \
    result(call(a), show_##to); \
  }
#define ONE_NUMBER(name, from, call) \
  static void do_##name(void) { \
    obj a = SEE(from); \
    number((uint64_t)call(a)); \
  }

NAT2(nat_add, lean_nat_add)
NAT2(nat_sub, lean_nat_sub)
NAT2(nat_mul, lean_nat_mul)
NAT2(nat_div, lean_nat_div)
NAT2(nat_mod, lean_nat_mod)
NAT2(nat_land, lean_nat_land)
NAT2(nat_lor, lean_nat_lor)
NAT2(nat_lxor, lean_nat_lxor)
NAT2(nat_gcd, lean_nat_gcd)
NAT2_BOOL(nat_eq, lean_nat_dec_eq)
NAT2_BOOL(nat_lt, lean_nat_dec_lt)
NAT2_BOOL(nat_le, lean_nat_dec_le)
ONE(nat_succ, nat, lean_nat_succ, nat)
ONE(nat_pred, nat, lean_nat_pred, nat)
ONE(nat_log2, nat, lean_nat_log2, nat)
ONE(nat_trailing_zeros, nat, lean_nat_trailing_zeros, nat)
ONE_NUMBER(uint8_of_nat, nat, lean_uint8_of_nat)
ONE_NUMBER(uint16_of_nat, nat, lean_uint16_of_nat)
ONE_NUMBER(uint32_of_nat, nat, lean_uint32_of_nat)
ONE_NUMBER(uint64_of_nat, nat, lean_uint64_of_nat)
static void do_usize_of_nat(void) {
  obj a = SEE(nat);
  number((uint32_t)lean_usize_of_nat(a)); /* a word of the machine: the part that all have */
}
/* a * b + rest over b: long division with a quotient that is known */
static void do_nat_divide_back(void) {
  obj a = SEE(nat), b = SEE(nat), c = SEE(nat);
  obj product = lean_nat_mul(a, b), sum = lean_nat_add(product, c);
  result(lean_nat_div(sum, b), show_nat);
  result(lean_nat_mod(sum, b), show_nat);
  if (b != lean_box(0)) result(lean_nat_div_exact(product, b), show_nat);
  lean_dec(product);
  lean_dec(sum);
}
static void do_nat_shiftl(void) {
  obj a = SEE(nat), by = lean_box(below(rarely() ? 900 : 70));
  result(lean_nat_shiftl(a, by), show_nat);
}
static void do_nat_shiftr(void) {
  obj a = SEE(nat), by = SEE(nat), near = lean_box(below(140));
  result(lean_nat_shiftr(a, by), show_nat);
  result(lean_nat_shiftr(a, near), show_nat);
}
static void do_nat_shift_nothing(void) { /* 0 stays 0, however far */
  obj by = SEE(nat);
  result(lean_nat_shiftl(lean_box(0), by), show_nat);
}
static void do_nat_pow(void) {
  obj a = SEE(nat), e = lean_box(below(rarely() ? 60 : 9));
  result(lean_nat_pow(a, e), show_nat);
}
static void do_nat_pow_one(void) { /* 0 + 1, whatever the exponent */
  obj e = SEE(nat);
  result(lean_nat_pow(lean_box(1), e), show_nat);
  result(lean_nat_pow(lean_box(0), e), show_nat);
}
static void do_nat_powmod(void) {
  obj a = SEE(nat), e = byte() & 1 ? lean_box(below(40)) : SEE(nat), m = SEE(nat);
  if (m == lean_box(0)) return; /* = pow: the result of a big exponent has no room */
  result(lean_nat_powmod(a, e, m), show_nat);
}
static void do_nat_powmod_zero(void) {
  obj a = SEE(nat);
  result(lean_nat_powmod(a, lean_box(below(9)), lean_box(0)), show_nat);
}
static void do_nat_of_words(void) {
  uint64_t v = bytes(8);
  v >>= below(64);
  say(" ");
  say_hex(v);
  result(lean_uint64_to_nat(v), show_nat);
  result(lean_usize_to_nat((uint32_t)v), show_nat);
  result(lean_uint32_to_nat((uint32_t)v), show_nat);
  result(lean_unsigned_to_nat((uint32_t)v), show_nat);
}
static void do_nat_of_text(void) {
  char digits[70];
  unsigned n = 1 + below(69);
  for (unsigned i = 0; i < n; i++) digits[i] = (char)('0' + byte() % 10);
  digits[n] = 0;
  say(" ");
  say(digits);
  result(lean_cstr_to_nat(digits), show_nat);
}

INT2(int_add, lean_int_add)
INT2(int_sub, lean_int_sub)
INT2(int_mul, lean_int_mul)
INT2(int_div, lean_int_div)
INT2(int_mod, lean_int_mod)
INT2(int_ediv, lean_int_ediv)
INT2(int_emod, lean_int_emod)
INT2_BOOL(int_eq, lean_int_dec_eq)
INT2_BOOL(int_lt, lean_int_dec_lt)
INT2_BOOL(int_le, lean_int_dec_le)
ONE(int_neg, int, lean_int_neg, int)
ONE(int_abs, int, lean_nat_abs, nat)
ONE(int_trailing_zeros, int, lean_int_trailing_zeros, nat)
ONE_NUMBER(int_nonneg, int, lean_int_dec_nonneg)
ONE_NUMBER(int8_of_int, int, lean_int8_of_int)
ONE_NUMBER(int16_of_int, int, lean_int16_of_int)
ONE_NUMBER(int32_of_int, int, lean_int32_of_int)
ONE_NUMBER(int64_of_int, int, lean_int64_of_int)
static void do_int_div_exact(void) {
  obj a = SEE(int), b = SEE(int), product = lean_int_mul(a, b);
  if (!lean_int_eq(b, lean_int64_to_int(0))) result(lean_int_div_exact(product, b), show_int);
  lean_dec(product);
}
static void do_int_to_nat(void) {
  obj a = make_nat();
  result(lean_int_to_nat(lean_nat_to_int(OWN(nat))), show_nat);
  lean_dec(a);
}
static void do_int_of_nat(void) { result(lean_nat_to_int(OWN(nat)), show_int); }
static void do_int_neg_succ(void) { result(lean_int_neg_succ_of_nat(OWN(nat)), show_int); }
static void do_int_of_words(void) {
  uint64_t v = bytes(8);
  v >>= below(64);
  if (byte() & 1) v = 0 - v;
  say(" ");
  say_hex(v);
  result(lean_int64_to_int((int64_t)v), show_int);
  result(lean_int64_to_int_sint((int64_t)v), show_int);
  result(lean_int32_to_int((uint32_t)v), show_int);
  result(lean_int_to_int((int)(uint32_t)v), show_int);
}

/* ---- Numbers of a fixed width. */

/* 0, 1, the largest, the smallest + the largest with a sign, a small one, any one. */
static uint64_t make_bits(unsigned width) {
  uint64_t all = width == 64 ? UINT64_MAX : ((uint64_t)1 << width) - 1, high = (uint64_t)1 << (width - 1);
  switch (byte() % 10) {
  case 0: return 0;
  case 1: return 1;
  case 2: return all;
  case 3: return high;
  case 4: return high - 1;
  case 5: return byte() % 70;
  case 6: return (all - byte() % 70) & all;
  default: return bytes(8) & all;
  }
}
#define TWO(kind, width) \
  kind##width##_t a = (kind##width##_t)make_bits(width), b = (kind##width##_t)make_bits(width); \
  say(" "); \
  say_hex(a); \
  say(" "); \
  say_hex(b)
#define BOTH_KINDS(name) \
  number(lean_##name##_add(a, b)); \
  number(lean_##name##_sub(a, b)); \
  number(lean_##name##_mul(a, b)); \
  number(lean_##name##_div(a, b)); \
  number(lean_##name##_mod(a, b)); \
  number(lean_##name##_land(a, b)); \
  number(lean_##name##_lor(a, b)); \
  number(lean_##name##_xor(a, b)); \
  number(lean_##name##_shift_left(a, b)); \
  number(lean_##name##_shift_right(a, b)); \
  number(lean_##name##_complement(a)); \
  number(lean_##name##_neg(a)); \
  number(lean_##name##_dec_eq(a, b)); \
  number(lean_##name##_dec_lt(a, b)); \
  number(lean_##name##_dec_le(a, b)); \
  number(lean_##name##_dec_le(a, a))
#define UNSIGNED(width) \
  TWO(uint, width); \
  BOTH_KINDS(uint##width); \
  number(lean_uint##width##_log2(a)); \
  result(lean_uint##width##_to_nat(a), show_nat); \
  number(lean_uint##width##_of_nat_mk(make_nat())); \
  number(lean_bool_to_uint##width(b & 1))
#define SIGNED(width) /* held as an unsigned number of that width */ \
  TWO(uint, width); \
  BOTH_KINDS(int##width); \
  number(lean_int##width##_abs(a)); \
  number(lean_bool_to_int##width(b & 1)); \
  obj n = make_nat(); \
  number(lean_int##width##_of_nat(n)); \
  lean_dec(n)
static void do_uint8(void) {
  UNSIGNED(8);
  number(lean_uint8_to_uint16(a));
  number(lean_uint8_to_uint32(a));
  number(lean_uint8_to_uint64(a));
  number(lean_uint8_to_usize(a));
}
static void do_uint16(void) {
  UNSIGNED(16);
  number(lean_uint16_to_uint8(a));
  number(lean_uint16_to_uint32(a));
  number(lean_uint16_to_uint64(a));
  number(lean_uint16_to_usize(a));
}
static void do_uint32(void) {
  UNSIGNED(32);
  number(lean_uint32_to_uint8(a));
  number(lean_uint32_to_uint16(a));
  number(lean_uint32_to_uint64(a));
  number(lean_uint32_to_usize(a));
}
static void do_uint64(void) {
  UNSIGNED(64);
  number(lean_uint64_to_uint8(a));
  number(lean_uint64_to_uint16(a));
  number(lean_uint64_to_uint32(a));
  number((uint32_t)lean_uint64_to_usize(a));
  number(lean_uint64_mix_hash(a, b));
  number(lean_uint64_mul_mod(a, b, make_bits(byte() & 1 ? 64 : 20)));
}
static void do_int8(void) {
  SIGNED(8);
  result(lean_int8_to_int(a), show_int);
  number(lean_int8_to_int16(a));
  number(lean_int8_to_int32(a));
  number(lean_int8_to_int64(a));
}
static void do_int16(void) {
  SIGNED(16);
  result(lean_int16_to_int(a), show_int);
  number(lean_int16_to_int8(a));
  number(lean_int16_to_int32(a));
  number(lean_int16_to_int64(a));
}
static void do_int32(void) {
  SIGNED(32);
  number(lean_int32_to_int8(a));
  number(lean_int32_to_int16(a));
  number(lean_int32_to_int64(a));
}
static void do_int64(void) {
  SIGNED(64);
  number(lean_int64_to_int8(a));
  number(lean_int64_to_int16(a));
  number(lean_int64_to_int32(a));
}
/* A word of the machine: the 32 bits that every one has. */
static void do_word(void) {
  TWO(uint, 32);
  number((uint32_t)lean_usize_add(a, b));
  number((uint32_t)lean_usize_sub(a, b));
  number((uint32_t)lean_usize_mul(a, b));
  number(lean_usize_div(a, b));
  number(lean_usize_mod(a, b));
  number(lean_usize_land(a, b));
  number(lean_usize_lor(a, b));
  number(lean_usize_xor(a, b));
  number((uint32_t)lean_usize_shift_left(a, b % 32));
  number(lean_usize_shift_right(a, b % 32));
  number(lean_usize_log2(a));
  number(lean_usize_dec_eq(a, b));
  number(lean_usize_dec_lt(a, b));
  number(lean_usize_dec_le(a, b));
  number(lean_usize_to_uint8(a));
  number(lean_usize_to_uint16(a));
  number(lean_usize_to_uint32(a));
  number(lean_usize_to_uint64(a));
  number((uint32_t)lean_usize_of_nat_mk(make_nat()));
}
static void do_bool(void) {
  uint8_t a = byte() & 1, b = byte() & 1;
  say_hex(a);
  say_hex(b);
  number(lean_strict_and(a, b));
  number(lean_strict_or(a, b));
}

/* ---- Constructors, as the C of a program makes, takes apart + uses them again. */

/* n fields that are objects (0 to 3), then numbers: a word, 8, 4, 2 bytes, 1 byte. */
static void do_fields(void) {
  unsigned n = byte() % 4, tag = byte() % (LeanMaxCtorTag + 1), rest = (n + 1) * sizeof(void *);
  uint64_t word8 = make_bits(64);
  uint32_t word4 = word();
  uint16_t word2 = (uint16_t)bytes(2);
  uint8_t word1 = (uint8_t)byte();
  size_t whole = word();
  obj o = lean_alloc_ctor(tag, n, sizeof(size_t) + 15);
  for (unsigned i = 0; i < n; i++) lean_ctor_set(o, i, make_item());
  lean_ctor_set_usize(o, n, whole);
  lean_ctor_set_uint64(o, rest, word8);
  lean_ctor_set_uint32(o, rest + 8, word4);
  lean_ctor_set_uint16(o, rest + 12, word2);
  lean_ctor_set_uint8(o, rest + 14, word1);
  say(" ");
  show(o);
  for (unsigned round = 0; round < 2; round++) {
    number(lean_ctor_get_usize(o, n) == whole);
    number(lean_ctor_get_uint64(o, rest) == word8);
    number(lean_ctor_get_uint32(o, rest + 8) == word4);
    number(lean_ctor_get_uint16(o, rest + 12) == word2);
    number(lean_ctor_get_uint8(o, rest + 14) == word1);
    lean_ctor_set_tag(o, (uint8_t)(tag / 2));
    number(lean_obj_tag(o));
    result(lean_obj_tag_nat(o), show_nat);
  }
  number(lean_is_exclusive_obj(o));
  if (byte() & 1) lean_inc(o), lean_dec(o);
  lean_dec_ref_known(o, n);
}
/* Every head of a list gets one more object; a cell that nobody else holds is used again. */
static void do_reuse(void) {
  obj list = OWN(list), done = lean_box(0);
  while (!lean_is_scalar(list)) {
    obj head = lean_ctor_get(list, 0), tail = lean_ctor_get(list, 1), cell;
    lean_inc(head);
    lean_inc(tail);
    if (lean_is_exclusive(list)) {
      lean_ctor_release(list, 0);
      lean_ctor_release(list, 1);
      cell = list;
    } else {
      lean_dec_ref(list);
      cell = lean_box(0);
    }
    if (rarely()) { /* no use for it after all */
      lean_del_object(cell);
      cell = lean_box(0);
    }
    obj pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, head);
    lean_ctor_set(pair, 1, lean_box(byte()));
    if (lean_is_scalar(cell)) cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, pair);
    lean_ctor_set(cell, 1, done);
    done = cell;
    list = tail;
  }
  result(done, show);
}
static void do_boxes(void) {
  uint64_t a = make_bits(64);
  uint32_t b = word();
  obj x = lean_box_uint64(a), y = lean_box_uint32(b), z = lean_box_usize(b);
  number(lean_unbox_uint64(x) == a);
  number(lean_unbox_uint32(y) == b);
  number(lean_unbox_usize(z) == b);
  number(lean_ptr_addr(x) == lean_ptr_addr(x));
  number(lean_ptr_addr(x) == lean_ptr_addr(z));
  lean_dec(x);
  lean_dec(y);
  lean_dec(z);
}

static void do_array_mk(void) { result(lean_array_mk(OWN(list)), show); }
static void do_array_to_list(void) { result(lean_array_to_list(OWN(objects)), show); }
static void do_array_replicate(void) {
  obj n = lean_box(below(30)), v = OWN(item);
  result(lean_mk_array(n, v), show);
}
static void do_array_push(void) {
  obj a = OWN(objects), v = OWN(item);
  for (unsigned n = below(12); n > 0; n--) a = lean_array_push(a, make_item());
  result(lean_array_push(a, v), show);
}
static void do_array_pop(void) { result(lean_array_pop(OWN(objects)), show); }
static void do_array_set(void) {
  obj a = OWN(objects), at = make_place(lean_array_size(a)), v = OWN(item);
  say(" ");
  show_nat(at);
  result(lean_array_set(a, at, v), show);
  lean_dec(at);
}
static void do_array_get(void) {
  obj a = SEE(objects), at = make_place(lean_array_size(a)), other = SEE(item);
  say(" ");
  show_nat(at);
  result(lean_array_get(other, a, at), show);
  lean_dec(at);
}
static void do_array_swap(void) {
  obj a = OWN(objects), i = make_place(lean_array_size(a)), j = make_place(lean_array_size(a));
  say(" ");
  show_nat(i);
  say(" ");
  show_nat(j);
  result(lean_array_swap(a, i, j), show);
  lean_dec(i);
  lean_dec(j);
}

/* The forms that the compiler takes where a place is known to be inside. */
static void do_array_inside(void) {
  obj a = OWN(objects), v = OWN(item);
  size_t n = lean_array_size(a);
  a = lean_array_push(a, v);
  size_t i = below((unsigned)n + 1), j = below((unsigned)n + 1);
  result(lean_array_get_size(a), show_nat);
  result(lean_array_fget(a, lean_box(i)), show);
  say(" ");
  show(lean_array_fget_borrowed(a, lean_box(i)));
  say(" ");
  show(lean_array_uget_borrowed(a, j));
  obj other = SEE(item), far = make_place(n), got = lean_array_get_borrowed(other, a, far);
  say(" ");
  show(got);
  if (!lean_nat_lt(far, lean_box(n + 1))) lean_dec(got); /* the default value comes counted */
  lean_dec(far);
  a = lean_array_fset(a, lean_box(i), make_item());
  result(lean_array_fswap(a, lean_box(i), lean_box(j)), show);
}
/* A mark that a row has one owner is for finding slow programs: it changes no value. */
static void do_marks(void) {
  obj a = lean_array_mark_linear(OWN(objects)), b = lean_sarray_mark_linear(OWN(bytes));
  obj s = lean_string_mark_linear(OWN(text));
  bool shared = byte() & 1;
  if (shared) lean_inc(a), lean_inc(b), lean_inc(s);
  obj a2 = lean_array_push(a, lean_box(7)), b2 = lean_byte_array_push(b, 7), s2 = lean_string_push(s, '7');
  if (shared) {
    result(lean_array_propagate_mark(a, a2), show);
    result(lean_sarray_propagate_mark(b, b2), show);
    result(lean_string_propagate_mark(s, s2), show);
    result(a, show);
    result(b, show);
    result(s, show);
  } else {
    result(a2, show);
    result(b2, show);
    result(s2, show);
  }
}

ONE(bytes_to_text, bytes, lean_byte_array_size, nat)
static void do_bytes_mk(void) { result(lean_byte_array_mk(OWN(boxed_bytes)), show_bytes); }
static void do_bytes_data(void) { result(lean_byte_array_data(OWN(bytes)), show); }
static void do_bytes_push(void) {
  obj a = OWN(bytes);
  for (unsigned n = below(40); n > 0; n--) a = lean_byte_array_push(a, (uint8_t)byte());
  result(lean_byte_array_push(a, (uint8_t)byte()), show_bytes);
}
static void do_bytes_set(void) {
  obj a = OWN(bytes), at = make_place(lean_sarray_size(a));
  say(" ");
  show_nat(at);
  result(lean_byte_array_set(a, at, (uint8_t)byte()), show_bytes);
  lean_dec(at);
}
static void do_bytes_get(void) {
  obj a = SEE(bytes), at = make_place(lean_sarray_size(a));
  say(" ");
  show_nat(at);
  number(lean_byte_array_get(a, at));
  lean_dec(at);
}
static void do_bytes_inside(void) {
  obj a = lean_byte_array_push(OWN(bytes), 1), none = lean_mk_empty_byte_array(lean_box(below(40)));
  size_t i = below((unsigned)lean_sarray_size(a));
  number(lean_byte_array_fget(a, lean_box(i)));
  uint8_t b = (uint8_t)byte();
  result(lean_byte_array_fset(a, lean_box(i), b), show_bytes);
  result(lean_byte_array_push(none, b), show_bytes);
}
static void do_bytes_copy_slice(void) {
  obj source = SEE(bytes), target = OWN(bytes);
  obj from = make_count(lean_sarray_size(source)), at = make_count(lean_sarray_size(target));
  obj n = make_count(lean_sarray_size(source));
  bool exact = byte() & 1;
  say(" ");
  show_nat(from);
  say(" ");
  show_nat(at);
  say(" ");
  show_nat(n);
  result(lean_byte_array_copy_slice(source, from, target, at, n, exact), show_bytes);
}
static void do_bytes_copy_self(void) { /* the source is the target */
  obj a = SEE(bytes);
  lean_inc(a);
  obj from = make_count(lean_sarray_size(a)), at = make_count(lean_sarray_size(a));
  obj n = make_count(lean_sarray_size(a));
  say(" ");
  show_nat(from);
  say(" ");
  show_nat(at);
  say(" ");
  show_nat(n);
  result(lean_byte_array_copy_slice(a, from, a, at, n, 0), show_bytes);
}
/* A second value that is often equal to the first one | differs from it in one place. */
static obj near_bytes(obj a) {
  size_t n = lean_sarray_size(a);
  if (rarely()) return make_bytes();
  obj b = lean_alloc_sarray(1, n, n);
  for (size_t i = 0; i < n; i++) lean_sarray_cptr(b)[i] = lean_sarray_cptr(a)[i];
  if (n && byte() & 1) {
    unsigned at = below((unsigned)n);
    lean_sarray_cptr(b)[at] = (uint8_t)byte();
  }
  if (n && rarely()) lean_sarray_set_size(b, n - 1);
  return b;
}
static void do_bytes_compare(void) {
  obj a = SEE(bytes), b = give(near_bytes(a), show_bytes, false);
  number(lean_byte_array_compare(a, b));
  number(lean_byte_array_dec_lt(a, b));
  number(lean_byte_array_dec_lt(b, a));
  number(lean_sarray_dec_eq(a, b));
}
static void do_slices_equal(void) {
  obj a = SEE(slice), b = make_slice();
  if (byte() & 1) { /* the same bytes in another array */
    size_t first = lean_unbox(lean_ctor_get(a, 1)), n = lean_unbox(lean_ctor_get(a, 2)) - first;
    obj bytes = lean_alloc_sarray(1, n, n);
    for (size_t i = 0; i < n; i++)
      lean_sarray_cptr(bytes)[i] = lean_sarray_cptr(lean_ctor_get(a, 0))[first + i];
    lean_dec(b);
    b = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(b, 0, bytes);
    lean_ctor_set(b, 1, lean_box(0));
    lean_ctor_set(b, 2, lean_box(n));
  }
  give(b, show, false);
  number(lean_byteslice_beq(a, b));
  number(lean_byteslice_beq(a, a));
}

static void do_text_mk(void) { result(lean_string_mk(OWN(chars)), show_text); }
static void do_text_of_bytes(void) {
  obj s = make_text();
  say(" ");
  show_text(s);
  result(lean_string_from_utf8_unchecked(lean_string_to_utf8(s)), show_text);
}
static void do_text_to_bytes(void) { result(lean_string_to_utf8(OWN(text)), show_bytes); }
/* Rows of bytes that only look like a character: the length, then the bytes. */
static const uint8_t strange[][5] = {
    {2, 0xc0, 0x80}, {2, 0xc1, 0xbf}, {3, 0xe0, 0x80, 0x80}, {3, 0xe0, 0x9f, 0xbf}, {3, 0xed, 0xa0, 0x80},
    {3, 0xed, 0xbf, 0xbf}, {4, 0xf0, 0x80, 0x80, 0x80}, {4, 0xf0, 0x8f, 0xbf, 0xbf},
    {4, 0xf4, 0x90, 0x80, 0x80}, {4, 0xf5, 0x80, 0x80, 0x80}, {4, 0xf7, 0xbf, 0xbf, 0xbf}, {1, 0x80},
    {1, 0xbf}, {1, 0xc2}, {2, 0xe0, 0xa0}, {3, 0xf0, 0x90, 0x80}, {1, 0xf8}, {1, 0xff}};
static void do_text_valid(void) {
  obj s = make_text(), a = lean_sarray_ensure_exclusive(lean_string_to_utf8(s));
  size_t n = lean_sarray_size(a);
  for (unsigned k = byte() % 4; n && k > 0; k--) {
    unsigned at = below((unsigned)n), high = byte() & 1 ? 0x80 : 0;
    lean_sarray_cptr(a)[at] = (uint8_t)(byte() | high);
  }
  if (n && rarely()) lean_sarray_set_size(a, n - 1);
  if (byte() & 1) {
    const uint8_t *row = strange[below(sizeof strange / sizeof *strange)];
    for (unsigned i = 1; i <= row[0]; i++) a = lean_byte_array_push(a, row[i]);
    if (byte() & 1) a = lean_byte_array_push(a, 'z');
  }
  give(a, show_bytes, false);
  number(lean_string_validate_utf8(a));
}
static void do_text_push(void) {
  obj s = OWN(text);
  for (unsigned n = below(9); n > 0; n--) s = lean_string_push(s, make_char());
  result(lean_string_push(s, make_char()), show_text);
}
static void do_text_append(void) {
  obj s = OWN(text), t = SEE(text);
  result(lean_string_append(s, t), show_text);
}
static void do_text_append_self(void) {
  obj s = SEE(text);
  lean_inc(s);
  result(lean_string_append(s, s), show_text);
}
static void do_text_sizes(void) {
  obj s = SEE(text);
  result(lean_string_length(s), show_nat);
  result(lean_string_utf8_byte_size(s), show_nat);
}
static obj near_text(obj s) {
  if (rarely()) return make_text();
  obj t = lean_mk_string_unchecked(lean_string_cstr(s), lean_string_size(s) - 1, lean_string_len(s));
  return byte() & 1 ? lean_string_push(t, make_char()) : t;
}
static void do_text_compare(void) {
  obj s = SEE(text), t = give(near_text(s), show_text, false);
  number(lean_string_compare(s, t));
  number(lean_string_dec_lt(s, t));
  number(lean_string_dec_lt(t, s));
  number(lean_string_dec_eq(s, t));
}
static void do_text_places(void) {
  obj s = SEE(text), at = make_place(lean_string_size(s));
  say(" ");
  show_nat(at);
  number(lean_string_utf8_get(s, at));
  number(lean_string_utf8_get_bang(s, at));
  obj some = lean_string_utf8_get_opt(s, at);
  if (lean_is_scalar(some)) say(" = none");
  else number(lean_unbox_uint32(lean_ctor_get(some, 0)));
  lean_dec(some);
  result(lean_string_utf8_next(s, at), show_nat);
  result(lean_string_utf8_prev(s, at), show_nat);
  number(lean_string_is_valid_pos(s, at));
  number(lean_string_utf8_at_end(s, at));
  lean_dec(at);
}
static void do_text_walk(void) { /* through the text by its characters */
  obj s = SEE(text), at = lean_box(0);
  while (!lean_string_utf8_at_end(s, at)) {
    number(lean_string_utf8_get_fast(s, at));
    number(lean_string_get_byte_fast(s, at));
    at = lean_string_utf8_next_fast(s, at);
  }
}
static void do_text_extract(void) {
  obj s = SEE(text), from = make_place(lean_string_size(s)), to = make_place(lean_string_size(s));
  say(" ");
  show_nat(from);
  say(" ");
  show_nat(to);
  result(lean_string_utf8_extract(s, from, to), show_text);
  if (lean_is_scalar(from) && lean_is_scalar(to) && lean_string_is_valid_pos(s, from) &&
      lean_string_is_valid_pos(s, to))
    result(lean_string_utf8_extract_fast(s, from, to), show_text);
  lean_dec(from);
  lean_dec(to);
}
static void do_text_set(void) {
  obj s = OWN(text), at = make_place(lean_string_size(s));
  uint32_t c = make_char();
  say(" ");
  show_nat(at);
  say(" ");
  say_hex(c);
  result(lean_string_utf8_set(s, at, c), show_text);
  lean_dec(at);
}
static void do_text_parts(void) { /* n bytes of one text against n bytes of another */
  obj s = SEE(text), t = give(near_text(s), show_text, false);
  unsigned size = (unsigned)lean_string_size(s) - 1, other = (unsigned)lean_string_size(t) - 1;
  unsigned i = below(size + 1), j = byte() & 1 && i <= other ? i : below(other + 1);
  unsigned most = size - i < other - j ? size - i : other - j, n = below(most + 1);
  say(" ");
  say_hex(i);
  say(" ");
  say_hex(j);
  say(" ");
  say_hex(n);
  number(lean_string_memcmp(s, t, lean_box(i), lean_box(j), lean_box(n)));
  number(lean_string_memcmp_lt(s, t, lean_box(i), lean_box(j), lean_box(n)));
  number(lean_string_memcmp_compare(s, t, lean_box(i), lean_box(j), lean_box(n)));
}
ONE_NUMBER(text_hash, text, lean_string_hash)
static void do_text_of_word(void) {
  uint32_t v = word();
  v >>= below(32);
  say(" ");
  say_hex(v);
  result(lean_string_of_usize(v), show_text);
}

static void do_text_own(void) { result(lean_string_ensure_exclusive(OWN(text)), show_text); }

static void do_names_equal(void) {
  obj a = SEE(name), b = SEE(name);
  number(lean_name_eq(a, b));
  number(lean_name_eq(a, a));
}
static void do_apply(void) {
  obj f = OWN(closure), a[20];
  unsigned n = 1 + below(20);
  say(" on");
  for (unsigned i = 0; i < n; i++) {
    a[i] = make_item();
    say(" ");
    show(a[i]);
  }
  obj r;
  switch (byte() & 1 ? n : 0) {
  case 1: r = lean_apply_1(f, a[0]); break;
  case 2: r = lean_apply_2(f, a[0], a[1]); break;
  case 3: r = lean_apply_3(f, a[0], a[1], a[2]); break;
  case 4: r = lean_apply_4(f, a[0], a[1], a[2], a[3]); break;
  case 5: r = lean_apply_5(f, a[0], a[1], a[2], a[3], a[4]); break;
  case 6: r = lean_apply_6(f, a[0], a[1], a[2], a[3], a[4], a[5]); break;
  case 7: r = lean_apply_7(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6]); break;
  case 8: r = lean_apply_8(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]); break;
  case 9: r = lean_apply_9(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]); break;
  case 10: r = lean_apply_10(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]); break;
  case 11:
    r = lean_apply_11(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10]);
    break;
  case 12:
    r = lean_apply_12(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]);
    break;
  case 13:
    r = lean_apply_13(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
                      a[12]);
    break;
  case 14:
    r = lean_apply_14(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
                      a[12], a[13]);
    break;
  case 15:
    r = lean_apply_15(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
                      a[12], a[13], a[14]);
    break;
  case 16:
    r = lean_apply_16(f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
                      a[12], a[13], a[14], a[15]);
    break;
  default: r = n > LEAN_CLOSURE_MAX_ARGS ? lean_apply_m(f, n, a) : lean_apply_n(f, n, a);
  }
  result(r, show);
}
static void do_thunk(void) {
  obj code = make_unit_call(), t = byte() % 4 ? lean_mk_thunk(code) : lean_thunk_pure(code);
  give(t, show, false);
  if (lean_is_persistent(t)) constant(code); /* the thunk lets go of it */
  number(lean_is_exclusive(t));
  obj value = lean_thunk_get(t);
  if (lean_is_persistent(t)) number(lean_is_exclusive(value)); /* no program may change it in place */
  say(" = ");
  show(value);
  lean_inc(t);
  result(lean_thunk_get_own(t), show);
  lean_dec(t);
}
static void do_task(void) {
  obj t = byte() & 1 ? lean_task_spawn(OWN(unit_call), lean_box(0)) : lean_task_pure(OWN(item));
  if (byte() & 1) {
    obj f = OWN(call);
    t = lean_task_map(f, t, lean_box(0), byte() & 1);
  }
  if (byte() & 1) lean_inc(t), result(t, show);
  result(lean_task_get_own(t), show);
}
static obj to_task(obj v) { return lean_task_pure(v); }
static void do_task_bind(void) {
  obj t = lean_task_pure(OWN(item)), f = lean_alloc_closure((void *)to_task, 1, 0);
  result(lean_task_bind(t, f, lean_box(0), byte() & 1), show);
}

static obj made;
static obj make_once(void) {
  obj a = lean_mk_empty_array_with_capacity(lean_box(1)), n = made;
  made = 0;
  return lean_array_push(a, n);
}
static uint8_t once8(void) { return (uint8_t)word(); }
static uint16_t once16(void) { return (uint16_t)word(); }
static uint32_t once32(void) { return word(); }
static uint64_t once64(void) { return bytes(8); }
static size_t once_word(void) { return word(); }
#define ONCE(type, call, make) \
  do { \
    static type place; \
    static lean_once_cell_t cell; \
    cell = (lean_once_cell_t)LEAN_ONCE_CELL_INITIALIZER; \
    number(call(&place, &cell, make)); \
    number(call(&place, &cell, make)); \
  } while (0)
static void do_once(void) {
  static obj place;
  static lean_once_cell_t cell;
  cell = (lean_once_cell_t)LEAN_ONCE_CELL_INITIALIZER;
  made = make_item();
  say(" ");
  show(made);
  for (int i = 0; i < 2; i++) {
    obj o = lean_obj_once(&place, &cell, make_once);
    say(" = ");
    show(o);
    number(lean_is_persistent(o));
  }
  constant(place);
  ONCE(uint8_t, lean_uint8_once, once8);
  ONCE(uint16_t, lean_uint16_once, once16);
  ONCE(uint32_t, lean_uint32_once, once32);
  ONCE(uint64_t, lean_uint64_once, once64);
  ONCE(size_t, lean_usize_once, once_word);
}
static void do_word_size(void) {
  obj bits = lean_system_platform_nbits(lean_box(0));
  number(bits == lean_box(8 * sizeof(size_t)));
}
static void do_panic(void) {
  obj value = SEE(item), message = OWN(text);
  result(lean_panic_fn_borrowed(value, message), show);
}
/* One item that n others hold, for more references than one instruction adds. */
static void do_many_references(void) {
  obj v = make_text();
  uint32_t n = 70000 + word() % 1000;
  say(" ");
  show(v);
  lean_inc_n(v, n);
  for (uint32_t i = 0; i < n; i++) lean_dec(v);
  number(lean_is_exclusive(v));
  result(v, show);
}
/* More references than the count holds: the object stays for ever. */
static void do_stuck_references(void) {
  obj v = make_text();
  if (byte() & 1) { /* the 32 bits of a count come round to 1 */
    unsigned held = 2 + below(4);
    for (unsigned i = 1; i < held; i++) lean_inc(v);
    lean_inc_n(v, UINT32_MAX - held + 2);
  } else {
    lean_inc_n(v, INT_MAX - below(3));
  }
  say(" ");
  show(v);
  number(lean_is_exclusive(v));
  lean_inc_n(v, 5);
  for (unsigned i = below(9); i > 0; i--) lean_inc(v);
  for (unsigned i = below(99); i > 0; i--) lean_dec(v);
  number(lean_is_exclusive(v));
  say(" = ");
  show(constant(v));
}
/* A number + its negation can share their digits: each lives on without the other. */
static void do_int_shared(void) {
  obj a = OWN(int), minus = lean_int_neg(a), sum = lean_int_add(a, minus);
  result(sum, show_int);
  if (byte() & 1) {
    lean_dec(a);
    a = lean_int_neg(minus);
  }
  result(lean_int_mul(minus, minus), show_int);
  lean_dec(minus);
  result(lean_int_sub(a, a), show_int);
  result(lean_int_mul(a, a), show_int);
  result(lean_int_to_nat(lean_int_mul(a, a)), show_nat);
  lean_dec(a);
}
/* Constants among the operands, shown again after use. */
static void do_number_constants(void) {
  obj a = make_nat(), b = make_int();
  if (!lean_is_scalar(a)) lean_mark_persistent(a);
  if (!lean_is_scalar(b)) lean_mark_persistent(b);
  constant(a), constant(b);
  say(" ");
  show_nat(a);
  say(" ");
  show_int(b);
  result(lean_nat_mul(a, a), show_nat);
  result(lean_nat_sub(a, a), show_nat);
  result(lean_nat_mod(a, a), show_nat);
  result(lean_nat_gcd(a, a), show_nat);
  result(lean_nat_shiftr(a, a), show_nat);
  result(lean_int_neg(b), show_int);
  result(lean_int_add(b, b), show_int);
  result(lean_nat_abs(b), show_nat);
  say(" = ");
  show_nat(a);
  say(" ");
  show_int(b);
}
/* A list too long to be freed by a function that calls itself. */
static void do_long_list(void) {
  obj list = lean_box(0);
  uint32_t n = 100000 + word() % 1000;
  for (uint32_t i = 0; i < n; i++) {
    obj cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, lean_box(i));
    lean_ctor_set(cell, 1, list);
    list = cell;
  }
  obj a = lean_array_mk(list);
  number(lean_array_size(a));
  lean_dec(a);
}

#define OPERATIONS(X) \
  X(nat_add) X(nat_sub) X(nat_mul) X(nat_div) X(nat_mod) X(nat_land) X(nat_lor) X(nat_lxor) \
  X(nat_gcd) X(nat_eq) X(nat_lt) X(nat_le) X(nat_succ) X(nat_pred) X(nat_log2) \
  X(nat_trailing_zeros) X(uint8_of_nat) X(uint16_of_nat) X(uint32_of_nat) X(uint64_of_nat) \
  X(usize_of_nat) X(nat_divide_back) X(nat_shiftl) X(nat_shiftr) X(nat_shift_nothing) X(nat_pow) \
  X(nat_pow_one) X(nat_powmod) X(nat_powmod_zero) X(nat_of_words) X(nat_of_text) X(int_add) \
  X(int_sub) X(int_mul) X(int_div) X(int_mod) X(int_ediv) X(int_emod) X(int_eq) X(int_lt) \
  X(int_le) X(int_neg) X(int_abs) X(int_trailing_zeros) X(int_nonneg) X(int8_of_int) \
  X(int16_of_int) X(int32_of_int) X(int64_of_int) X(int_div_exact) X(int_to_nat) X(int_of_nat) \
  X(int_neg_succ) X(int_of_words) X(uint8) X(uint16) X(uint32) X(uint64) X(int8) X(int16) \
  X(int32) X(int64) X(word) X(bool) X(fields) X(reuse) X(boxes) X(array_mk) X(array_to_list) X(array_replicate) X(array_push) \
  X(array_pop) X(array_set) X(array_get) X(array_swap) X(array_inside) X(marks) X(bytes_to_text) X(bytes_mk) X(bytes_data) \
  X(bytes_push) X(bytes_set) X(bytes_get) X(bytes_inside) X(bytes_copy_slice) X(bytes_copy_self) X(bytes_compare) \
  X(slices_equal) X(text_mk) X(text_of_bytes) X(text_to_bytes) X(text_valid) X(text_push) \
  X(text_append) X(text_append_self) X(text_sizes) X(text_compare) X(text_places) X(text_walk) \
  X(text_extract) X(text_set) X(text_parts) X(text_hash) X(text_of_word) X(text_own) X(names_equal) X(apply) \
  X(thunk) X(task) X(task_bind) X(once) X(word_size) X(panic) X(many_references) X(stuck_references) \
  X(long_list) X(int_shared) X(number_constants)

#define ENTRY(name) {#name, do_##name},
static const struct {
  const char *name;
  void (*run)(void);
} operations[] = {OPERATIONS(ENTRY)};

/* The face of both builds. */
__attribute__((visibility("default"))) unsigned driver_count(void) {
  return sizeof operations / sizeof *operations;
}
__attribute__((visibility("default"))) const char *driver_name(unsigned at) {
  return operations[at].name;
}
/* A case of these takes a thousand times as long as another: they get few. */
__attribute__((visibility("default"))) bool driver_heavy(unsigned at) {
  return operations[at].run == do_many_references || operations[at].run == do_long_list;
}
__attribute__((visibility("default"))) size_t driver_run(unsigned at, const uint8_t *bytes, size_t n,
                                                         char *text, size_t room) {
  in = bytes;
  in_n = n;
  out = text;
  out_n = 0;
  out_room = room;
  say(operations[at].name);
  operations[at].run();
  after();
  return out_n;
}
