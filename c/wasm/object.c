/* Objects: their life, constants, thunks, closures, tasks, names, panics. */

/* A program that panics goes on with the default value: that is the meaning of `panic!` in Lean.
   An internal failure (no memory, a branch the compiler ruled out) ends the module. */
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic(char const *message) {
  (void)message;
  FV_STOP();
}
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_out_of_memory(void) { FV_STOP(); }
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_unreachable(void) { FV_STOP(); }
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_overflow(void) { FV_STOP(); }
LEAN_EXPORT fv_obj *lean_panic_fn_borrowed(b_lean_obj_arg value, lean_obj_arg message) {
  lean_dec(message);
  lean_inc(value);
  return value;
}

/* ---- Blocks of objects. lean.h puts a word with the size before each object that it allocates
   itself; the others (arrays, strings, closures) come through here + get the same word: one way to
   free every object. */

LEAN_EXPORT void lean_inc_heartbeat(void) {}
LEAN_EXPORT fv_obj *lean_alloc_object(size_t n) {
  size_t *block = malloc(lean_usize_add_checked(n, sizeof(size_t)));
  if (!block) lean_internal_panic_out_of_memory();
  *block = n;
  return (fv_obj *)(block + 1);
}
LEAN_EXPORT void lean_free_object(fv_obj *o) { lean_free_small_object(o); }

/* ---- Reference counts: above 0 = counted, 0 = a constant, below 0 = more than an int can count,
   so never freed. */

LEAN_EXPORT void lean_inc_ref_huge_n(fv_obj *o, size_t n) {
  int count = lean_internal_get_rc(o);
  if (count > 0)
    lean_internal_set_rc(o, n > (size_t)(INT_MAX - count) ? LEAN_RC_STUCK_ST : count + (int)n);
}

/* What an object holds: `n` objects from `first` on + up to two more. */
typedef struct {
  fv_obj **first;
  size_t n;
  fv_obj *more[2];
} fv_parts;

/* A big number: the array of its digits, its sign (number.c). */
typedef struct {
  fv_obj head;
  fv_obj *digits;
  bool negative;
} fv_big;

static fv_parts fv_parts_of(fv_obj *o) {
  switch (lean_ptr_tag(o)) {
  case LeanClosure:
    return (fv_parts){lean_closure_arg_cptr(o), lean_closure_num_fixed(o), {0, 0}};
  case LeanArray: return (fv_parts){lean_array_cptr(o), lean_array_size(o), {0, 0}};
  case LeanScalarArray:
  case LeanString: return (fv_parts){0, 0, {0, 0}};
  case LeanMPZ: return (fv_parts){0, 0, {((fv_big *)o)->digits, 0}};
  case LeanThunk:
    return (fv_parts){0, 0, {lean_to_thunk(o)->m_closure, lean_to_thunk(o)->m_value}};
  case LeanTask: return (fv_parts){0, 0, {lean_to_task(o)->m_value, 0}};
  case LeanStructArray:
  case LeanPromise:
  case LeanRef:
  case LeanExternal:
  case LeanReserved: FV_STOP(); /* no program that reaches this runtime makes one */
  default: return (fv_parts){lean_ctor_obj_cptr(o), lean_ctor_num_objs(o), {0, 0}};
  }
}

/* The objects to free wait in a list through their own headers (4 bytes of the count, + 2 more for
   an address of 48 bits): a value of any depth is freed without a stack. */
enum { FV_LINK = sizeof(void *) == 4 ? 4 : 6 };

static inline void fv_drop(fv_obj *o, fv_obj **waiting) {
  if (!o || lean_is_scalar(o)) return;
  int count = lean_internal_get_rc(o);
  if (count > 1) {
    lean_internal_set_rc(o, count - 1);
  } else if (count == 1) {
    memcpy(o, waiting, FV_LINK);
    *waiting = o;
  }
}
LEAN_EXPORT void lean_dec_ref_cold(fv_obj *o) {
  if (lean_internal_get_rc(o) != 1) return;
  fv_obj *waiting = 0;
  for (;;) {
    fv_parts parts = fv_parts_of(o);
    for (size_t i = 0; i < parts.n; i++) fv_drop(parts.first[i], &waiting);
    fv_drop(parts.more[0], &waiting);
    fv_drop(parts.more[1], &waiting);
    lean_free_object(o);
    if (!waiting) return;
    o = waiting;
    waiting = 0;
    memcpy(&waiting, o, FV_LINK);
  }
}

/* ---- Constants: everything that a constant reaches loses its count + is never freed. */

typedef struct {
  fv_obj **p;
  size_t n, room;
} fv_stack;

static void fv_push(fv_stack *s, fv_obj *o) {
  if (!o || lean_is_scalar(o) || lean_internal_get_rc(o) == 0) return;
  if (s->n == s->room) {
    size_t room = 2 * s->room + 64;
    fv_obj **p = malloc(room * sizeof *p);
    if (!p) lean_internal_panic_out_of_memory();
    if (s->room) {
      memcpy(p, s->p, s->n * sizeof *p);
      free_sized(s->p, s->room * sizeof *p);
    }
    s->p = p;
    s->room = room;
  }
  s->p[s->n++] = o;
}
LEAN_EXPORT void lean_mark_persistent(fv_obj *o) {
  fv_stack todo = {0, 0, 0};
  for (fv_push(&todo, o); todo.n;) {
    o = todo.p[--todo.n];
    if (lean_internal_get_rc(o) == 0) continue; /* reached twice */
    lean_internal_set_rc(o, 0);
    fv_parts parts = fv_parts_of(o);
    for (size_t i = 0; i < parts.n; i++) fv_push(&todo, parts.first[i]);
    fv_push(&todo, parts.more[0]);
    fv_push(&todo, parts.more[1]);
  }
  if (todo.room) free_sized(todo.p, todo.room * sizeof *todo.p);
}

/* A constant made on first use. */
LEAN_EXPORT fv_obj *lean_obj_once_cold(fv_obj **place, lean_once_cell_t *cell, fv_obj *(*make)(void)) {
  if (cell->state != 1) {
    fv_constant_begin();
    fv_obj *value = make();
    lean_mark_persistent(value);
    fv_constant_end();
    *place = value;
    cell->state = 1;
  }
  return *place;
}
#define FV_ONCE(name, type) \
  LEAN_EXPORT type name(type *place, lean_once_cell_t *cell, type (*make)(void)) { \
    if (cell->state != 1) { \
      *place = make(); \
      cell->state = 1; \
    } \
    return *place; \
  }
FV_ONCE(lean_uint8_once_cold, uint8_t)
FV_ONCE(lean_uint16_once_cold, uint16_t)
FV_ONCE(lean_uint32_once_cold, uint32_t)
FV_ONCE(lean_uint64_once_cold, uint64_t)
FV_ONCE(lean_usize_once_cold, size_t)

/* A thunk keeps the value of its first use; a constant thunk's value becomes a constant. */
LEAN_EXPORT b_lean_obj_res lean_thunk_get_core(b_lean_obj_arg t) {
  lean_thunk_object *thunk = lean_to_thunk(t);
  fv_obj *closure = thunk->m_closure;
  if (closure) {
    bool constant = lean_is_persistent(t);
    thunk->m_closure = 0;
    if (constant) fv_constant_begin();
    fv_obj *value = lean_apply_1(closure, lean_box(0));
    if (constant) {
      lean_mark_persistent(value);
      fv_constant_end();
    }
    thunk->m_value = value;
  }
  if (!thunk->m_value) FV_STOP(); /* a thunk that waits for its own value */
  return thunk->m_value;
}

/* ---- Closures. A function of more than 16 arguments takes them as one array. */

typedef fv_obj *fv_a;

static fv_a fv_call(void *f, unsigned n, fv_a *a) {
  typedef fv_a T;
  switch (n) {
  case 1: return ((T(*)(T))f)(a[0]);
  case 2: return ((T(*)(T, T))f)(a[0], a[1]);
  case 3: return ((T(*)(T, T, T))f)(a[0], a[1], a[2]);
  case 4: return ((T(*)(T, T, T, T))f)(a[0], a[1], a[2], a[3]);
  case 5: return ((T(*)(T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4]);
  case 6: return ((T(*)(T, T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4], a[5]);
  case 7: return ((T(*)(T, T, T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
  case 8:
    return ((T(*)(T, T, T, T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
  case 9:
    return ((T(*)(T, T, T, T, T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
                                                a[8]);
  case 10:
    return ((T(*)(T, T, T, T, T, T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
                                                   a[8], a[9]);
  case 11:
    return ((T(*)(T, T, T, T, T, T, T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6],
                                                      a[7], a[8], a[9], a[10]);
  case 12:
    return ((T(*)(T, T, T, T, T, T, T, T, T, T, T, T))f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6],
                                                         a[7], a[8], a[9], a[10], a[11]);
  case 13:
    return ((T(*)(T, T, T, T, T, T, T, T, T, T, T, T, T))f)(
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12]);
  case 14:
    return ((T(*)(T, T, T, T, T, T, T, T, T, T, T, T, T, T))f)(
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13]);
  case 15:
    return ((T(*)(T, T, T, T, T, T, T, T, T, T, T, T, T, T, T))f)(
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13],
        a[14]);
  case 16:
    return ((T(*)(T, T, T, T, T, T, T, T, T, T, T, T, T, T, T, T))f)(
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13],
        a[14], a[15]);
  default: return ((T(*)(T *))f)(a);
  }
}

/* The arguments that the closure f already holds go to `to`, each counted; f is used up. */
static void fv_unpack(fv_a f, unsigned held, fv_a *to) {
  fv_a *from = lean_closure_arg_cptr(f);
  if (lean_is_exclusive(f)) {
    for (unsigned i = 0; i < held; i++) to[i] = from[i];
    lean_free_object(f);
  } else {
    for (unsigned i = 0; i < held; i++) {
      to[i] = from[i];
      lean_inc(to[i]);
    }
    lean_dec_ref(f);
  }
}
static fv_a fv_apply(fv_a f, unsigned n, fv_a *args) {
  for (;;) {
    if (lean_is_scalar(f)) { /* a proof: it has no code + takes anything */
      for (unsigned i = 0; i < n; i++) lean_dec(args[i]);
      return f;
    }
    unsigned arity = lean_closure_arity(f), held = lean_closure_num_fixed(f), missing = arity - held;
    void *code = lean_closure_fun(f);
    if (n < missing) {
      fv_a more = lean_alloc_closure(code, arity, held + n);
      fv_unpack(f, held, lean_closure_arg_cptr(more));
      for (unsigned i = 0; i < n; i++) lean_closure_arg_cptr(more)[held + i] = args[i];
      return more;
    }
    fv_a few[LEAN_CLOSURE_MAX_ARGS];
    fv_a *all = arity <= LEAN_CLOSURE_MAX_ARGS ? few : __builtin_alloca(arity * sizeof(fv_a));
    fv_unpack(f, held, all);
    for (unsigned i = 0; i < missing; i++) all[held + i] = args[i];
    fv_a result = fv_call(code, arity, all);
    if (n == missing) return result;
    f = result;
    args += missing;
    n -= missing;
  }
}
LEAN_EXPORT fv_a lean_apply_n(fv_a f, unsigned n, fv_a *args) { return fv_apply(f, n, args); }
LEAN_EXPORT fv_a lean_apply_m(fv_a f, unsigned n, fv_a *args) { return fv_apply(f, n, args); }
#define FV_APPLY(n, takes, ...) \
  LEAN_EXPORT fv_a lean_apply_##n takes { return fv_apply(f, n, (fv_a[]){__VA_ARGS__}); }
FV_APPLY(1, (fv_a f, fv_a a), a)
FV_APPLY(2, (fv_a f, fv_a a, fv_a b), a, b)
FV_APPLY(3, (fv_a f, fv_a a, fv_a b, fv_a c), a, b, c)
FV_APPLY(4, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d), a, b, c, d)
FV_APPLY(5, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e), a, b, c, d, e)
FV_APPLY(6, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g), a, b, c, d, e, g)
FV_APPLY(7, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h), a, b, c, d, e, g, h)
FV_APPLY(8, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i), a, b, c, d, e,
         g, h, i)
FV_APPLY(9, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j), a, b,
         c, d, e, g, h, i, j)
FV_APPLY(10, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j, fv_a k),
         a, b, c, d, e, g, h, i, j, k)
FV_APPLY(11, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j, fv_a k,
              fv_a l), a, b, c, d, e, g, h, i, j, k, l)
FV_APPLY(12, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j, fv_a k,
              fv_a l, fv_a m), a, b, c, d, e, g, h, i, j, k, l, m)
FV_APPLY(13, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j, fv_a k,
              fv_a l, fv_a m, fv_a n), a, b, c, d, e, g, h, i, j, k, l, m, n)
FV_APPLY(14, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j, fv_a k,
              fv_a l, fv_a m, fv_a n, fv_a o), a, b, c, d, e, g, h, i, j, k, l, m, n, o)
FV_APPLY(15, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j, fv_a k,
              fv_a l, fv_a m, fv_a n, fv_a o, fv_a p), a, b, c, d, e, g, h, i, j, k, l, m, n, o, p)
FV_APPLY(16, (fv_a f, fv_a a, fv_a b, fv_a c, fv_a d, fv_a e, fv_a g, fv_a h, fv_a i, fv_a j, fv_a k,
              fv_a l, fv_a m, fv_a n, fv_a o, fv_a p, fv_a q), a, b, c, d, e, g, h, i, j, k, l, m, n,
         o, p, q)

/* ---- Tasks run at once, where the program makes them (as Lean's runtime without a task manager):
   a task = its value. */

LEAN_EXPORT lean_obj_res lean_task_pure(lean_obj_arg value) {
  lean_task_object *t = (lean_task_object *)lean_alloc_small_object(sizeof(lean_task_object));
  lean_set_st_header((fv_obj *)t, LeanTask, 0);
  t->m_value = value;
  t->m_imp = 0;
  return (fv_obj *)t;
}
LEAN_EXPORT b_lean_obj_res lean_task_get(b_lean_obj_arg t) { return lean_to_task(t)->m_value; }
LEAN_EXPORT lean_obj_res lean_task_spawn_core(lean_obj_arg f, unsigned priority, bool keep_alive) {
  (void)priority, (void)keep_alive;
  return lean_task_pure(lean_apply_1(f, lean_box(0)));
}
LEAN_EXPORT lean_obj_res lean_task_map_core(lean_obj_arg f, lean_obj_arg t, unsigned priority,
                                            bool sync, bool keep_alive) {
  (void)priority, (void)sync, (void)keep_alive;
  return lean_task_pure(lean_apply_1(f, lean_task_get_own(t)));
}
LEAN_EXPORT lean_obj_res lean_task_bind_core(lean_obj_arg t, lean_obj_arg f, unsigned priority,
                                             bool sync, bool keep_alive) {
  (void)priority, (void)sync, (void)keep_alive;
  return lean_apply_1(f, lean_task_get_own(t));
}

/* ---- Lean's own names (`Lean.Name`): equal = the same parts, from the last one on. */
LEAN_EXPORT uint8_t lean_name_eq(b_lean_obj_arg a, b_lean_obj_arg b) {
  for (; a != b; a = lean_ctor_get(a, 0), b = lean_ctor_get(b, 0)) {
    if (lean_is_scalar(a) || lean_is_scalar(b) || lean_ptr_tag(a) != lean_ptr_tag(b)) return 0;
    fv_obj *x = lean_ctor_get(a, 1), *y = lean_ctor_get(b, 1);
    if (!(lean_ptr_tag(a) == 1 ? lean_string_eq(x, y) : lean_nat_eq(x, y))) return 0;
  }
  return 1;
}

LEAN_EXPORT lean_obj_res lean_system_platform_nbits(lean_obj_arg unit) {
  (void)unit;
  return lean_box(8 * sizeof(void *));
}
