/* The face of the module (contract W2-W4). Before this text stand the programs + `fv_start_constants`,
   which sets the constants that Lean's module initializers set; after it one line for each program:
   FV_PROGRAM(<name>, <its C function>, <1 = it can refuse its input>). */

/* A trap leaves the state at FV_INSIDE: every later call traps too. Volatile: C knows no traps, so a
   compiler that sees through a program takes the write before it for a dead one. */
static volatile enum { FV_NEW, FV_READY, FV_INSIDE } fv_state;
static uint32_t fv_live, fv_asked; /* the place that the next call may use, 0 = none; its size */
static struct {
  uint32_t status, place, size;
} fv_answer;

static uint32_t fv_place_of(const void *p) { return (uint32_t)(size_t)p; }

static uint32_t fv_alloc(uint32_t size) {
  size_t *block = 0;
  size_t around = sizeof(size_t) + sizeof(lean_sarray_object);
  if (size <= FV_LARGEST - around) block = malloc(around + size);
  if (!block) return 0;
  *block = sizeof(lean_sarray_object) + size;
  fv_obj *input = (fv_obj *)(block + 1);
  lean_set_st_header(input, LeanScalarArray, 1);
  lean_to_sarray(input)->m_size = size;
  lean_to_sarray(input)->m_capacity = size;
  return fv_place_of(lean_sarray_cptr(input));
}
__attribute__((export_name("fvdep_alloc"))) uint32_t fvdep_alloc(uint32_t size) {
  bool first = fv_state == FV_NEW;
  if (fv_state == FV_INSIDE) FV_STOP();
  fv_state = FV_INSIDE;
  if (first) {
    fv_memory_start();
    fv_constant_begin();
    fv_start_constants();
    fv_constant_end();
  }
  fv_forget();
  fv_live = fv_alloc(size);
  fv_asked = size;
  fv_state = FV_READY;
  return fv_live;
}

static uint32_t fv_run(fv_obj *(*program)(fv_obj *), bool refuses, uint32_t place, uint32_t size) {
  if (fv_state != FV_READY || place == 0 || place != fv_live || size > fv_asked) FV_STOP();
  fv_state = FV_INSIDE;
  fv_live = 0;
  fv_obj *input = (fv_obj *)(size_t)(place - sizeof(lean_sarray_object));
  lean_to_sarray(input)->m_size = size;
  fv_obj *result = program(input);
  fv_answer.status = refuses && lean_is_scalar(result);
  fv_answer.place = fv_answer.size = 0;
  if (!fv_answer.status) {
    if (refuses) result = lean_ctor_get(result, 0);
    fv_answer.place = fv_place_of(lean_sarray_cptr(result));
    fv_answer.size = (uint32_t)lean_sarray_size(result);
  }
  fv_state = FV_READY;
  return fv_place_of(&fv_answer);
}
#define FV_PROGRAM(name, function, refuses) \
  __attribute__((export_name("fvdep_call_" #name))) uint32_t fvdep_call_##name(uint32_t place, \
                                                                               uint32_t size) { \
    return fv_run(function, refuses, place, size); \
  }
