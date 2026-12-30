/* Memory. One heap that grows upward, cut into blocks by size class; a free list per class.

   A call's blocks are all given back at once, at the next call (`fv_forget`). A constant that a
   program makes on first use has to stay: while it is made, blocks come from a second arena, whose
   pieces are cut out of the same heap. Each piece is pinned; the calls after it step over it. So a
   constant keeps its own blocks + nothing else of the call that made it.

   Every block starts at 4 mod 8 and lean.h puts a 4-byte size before a small object: objects stand
   at 0 mod 8, where a field of 8 bytes may be read. */

enum { FV_CLASSES = 125, FV_PIECE = 4096 };
#define FV_LARGEST ((size_t)1 << 31)

typedef struct {
  unsigned index;
  size_t size;
} fv_class;

/* 8, 16, … 256 bytes, then four sizes for each doubling up to 2 GiB. */
static inline fv_class fv_class_of(size_t n) {
  if (n <= 256) {
    unsigned index = n ? (unsigned)((n + 7) / 8) : 1;
    return (fv_class){index, (size_t)index * 8};
  }
  unsigned top = 31 - (unsigned)__builtin_clz((uint32_t)(n - 1));
  unsigned quarter = (unsigned)((n - 1) >> (top - 2)) & 3;
  return (fv_class){33 + (top - 8) * 4 + quarter, (size_t)(5 + quarter) << (top - 2)};
}

typedef struct {
  void *free[FV_CLASSES]; /* freed blocks of a class, linked through their first word */
  char *next, *end;       /* the part of the heap from which new blocks are cut */
} fv_arena;

/* A pinned piece, at its own start. */
typedef struct fv_pin {
  struct fv_pin *above;
  char *end;
} fv_pin;

/* `fv_arena_now` = the arena in use, `fv_arena_other` = the other one of the two. */
static fv_arena fv_arena_now, fv_arena_other;
static unsigned fv_making;      /* constants being made, one inside the other */
static char *fv_base, *fv_limit; /* the heap: where it starts, where the memory ends today */
static fv_pin *fv_lowest;       /* the pinned pieces, from the lowest up */
static fv_pin *fv_passed, *fv_ahead; /* the pins on both sides of the call's arena */
static fv_pin *fv_latest;       /* the piece from which constants are cut */

extern char __heap_base[];

static bool fv_grow(size_t need) {
  size_t pages = (need + 65535) >> 16, quarter = __builtin_wasm_memory_size(0) / 4;
  if (__builtin_wasm_memory_grow(0, pages + quarter) == (size_t)-1 &&
      __builtin_wasm_memory_grow(0, pages) == (size_t)-1)
    return false;
  fv_limit = (char *)(__builtin_wasm_memory_size(0) << 16);
  return true;
}

/* `size` bytes for the call from the heap: past a pin where the gap before it is too small. 0 = the
   memory ends. */
static char *fv_cut(fv_arena *call, size_t size) {
  while (size > (size_t)(call->end - call->next)) {
    if (fv_ahead) {
      call->next = fv_ahead->end;
      fv_passed = fv_ahead;
      fv_ahead = fv_ahead->above;
    } else if (!fv_grow(size - (size_t)(call->end - call->next))) {
      return 0;
    }
    call->end = fv_ahead ? (char *)fv_ahead : fv_limit;
  }
  char *block = call->next;
  call->next += size;
  return block;
}

/* Room for a constant's block of `size` bytes: the present piece made longer where the heap goes on
   behind it, else a new one. */
static bool fv_pin_piece(size_t size) {
  size_t room = size + sizeof(fv_pin);
  if (room < FV_PIECE) room = FV_PIECE;
  char *piece = fv_cut(&fv_arena_other, room);
  if (!piece) return false;
  if (fv_latest && fv_latest->end == piece) {
    fv_latest->end = fv_arena_now.end = piece + room;
    return true;
  }
  fv_pin *pin = (fv_pin *)piece;
  *pin = (fv_pin){fv_ahead, piece + room};
  if (fv_passed) fv_passed->above = pin;
  else fv_lowest = pin;
  fv_passed = fv_latest = pin;
  fv_arena_now.next = piece + sizeof(fv_pin);
  fv_arena_now.end = piece + room;
  return true;
}

void *malloc(size_t n) {
  if (n > FV_LARGEST) return 0;
  fv_class class = fv_class_of(n);
  void *block = fv_arena_now.free[class.index];
  if (block) {
    fv_arena_now.free[class.index] = *(void **)block;
    return block;
  }
  if (class.size > (size_t)(fv_arena_now.end - fv_arena_now.next)) {
    if (!fv_making) return fv_cut(&fv_arena_now, class.size);
    if (!fv_pin_piece(class.size)) return 0;
  }
  block = fv_arena_now.next;
  fv_arena_now.next += class.size;
  return block;
}

/* A block goes back to the arena in use, which is its own: what a constant's initializer frees it
   has also made, and a finished constant is never freed. */
void free_sized(void *block, size_t n) {
  fv_class class = fv_class_of(n);
  *(void **)block = fv_arena_now.free[class.index];
  fv_arena_now.free[class.index] = block;
}

static void fv_swap(void) {
  fv_arena now = fv_arena_now;
  fv_arena_now = fv_arena_other;
  fv_arena_other = now;
}
/* Around the making of a constant (the start, a once cell, a constant's thunk). */
static void fv_constant_begin(void) {
  if (fv_making++ == 0) fv_swap();
}
static void fv_constant_end(void) {
  if (--fv_making == 0) fv_swap();
}

/* The next call starts: every block of the calls before it is free again. */
static void fv_forget(void) {
  memset(fv_arena_now.free, 0, sizeof fv_arena_now.free);
  fv_passed = 0;
  fv_ahead = fv_lowest;
  fv_arena_now.next = fv_base;
  fv_arena_now.end = fv_ahead ? (char *)fv_ahead : fv_limit;
}
static void fv_memory_start(void) {
  fv_base = (char *)((((size_t)__heap_base + 7) & ~(size_t)7) + 4);
  fv_limit = (char *)(__builtin_wasm_memory_size(0) << 16);
  fv_forget();
}
