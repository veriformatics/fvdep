/* The runtime of c/wasm on this machine beside Lean's own (`reference.c`, a shared object of its own):
   one input runs in both, the transcripts must be equal. Of lane.c + of the fuzzer's harness. */
#include "heap.c"

#include <object.c>

#include <array.c>

#include <string.c>

#include <digits.c>

#include <number.c>

#include "driver.c"

#include "cases.c"
#include <dlfcn.h>

static struct {
  unsigned (*count)(void);
  const char *(*name)(unsigned);
  size_t (*run)(unsigned, const uint8_t *, size_t, char *, size_t);
} theirs;

static _Noreturn void both_die(const char *what) {
  fprintf(stderr, "wasm-runtime: %s\n", what);
  exit(2);
}
static void both_open(const char *path) {
  void *so = dlopen(path, RTLD_NOW | RTLD_LOCAL);
  if (!so) both_die(dlerror());
  void (*start)(void);
  *(void **)&start = dlsym(so, "driver_start");
  *(void **)&theirs.count = dlsym(so, "driver_count");
  *(void **)&theirs.name = dlsym(so, "driver_name");
  *(void **)&theirs.run = dlsym(so, "driver_run");
  if (!start || !theirs.count || !theirs.name || !theirs.run) both_die("the reference lacks a function");
  start();
  bool same = theirs.count() == driver_count();
  for (unsigned i = 0; same && i < driver_count(); i++) same = !strcmp(theirs.name(i), driver_name(i));
  if (!same) both_die("the reference has other operations");
}

static char text_ours[TEXT_ROOM + 1], text_theirs[TEXT_ROOM + 1];

/* false = the transcripts differ, + the first difference is printed. */
static bool both_equal(unsigned at, const uint8_t *bytes, size_t n) {
  size_t a = theirs.run(at, bytes, n, text_theirs, TEXT_ROOM);
  size_t b = driver_run(at, bytes, n, text_ours, TEXT_ROOM);
  if (a == b && memcmp(text_theirs, text_ours, a) == 0) return true;
  size_t i = 0;
  while (i < a && i < b && text_theirs[i] == text_ours[i]) i++;
  size_t from = i > 200 ? i - 200 : 0;
  printf("  at character %zu of the transcript of %s\n  Lean's: …%.*s\n  fvdep's: …%.*s\n", i,
         driver_name(at), (int)(a - from < 300 ? a - from : 300), text_theirs + from,
         (int)(b - from < 300 ? b - from : 300), text_ours + from);
  return false;
}
