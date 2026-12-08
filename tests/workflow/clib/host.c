/* U9-D1b's C host (contract docs/contracts/U9-clib.md S1-S4, N; tests/workflow/cases.py
   W.clib.host + W.clib.hooks): the seam-built launch libraries libfvdep_base64_encode.so +
   libfvdep_base64_decode.so, each in its own directory beside its own helper copy, through their
   C ABI. Usage: host <mode> — vectors | threads | fork | signals (the shipped helper), counts |
   fail-start | fail-init | nomem | skew (a test helper first on the loader path: fvdep-dev clib
   helper --test).
   Prints one FAIL line per broken check; exit 0 = every check held. */
#define _GNU_SOURCE
#include <dirent.h>
#include <dlfcn.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#define FVDEP_OK 0
#define FVDEP_REJECTED 1
#define FVDEP_ERR_INIT 2
#define FVDEP_ERR_ARG 3
#define FVDEP_ERR_NOMEM 4
#define FVDEP_ERR_FORKED 5

int fvdep_call_base64_encode(const uint8_t *in, size_t in_len, uint8_t **out, size_t *out_len);
int fvdep_init_base64_encode(void);
void fvdep_free_base64_encode(uint8_t *p);
int fvdep_call_base64_decode(const uint8_t *in, size_t in_len, uint8_t **out, size_t *out_len);
int fvdep_init_base64_decode(void);
void fvdep_free_base64_decode(uint8_t *p);

typedef int (*call_fn)(const uint8_t *, size_t, uint8_t **, size_t *);
typedef void (*free_fn)(uint8_t *);
typedef void (*hook_fn)(void);
typedef void (*counts_fn)(int *, int *);

static int failures;
/* A non-NULL address: a status but FVDEP_OK must overwrite *out with NULL. */
static uint8_t dummy;

#define CHECK(cond, ...)                \
  do {                                  \
    if (!(cond)) {                      \
      failures++;                       \
      printf("FAIL line %d: ", __LINE__); \
      printf(__VA_ARGS__);              \
      printf("\n");                     \
    }                                   \
  } while (0)

/* One call on `in`: its status; with FVDEP_OK the output = want, released; else *out NULL + 0. */
static void expect(call_fn call, free_fn release, const char *in, int status, const char *want) {
  uint8_t *out = &dummy;
  size_t n = 7;
  int s = call((const uint8_t *)in, strlen(in), &out, &n);
  CHECK(s == status, "\"%s\": status %d, expected %d", in, s, status);
  if (s == FVDEP_OK) {
    CHECK(out != NULL && out != &dummy, "\"%s\": no buffer", in);
    CHECK(want && n == strlen(want) && (n == 0 || memcmp(out, want, n) == 0),
          "\"%s\": %zu bytes, expected \"%s\"", in, n, want ? want : "(none)");
    release(out);
  } else {
    CHECK(out == NULL && n == 0, "\"%s\": status %d left an output", in, s);
  }
}

#define ENC fvdep_call_base64_encode, fvdep_free_base64_encode
#define DEC fvdep_call_base64_decode, fvdep_free_base64_decode

/* RFC 4648 section 10's vectors. */
static const char *plain[] = {"", "f", "fo", "foo", "foob", "fooba", "foobar"};
static const char *coded[] = {"", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"};

/* Distinct mapped files whose path ends in `suffix` (/proc/self/maps). */
static int mapped(const char *suffix) {
  FILE *f = fopen("/proc/self/maps", "r");
  char line[4096], seen[16][4096];
  int k = 0;
  size_t sl = strlen(suffix);
  if (!f) return -1;
  while (fgets(line, sizeof line, f)) {
    line[strcspn(line, "\n")] = 0;
    char *p = strchr(line, '/');
    if (!p) continue;
    size_t pl = strlen(p);
    if (pl < sl || strcmp(p + pl - sl, suffix) != 0) continue;
    int dup = 0;
    for (int i = 0; i < k; i++) dup |= strcmp(seen[i], p) == 0;
    if (!dup && k < 16) strcpy(seen[k++], p);
  }
  fclose(f);
  return k;
}

static void vectors(void) {
  for (int i = 0; i < 7; i++) {
    expect(ENC, plain[i], FVDEP_OK, coded[i]);
    expect(DEC, coded[i], FVDEP_OK, plain[i]);
  }
  /* The canonical decoder: no padding, nonzero trailing bits, a line feed, padding alone. */
  expect(DEC, "Zg", FVDEP_REJECTED, NULL);
  expect(DEC, "Zh==", FVDEP_REJECTED, NULL);
  expect(DEC, "Zm9v\n", FVDEP_REJECTED, NULL);
  expect(DEC, "====", FVDEP_REJECTED, NULL);
  /* S3's argument rule: out or out_len NULL, in NULL with in_len > 0; NULL with 0 is legal. */
  uint8_t *o = &dummy;
  size_t n = 9;
  CHECK(fvdep_call_base64_encode((const uint8_t *)"f", 1, NULL, &n) == FVDEP_ERR_ARG && n == 0,
        "out NULL");
  CHECK(fvdep_call_base64_encode((const uint8_t *)"f", 1, &o, NULL) == FVDEP_ERR_ARG && o == NULL,
        "out_len NULL");
  o = &dummy;
  n = 9;
  CHECK(fvdep_call_base64_decode(NULL, 1, &o, &n) == FVDEP_ERR_ARG && o == NULL && n == 0,
        "in NULL with 1 byte");
  o = &dummy;
  n = 9;
  CHECK(fvdep_call_base64_encode(NULL, 0, &o, &n) == FVDEP_OK && o != NULL && o != &dummy && n == 0,
        "in NULL with 0 bytes");
  fvdep_free_base64_encode(o);
  fvdep_free_base64_encode(NULL);
  fvdep_free_base64_decode(NULL);
  CHECK(fvdep_init_base64_encode() == FVDEP_OK && fvdep_init_base64_decode() == FVDEP_OK, "init");
  /* S1: two directories, one helper + one runtime mapped. */
  CHECK(mapped("/libfvdep_shim.so.1") == 1, "%d helpers mapped", mapped("/libfvdep_shim.so.1"));
  CHECK(mapped("/libleanshared.so") == 1, "%d runtimes mapped", mapped("/libleanshared.so"));
}

struct job {
  int t, bad;
};

/* 200 round trips of distinct inputs (0-96 bytes) through both modules. */
static void *trips(void *arg) {
  struct job *j = arg;
  uint8_t buf[128];
  for (int i = 0; i < 200; i++) {
    size_t len = (size_t)(i % 97);
    for (size_t k = 0; k < len; k++) buf[k] = (uint8_t)(k * 31 + (size_t)i + (size_t)j->t * 7);
    uint8_t *e = NULL, *d = NULL;
    size_t en = 0, dn = 0;
    if (fvdep_call_base64_encode(buf, len, &e, &en) != FVDEP_OK || en != 4 * ((len + 2) / 3)) {
      j->bad++;
      continue;
    }
    if (fvdep_call_base64_decode(e, en, &d, &dn) != FVDEP_OK || dn != len ||
        (len && memcmp(d, buf, len) != 0))
      j->bad++;
    fvdep_free_base64_encode(e);
    fvdep_free_base64_decode(d);
  }
  return NULL;
}

static void threads(void) {
  struct job a = {1, 0}, b = {2, 0};
  pthread_t ta, tb;
  CHECK(pthread_create(&ta, NULL, trips, &a) == 0 && pthread_create(&tb, NULL, trips, &b) == 0,
        "pthread_create");
  pthread_join(ta, NULL);
  pthread_join(tb, NULL);
  CHECK(a.bad == 0 && b.bad == 0, "%d + %d round trips failed", a.bad, b.bad);
}

/* S4: after the first call a fork child gets ERR_ARG before ERR_FORKED; its free does nothing. */
static void forked(void) {
  expect(ENC, "f", FVDEP_OK, "Zg==");
  pid_t p = fork();
  if (p == 0) {
    int bad = 0;
    uint8_t *o = &dummy;
    size_t n = 9;
    int s = fvdep_call_base64_encode((const uint8_t *)"f", 1, &o, &n);
    if (s != FVDEP_ERR_FORKED || o != NULL || n != 0) bad |= 1;
    if (fvdep_call_base64_encode((const uint8_t *)"f", 1, NULL, &n) != FVDEP_ERR_ARG) bad |= 2;
    if (fvdep_init_base64_decode() != FVDEP_ERR_FORKED) bad |= 4;
    fvdep_free_base64_encode(NULL);
    _exit(bad);
  }
  int st = 0;
  CHECK(p > 0 && waitpid(p, &st, 0) == p, "fork");
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "child status %d", st);
  expect(ENC, "fo", FVDEP_OK, "Zm8=");
}

/* A signal set as the kernel prints it (/proc/<pid>/task/<tid>/status: bit n - 1 = signal n). */
static unsigned long long bits(const sigset_t *set) {
  unsigned long long b = 0;
  for (int s = 1; s <= 64; s++)
    if (sigismember(set, s) == 1) b |= 1ULL << (s - 1);
  return b;
}

/* The process's threads besides the calling (main) one, each task's SigBlk + Name as the kernel
   prints them: how many there are (-1 = unreadable); *exact = how many block exactly `want`; *bad =
   how many leave one of its signals unblocked, the first named in `first`. */
static int others(unsigned long long want, int *exact, int *bad, char *first, size_t cap) {
  char path[300], line[256], name[64] = "?";
  int n = 0;
  *exact = *bad = 0;
  DIR *d = opendir("/proc/self/task");
  if (!d) return -1;
  struct dirent *e;
  while ((e = readdir(d)) != NULL) {
    if (e->d_name[0] == '.' || atol(e->d_name) == (long)getpid()) continue;
    snprintf(path, sizeof path, "/proc/self/task/%s/status", e->d_name);
    FILE *f = fopen(path, "r");
    if (!f) continue;
    while (fgets(line, sizeof line, f)) {
      if (strncmp(line, "Name:", 5) == 0) sscanf(line + 5, "%63s", name);
      if (strncmp(line, "SigBlk:", 7) != 0) continue;
      unsigned long long m = strtoull(line + 7, NULL, 16);
      n++;
      if (m == want) (*exact)++;
      if ((m & want) != want && (*bad)++ == 0)
        snprintf(first, cap, "%.20s %.63s %llx", e->d_name, name, m);
    }
    fclose(f);
  }
  closedir(d);
  return n;
}

static void on_pipe(int sig) { (void)sig; }

/* S2: the module initializer keeps SIGPIPE's disposition; the dispatcher blocks exactly every
   blockable signal but the synchronous faults; no other thread fvdep or Lean's runtime starts takes
   one of those signals (its libuv thread inherits the dispatcher's mask; the kernel's io_uring
   threads — measured: iou-sqp-<pid>, libuv's submission-queue poller — block every signal but
   SIGKILL + SIGSTOP); the calling thread's own mask stays as it was. */
static void signals(void) {
  struct sigaction act, now;
  memset(&act, 0, sizeof act);
  act.sa_handler = on_pipe;
  sigset_t mine, after, dispatcher;
  sigemptyset(&mine);
  sigaddset(&mine, SIGUSR1);
  CHECK(sigaction(SIGPIPE, &act, NULL) == 0 && pthread_sigmask(SIG_SETMASK, &mine, NULL) == 0,
        "setup");
  expect(ENC, "f", FVDEP_OK, "Zg==");
  CHECK(fvdep_init_base64_decode() == FVDEP_OK, "init");
  CHECK(sigaction(SIGPIPE, NULL, &now) == 0 && now.sa_handler == on_pipe, "SIGPIPE's handler lost");
  CHECK(pthread_sigmask(SIG_SETMASK, NULL, &after) == 0 && bits(&after) == bits(&mine),
        "the caller's mask %llx, expected %llx", bits(&after), bits(&mine));
  sigfillset(&dispatcher);
  int faults[] = {SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGTRAP, SIGSYS};
  for (int i = 0; i < 6; i++) sigdelset(&dispatcher, faults[i]);
  /* The kernel never blocks SIGKILL + SIGSTOP. */
  unsigned long long want = bits(&dispatcher) & ~(1ULL << (SIGKILL - 1)) & ~(1ULL << (SIGSTOP - 1));
  int exact, bad;
  char first[128] = "";
  int n = others(want, &exact, &bad, first, sizeof first);
  CHECK(n >= 1 && exact >= 1 && bad == 0,
        "%d threads besides the caller's: %d block exactly %llx, %d leave one of its signals "
        "unblocked (first: %s)",
        n, exact, want, bad, first);
}

static void *hook(const char *name) {
  void *p = dlsym(RTLD_DEFAULT, name);
  if (!p) {
    printf("FAIL no %s: the test helper is not loaded\n", name);
    exit(2);
  }
  return p;
}

static void counts(int inits, int calls) {
  int i = -1, c = -1;
  ((counts_fn)hook("fvdep_shim_test_counts"))(&i, &c);
  CHECK(i == inits && c == calls, "counts %d/%d, expected %d/%d", i, c, inits, calls);
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: host <mode>\n");
    return 2;
  }
  const char *m = argv[1];
  if (strcmp(m, "vectors") == 0) {
    vectors();
  } else if (strcmp(m, "threads") == 0) {
    threads();
  } else if (strcmp(m, "fork") == 0) {
    forked();
  } else if (strcmp(m, "signals") == 0) {
    signals();
  } else if (strcmp(m, "counts") == 0) {
    /* inits = initializers run, calls = calls run (a rejection included). */
    counts(0, 0);
    expect(ENC, "f", FVDEP_OK, "Zg==");
    counts(1, 1);
    expect(DEC, "Zg==", FVDEP_OK, "f");
    counts(2, 2);
    CHECK(fvdep_init_base64_encode() == FVDEP_OK, "init again");
    expect(DEC, "Zg", FVDEP_REJECTED, NULL);
    counts(2, 3);
  } else if (strcmp(m, "fail-start") == 0) {
    /* S2: a failed start poisons the helper: every module, call + init; ERR_ARG still first. */
    ((hook_fn)hook("fvdep_shim_test_fail_start"))();
    size_t n = 9;
    int s = fvdep_call_base64_encode((const uint8_t *)"f", 1, NULL, &n);
    CHECK(s == FVDEP_ERR_ARG, "arg first");
    expect(ENC, "f", FVDEP_ERR_INIT, NULL);
    expect(DEC, "Zg==", FVDEP_ERR_INIT, NULL);
    CHECK(fvdep_init_base64_decode() == FVDEP_ERR_INIT, "init after a failed start");
    counts(0, 0);
  } else if (strcmp(m, "fail-init") == 0) {
    /* S2: a failed initializer poisons the helper for every module after it. */
    ((hook_fn)hook("fvdep_shim_test_fail_next_init"))();
    CHECK(fvdep_init_base64_encode() == FVDEP_ERR_INIT, "the failing initializer");
    counts(1, 0);
    expect(ENC, "f", FVDEP_ERR_INIT, NULL);
    expect(DEC, "Zg==", FVDEP_ERR_INIT, NULL);
    CHECK(fvdep_init_base64_decode() == FVDEP_ERR_INIT, "another module's init");
    counts(1, 0);
  } else if (strcmp(m, "nomem") == 0) {
    /* S3: the output buffer's malloc fails once; a rejection allocates nothing. */
    ((hook_fn)hook("fvdep_shim_test_fail_next_alloc"))();
    expect(DEC, "Zg", FVDEP_REJECTED, NULL);
    expect(ENC, "f", FVDEP_ERR_NOMEM, NULL);
    expect(ENC, "f", FVDEP_OK, "Zg==");
    counts(2, 3);
  } else if (strcmp(m, "skew") == 0) {
    /* S1: a helper of another shim id refuses the module; the call never reaches the dispatcher. */
    expect(ENC, "f", FVDEP_ERR_INIT, NULL);
    CHECK(fvdep_init_base64_decode() == FVDEP_ERR_INIT, "init under another id");
    counts(0, 0);
  } else {
    fprintf(stderr, "host: unknown mode %s\n", m);
    return 2;
  }
  return failures ? 1 : 0;
}
