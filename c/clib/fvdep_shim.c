/* The shared helper libfvdep_shim.so.1 (contract docs/contracts/U9-clib.md S1-S6; residue
   `c-shim`): one dispatcher thread per process runs every fvdep call + Lean initializer, one at a
   time. Parameters: -DFVDEP_SHIM_ID="<id>" (+ -DFVDEP_SHIM_TEST: the test-only controls of N). */
#include "fvdep_glibc.h"
#include "fvdep_shim.h"

#ifndef FVDEP_SHIM_ID
#error "fvdep_shim.c needs FVDEP_SHIM_ID"
#endif

#define FVDEP_API __attribute__((visibility("default")))

/* Exported by libleanshared.so (runtime/thread.cpp); lean.h does not declare it. */
void lean_initialize_thread(void);

enum { IDLE, POSTED, DONE };
enum { JOB_INIT, JOB_CALL };

/* S4: 0 until the first entry's compare-and-swap; read by every entry before any lock. */
static int owner;
/* Zero bytes = PTHREAD_ONCE_INIT, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER (S8). */
static fvdep_pthread_once_t boot_once;
static fvdep_pthread_mutex_t mu;
static fvdep_pthread_cond_t cv_idle, cv_work, cv_done;
/* Under mu, or written once inside boot_once; `poisoned` also by the dispatcher while it runs a job
   (state = POSTED: no other thread reads it then; mu orders the write before DONE). */
static int started, ready, poisoned, state = IDLE;
/* The dispatcher's alone. */
static int thread_cached;
static struct {
  int kind;
  struct fvdep_module *m;
  const uint8_t *in;
  size_t n;
  uint8_t *out;
  size_t out_n;
  int status;
} job;

#ifdef FVDEP_SHIM_TEST
static int test_fail_start, test_fail_init, test_fail_alloc, test_inits, test_calls;
FVDEP_API void fvdep_shim_test_fail_start(void) {
  __atomic_store_n(&test_fail_start, 1, __ATOMIC_SEQ_CST);
}
FVDEP_API void fvdep_shim_test_fail_next_init(void) {
  __atomic_store_n(&test_fail_init, 1, __ATOMIC_SEQ_CST);
}
FVDEP_API void fvdep_shim_test_fail_next_alloc(void) {
  __atomic_store_n(&test_fail_alloc, 1, __ATOMIC_SEQ_CST);
}
FVDEP_API void fvdep_shim_test_counts(int *inits, int *calls) {
  if (inits) *inits = __atomic_load_n(&test_inits, __ATOMIC_SEQ_CST);
  if (calls) *calls = __atomic_load_n(&test_calls, __ATOMIC_SEQ_CST);
}
#endif

/* S4: the first entry's pid becomes the owner; another pid = a fork child. */
static int owner_check(void) {
  int me = getpid();
  int expected = 0;
  if (__atomic_compare_exchange_n(&owner, &expected, me, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
    return FVDEP_OK;
  return expected == me ? FVDEP_OK : FVDEP_ERR_FORKED;
}

/* S2: a module's initializer once, SIGPIPE's disposition kept; any error poisons the helper. */
static int run_init(struct fvdep_module *m) {
  if (m->initialized) return FVDEP_OK;
  fvdep_sigaction_t pipe;
  if (sigaction(FVDEP_SIGPIPE, NULL, &pipe) != 0) {
    poisoned = 1;
    return FVDEP_ERR_INIT;
  }
  lean_object *r = m->init(1);
  int ok = !lean_io_result_is_error(r);
  lean_dec(r);
  if (!thread_cached) {
    lean_initialize_thread();
    thread_cached = 1;
  }
#ifdef FVDEP_SHIM_TEST
  __atomic_add_fetch(&test_inits, 1, __ATOMIC_SEQ_CST);
  if (__atomic_exchange_n(&test_fail_init, 0, __ATOMIC_SEQ_CST)) ok = 0;
#endif
  if (ok) lean_io_mark_end_initialization();
  if (sigaction(FVDEP_SIGPIPE, &pipe, NULL) != 0) ok = 0;
  if (!ok) {
    poisoned = 1;
    return FVDEP_ERR_INIT;
  }
  m->initialized = 1;
  return FVDEP_OK;
}

/* S3: the input copied into a fresh ByteArray, the bound function applied (owned), the result's
   bytes copied into a malloc'd buffer of at least one byte, the Lean result released once. */
static int run_call(struct fvdep_module *m) {
  int s = run_init(m);
  if (s != FVDEP_OK) return s;
#ifdef FVDEP_SHIM_TEST
  __atomic_add_fetch(&test_calls, 1, __ATOMIC_SEQ_CST);
#endif
  lean_object *arg = lean_alloc_sarray(1, job.n, job.n);
  if (job.n) __builtin_memcpy(lean_sarray_cptr(arg), job.in, job.n);
  lean_object *r = m->fn(arg);
  lean_object *bytes = r;
  if (m->option) {
    if (lean_is_scalar(r)) return FVDEP_REJECTED;
    bytes = lean_ctor_get(r, 0);
  }
  size_t k = lean_sarray_size(bytes);
  uint8_t *o = NULL;
#ifdef FVDEP_SHIM_TEST
  if (!__atomic_exchange_n(&test_fail_alloc, 0, __ATOMIC_SEQ_CST))
#endif
    o = malloc(k ? k : 1);
  if (o && k) __builtin_memcpy(o, lean_sarray_cptr(bytes), k);
  lean_dec(r);
  if (!o) return FVDEP_ERR_NOMEM;
  job.out = o;
  job.out_n = k;
  return FVDEP_OK;
}

static void *worker(void *unused) {
  (void)unused;
  pthread_mutex_lock(&mu);
  ready = 1;
  pthread_cond_broadcast(&cv_done);
  for (;;) {
    while (state != POSTED) pthread_cond_wait(&cv_work, &mu);
    pthread_mutex_unlock(&mu);
    job.status = job.kind == JOB_INIT ? run_init(job.m) : run_call(job.m);
    pthread_mutex_lock(&mu);
    state = DONE;
    pthread_cond_broadcast(&cv_done);
  }
  return NULL;
}

/* S2: every blockable signal blocked but the synchronous faults. */
static int worker_mask(fvdep_sigset_t *set) {
  return sigfillset(set) == 0 && sigdelset(set, FVDEP_SIGSEGV) == 0 &&
         sigdelset(set, FVDEP_SIGBUS) == 0 && sigdelset(set, FVDEP_SIGFPE) == 0 &&
         sigdelset(set, FVDEP_SIGILL) == 0 && sigdelset(set, FVDEP_SIGTRAP) == 0 &&
         sigdelset(set, FVDEP_SIGSYS) == 0;
}

/* S2: the dispatcher (detached, 1 GiB stack, its own mask; the creating thread's mask restored);
   a failed start poisons the helper. */
static void boot(void) {
  fvdep_pthread_attr_t attr;
  fvdep_sigset_t block, old;
  fvdep_pthread_t thread;
#ifdef FVDEP_SHIM_TEST
  if (__atomic_load_n(&test_fail_start, __ATOMIC_SEQ_CST)) {
    poisoned = 1;
    return;
  }
#endif
  if (pthread_attr_init(&attr) != 0) {
    poisoned = 1;
    return;
  }
  int ok = pthread_attr_setdetachstate(&attr, FVDEP_PTHREAD_CREATE_DETACHED) == 0 &&
           pthread_attr_setstacksize(&attr, (size_t)1 << 30) == 0 && worker_mask(&block) &&
           pthread_sigmask(FVDEP_SIG_SETMASK, &block, &old) == 0;
  if (ok) {
    ok = pthread_create(&thread, &attr, worker, NULL) == 0;
    if (pthread_sigmask(FVDEP_SIG_SETMASK, &old, NULL) != 0) ok = 0;
  }
  if (pthread_attr_destroy(&attr) != 0) ok = 0;
  if (!ok) {
    poisoned = 1;
    return;
  }
  pthread_mutex_lock(&mu);
  while (!ready) pthread_cond_wait(&cv_done, &mu);
  pthread_mutex_unlock(&mu);
  started = 1;
}

/* S2 + S3: one job at a time on the dispatcher, deferred cancellation disabled meanwhile. */
static int dispatch(int kind, struct fvdep_module *m, const uint8_t *in, size_t n, uint8_t **out,
                    size_t *out_n) {
  int cancel;
  if (pthread_setcancelstate(FVDEP_PTHREAD_CANCEL_DISABLE, &cancel) != 0) return FVDEP_ERR_INIT;
  int s = FVDEP_ERR_INIT;
  if (pthread_once(&boot_once, boot) == 0 && started && pthread_mutex_lock(&mu) == 0) {
    while (state != IDLE) pthread_cond_wait(&cv_idle, &mu);
    if (!poisoned) {
      job.kind = kind;
      job.m = m;
      job.in = in;
      job.n = n;
      job.out = NULL;
      job.out_n = 0;
      state = POSTED;
      pthread_cond_signal(&cv_work);
      while (state != DONE) pthread_cond_wait(&cv_done, &mu);
      s = job.status;
      if (s == FVDEP_OK && kind == JOB_CALL) {
        *out = job.out;
        *out_n = job.out_n;
      }
      state = IDLE;
      pthread_cond_signal(&cv_idle);
    }
    pthread_mutex_unlock(&mu);
  }
  pthread_setcancelstate(cancel, NULL);
  return s;
}

/* S3: statuses in order ERR_ARG, ERR_FORKED, ERR_INIT (another id included), then the call's. */
FVDEP_API int fvdep_shim_call(const char *id, struct fvdep_module *m, const uint8_t *in,
                              size_t in_len, uint8_t **out, size_t *out_len) {
  if (out) *out = NULL;
  if (out_len) *out_len = 0;
  if (!out || !out_len || (!in && in_len) || lean_alloc_sarray_would_overflow(1, in_len))
    return FVDEP_ERR_ARG;
  if (owner_check() != FVDEP_OK) return FVDEP_ERR_FORKED;
  if (__builtin_strcmp(id, FVDEP_SHIM_ID) != 0) return FVDEP_ERR_INIT;
  return dispatch(JOB_CALL, m, in, in_len, out, out_len);
}

FVDEP_API int fvdep_shim_init(const char *id, struct fvdep_module *m) {
  if (owner_check() != FVDEP_OK) return FVDEP_ERR_FORKED;
  if (__builtin_strcmp(id, FVDEP_SHIM_ID) != 0) return FVDEP_ERR_INIT;
  return dispatch(JOB_INIT, m, NULL, 0, NULL, NULL);
}

/* S3 + S4: NULL = no effect; in a fork child the buffer leaks (free is not async-signal-safe). */
FVDEP_API void fvdep_shim_free(uint8_t *p) {
  if (!p) return;
  int o = __atomic_load_n(&owner, __ATOMIC_SEQ_CST);
  if (o != 0 && getpid() != o) return;
  free(p);
}
