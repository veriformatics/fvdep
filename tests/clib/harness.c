#define _GNU_SOURCE
#include ENC_HEADER
#include ENC_HEADER
#ifndef NO_DECODER
#include "fvdep_base64_decode.h"
#endif

#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <link.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#if !defined(FVDEP_OK) || !defined(FVDEP_REJECTED) || !defined(FVDEP_ERR_INIT) || !defined(FVDEP_ERR_ARG) || !defined(FVDEP_ERR_NOMEM) || !defined(FVDEP_ERR_FORKED)
#error expected all six public status macros
#endif
_Static_assert(FVDEP_OK == 0 && FVDEP_REJECTED == 1 && FVDEP_ERR_INIT == 2 && FVDEP_ERR_ARG == 3 &&
    FVDEP_ERR_NOMEM == 4 && FVDEP_ERR_FORKED == 5, "S3 status values");
_Static_assert(sizeof(size_t) == 8, "Linux x86-64 LP64 ABI");

#define SYM_(role, module) fvdep_##role##_##module
#define SYM(role, module) SYM_(role, module)
#define TEXT_(x) #x
#define TEXT(x) TEXT_(x)
#define REQUIRE(expr) do { if (!(expr)) die(#expr, __LINE__); } while (0)

typedef int (*call_t)(const uint8_t *, size_t, uint8_t **, size_t *);
typedef int (*init_t)(void);
typedef void (*free_t)(uint8_t *);
#define TYPES(m) \
    _Static_assert(__builtin_types_compatible_p(__typeof__(&SYM(call, m)), call_t), "S3 call"); \
    _Static_assert(__builtin_types_compatible_p(__typeof__(&SYM(init, m)), init_t), "S3 init"); \
    _Static_assert(__builtin_types_compatible_p(__typeof__(&SYM(free, m)), free_t), "S3 free")
TYPES(ENC_MODULE);
#ifndef NO_DECODER
TYPES(base64_decode);
#endif

struct api {
    void *handle;
    call_t call;
    init_t init;
    free_t release;
};

static void die(const char *what, int line) {
    fprintf(stderr, "harness.c:%d: %s\n", line, what);
    exit(1);
}

static void *lookup(void *handle, const char *name) {
    void *found = dlsym(handle, name);
    if (!found) die(dlerror(), __LINE__);
    return found;
}

static struct api load(const char *path, const char *m) {
    struct api a;
    char symbol[128];
    a.handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!a.handle) die(dlerror(), __LINE__);
#define GET(role, field, type) do { \
    int n = snprintf(symbol, sizeof(symbol), "fvdep_" #role "_%s", m); \
    REQUIRE(n > 0 && (size_t)n < sizeof(symbol)); \
    a.field = (type)lookup(a.handle, symbol); \
} while (0)
    GET(call, call, call_t);
    GET(init, init, init_t);
    GET(free, release, free_t);
#undef GET
    return a;
}

static const char *leaf(const char *name) {
    const char *slash = strrchr(name, '/');
    return slash ? slash + 1 : name;
}

struct maps {
    const char *enc, *dec;
    unsigned helper, runtime, encoder, decoder;
};

static int mapped(struct dl_phdr_info *info, size_t size, void *opaque) {
    (void)size;
    struct maps *m = opaque;
    const char *name = leaf(info->dlpi_name);
    if (!strcmp(name, m->enc)) ++m->encoder;
    if (!strcmp(name, m->dec)) ++m->decoder;
    if (!strcmp(name, "libfvdep_shim.so.1")) ++m->helper;
    if (!strcmp(name, "libleanshared.so")) {
        const char *pin = getenv("CLIB_TEST_RUNTIME");
        struct stat want, got;
        REQUIRE(pin && stat(pin, &want) == 0 && stat(info->dlpi_name, &got) == 0);
        REQUIRE(want.st_dev == got.st_dev && want.st_ino == got.st_ino);
        ++m->runtime;
    }
    return 0;
}

static void check_maps(const char *enc, const char *dec) {
    struct maps maps = {.enc = leaf(enc), .dec = leaf(dec)};
    REQUIRE(dl_iterate_phdr(mapped, &maps) == 0);
    REQUIRE(maps.helper == 1 && maps.runtime == 1 && maps.encoder == 1);
    REQUIRE(maps.decoder == (unsigned)(strcmp(dec, "-") != 0));
}

static void expect(const struct api *a, const uint8_t *in, size_t len,
                   int want, const uint8_t *bytes, size_t count) {
    uint8_t sentinel = 42;
    uint8_t *out = &sentinel;
    size_t n = SIZE_MAX;
    const int rc = a->call(in, len, &out, &n);
    if (rc != want) fprintf(stderr, "status %d != %d (input length %zu)\n", rc, want, len);
    REQUIRE(rc == want);
    if (want == FVDEP_OK) {
        REQUIRE(out && n == count && out != &sentinel);
        if (n) REQUIRE(!memcmp(out, bytes, n));
        else out[0] = 52;  /* Even an empty successful result owns one writable byte. */
        a->release(out);
    } else {
        REQUIRE(!out && !n);
    }
}

static void corpus(const struct api *a, const struct api *b) {
    int kind, reject;
    unsigned seen = 0;
    while ((kind = fgetc(stdin)) != EOF) {
        reject = fgetc(stdin);
        uint32_t len, count;
        REQUIRE((kind == 0 || (kind == 1 && b)) && (reject == 0 || reject == 1));
        REQUIRE(fread(&len, sizeof(len), 1, stdin) == 1);
        REQUIRE(fread(&count, sizeof(count), 1, stdin) == 1);
        REQUIRE(len <= (1u << 21) && count <= (1u << 21));
        uint8_t *got = malloc((size_t)len + 2), *copy = malloc((size_t)len + 2);
        uint8_t *answer = malloc((size_t)count + 1);
        REQUIRE(got && copy && answer);
        got[0] = 0xA5;
        got[(size_t)len + 1] = 0x5A;
        REQUIRE(fread(got + 1, 1, len, stdin) == len && fread(answer, 1, count, stdin) == count);
        memcpy(copy, got, (size_t)len + 2);
        const uint8_t *view = len == 0 && seen % 2 == 0 ? NULL : got + 1;
        expect(kind == 0 ? a : b, view, len, reject ? FVDEP_REJECTED : FVDEP_OK, answer, count);
        REQUIRE(!memcmp(copy, got, (size_t)len + 2));
        free(answer);
        free(copy);
        free(got);
        ++seen;
    }
    REQUIRE(feof(stdin) && !ferror(stdin) && seen > 100);  /* Nonempty generator control. */
}

#ifndef NO_DECODER
static const uint8_t raw[] = {0, 1, 2, 3}, encoded[] = "AAECAw==";
static const uint8_t other_raw[] = {0, 255, 16}, other_encoded[] = "AP8Q";

static void encode_check(const struct api *a) {
    expect(a, raw, sizeof(raw), FVDEP_OK, encoded, sizeof(encoded) - 1);
}

static void decode_check(const struct api *b) {
    expect(b, other_encoded, sizeof(other_encoded) - 1, FVDEP_OK, other_raw, sizeof(other_raw));
}

static void arguments(const struct api *a) {
    uint8_t sentinel = 42, *p = &sentinel;
    size_t n = 42;
    REQUIRE(a->call(raw, sizeof(raw), NULL, &n) == FVDEP_ERR_ARG && !n);
    REQUIRE(a->call(raw, sizeof(raw), &p, NULL) == FVDEP_ERR_ARG && !p);
    REQUIRE(a->call(raw, sizeof(raw), NULL, NULL) == FVDEP_ERR_ARG);
    expect(a, NULL, 1, FVDEP_ERR_ARG, NULL, 0);
    expect(a, raw, SIZE_MAX, FVDEP_ERR_ARG, NULL, 0);
}

static void sigpipe(int sig) { (void)sig; }

static int same_mask(const sigset_t *a, const sigset_t *b) {
    for (int s = 1; s < NSIG; ++s) if (sigismember(a, s) != sigismember(b, s)) return 0;
    return 1;
}

static void install_sigpipe(struct sigaction *action) {
    memset(action, 0, sizeof(*action));
    action->sa_handler = sigpipe;
    action->sa_flags = SA_RESTART;
    REQUIRE(sigemptyset(&action->sa_mask) == 0);
    REQUIRE(sigaddset(&action->sa_mask, SIGUSR2) == 0);
    REQUIRE(sigaction(SIGPIPE, action, NULL) == 0);
}

static void sigpipe_kept(const struct sigaction *expected) {
    struct sigaction actual;
    REQUIRE(sigaction(SIGPIPE, NULL, &actual) == 0);
    REQUIRE(actual.sa_handler == sigpipe && (actual.sa_flags & SA_RESTART));
    REQUIRE(same_mask(&actual.sa_mask, &expected->sa_mask));
}

static void wait_barrier(pthread_barrier_t *barrier) {
    const int rc = pthread_barrier_wait(barrier);
    REQUIRE(!rc || rc == PTHREAD_BARRIER_SERIAL_THREAD);
}

struct work {
    const struct api *api;
    pthread_barrier_t *barrier;
    void (*check)(const struct api *);
};

static void *worker(void *arg) {
    struct work *job = arg;
    sigset_t mask, after;
    REQUIRE(!sigemptyset(&mask) && !sigaddset(&mask, SIGUSR1));
    REQUIRE(!pthread_sigmask(SIG_SETMASK, &mask, NULL));
    wait_barrier(job->barrier);
    for (unsigned i = 0; i < 32; ++i) job->check(job->api);
    REQUIRE(!pthread_sigmask(SIG_SETMASK, NULL, &after) && same_mask(&mask, &after));
    return NULL;
}

static void threads(const struct api *a, const struct api *b) {
    struct sigaction sig;
    install_sigpipe(&sig);
    pthread_barrier_t barrier;
    pthread_t first, second;
    struct work enc = {a, &barrier, encode_check}, dec = {b, &barrier, decode_check};
    REQUIRE(!pthread_barrier_init(&barrier, NULL, 3));
    REQUIRE(!pthread_create(&first, NULL, worker, &enc));
    REQUIRE(!pthread_create(&second, NULL, worker, &dec));
    wait_barrier(&barrier);
    REQUIRE(!pthread_join(first, NULL) && !pthread_join(second, NULL));
    REQUIRE(!pthread_barrier_destroy(&barrier));
    sigpipe_kept(&sig);
}

static void late(const struct api *a, const struct api *b) {
    struct sigaction sig;
    install_sigpipe(&sig);
    uint8_t *keep = NULL;
    size_t n = 0;
    REQUIRE(a->call(raw, sizeof(raw), &keep, &n) == FVDEP_OK && keep && n == sizeof(encoded) - 1);
    encode_check(a);
    sigpipe_kept(&sig);
    REQUIRE(b->init() == FVDEP_OK && b->init() == FVDEP_OK);
    sigpipe_kept(&sig);
    decode_check(b);
    REQUIRE(!memcmp(keep, encoded, n));
    a->release(keep);
}

/* Scope the free observation to one existing buffer in the defensive fork child. */
static _Atomic(uint8_t *) fork_buffer;
static pid_t owner;
extern void __libc_free(void *);
void free(void *p) {
    if (p && p == atomic_load_explicit(&fork_buffer, memory_order_acquire) && getpid() != owner)
        _exit(51);
    __libc_free(p);
}

static void exited(pid_t pid, int expected) {
    int status;
    pid_t got;
    do { got = waitpid(pid, &status, 0); } while (got < 0 && errno == EINTR);
    REQUIRE(got == pid && WIFEXITED(status) && WEXITSTATUS(status) == expected);
}

static void forks(const struct api *a, const struct api *b) {
    DIR *tasks = opendir("/proc/self/task");
    REQUIRE(tasks != NULL);
    unsigned count = 0;
    for (struct dirent *e = readdir(tasks); e != NULL; e = readdir(tasks)) if (e->d_name[0] != '.') ++count;
    REQUIRE(closedir(tasks) == 0 && count == 1);
    pid_t pid = fork();
    REQUIRE(pid >= 0);
    if (!pid) {
        REQUIRE(a->init() == FVDEP_OK);
        encode_check(a);
        _exit(0);
    }
    exited(pid, 0);

    uint8_t *keep = NULL;
    size_t n = 0;
    REQUIRE(a->call(raw, sizeof(raw), &keep, &n) == FVDEP_OK && keep && n == sizeof(encoded) - 1);
    owner = getpid();
    atomic_store_explicit(&fork_buffer, keep, memory_order_release);
    pid = fork();
    REQUIRE(pid >= 0);
    if (!pid) {
        /* Positive control for free observation; libc free itself is never reached. */
        void (*volatile observed_free)(void *) = free;
        observed_free(keep);
        _exit(52);
    }
    exited(pid, 51);
    pid = fork();
    REQUIRE(pid >= 0);
    if (!pid) {
        /* Defensive early-return guard only. No continuing Lean work after fork. */
        uint8_t *out = keep;
        size_t len = n;
        if (a->call(NULL, 1, &out, &len) != FVDEP_ERR_ARG || out || len) _exit(53);
        out = keep; len = n;
        if (b->call(NULL, 0, &out, &len) != FVDEP_ERR_FORKED || out || len) _exit(54);
        if (b->init() != FVDEP_ERR_FORKED || a->init() != FVDEP_ERR_FORKED) _exit(55);
        a->release(keep);
        _exit(0);
    }
    exited(pid, 0);
    atomic_store_explicit(&fork_buffer, NULL, memory_order_relaxed);
    REQUIRE(!memcmp(keep, encoded, n));
    a->release(keep);
    decode_check(b);
}

typedef void (*plant_t)(void);
typedef void (*counts_t)(int *, int *);

static void controls(const struct api *a, const struct api *b, const char *mode, const char *path) {
    void *h = dlopen(path, RTLD_NOLOAD | RTLD_NOW | RTLD_LOCAL);
    if (!h) die(dlerror(), __LINE__);
    counts_t counts = (counts_t)lookup(h, "fvdep_shim_test_counts");
    int init = -1, calls = -1;
    counts(&init, &calls);
    REQUIRE(init == 0 && calls == 0);
    arguments(a);
    counts(&init, &calls);
    REQUIRE(init == 0 && calls == 0);
    if (!strcmp(mode, "counts")) {
        REQUIRE(a->init() == FVDEP_OK && a->init() == FVDEP_OK);
        encode_check(a);
        decode_check(b);
        REQUIRE(b->init() == FVDEP_OK);
        counts(&init, &calls);
        REQUIRE(init == 2 && calls == 2);
    } else if (!strcmp(mode, "start") || !strcmp(mode, "skew")) {
        if (!strcmp(mode, "start")) ((plant_t)lookup(h, "fvdep_shim_test_fail_start"))();
        REQUIRE(a->init() == FVDEP_ERR_INIT && b->init() == FVDEP_ERR_INIT);
        expect(a, raw, sizeof(raw), FVDEP_ERR_INIT, NULL, 0);
        expect(b, NULL, 0, FVDEP_ERR_INIT, NULL, 0);
        arguments(a);
        counts(&init, &calls);
        REQUIRE(init == 0 && calls == 0);
    } else if (!strcmp(mode, "poison")) {
        uint8_t *keep = NULL;
        size_t n = 0;
        REQUIRE(a->call(raw, sizeof(raw), &keep, &n) == FVDEP_OK && keep && n == sizeof(encoded) - 1);
        ((plant_t)lookup(h, "fvdep_shim_test_fail_next_init"))();
        REQUIRE(b->init() == FVDEP_ERR_INIT);
        counts(&init, &calls);
        int ci, cc;
        REQUIRE(a->init() == FVDEP_ERR_INIT && b->init() == FVDEP_ERR_INIT);
        arguments(b);
        expect(a, raw, sizeof(raw), FVDEP_ERR_INIT, NULL, 0);
        expect(b, (const uint8_t *)"AB==", 4, FVDEP_ERR_INIT, NULL, 0);
        REQUIRE(!memcmp(keep, encoded, n));
        a->release(keep);
        counts(&ci, &cc);
        REQUIRE(ci == init && cc == calls && calls == 1);
    } else {
        REQUIRE(!strcmp(mode, "nomem") && b->init() == FVDEP_OK);
        ((plant_t)lookup(h, "fvdep_shim_test_fail_next_alloc"))();
        expect(b, (const uint8_t *)"AB==", 4, FVDEP_REJECTED, NULL, 0);
        expect(b, NULL, 0, FVDEP_ERR_NOMEM, NULL, 0);
        expect(b, NULL, 0, FVDEP_OK, NULL, 0);
        encode_check(a);
    }
    REQUIRE(dlclose(h) == 0);
}
#endif

int main(int argc, char **argv) {
    REQUIRE(argc == 5);
    const char *mode = argv[1];
    struct api a = load(argv[2], TEXT(ENC_MODULE));
#ifndef NO_DECODER
    struct api b = load(argv[3], "base64_decode");
    if (!strcmp(mode, "threads")) threads(&a, &b);
    else if (!strcmp(mode, "late")) late(&a, &b);
    else if (!strcmp(mode, "fork")) forks(&a, &b);
    else if (!strcmp(mode, "arguments")) {
        arguments(&a);
        arguments(&b);
        expect(&b, NULL, 0, FVDEP_OK, NULL, 0);
        expect(&b, (const uint8_t *)"AAB=", 4, FVDEP_REJECTED, NULL, 0);
        a.release(NULL);
        b.release(NULL);
    } else if (!strcmp(mode, "corpus")) corpus(&a, &b);
    else controls(&a, &b, mode, argv[4]);
    REQUIRE(dlclose(b.handle) == 0);
#else
    REQUIRE(!strcmp(mode, "corpus"));
    corpus(&a, NULL);
#endif
    REQUIRE(dlclose(a.handle) == 0);
    check_maps(argv[2], argv[3]);  /* S1 and S5: one helper/runtime, no unload after both close. */
    printf("OK %s\n", mode);
    return 0;
}
