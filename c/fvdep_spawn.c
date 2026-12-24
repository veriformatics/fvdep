/* Sandbox spawn shim (docs/contracts/U5-sandbox.md R2, R4, R8; residue `sandbox-spawn`): the
 * mechanism alone; descriptor roles, deadlines, retention + framing stay in Lean. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include "fvdep_spawn.h"

extern char **environ;

typedef int (*fvdep_closefrom_fn)(posix_spawn_file_actions_t *, int);

/* glibc ≥ 2.34's posix_spawn_file_actions_addclosefrom_np, resolved at run time: the Lean
 * toolchain links against its own older glibc (an undefined symbol at link time), while the
 * system's libc answers at run time. Absent → NULL: the spawn refuses (ENOSYS) rather than run a
 * step with inherited descriptors open. */
static fvdep_closefrom_fn fvdep_closefrom(void) {
    fvdep_closefrom_fn fn;
    *(void **)(&fn) = dlsym(RTLD_DEFAULT, "posix_spawn_file_actions_addclosefrom_np");
    return fn;
}

static lean_obj_res fvdep_error(int error) {
    lean_object *r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, lean_usize_to_nat((size_t)error));
    return lean_io_result_mk_ok(r);
}

static lean_obj_res fvdep_values(size_t n, const size_t *vs) {
    lean_object *a = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; i++) {
        lean_array_set_core(a, i, lean_usize_to_nat(vs[i]));
    }
    lean_object *r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, a);
    return lean_io_result_mk_ok(r);
}

static lean_obj_res fvdep_unit(int result) {
    if (result < 0) {
        return fvdep_error(errno);
    }
    lean_object *r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, lean_box(0));
    return lean_io_result_mk_ok(r);
}

/* A Lean string with an interior NUL would reach the kernel cut at it (another path or argument
 * than the caller's): EINVAL. */
static int fvdep_cstr(b_lean_obj_arg s, const char **out) {
    const char *c = lean_string_cstr(s);
    if (strlen(c) + 1 != lean_string_size(s)) {
        return EINVAL;
    }
    *out = c;
    return 0;
}

/* argv as a NULL-terminated array over the borrowed Lean strings (the caller frees the array), or
 * NULL with *e = ENOMEM or EINVAL (an element with an interior NUL). */
static char **fvdep_argv(b_lean_obj_arg argv, int *e) {
    size_t n = lean_array_size(argv);
    char **out = malloc((n + 1) * sizeof(char *));
    if (out == NULL) {
        *e = ENOMEM;
        return NULL;
    }
    for (size_t i = 0; i < n; i++) {
        const char *s;
        if ((*e = fvdep_cstr(lean_array_get_core(argv, i), &s)) != 0) {
            free(out);
            return NULL;
        }
        out[i] = (char *)s;
    }
    out[n] = NULL;
    return out;
}

/* The spawned process starts with an empty signal mask + every catchable signal at its default:
 * an ignored disposition (the Lean runtime ignores SIGPIPE) survives exec. */
static int fvdep_attr(posix_spawnattr_t *attr) {
    sigset_t none, all;
    sigemptyset(&none);
    sigfillset(&all);
    sigdelset(&all, SIGKILL);
    sigdelset(&all, SIGSTOP);
    int e = posix_spawnattr_init(attr);
    if (e != 0) {
        return e;
    }
    if ((e = posix_spawnattr_setsigmask(attr, &none)) != 0 ||
        (e = posix_spawnattr_setsigdefault(attr, &all)) != 0 ||
        (e = posix_spawnattr_setflags(attr, POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_SETSIGDEF)) != 0) {
        posix_spawnattr_destroy(attr);
    }
    return e;
}

LEAN_EXPORT lean_obj_res fvdep_spawn_bwrap(b_lean_obj_arg path, b_lean_obj_arg argv) {
    const char *cpath;
    int e = fvdep_cstr(path, &cpath);
    if (e != 0) {
        return fvdep_error(e);
    }
    /* read + write ends of stdout, stderr, status (3), output (4) */
    int fds[8];
    int made = 0;
    while (made < 8) {
        int p[2];
        if (pipe2(p, O_CLOEXEC) != 0) {
            e = errno;
            goto fail;
        }
        /* Every end above 4: a write end already at its target descriptor would keep its
         * close-on-exec flag through dup2, and one at another pipe's target would be overwritten
         * before its own dup2. */
        for (int k = 0; k < 2; k++) {
            if (p[k] < 5) {
                int moved = fcntl(p[k], F_DUPFD_CLOEXEC, 5);
                if (moved < 0) {
                    e = errno;
                    close(p[0]);
                    close(p[1]);
                    goto fail;
                }
                close(p[k]);
                p[k] = moved;
            }
        }
        fds[made] = p[0];
        fds[made + 1] = p[1];
        made += 2;
    }
    fvdep_closefrom_fn closefrom = fvdep_closefrom();
    if (closefrom == NULL) {
        e = ENOSYS;
        goto fail;
    }
    char **cargv = fvdep_argv(argv, &e);
    if (cargv == NULL) {
        goto fail;
    }
    posix_spawn_file_actions_t fa;
    if ((e = posix_spawn_file_actions_init(&fa)) != 0) {
        free(cargv);
        goto fail;
    }
    if ((e = posix_spawn_file_actions_addopen(&fa, 0, "/dev/null", O_RDONLY, 0)) != 0 ||
        (e = posix_spawn_file_actions_adddup2(&fa, fds[1], 1)) != 0 ||
        (e = posix_spawn_file_actions_adddup2(&fa, fds[3], 2)) != 0 ||
        (e = posix_spawn_file_actions_adddup2(&fa, fds[5], 3)) != 0 ||
        (e = posix_spawn_file_actions_adddup2(&fa, fds[7], 4)) != 0 ||
        /* bwrap passes every inherited descriptor into the sandbox (vflab, bubblewrap 0.11.1) */
        (e = closefrom(&fa, 5)) != 0) {
        posix_spawn_file_actions_destroy(&fa);
        free(cargv);
        goto fail;
    }
    posix_spawnattr_t attr;
    if ((e = fvdep_attr(&attr)) != 0) {
        posix_spawn_file_actions_destroy(&fa);
        free(cargv);
        goto fail;
    }
    char *envp[] = {NULL};
    pid_t pid;
    e = posix_spawn(&pid, cpath, &fa, &attr, cargv, envp);
    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&fa);
    free(cargv);
    if (e != 0) {
        goto fail;
    }
    for (int k = 1; k < 8; k += 2) {
        close(fds[k]);
    }
    size_t vs[5] = {(size_t)pid, (size_t)fds[0], (size_t)fds[2], (size_t)fds[4], (size_t)fds[6]};
    return fvdep_values(5, vs);
fail:
    for (int k = 0; k < made; k++) {
        close(fds[k]);
    }
    return fvdep_error(e);
}

/* Interrupt forwarding (U5b L3; residue `git`): every live git process group is recorded from its
 * spawn to its reap; SIGHUP, SIGINT, SIGQUIT + SIGTERM, each whose disposition is the default at the
 * first git spawn (an ignored one stays ignored: a background job's SIGINT), kill every recorded group
 * (SIGKILL), then take their default action. A slot = 0 (free), -1 (reserved by a spawn in progress)
 * or a group id (its leader's pid). A table change (a spawn up to its record, a forget up to its reap)
 * runs with the four blocked in its thread + counted in fvdep_busy; the handler sets fvdep_dying, then
 * waits the count out; a change that sees fvdep_dying parks until the process ends (seq_cst: one of
 * the two sees the other) ⇒ no git starts unrecorded, no forwarded kill names a reaped group id, and
 * no thread returns to Lean after a forwarded signal. */
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "the handler reads the table: lock-free ints alone");
#define FVDEP_GROUPS 16
static _Atomic int fvdep_groups[FVDEP_GROUPS];
static _Atomic int fvdep_busy;
static _Atomic int fvdep_dying;
static pthread_once_t fvdep_forwarding = PTHREAD_ONCE_INIT;
static const int fvdep_forwarded[] = {SIGHUP, SIGINT, SIGQUIT, SIGTERM};
#define FVDEP_FORWARDED (sizeof fvdep_forwarded / sizeof fvdep_forwarded[0])

static void fvdep_forwarded_set(sigset_t *set) {
    sigemptyset(set);
    for (size_t i = 0; i < FVDEP_FORWARDED; i++) {
        sigaddset(set, fvdep_forwarded[i]);
    }
}

/* Async-signal-safe calls alone (lock-free atomics, poll, getpgrp, kill, memset, sigemptyset,
 * sigaction, raise): the raised signal stays pending until the handler returns, then its default
 * action ends the process as the original signal would have. */
static void fvdep_forward(int sig) {
    int saved = errno;
    atomic_store(&fvdep_dying, 1);
    while (atomic_load(&fvdep_busy) != 0) {
        poll(NULL, 0, 1);
    }
    pid_t own = getpgrp();
    for (int i = 0; i < FVDEP_GROUPS; i++) {
        int g = atomic_load(&fvdep_groups[i]);
        if (g > 1 && g != own) {
            kill(-g, SIGKILL);
        }
    }
    struct sigaction dfl;
    memset(&dfl, 0, sizeof dfl);
    dfl.sa_handler = SIG_DFL;
    sigemptyset(&dfl.sa_mask);
    sigaction(sig, &dfl, NULL);
    raise(sig);
    errno = saved;
}

static void fvdep_forward_install(void) {
    struct sigaction act;
    memset(&act, 0, sizeof act);
    act.sa_handler = fvdep_forward;
    fvdep_forwarded_set(&act.sa_mask);
    act.sa_flags = SA_RESTART;
    for (size_t i = 0; i < FVDEP_FORWARDED; i++) {
        struct sigaction old;
        if (sigaction(fvdep_forwarded[i], NULL, &old) == 0 && (old.sa_flags & SA_SIGINFO) == 0 &&
            old.sa_handler == SIG_DFL) {
            sigaction(fvdep_forwarded[i], &act, NULL);
        }
    }
}

/* Enters a table change (the four blocked in this thread); after a forwarded signal it parks: the
 * handler, on another thread, ends the process. */
static void fvdep_enter(void) {
    atomic_fetch_add(&fvdep_busy, 1);
    if (atomic_load(&fvdep_dying) != 0) {
        atomic_fetch_sub(&fvdep_busy, 1);
        for (;;) {
            pause();
        }
    }
}

static void fvdep_leave(void) {
    atomic_fetch_sub(&fvdep_busy, 1);
}

/* A waitpid status → .ok #[0, exit code] | .ok #[1, signal]. */
static lean_obj_res fvdep_status(int status) {
    size_t vs[2];
    if (WIFSIGNALED(status)) {
        vs[0] = 1;
        vs[1] = (size_t)WTERMSIG(status);
    } else {
        vs[0] = 0;
        vs[1] = (size_t)WEXITSTATUS(status);
    }
    return fvdep_values(2, vs);
}
/* Git (docs/contracts/U5b-oracle.md L3–L4; residue `git`): stdout + stderr pipes, every end ≥ 3 (a
 * free 0–2 would be clobbered by the child's dup2), then posix_spawnp(file, argv, envp) — `file`
 * searched in the caller's PATH, the one the Lean side passes in envp — with stdin = the file at
 * `stdin_path` ("" = /dev/null), every descriptor ≥ 3 closed, the fvdep_attr signal state + its own
 * process group (pgid = its pid: a deadline kill reaches its helpers), recorded until its reap
 * (interrupt forwarding above; every slot live → EAGAIN) → .ok #[pid, stdout, stderr] (the read
 * ends, close-on-exec). */
LEAN_EXPORT lean_obj_res fvdep_spawn_proc(b_lean_obj_arg file, b_lean_obj_arg argv,
                                          b_lean_obj_arg envp, b_lean_obj_arg stdin_path) {
    const char *cfile;
    const char *cin;
    int e = fvdep_cstr(file, &cfile);
    if (e == 0) {
        e = fvdep_cstr(stdin_path, &cin);
    }
    if (e != 0) {
        return fvdep_error(e);
    }
    /* read + write ends of stdout, stderr */
    int fds[4];
    int made = 0;
    while (made < 4) {
        int p[2];
        if (pipe2(p, O_CLOEXEC) != 0) {
            e = errno;
            goto fail;
        }
        for (int k = 0; k < 2; k++) {
            if (p[k] < 3) {
                int moved = fcntl(p[k], F_DUPFD_CLOEXEC, 3);
                if (moved < 0) {
                    e = errno;
                    close(p[0]);
                    close(p[1]);
                    goto fail;
                }
                close(p[k]);
                p[k] = moved;
            }
        }
        fds[made] = p[0];
        fds[made + 1] = p[1];
        made += 2;
    }
    fvdep_closefrom_fn closefrom = fvdep_closefrom();
    if (closefrom == NULL) {
        e = ENOSYS;
        goto fail;
    }
    char **cargv = fvdep_argv(argv, &e);
    if (cargv == NULL) {
        goto fail;
    }
    char **cenv = fvdep_argv(envp, &e);
    if (cenv == NULL) {
        free(cargv);
        goto fail;
    }
    posix_spawn_file_actions_t fa;
    if ((e = posix_spawn_file_actions_init(&fa)) != 0) {
        free(cargv);
        free(cenv);
        goto fail;
    }
    if ((e = posix_spawn_file_actions_addopen(&fa, 0, cin[0] == '\0' ? "/dev/null" : cin, O_RDONLY,
                                              0)) != 0 ||
        (e = posix_spawn_file_actions_adddup2(&fa, fds[1], 1)) != 0 ||
        (e = posix_spawn_file_actions_adddup2(&fa, fds[3], 2)) != 0 ||
        (e = closefrom(&fa, 3)) != 0) {
        posix_spawn_file_actions_destroy(&fa);
        free(cargv);
        free(cenv);
        goto fail;
    }
    posix_spawnattr_t attr;
    if ((e = fvdep_attr(&attr)) != 0) {
        posix_spawn_file_actions_destroy(&fa);
        free(cargv);
        free(cenv);
        goto fail;
    }
    if ((e = posix_spawnattr_setpgroup(&attr, 0)) != 0 ||
        (e = posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_SETSIGDEF |
                                                 POSIX_SPAWN_SETPGROUP)) != 0) {
        posix_spawnattr_destroy(&attr);
        posix_spawn_file_actions_destroy(&fa);
        free(cargv);
        free(cenv);
        goto fail;
    }
    pthread_once(&fvdep_forwarding, fvdep_forward_install);
    sigset_t fwd, mask;
    fvdep_forwarded_set(&fwd);
    pthread_sigmask(SIG_BLOCK, &fwd, &mask);
    fvdep_enter();
    int slot = -1;
    for (int i = 0; i < FVDEP_GROUPS && slot < 0; i++) {
        int expect = 0;
        if (atomic_compare_exchange_strong(&fvdep_groups[i], &expect, -1)) {
            slot = i;
        }
    }
    pid_t pid = 0;
    e = slot < 0 ? EAGAIN : posix_spawnp(&pid, cfile, &fa, &attr, cargv, cenv);
    if (slot >= 0) {
        atomic_store(&fvdep_groups[slot], e == 0 ? (int)pid : 0);
    }
    fvdep_leave();
    pthread_sigmask(SIG_SETMASK, &mask, NULL);
    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&fa);
    free(cargv);
    free(cenv);
    if (e != 0) {
        goto fail;
    }
    close(fds[1]);
    close(fds[3]);
    size_t vs[3] = {(size_t)pid, (size_t)fds[0], (size_t)fds[2]};
    return fvdep_values(3, vs);
fail:
    for (int k = 0; k < made; k++) {
        close(fds[k]);
    }
    return fvdep_error(e);
}

LEAN_EXPORT lean_obj_res fvdep_spawn_killpg(uint32_t pgid, uint32_t sig) {
    /* A git child's own group alone: 0 (the caller's group), 1 (init's), a value that reads as
     * negative and the caller's own group are refused. */
    if ((pid_t)pgid <= 1 || (pid_t)pgid == getpgrp()) {
        errno = EINVAL;
        return fvdep_unit(-1);
    }
    return fvdep_unit(killpg((pid_t)pgid, (int)sig));
}

LEAN_EXPORT lean_obj_res fvdep_spawn_poll(b_lean_obj_arg fds, uint32_t timeout) {
    size_t n = lean_array_size(fds);
    struct pollfd *p = calloc(n ? n : 1, sizeof(struct pollfd));
    size_t *vs = malloc((n ? n : 1) * sizeof(size_t));
    if (p == NULL || vs == NULL) {
        free(p);
        free(vs);
        return fvdep_error(ENOMEM);
    }
    for (size_t i = 0; i < n; i++) {
        p[i].fd = (int)lean_usize_of_nat(lean_array_get_core(fds, i));
        p[i].events = POLLIN;
    }
    int r = poll(p, (nfds_t)n, timeout > INT32_MAX ? INT32_MAX : (int)timeout);
    if (r < 0) {
        int e = errno;
        free(p);
        free(vs);
        return fvdep_error(e);
    }
    for (size_t i = 0; i < n; i++) {
        vs[i] = (size_t)(unsigned short)p[i].revents;
    }
    lean_obj_res out = fvdep_values(n, vs);
    free(p);
    free(vs);
    return out;
}

LEAN_EXPORT lean_obj_res fvdep_spawn_kill(uint32_t pid, uint32_t sig) {
    /* The supervisor signals its own bwrap child alone: pid 0 (its process group) or a value that
     * reads as negative (-1 = every process it may signal: on vflab, the whole shared login) is
     * refused. */
    if ((pid_t)pid <= 0) {
        errno = EINVAL;
        return fvdep_unit(-1);
    }
    return fvdep_unit(kill((pid_t)pid, (int)sig));
}

LEAN_EXPORT lean_obj_res fvdep_spawn_wait(uint32_t pid) {
    int status;
    if (waitpid((pid_t)pid, &status, 0) < 0) {
        return fvdep_error(errno);
    }
    return fvdep_status(status);
}

/* A git child's end (U5b L3): waitid(WNOWAIT) with the forwarded signals open (one arriving kills its
 * group meanwhile), then, as a table change, its group forgotten while the leader is still a zombie
 * (its group id cannot be reused yet), then waitpid. */
LEAN_EXPORT lean_obj_res fvdep_spawn_git_wait(uint32_t pid) {
    siginfo_t info;
    memset(&info, 0, sizeof info);
    if (waitid(P_PID, (id_t)pid, &info, WEXITED | WNOWAIT) != 0) {
        return fvdep_error(errno);
    }
    sigset_t fwd, mask;
    fvdep_forwarded_set(&fwd);
    pthread_sigmask(SIG_BLOCK, &fwd, &mask);
    fvdep_enter();
    for (int i = 0; i < FVDEP_GROUPS; i++) {
        int expect = (int)pid;
        atomic_compare_exchange_strong(&fvdep_groups[i], &expect, 0);
    }
    int status;
    pid_t r = waitpid((pid_t)pid, &status, 0);
    int e = errno;
    fvdep_leave();
    pthread_sigmask(SIG_SETMASK, &mask, NULL);
    if (r < 0) {
        return fvdep_error(e);
    }
    return fvdep_status(status);
}

LEAN_EXPORT lean_obj_res fvdep_step_nodump(lean_obj_arg unit) {
    (void)unit;
    return fvdep_unit(prctl(PR_SET_DUMPABLE, 0, 0, 0, 0));
}

LEAN_EXPORT lean_obj_res fvdep_step_channel(uint32_t fd) {
    /* The supervisor's output pipe arrives inherited, so without FD_CLOEXEC (exec closed every
     * descriptor that had it). Started without it, the number is this process's own: Lean 4.35's
     * libuv opens an io_uring there (vflab), close-on-exec like every descriptor it opens. */
    int flags = fcntl((int)fd, F_GETFD);
    if (flags < 0)
        return fvdep_unit(-1);
    struct stat st;
    if ((flags & FD_CLOEXEC) != 0 || fstat((int)fd, &st) != 0 || !S_ISFIFO(st.st_mode)) {
        errno = EBADF;
        return fvdep_unit(-1);
    }
    return fvdep_unit(fcntl((int)fd, F_SETFD, flags | FD_CLOEXEC));
}

LEAN_EXPORT lean_obj_res fvdep_step_core_limit(uint32_t limit) {
    struct rlimit r = {limit, limit};
    return fvdep_unit(setrlimit(RLIMIT_CORE, &r));
}

LEAN_EXPORT lean_obj_res fvdep_step_file_limit(uint64_t bytes) {
    struct rlimit r = {(rlim_t)bytes, (rlim_t)bytes};
    return fvdep_unit(setrlimit(RLIMIT_FSIZE, &r));
}

LEAN_EXPORT lean_obj_res fvdep_step_spawn(b_lean_obj_arg argv, b_lean_obj_arg stdin_path,
                                          b_lean_obj_arg stdout_path) {
    if (lean_array_size(argv) == 0) {
        return fvdep_error(EINVAL);
    }
    const char *in;
    const char *out;
    int e = fvdep_cstr(stdin_path, &in);
    if (e == 0) {
        e = fvdep_cstr(stdout_path, &out);
    }
    if (e != 0) {
        return fvdep_error(e);
    }
    char **cargv = fvdep_argv(argv, &e);
    if (cargv == NULL) {
        return fvdep_error(e);
    }
    posix_spawn_file_actions_t fa;
    if ((e = posix_spawn_file_actions_init(&fa)) != 0) {
        free(cargv);
        return fvdep_error(e);
    }
    /* U8 C10: the adapter's staged request lines on stdin (read-only, never a link); "" = the
     * helper's own stdin (bwrap's /dev/null). */
    if ((in[0] != '\0' &&
         (e = posix_spawn_file_actions_addopen(&fa, 0, in, O_RDONLY | O_NOFOLLOW, 0)) != 0) ||
        (out[0] != '\0' &&
         (e = posix_spawn_file_actions_addopen(&fa, 1, out,
                                               O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0644)) != 0)) {
        posix_spawn_file_actions_destroy(&fa);
        free(cargv);
        return fvdep_error(e);
    }
    posix_spawnattr_t attr;
    if ((e = fvdep_attr(&attr)) != 0) {
        posix_spawn_file_actions_destroy(&fa);
        free(cargv);
        return fvdep_error(e);
    }
    pid_t pid;
    e = posix_spawnp(&pid, cargv[0], &fa, &attr, cargv, environ);
    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&fa);
    free(cargv);
    if (e != 0) {
        return fvdep_error(e);
    }
    size_t vs[1] = {(size_t)pid};
    return fvdep_values(1, vs);
}

LEAN_EXPORT lean_obj_res fvdep_step_killall(lean_obj_arg unit) {
    (void)unit;
    /* kill(-1) reaches every process of the caller's PID namespace that it may signal: run outside
     * the step's fresh namespace it killed every process of the shared login on vflab. Inside, the
     * helper is PID 2 (bwrap's init = 1); in the host's namespace PID 2 is kthreadd, so no user
     * process passes this check. */
    if (getpid() != 2) {
        errno = EPERM;
        return fvdep_unit(-1);
    }
    return fvdep_unit(kill(-1, SIGKILL));
}

LEAN_EXPORT lean_obj_res fvdep_step_statvfs(b_lean_obj_arg path) {
    const char *cpath;
    int e = fvdep_cstr(path, &cpath);
    if (e != 0) {
        return fvdep_error(e);
    }
    struct statvfs s;
    if (statvfs(cpath, &s) != 0) {
        return fvdep_error(errno);
    }
    size_t vs[1] = {(size_t)s.f_bavail};
    return fvdep_values(1, vs);
}

LEAN_EXPORT lean_obj_res fvdep_step_peak(lean_obj_arg unit) {
    (void)unit;
    struct rusage u;
    if (getrusage(RUSAGE_CHILDREN, &u) != 0) {
        return fvdep_error(errno);
    }
    size_t vs[1] = {(size_t)u.ru_maxrss};
    return fvdep_values(1, vs);
}

LEAN_EXPORT lean_obj_res fvdep_grow_statvfs(b_lean_obj_arg path) {
    const char *cpath;
    int e = fvdep_cstr(path, &cpath);
    if (e != 0) {
        return fvdep_error(e);
    }
    struct statvfs s;
    if (statvfs(cpath, &s) != 0) {
        return fvdep_error(errno);
    }
    size_t vs[2] = {(size_t)s.f_bavail, (size_t)s.f_frsize};
    return fvdep_values(2, vs);
}

LEAN_EXPORT lean_obj_res fvdep_grow_lstatat(uint32_t dir, b_lean_obj_arg name) {
    /* One component, as readdir gave it (bytes, not text): nonempty, neither `.` nor `..`, no
     * `/`, no NUL, at most NAME_MAX bytes. Kept here, below every caller. */
    size_t n = lean_sarray_size(name);
    const uint8_t *p = lean_sarray_cptr(name);
    if (n == 0 || n > NAME_MAX || memchr(p, '/', n) != NULL || memchr(p, 0, n) != NULL ||
        (n == 1 && p[0] == '.') || (n == 2 && p[0] == '.' && p[1] == '.')) {
        return fvdep_error(EINVAL);
    }
    char c[NAME_MAX + 1];
    memcpy(c, p, n);
    c[n] = 0;
    struct stat st;
    if (fstatat((int)dir, c, &st, AT_SYMLINK_NOFOLLOW) != 0) {
        return fvdep_error(errno);
    }
    size_t vs[2] = {(size_t)(st.st_mode & S_IFMT), st.st_size < 0 ? 0 : (size_t)st.st_size};
    return fvdep_values(2, vs);
}

LEAN_EXPORT lean_obj_res fvdep_step_open_regular(b_lean_obj_arg path) {
    const char *cpath;
    int e = fvdep_cstr(path, &cpath);
    if (e != 0) {
        return fvdep_error(e);
    }
    int fd = open(cpath, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) {
        return fvdep_error(errno);
    }
    struct stat st;
    if (fstat(fd, &st) != 0) {
        e = errno;
        close(fd);
        return fvdep_error(e);
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return fvdep_error(0);
    }
    size_t vs[2] = {(size_t)fd, (size_t)st.st_size};
    return fvdep_values(2, vs);
}
