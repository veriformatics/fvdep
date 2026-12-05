#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/syscall.h>
#include <unistd.h>

/* O2 / U3 F1: one private --out, only the old record unlink, four target renames and their dir syncs. */
static const char *dir, *cut, *logpath, *header, *library;
static const char *pending_op, *pending_file;
static const char record[] = "fvdep-build.json", guard[] = ".fvdep-build.lock";

__attribute__((constructor)) static void setup(void) {
    dir = getenv("CLIB_FAULT_OUT");
    cut = getenv("CLIB_FAULT_CUT");
    logpath = getenv("CLIB_FAULT_LOG");
    header = getenv("CLIB_FAULT_HEADER");
    library = getenv("CLIB_FAULT_LIBRARY");
}

static bool active(void) { return dir && *dir == '/' && cut && logpath && header && library; }

static bool fd_path(int fd, char path[PATH_MAX]) {
    char proc[64];
    snprintf(proc, sizeof(proc), "/proc/self/fd/%d", fd);
    ssize_t n = readlink(proc, path, PATH_MAX - 1);
    if (n < 0 || n == PATH_MAX - 1) return false;
    path[n] = '\0';
    return true;
}

static const char *in_output(const char *p) {
    size_t len = strlen(dir);
    if (strncmp(p, dir, len) || p[len] != '/') return NULL;
    const char *name = p + len + 1;
    while (!strncmp(name, "./", 2)) name += 2;
    if (!strcmp(name, record)) return record;
    if (!strcmp(name, header)) return header;
    if (!strcmp(name, library)) return library;
    if (!strcmp(name, "libfvdep_shim.so.1")) return "libfvdep_shim.so.1";
    return NULL;
}

static const char *leaf_at(int fd, const char *p) {
    if (!active()) return NULL;
    if (*p == '/') return in_output(p);
    char base[PATH_MAX], full[PATH_MAX];
    if (fd == AT_FDCWD ? !getcwd(base, sizeof(base)) : !fd_path(fd, base)) return NULL;
    int n = snprintf(full, sizeof(full), "%s/%s", base, p);
    return n >= 0 && (size_t)n < sizeof(full) ? in_output(full) : NULL;
}

static bool held(void) {
    char path[PATH_MAX];
    int n = snprintf(path, sizeof(path), "%s/%s", dir, guard);
    if (n < 0 || (size_t)n >= sizeof(path)) _exit(120);
    int fd = (int)syscall(SYS_openat, AT_FDCWD, path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) return false;
    int rc = flock(fd, LOCK_SH | LOCK_NB), saved = errno;
    if (syscall(SYS_close, fd) < 0) _exit(120);
    return rc < 0 && saved == EWOULDBLOCK;
}

static bool probe(const char *op, const char *name) {
    int saved = errno;
    char event[160], line[192];
    int n = snprintf(event, sizeof(event), "%s:%s", op, name);
    if (n < 0 || (size_t)n >= sizeof(event)) _exit(120);
    bool fail = !strcmp(cut, event);
    n = snprintf(line, sizeof(line), "%s%s%s\n", held() ? "" : "unguarded ", event, fail ? " EIO" : "");
    int fd = (int)syscall(SYS_openat, AT_FDCWD, logpath, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0600);
    if (fd < 0 || n < 0 || (size_t)n >= sizeof(line) || syscall(SYS_write, fd, line, (size_t)n) != n ||
        syscall(SYS_close, fd) < 0) _exit(120);
    errno = fail ? EIO : saved;
    return fail;
}

static int staged(const char *op, const char *name, int rc) {
    if (!rc && name) {
        pending_op = op;
        pending_file = name;
    }
    return rc;
}

static const char *old_record(int fd, const char *path) {
    const char *name = leaf_at(fd, path);
    return name && !strcmp(name, record) ? name : NULL;
}

int unlink(const char *path) {
    const char *name = old_record(AT_FDCWD, path);
    if (name && probe("unlink", name)) return -1;
    int (*real)(const char *) = dlsym(RTLD_NEXT, "unlink");
    return staged("unlink", name, real(path));
}

int unlinkat(int fd, const char *path, int flags) {
    const char *name = old_record(fd, path);
    if (name && probe("unlink", name)) return -1;
    int (*real)(int, const char *, int) = dlsym(RTLD_NEXT, "unlinkat");
    return staged("unlink", name, real(fd, path, flags));
}

int rename(const char *src, const char *dst) {
    const char *name = leaf_at(AT_FDCWD, dst);
    if (name && probe("rename", name)) return -1;
    int (*real)(const char *, const char *) = dlsym(RTLD_NEXT, "rename");
    return staged("rename", name, real(src, dst));
}

int renameat(int from, const char *src, int to, const char *dst) {
    const char *name = leaf_at(to, dst);
    if (name && probe("rename", name)) return -1;
    int (*real)(int, const char *, int, const char *) = dlsym(RTLD_NEXT, "renameat");
    return staged("rename", name, real(from, src, to, dst));
}

int fsync(int fd) {
    char path[PATH_MAX], operation[32];
    if (pending_file && fd_path(fd, path) && !strcmp(dir, path)) {
        snprintf(operation, sizeof(operation), "sync:%s", pending_op);
        const char *name = pending_file;
        pending_file = NULL;
        if (probe(operation, name)) return -1;
    }
    int (*real)(int) = dlsym(RTLD_NEXT, "fsync");
    return real(fd);
}
