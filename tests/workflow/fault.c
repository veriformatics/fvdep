#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/syscall.h>
#include <unistd.h>

/* F1/F2 seam. Scope = one private project, one target + its documented temps. */
enum Part { other, project, target, temp };
static const char *dir, *name, *mode, *log_path;
static _Atomic bool renamed;
static _Atomic int sync_dir = -1;  /* -1: not acquired, -2: finished */

__attribute__((constructor)) static void setup(void) {
    dir = getenv("WF_TEST_PROJECT");
    name = getenv("WF_TEST_TARGET");
    mode = getenv("WF_TEST_MODE");
    log_path = getenv("WF_TEST_LOG");
}

static bool active(void) {
    return dir && name && mode && log_path && dir[0] == '/' && !strchr(name, '/');
}

static enum Part part(const char *path) {
    size_t len = strlen(dir);
    if (strncmp(path, dir, len)) return other;
    if (!path[len]) return project;
    if (path[len] != '/') return other;
    const char *leaf = path + len + 1;
    while (!strncmp(leaf, "./", 2)) leaf += 2;
    if (!*leaf || !strcmp(leaf, ".")) return project;
    if (strchr(leaf, '/')) return other;
    if (!strcmp(leaf, name)) return target;
    len = strlen(name);
    return *leaf == '.' && !strncmp(leaf + 1, name, len) &&
        !strncmp(leaf + 1 + len, ".tmp-", 5) ? temp : other;
}

static bool fd_path(int fd, char path[PATH_MAX]) {
    char proc[64];
    snprintf(proc, sizeof(proc), "/proc/self/fd/%d", fd);
    ssize_t n = readlink(proc, path, PATH_MAX - 1);
    if (n < 0 || n == PATH_MAX - 1) return false;
    path[n] = '\0';
    return true;
}

static enum Part fd_part(int fd) {
    char path[PATH_MAX];
    return active() && fd_path(fd, path) ? part(path) : other;
}

static enum Part at_part(int fd, const char *path) {
    if (!active()) return other;
    if (path[0] == '/') return part(path);
    char base[PATH_MAX], full[PATH_MAX];
    if (fd == AT_FDCWD ? !getcwd(base, sizeof(base)) : !fd_path(fd, base)) return other;
    int n = snprintf(full, sizeof(full), "%s/%s", base, path);
    return n >= 0 && (size_t)n < sizeof(full) ? part(full) : other;
}

/* Bypass interposition for the harness's own log. Record injection, not a guessed failure. */
static bool probe(const char *op) {
    int old = errno;
    bool fail = !strcmp(mode, op);
    char line[64];
    int n = snprintf(line, sizeof(line), "%s %s\n", op, fail ? "EIO" : "pass");
    int fd = (int)syscall(SYS_openat, AT_FDCWD, log_path,
                         O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0600);
    if (n < 0 || (size_t)n >= sizeof(line) || fd < 0 ||
        syscall(SYS_write, fd, line, (size_t)n) != n || syscall(SYS_close, fd) < 0) _exit(120);
    errno = fail ? EIO : old;
    return fail;
}

static int fd_env(const char *key) {
    const char *s = getenv(key);
    if (!s) _exit(121);
    char *end;
    long value = strtol(s, &end, 10);
    if (end == s || *end || value < 3 || value > INT_MAX) _exit(121);
    return (int)value;
}

static void pause_rename(void) {
    if (strcmp(mode, "hold-rename")) return;
    int ready = fd_env("WF_TEST_READY"), release = fd_env("WF_TEST_RELEASE");
    char byte = 'R';
    if (syscall(SYS_write, ready, &byte, 1) != 1 || syscall(SYS_read, release, &byte, 1) != 1 ||
        byte != 'G') _exit(121);
}

static bool open_fault(enum Part p, int flags) {
    switch (p) {
    case project:
        if (!renamed || !(flags & O_DIRECTORY) || sync_dir != -1 || !probe("dir-open")) return false;
        sync_dir = -2;
        return true;
    case temp: return (flags & O_CREAT) && probe("create");
    case target: return probe("target-open");
    default: return false;
    }
}

static int opened(enum Part p, int flags, int fd) {
    /* Q2/guard directory descriptors do not belong to F2's directory sync. */
    if (renamed && p == project && (flags & O_DIRECTORY) && fd >= 0 && sync_dir == -1) sync_dir = fd;
    return fd;
}

static mode_t open_mode(int flags, va_list args) {
    return (flags & O_CREAT) || ((flags & O_TMPFILE) == O_TMPFILE) ? va_arg(args, mode_t) : 0;
}

#define OPEN(fn) \
int fn(const char *path, int flags, ...) { \
    enum Part p = at_part(AT_FDCWD, path); \
    if (open_fault(p, flags)) return -1; \
    va_list args; va_start(args, flags); mode_t file_mode = open_mode(flags, args); va_end(args); \
    int (*real_fn)(const char *, int, ...) = dlsym(RTLD_NEXT, #fn); \
    return opened(p, flags, real_fn(path, flags, file_mode)); \
}
#define OPEN_AT(fn) \
int fn(int fd, const char *path, int flags, ...) { \
    enum Part p = at_part(fd, path); \
    if (open_fault(p, flags)) return -1; \
    va_list args; va_start(args, flags); mode_t file_mode = open_mode(flags, args); va_end(args); \
    int (*real_fn)(int, const char *, int, ...) = dlsym(RTLD_NEXT, #fn); \
    return opened(p, flags, real_fn(fd, path, flags, file_mode)); \
}
#define OPEN_FIXED(fn) \
int fn(const char *path, int flags) { \
    enum Part p = at_part(AT_FDCWD, path); \
    if (open_fault(p, flags)) return -1; \
    int (*real_fn)(const char *, int) = dlsym(RTLD_NEXT, #fn); \
    return opened(p, flags, real_fn(path, flags)); \
}
#define OPEN_AT_FIXED(fn) \
int fn(int fd, const char *path, int flags) { \
    enum Part p = at_part(fd, path); \
    if (open_fault(p, flags)) return -1; \
    int (*real_fn)(int, const char *, int) = dlsym(RTLD_NEXT, #fn); \
    return opened(p, flags, real_fn(fd, path, flags)); \
}
OPEN(open)
OPEN(open64)
OPEN_AT(openat)
OPEN_AT(openat64)
OPEN_FIXED(__open_2)
OPEN_FIXED(__open64_2)
OPEN_AT_FIXED(__openat_2)
OPEN_AT_FIXED(__openat64_2)

ssize_t write(int fd, const void *bytes, size_t count) {
    if (fd_part(fd) == temp && probe("write")) return -1;
    ssize_t (*real_fn)(int, const void *, size_t) = dlsym(RTLD_NEXT, "write");
    return real_fn(fd, bytes, count);
}

int fsync(int fd) {
    enum Part p = fd_part(fd);
    if ((p == temp && probe("sync")) || (p == project && fd == sync_dir && probe("dir-sync"))) return -1;
    int (*real_fn)(int) = dlsym(RTLD_NEXT, "fsync");
    return real_fn(fd);
}

int close(int fd) {
    enum Part p = fd_part(fd);
    int (*real_fn)(int) = dlsym(RTLD_NEXT, "close");
    int rc = real_fn(fd);
    /* Linux releases the descriptor even when close reports an error. */
    if (p == temp && probe("close")) return -1;
    if (p == project && fd == sync_dir) {
        sync_dir = -2;
        if (probe("dir-close")) return -1;
    }
    return rc;
}

static bool replacing(int oldfd, const char *old, int newfd, const char *new_path) {
    return at_part(oldfd, old) == temp && at_part(newfd, new_path) == target;
}

static int rename_result(bool hit, int rc) {
    if (!hit || rc) return rc;
    renamed = true;
    if (probe("rename-land")) return -1;
    return rc;
}

int rename(const char *old, const char *new_path) {
    bool hit = replacing(AT_FDCWD, old, AT_FDCWD, new_path);
    if (hit && probe("rename")) return -1;
    if (hit) pause_rename();
    int (*real_fn)(const char *, const char *) = dlsym(RTLD_NEXT, "rename");
    return rename_result(hit, real_fn(old, new_path));
}

int renameat(int oldfd, const char *old, int newfd, const char *new_path) {
    bool hit = replacing(oldfd, old, newfd, new_path);
    if (hit && probe("rename")) return -1;
    if (hit) pause_rename();
    int (*real_fn)(int, const char *, int, const char *) = dlsym(RTLD_NEXT, "renameat");
    return rename_result(hit, real_fn(oldfd, old, newfd, new_path));
}

int flock(int fd, int operation) {
    if (fd_part(fd) == target && probe("flock")) return -1;
    int (*real_fn)(int, int) = dlsym(RTLD_NEXT, "flock");
    return real_fn(fd, operation);
}

int unlink(const char *path) {
    if (at_part(AT_FDCWD, path) == temp && probe("unlink")) return -1;
    int (*real_fn)(const char *) = dlsym(RTLD_NEXT, "unlink");
    return real_fn(path);
}
