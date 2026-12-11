/* Fixture-local EIO plant for the atomic replacement contract; no other path is affected. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int renamed;

static int target(const char *path) {
    const char *name = getenv("FVDEP_UPDATES_FAIL_NAME");
    const char *slash = strrchr(path, '/');
    return name && !strcmp(name, slash ? slash + 1 : path);
}

static int before(void) {
    const char *mode = getenv("FVDEP_UPDATES_FAIL_MODE");
    return mode && !strcmp(mode, "before");
}

int rename(const char *old, const char *new) {
    int (*real)(const char *, const char *) = dlsym(RTLD_NEXT, "rename");
    int hit = target(new);
    if (hit && before()) { errno = EIO; return -1; }
    int rc = real(old, new);
    if (hit && rc == 0) renamed = 1;
    return rc;
}

int renameat(int oldfd, const char *old, int newfd, const char *new) {
    int (*real)(int, const char *, int, const char *) = dlsym(RTLD_NEXT, "renameat");
    int hit = target(new);
    if (hit && before()) { errno = EIO; return -1; }
    int rc = real(oldfd, old, newfd, new);
    if (hit && rc == 0) renamed = 1;
    return rc;
}

int fsync(int fd) {
    int (*real)(int) = dlsym(RTLD_NEXT, "fsync");
    if (renamed && !before()) { renamed = 0; errno = EIO; return -1; }
    return real(fd);
}
