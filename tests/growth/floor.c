#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <sys/statvfs.h>

/* Absent root: probe its parent's figure. Existing root: change free space at commit.
 * A process without the case's exact selector gets the real syscall answer. */
static atomic_uint visits;
static int low(const char *path) {
    const char *target = getenv("GROWTH_TEST_VFS_PATH");
    const char *alt = getenv("GROWTH_TEST_VFS_ALT");
    const char *after = getenv("GROWTH_TEST_VFS_AFTER");
    int match = (target && strcmp(path, target) == 0) || (alt && strcmp(path, alt) == 0);
    return match && after && atomic_fetch_add(&visits, 1) >= strtoul(after, NULL, 10);
}

#define FLOOR(fn, buf)                                                        \
int fn(const char *path, struct buf *out) {                                     \
    int (*real)(const char *, struct buf *) = dlsym(RTLD_NEXT, #fn);             \
    int rc = real(path, out);                                                  \
    if (rc == 0 && low(path)) out->f_bavail = 0;                                \
    return rc;                                                                \
}
FLOOR(statvfs, statvfs)
FLOOR(statvfs64, statvfs64)