/* Linux x86_64 (LP64) glibc ABI, declared by hand for fvdep's C shim (contract
   docs/contracts/U9-clib.md S8): the toolchain's clang ships freestanding headers alone. Each table
   row is checked against the system headers by gate stage `clib-abi` (FVDEP_GLIBC_SYSTEM maps the
   type macros to the system's types there): sizes, alignments, prototypes + constants. */
#ifndef FVDEP_GLIBC_H
#define FVDEP_GLIBC_H

#include <stddef.h>

/* Opaque storage the shim never inspects (glibc x86_64 sizes + alignments). */
typedef unsigned long fvdep_pthread_t;
typedef int fvdep_pthread_once_t;
typedef int fvdep_pid_t;
typedef union { char bytes[40]; long align; } fvdep_pthread_mutex_t;
typedef union { char bytes[48]; long long align; } fvdep_pthread_cond_t;
typedef union { char bytes[56]; long align; } fvdep_pthread_attr_t;
typedef union { char bytes[128]; unsigned long align; } fvdep_sigset_t;
typedef union { char bytes[152]; long align; } fvdep_sigaction_t;

#ifdef FVDEP_GLIBC_SYSTEM
#define FVDEP_T(fvdep, sys) sys
#else
#define FVDEP_T(fvdep, sys) fvdep
#endif
#define FVDEP_THREAD FVDEP_T(fvdep_pthread_t, pthread_t)
#define FVDEP_ONCE FVDEP_T(fvdep_pthread_once_t, pthread_once_t)
#define FVDEP_PID FVDEP_T(fvdep_pid_t, pid_t)
#define FVDEP_MUTEX FVDEP_T(fvdep_pthread_mutex_t, pthread_mutex_t)
#define FVDEP_COND FVDEP_T(fvdep_pthread_cond_t, pthread_cond_t)
#define FVDEP_ATTR FVDEP_T(fvdep_pthread_attr_t, pthread_attr_t)
#define FVDEP_SIGSET FVDEP_T(fvdep_sigset_t, sigset_t)
#define FVDEP_SIGACTION FVDEP_T(fvdep_sigaction_t, struct sigaction)

/* (fvdep's storage, the system's type) */
#define FVDEP_GLIBC_STORAGE(X) \
  X(fvdep_pthread_t, pthread_t) \
  X(fvdep_pthread_once_t, pthread_once_t) \
  X(fvdep_pid_t, pid_t) \
  X(fvdep_pthread_mutex_t, pthread_mutex_t) \
  X(fvdep_pthread_cond_t, pthread_cond_t) \
  X(fvdep_pthread_attr_t, pthread_attr_t) \
  X(fvdep_sigset_t, sigset_t) \
  X(fvdep_sigaction_t, struct sigaction)

/* (result, name, parameters) */
#define FVDEP_GLIBC_FUNCTIONS(X) \
  X(int, pthread_once, (FVDEP_ONCE *, void (*)(void))) \
  X(int, pthread_mutex_lock, (FVDEP_MUTEX *)) \
  X(int, pthread_mutex_unlock, (FVDEP_MUTEX *)) \
  X(int, pthread_cond_wait, (FVDEP_COND *, FVDEP_MUTEX *)) \
  X(int, pthread_cond_signal, (FVDEP_COND *)) \
  X(int, pthread_cond_broadcast, (FVDEP_COND *)) \
  X(int, pthread_attr_init, (FVDEP_ATTR *)) \
  X(int, pthread_attr_destroy, (FVDEP_ATTR *)) \
  X(int, pthread_attr_setdetachstate, (FVDEP_ATTR *, int)) \
  X(int, pthread_attr_setstacksize, (FVDEP_ATTR *, size_t)) \
  X(int, pthread_create, (FVDEP_THREAD *, const FVDEP_ATTR *, void *(*)(void *), void *)) \
  X(int, pthread_sigmask, (int, const FVDEP_SIGSET *, FVDEP_SIGSET *)) \
  X(int, pthread_setcancelstate, (int, int *)) \
  X(int, sigfillset, (FVDEP_SIGSET *)) \
  X(int, sigdelset, (FVDEP_SIGSET *, int)) \
  X(int, sigaction, (int, const FVDEP_SIGACTION *, FVDEP_SIGACTION *)) \
  X(FVDEP_PID, getpid, (void)) \
  X(void *, malloc, (size_t)) \
  X(void, free, (void *))

/* (fvdep's name, the system's name, value) */
#define FVDEP_GLIBC_CONSTANTS(X) \
  X(FVDEP_SIG_SETMASK, SIG_SETMASK, 2) \
  X(FVDEP_PTHREAD_CREATE_DETACHED, PTHREAD_CREATE_DETACHED, 1) \
  X(FVDEP_PTHREAD_CANCEL_DISABLE, PTHREAD_CANCEL_DISABLE, 1) \
  X(FVDEP_SIGILL, SIGILL, 4) \
  X(FVDEP_SIGTRAP, SIGTRAP, 5) \
  X(FVDEP_SIGBUS, SIGBUS, 7) \
  X(FVDEP_SIGFPE, SIGFPE, 8) \
  X(FVDEP_SIGSEGV, SIGSEGV, 11) \
  X(FVDEP_SIGPIPE, SIGPIPE, 13) \
  X(FVDEP_SIGSYS, SIGSYS, 31)

#define FVDEP_SIG_SETMASK 2
#define FVDEP_PTHREAD_CREATE_DETACHED 1
#define FVDEP_PTHREAD_CANCEL_DISABLE 1
#define FVDEP_SIGILL 4
#define FVDEP_SIGTRAP 5
#define FVDEP_SIGBUS 7
#define FVDEP_SIGFPE 8
#define FVDEP_SIGSEGV 11
#define FVDEP_SIGPIPE 13
#define FVDEP_SIGSYS 31

#ifndef FVDEP_GLIBC_SYSTEM
#define FVDEP_GLIBC_DECLARE(result, name, params) result name params;
FVDEP_GLIBC_FUNCTIONS(FVDEP_GLIBC_DECLARE)
#undef FVDEP_GLIBC_DECLARE
#endif

#endif
