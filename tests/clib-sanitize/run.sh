#!/usr/bin/env bash
# G4's sanitizer lane (docs/contracts/U9-clib.md G4; residue `c-shim`): the launch abi closure's
# phase-1 C (tools/clib-root.sh on a fresh cache) + the shim's sources rebuilt by the host gcc under
# ASan + UBSan (-fno-sanitize-recover=all) with leanc's own compile flags: the encode + decode
# module libraries, each beside a build of the shipped helper's sources, + the test helper
# (-DFVDEP_SHIM_TEST), one of another shim id + two planted copies (an output buffer one byte short;
# a free that never frees); then the C host (tests/workflow/clib/host.c) in every mode, each planted
# copy firing (heap-buffer-overflow; LeakSanitizer) beside its clean control, and the c-shim fuzz
# corpus (tests/fuzz/c-shim/) through its harness (tests/fuzz/c_shim.c). Every run under
# RLIMIT_CORE = 1 (ASan's disable_coredump=0) + LeakSanitizer's suppressions (lsan.supp: Lean's
# runtime alone). Its phase check runs fvdep-step ⇒ a PID namespace of the job's own
# (pidns-check). Prints PASS/FAIL per check; exit 1 on a failure.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd -- "$root"
bash tools/pidns-check.sh || exit 2
mkdir -p .gate
work=$(mktemp -d -p "$root/.gate" clib-sanitize.XXXXXX)
trap 'chmod -R u+w "$work"; rm -rf "$work"' EXIT
if ! (cd tool && lake build «fvdep-dev» «fvdep-step» «fvdep-parse») >"$work/build.log" 2>&1; then
    tail -n 60 "$work/build.log" >&2
    exit 2
fi
dev=$root/tool/.lake/build/bin/fvdep-dev
tc=$(cd tool && lean --print-prefix)
if ! FVDEP_CACHE=$work/cache bash tools/clib-root.sh "$work/root" >"$work/root.log" 2>&1; then
    tail -n 40 "$work/root.log" >&2
    exit 2
fi
c=$work/root/c
san=(-g -O1 -fno-omit-frame-pointer '-fsanitize=address,undefined' -fno-sanitize-recover=all)
# leanc's own compile flags (the recipe's compiler: hidden visibility, the runtime's headers), so the
# rebuilt objects keep the shipped symbols + layout; -DNDEBUG as the recipe.
read -ra lc <<<"$("$tc/bin/leanc" --print-cflags)"
own=(-std=gnu11 -Wall -Wextra -Werror -DNDEBUG -I c/clib "${lc[@]}")
# The recipe's link tail (S1, S5) + -Bsymbolic (leanc's own for a shared object).
linktail=('-Wl,-z,defs' '-Wl,-z,nodelete' "-Wl,-rpath,\$ORIGIN" '-Wl,-Bsymbolic')
# One shim id for every stub + helper built here (the handshake compares the two: any shared value
# tests the same code; skew = another).
id='"fvdep/c-shim/1"'
failures=0
pass() { printf 'PASS %s\n' "$1"; }
fail() {
    printf 'FAIL %s\n' "$1"
    failures=$((failures + 1))
}

# The closure's C, once (Lean's IR C: its own warning policy; clang's default dialect).
mkdir -p "$work/obj"
n=0
while IFS= read -r -d '' f; do
    gcc -c -std=gnu17 -w -DNDEBUG "${lc[@]}" "${san[@]}" "$f" -o "$work/obj/c$n.o"
    n=$((n + 1))
done < <(find "$c" -name '*.c' -print0 | sort -z)
printf 'clib-sanitize: %d closure files\n' "$n"

# helper DIR ID [SRC [FLAG]] → DIR/libfvdep_shim.so.1
helper() {
    mkdir -p "$1"
    gcc -c "${own[@]}" "${san[@]}" -DFVDEP_SHIM_ID="$2" ${4:+"$4"} "${3:-c/clib/fvdep_shim.c}" \
        -o "$1/shim.o"
    gcc -shared "${san[@]}" -o "$1/libfvdep_shim.so.1" "$1/shim.o" -L"$tc/lib/lean" -lleanshared \
        '-Wl,-soname,libfvdep_shim.so.1' "${linktail[@]}"
}

# module OP OPTION → DIR/libfvdep_base64_OP.so beside its helper (the binding = Q's reader's).
module() {
    local op=$1 dir=$work/$1 sym form init
    read -r sym form init < <(cd "$c" && find . -name '*.c' | sed 's#^\./##' | sort |
        xargs "$dev" clib qualify --impl "Launch.Base64Abi.$op")
    [[ $form == direct || $form == boxed ]] || {
        echo "clib-sanitize: no binding for Launch.Base64Abi.$op: $sym $form $init" >&2
        exit 2
    }
    printf 'clib-sanitize: base64.%s binds %s (%s), init %s\n' "$op" "$sym" "$form" "$init"
    helper "$dir" "$id"
    gcc -c "${own[@]}" "${san[@]}" -DFVDEP_M="base64_$op" -DFVDEP_FN="$sym" -DFVDEP_INIT="$init" \
        -DFVDEP_OPTION="$2" -DFVDEP_SHIM_ID="$id" c/clib/fvdep_stub.c -o "$dir/stub.o"
    gcc -shared "${san[@]}" -o "$dir/libfvdep_base64_$op.so" "$work"/obj/c*.o "$dir/stub.o" \
        -L"$dir" -l:libfvdep_shim.so.1 -L"$tc/lib/lean" -lleanshared \
        "-Wl,-soname,libfvdep_base64_$op.so" "${linktail[@]}"
}
module encode 0
module decode 1
helper "$work/test" "$id" "" -DFVDEP_SHIM_TEST
helper "$work/skew" '"fvdep/c-shim/skew"' "" -DFVDEP_SHIM_TEST
# planted NAME SED LINE → a helper in $work/NAME from c/clib/fvdep_shim.c edited by SED (LINE = the
# edited line's pattern, present exactly once: else the plant's anchor is gone).
planted() {
    sed "$2" c/clib/fvdep_shim.c >"$work/$1.c"
    [[ "$(grep -c -- "$3" "$work/$1.c")" == 1 ]] || {
        echo "clib-sanitize: the $1 plant's anchor is gone from c/clib/fvdep_shim.c" >&2
        exit 2
    }
    helper "$work/$1" "$id" "$work/$1.c"
}
# The planted faults: the output buffer one byte short of the copy; a free that never frees.
planted overflow 's/o = malloc(k ? k : 1);/o = malloc(k ? k - 1 : 1);/' 'malloc(k ? k - 1 : 1)'
planted leak 's/^  free(p);$/  (void)p;/' '^  (void)p;$'

link=(-L"$work/encode" -lfvdep_base64_encode -L"$work/decode" -lfvdep_base64_decode
    "-Wl,-rpath,$work/encode:$work/decode" "-Wl,-rpath-link,$work/encode:$tc/lib/lean")
gcc -std=gnu11 -Wall -Wextra -Werror "${san[@]}" -pthread -o "$work/host" tests/workflow/clib/host.c \
    "${link[@]}" -ldl
gcc -std=gnu11 -Wall -Wextra -Werror "${san[@]}" -o "$work/fuzz" tests/fuzz/c_shim.c tests/fuzz/replay.c \
    "${link[@]}"

# run NAME HELPERDIR PROGRAM ARG… → its exit; output in $work/NAME.log. The helper directory first on
# the loader path replaces the modules' own helper (RUNPATH comes after LD_LIBRARY_PATH).
run() {
    local name=$1 lib=$2
    shift 2
    ASAN_OPTIONS=disable_coredump=0:detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1 \
        LSAN_OPTIONS="suppressions=$root/tests/clib-sanitize/lsan.supp:print_suppressions=0" \
        LD_LIBRARY_PATH="${lib:+$lib:}$tc/lib/lean" prlimit --core=1:1 -- "$@" >"$work/$name.log" 2>&1
}
check() { # NAME HELPERDIR PROGRAM ARG…: exit 0 expected
    if run "$@"; then pass "$1"; else
        fail "$1 (exit $?)"
        tail -n 20 "$work/$1.log"
    fi
}
for m in vectors threads fork signals; do check "$m" "" "$work/host" "$m"; done
for m in counts fail-start fail-init nomem; do check "$m" "$work/test" "$work/host" "$m"; done
check skew "$work/skew" "$work/host" skew
# fires NAME EXPECT: the planted helper first on the loader path fails vectors naming EXPECT (its
# clean control = vectors above: the suppressions leave the helper's own leaks reported).
fires() {
    if run "$1" "$work/$1" "$work/host" vectors; then
        fail "$1: the planted fault passed"
    elif grep -q -- "$2" "$work/$1.log"; then
        pass "$1 planted: $2"
    else
        fail "$1: exit nonzero without $2"
        tail -n 20 "$work/$1.log"
    fi
}
fires overflow heap-buffer-overflow
fires leak 'LeakSanitizer: detected memory leaks'
mapfile -t corpus < <(git ls-files -co --exclude-standard -- tests/fuzz/c-shim/ | sort)
if [[ ${#corpus[@]} -eq 0 ]]; then
    fail "c-shim corpus: no file in tests/fuzz/c-shim/"
# replay.c bounds each input's CPU time (its default 1,000 ms, as stage fuzz-replay's); its line names
# the slowest input.
elif run c-shim "" "$work/fuzz" "${corpus[@]}"; then
    pass "c-shim corpus ${#corpus[@]} inputs ($(grep '^replayed ' "$work/c-shim.log" | cut -d' ' -f3-))"
else
    fail "c-shim corpus at $(grep '^replay ' "$work/c-shim.log" | tail -n 1 | cut -d' ' -f2)"
    grep -v '^replay ' "$work/c-shim.log" | head -n 20
fi
printf 'clib-sanitize: %d failure(s)\n' "$failures"
[[ $failures -eq 0 ]]
