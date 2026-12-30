#!/usr/bin/env bash
# Coverage-guided fuzzing (contract docs/contracts/U3-codecs.md "Fuzz"; .claude/rules/checks.md):
# AFL++ from tools/afl.lock, built project-local by the host gcc into .tools/afl/<version>/;
# targets = the FvdepFuzz Lean entries + the C harnesses in tests/fuzz/, each corpus (seeds +
# every crash input, pinned) = tests/fuzz/<target>/.
#   fuzz.sh engine                   verify the pinned tarball + build afl-fuzz, afl-cmin, the
#                                    compiler runtime + aflpp_driver (cached per version)
#   fuzz.sh build TARGET MODE        MODE cov = engine build (SanCov + UBSan trap) | ctl = engine
#                                    control (the harness alone instrumented) | replay = no engine
#                                    (C targets under gcc ASan + UBSan); prints the binary
#   fuzz.sh replay [TARGET…]         every corpus file through each replay build (stage
#                                    `fuzz-replay`); an abort or an input past the per-input
#                                    CPU bound (tests/fuzz/replay.c) names its input; each
#                                    target's line names its slowest input (c-shim's corpus
#                                    replays in stage `clib-sanitize`: the exact phase-1 C;
#                                    wasm-runtime's in stage `wasm-runtime`)
#   fuzz.sh campaign TARGET SECONDS [MODE]   build, then an afl-fuzz time box →
#                                            .gate/fuzz/out/TARGET[-MODE]
#   fuzz.sh run TARGET SECONDS [MODE]        the time box alone, on the built binary (parallel runs
#                                            in one workspace: build each first, then run)
#   fuzz.sh cmin TARGET              minimize corpus + campaign queue → .gate/fuzz/cmin/TARGET
#   fuzz.sh pin VERSION              print tools/afl.lock's line for VERSION
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root"

TARGETS=(json-decode lock-decode unframe manifest-decode protocol-request index-decode export-decode
    git-tree git-batch oracle-result profile-record observe-decode protocol-reply sample-read
    lifecycle-decode lifecycle-record scan-cargo scan-uv scan-lake scan-npm scan-pnpm growth-delta
    growth-refs growth-state growth-ranking growth-registry wasm-text wasm-module sha256 sha512
    sys-actions c-shim wasm-runtime)

die() {
    printf 'fuzz: %s\n' "$*" >&2
    exit 1
}

read -r _ version _ digest url < <(grep -v '^#' tools/afl.lock) || die "tools/afl.lock: no pin line"
afl="$root/.tools/afl/$version"
out="$root/.gate/fuzz"
tc=""

sha() { sha256sum <"$1" | cut -c1-64; }

toolchain() { [[ -n $tc ]] || tc="$(cd tool && lean --print-prefix)"; }

# Lean targets: module, @[export] entry, IO entry (0 | 1).
lean_target() {
    case "$1" in
    json-decode) echo "FvdepFuzz.Json fvdep_fuzz_json 0" ;;
    lock-decode) echo "FvdepFuzz.Lock fvdep_fuzz_lock 0" ;;
    unframe) echo "FvdepFuzz.Frame fvdep_fuzz_unframe 0" ;;
    manifest-decode) echo "FvdepFuzz.Manifest fvdep_fuzz_manifest 1" ;;
    protocol-request) echo "FvdepFuzz.Protocol fvdep_fuzz_protocol 0" ;;
    index-decode) echo "FvdepFuzz.Index fvdep_fuzz_index 0" ;;
    export-decode) echo "FvdepFuzz.Export fvdep_fuzz_export 0" ;;
    git-tree) echo "FvdepFuzz.Library fvdep_fuzz_git_tree 0" ;;
    git-batch) echo "FvdepFuzz.Library fvdep_fuzz_git_batch 0" ;;
    oracle-result) echo "FvdepFuzz.Oracle fvdep_fuzz_oracle 0" ;;
    profile-record) echo "FvdepFuzz.Profile fvdep_fuzz_profile 0" ;;
    observe-decode) echo "FvdepFuzz.Observe fvdep_fuzz_observe 0" ;;
    protocol-reply) echo "FvdepFuzz.Adapter fvdep_fuzz_protocol_reply 0" ;;
    sample-read) echo "FvdepFuzz.Sample fvdep_fuzz_sample_read 0" ;;
    lifecycle-decode) echo "FvdepFuzz.Lifecycle fvdep_fuzz_lifecycle 0" ;;
    lifecycle-record) echo "FvdepFuzz.Record fvdep_fuzz_lifecycle_record 0" ;;
    scan-cargo) echo "FvdepFuzz.Scan fvdep_fuzz_scan_cargo 0" ;;
    scan-uv) echo "FvdepFuzz.Scan fvdep_fuzz_scan_uv 0" ;;
    scan-lake) echo "FvdepFuzz.Scan fvdep_fuzz_scan_lake 0" ;;
    scan-npm) echo "FvdepFuzz.Scan fvdep_fuzz_scan_npm 0" ;;
    scan-pnpm) echo "FvdepFuzz.Scan fvdep_fuzz_scan_pnpm 0" ;;
    growth-delta) echo "FvdepFuzz.Grow fvdep_fuzz_growth_delta 0" ;;
    growth-refs) echo "FvdepFuzz.Grow fvdep_fuzz_growth_refs 0" ;;
    growth-state) echo "FvdepFuzz.Grow fvdep_fuzz_growth_state 0" ;;
    growth-ranking) echo "FvdepFuzz.Grow fvdep_fuzz_growth_ranking 0" ;;
    growth-registry) echo "FvdepFuzz.Grow fvdep_fuzz_growth_registry 0" ;;
    wasm-text) echo "FvdepFuzz.Wasm fvdep_fuzz_wasm_text 0" ;;
    wasm-module) echo "FvdepFuzz.Wasm fvdep_fuzz_wasm_module 0" ;;
    *) return 1 ;;
    esac
}

engine() {
    [[ -x $afl/afl-fuzz && -x $afl/afl-cmin && -f $afl/afl-rt.o && -f $afl/afl-driver.o ]] &&
        return 0
    local tarball="$root/.tools/cache/afl-$version.tar.gz" src
    mkdir -p "$root/.tools/cache" "$afl"
    if [[ ! -f $tarball || "$(sha "$tarball")" != "$digest" ]]; then
        curl -fsSL --max-time 300 -o "$tarball.part" "$url" || die "fetch $url failed"
        [[ "$(sha "$tarball.part")" == "$digest" ]] ||
            die "$url: sha256 $(sha "$tarball.part") differs from tools/afl.lock"
        mv "$tarball.part" "$tarball"
    fi
    # Scratch stays under .gate (ignored): a failed step leaves nothing outside the workspace.
    src="$out/afl-src.$$"
    rm -rf -- "$src"
    mkdir -p "$src"
    tar -xzf "$tarball" -C "$src" --strip-components=1
    # The engine never runs AFL++'s own instrumenting compilers: its install paths stay unset.
    local defs=(-DAFL_PATH='"/nonexistent"' -DBIN_PATH='"/nonexistent"' -DDOC_PATH='"/nonexistent"')
    local common=(src/afl-common.c src/afl-sharedmem.c src/afl-forkserver.c src/afl-performance.c)
    (
        cd "$src"
        gcc -std=gnu11 -O3 -funroll-loops -Iinclude "${defs[@]}" src/afl-main.c src/afl-fuzz*.c \
            "${common[@]}" -o "$afl/afl-fuzz" -lm -ldl -lrt -lpthread
        gcc -std=gnu11 -O3 -funroll-loops -Iinclude "${defs[@]}" src/afl-cmin.c "${common[@]}" \
            -o "$afl/afl-cmin" -lm -ldl -lrt -lpthread
        gcc -O3 -fPIC -Iinclude -c instrumentation/afl-compiler-rt.o.c -o "$afl/afl-rt.o"
        gcc -O3 -fPIC -Iinclude -c utils/aflpp_driver/aflpp_driver.c -o "$afl/afl-driver.o"
    ) >&2 || die "engine build failed"
    rm -rf -- "$src"
    printf 'fuzz: AFL++ %s built\n' "$version" >&2
}

# obj CC SRC FLAGS… → a cached object keyed by compiler path, flags + source bytes (Lean IR C
# includes lean.h alone, whose toolchain the compiler path names).
obj() {
    local cc="$1" src="$2" key o
    shift 2
    key="$({ printf '%s\0' "$cc" "$@"; cat -- "$src"; } | sha256sum | cut -c1-32)"
    o="$out/obj/$key.o"
    if [[ ! -f $o ]]; then
        mkdir -p "$out/obj"
        "$cc" "$@" -c "$src" -o "$o.part" >&2 || die "$src: compile failed"
        mv "$o.part" "$o"
    fi
    printf '%s\n' "$o"
}

# closure MODULE → the IR C of MODULE + of every fvdep module it imports: Lake's setup data lists
# the transitive closure; toolchain modules (Init, Std, Lean, Lake) link prebuilt.
closure() {
    python3 -I - "$root" "$1" <<'PY'
import json, pathlib, sys
root, mod = pathlib.Path(sys.argv[1]), sys.argv[2]
ir = root / "tool/.lake/build/ir"
rel = mod.replace(".", "/")
paths = [ir / (rel + ".c")]
arts = json.loads((ir / (rel + ".setup.json")).read_text(encoding="utf-8"))["importArts"]
for name, groups in sorted(arts.items()):
    if name.split(".")[0] in ("Init", "Std", "Lean", "Lake"):
        continue
    olean = next(p for g in groups for p in g if p.endswith(".olean"))
    paths.append(pathlib.Path(olean.replace("/lib/lean/", "/ir/").removesuffix(".olean") + ".c"))
for p in paths:
    if not p.is_file():
        sys.exit(f"fuzz: {p}: no IR C")
    print(p)
PY
}

build_lean() {
    local t="$1" mode="$2" mod entry io src bin
    read -r mod entry io < <(lean_target "$t")
    toolchain
    # The target's own module too: the library builds its root's imports alone, so a target
    # module outside them has no IR after a fresh build (sample-read's first campaign: no link).
    (cd tool && lake build FvdepFuzz "+$mod" libfvdepnative >&2) || die "lake build $mod failed"
    local cov=("-fsanitize-coverage=trace-pc-guard,trace-cmp" -fsanitize=undefined
        -fsanitize-trap=undefined)
    local irf=(-O2) hf=(-O2 -isystem /usr/include/x86_64-linux-gnu -isystem /usr/include)
    case "$mode" in
    cov) irf+=("${cov[@]}") hf+=("${cov[@]}") ;;
    ctl) hf+=(-fsanitize-coverage=trace-pc-guard) ;;
    replay) ;;
    *) die "build: mode cov | ctl | replay" ;;
    esac
    local objs=() link=() srcs
    srcs="$(closure "$mod")" || die "$t: no IR closure of $mod"
    while read -r src; do
        objs+=("$(obj "$tc/bin/leanc" "$src" "${irf[@]}")")
    done <<<"$srcs"
    objs+=("$(obj "$tc/bin/leanc" tests/fuzz/lean.c "${hf[@]}" -DFUZZ_ENTRY="$entry" \
        -DFUZZ_INIT="initialize_fvdeptool_${mod//./_}" -DFUZZ_IO="$io")")
    if [[ $mode == replay ]]; then
        link=("$(obj gcc tests/fuzz/replay.c -O2)")
    else
        engine
        link=("$afl/afl-driver.o" "$afl/afl-rt.o")
    fi
    bin="$out/bin/$t-$mode"
    mkdir -p "$out/bin"
    gcc -o "$bin" "${objs[@]}" "${link[@]}" tool/.lake/build/lib/libfvdepnative.a \
        -L"$tc/lib/lean" -Wl,--start-group -lInit -lStd -lLean -lLake -lleancpp -lleanrt \
        -lcadical -Wl,--end-group -L"$tc/lib" -l:libc++.a -l:libc++abi.a -l:libgmp.a \
        -l:libuv.a -l:libssl.a -l:libcrypto.a -lpthread -ldl -lrt -lm >&2 || die "$t: link failed"
    printf '%s\n' "$bin"
}

# cov_c BIN FLAGS… -- SRC… -- LINK… → a C target's engine build: each SRC compiled by the
# toolchain clang (`leanc`: it carries clang's builtin headers) with SanCov + UBSan trap (rebuilt
# every time: small, so a header change always counts), linked by the host gcc against the engine
# + LINK.
cov_c() {
    local bin="$1" flags=() srcs=() tmp s
    shift
    while [[ $1 != -- ]]; do
        flags+=("$1")
        shift
    done
    shift
    while [[ $# -gt 0 && $1 != -- ]]; do
        srcs+=("$1")
        shift
    done
    [[ $# -gt 0 ]] && shift
    toolchain
    engine
    tmp="$out/cov-obj/${bin##*/}.$$"
    rm -rf -- "$tmp"
    mkdir -p "$tmp"
    for s in "${srcs[@]}"; do
        "$tc/bin/leanc" -std=gnu11 -O2 -isystem /usr/include/x86_64-linux-gnu \
            -isystem /usr/include "${flags[@]}" "-fsanitize-coverage=trace-pc-guard,trace-cmp" \
            -fsanitize=undefined -fsanitize-trap=undefined -c "$s" -o "$tmp/$(basename "$s" .c).o" \
            >&2 ||
            die "$s: compile failed"
    done
    gcc -o "$bin" "$tmp"/*.o "$afl/afl-driver.o" "$afl/afl-rt.o" "$@" >&2 ||
        die "$bin: link failed"
    rm -rf -- "$tmp"
}

# sha256 + sha512: lowered limits reach the chunk loop (sha256: + the total limit, S5's as in
# tests/sha256/build.sh; sha512: a 255-byte one-shot, 384-byte chunks); each target's reference =
# HACL's one-shot over the same bytes.
build_sha() {
    local bits="$1" mode="$2" v=vendor/hacl-star/dist bin="$out/bin/sha$1-$2"
    local inc=(-I c -I "$v/gcc-compatible" -I "$v/karamel/include"
        -I "$v/karamel/krmllib/dist/minimal")
    local -a small
    case "$bits" in
    256) small=(-DFVDEP_SHA256_ONESHOT_MAX=127 -DFVDEP_SHA256_CHUNK=64
        -DFVDEP_SHA256_TOTAL_MAX=513) ;;
    *) small=(-DFVDEP_SHA512_ONESHOT_MAX=255 -DFVDEP_SHA512_CHUNK=384) ;;
    esac
    local srcs=("tests/fuzz/sha$bits.c" "c/fvdep_sha${bits}_core.c"
        "$v/gcc-compatible/Hacl_Hash_SHA2.c")
    mkdir -p "$out/bin"
    case "$mode" in
    cov) cov_c "$bin" "${inc[@]}" "${small[@]}" -- "${srcs[@]}" -- -lm -ldl -lpthread ;;
    replay)
        gcc -std=gnu11 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
            -fno-sanitize-recover=all "${inc[@]}" "${small[@]}" "${srcs[@]}" tests/fuzz/replay.c \
            -o "$bin" >&2 || die "sha$bits: build failed"
        ;;
    *) die "build sha$bits: mode cov | replay" ;;
    esac
    printf '%s\n' "$bin"
}

# sys-actions: the shim + guard (c/fvdep_sys.c) over the Lean runtime alone (no module).
build_sys_actions() {
    local mode="$1" bin="$out/bin/sys-actions-$1"
    toolchain
    local srcs=(tests/fuzz/sys_actions.c c/fvdep_sys.c)
    # The runtime's IO errors are Init's exports: both archives in one group.
    local rt=(-L"$tc/lib/lean" "-Wl,--start-group" -lInit -lleanrt -lcadical "-Wl,--end-group"
        -L"$tc/lib" -l:libc++.a -l:libc++abi.a -l:libgmp.a -l:libuv.a -l:libssl.a -l:libcrypto.a
        -lpthread -ldl -lrt -lm)
    mkdir -p "$out/bin"
    case "$mode" in
    cov) cov_c "$bin" -I c -I "$tc/include" -- "${srcs[@]}" -- "${rt[@]}" ;;
    replay)
        gcc -std=gnu11 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
            -fno-sanitize-recover=all -I c -I "$tc/include" "${srcs[@]}" tests/fuzz/replay.c \
            -o "$bin" "${rt[@]}" >&2 || die "sys-actions: build failed"
        ;;
    *) die "build sys-actions: mode cov | replay" ;;
    esac
    printf '%s\n' "$bin"
}

# c-shim (contract docs/contracts/U9-clib.md G4): the launch abi closure's phase-1 C
# (tools/clib-root.sh on a fresh cache: one sandboxed phase check) + the shim's helper + the encode +
# decode stubs (bindings = Q's reader: fvdep-dev clib qualify) + the harness tests/fuzz/c_shim.c,
# each compiled by the toolchain clang with SanCov + UBSan trap, linked by the host gcc against the
# engine + the Lean runtime. Its replay = stage clib-sanitize's (the same C under ASan + UBSan).
build_c_shim() {
    local mode="$1" bin="$out/bin/c-shim-$1" croot="$out/c-shim-root" f op opt sym form init i=0
    [[ $mode == cov ]] || die "build c-shim: mode cov (its corpus replays in stage clib-sanitize)"
    toolchain
    engine
    (cd tool && lake build «fvdep-dev» «fvdep-step» «fvdep-parse» >&2) || die "lake build fvdep-dev failed"
    rm -rf -- "$croot"
    FVDEP_CACHE="$croot/cache" bash tools/clib-root.sh "$croot" >&2 || die "c-shim: tools/clib-root.sh failed"
    local cov=(-O2 "-fsanitize-coverage=trace-pc-guard,trace-cmp" -fsanitize=undefined
        -fsanitize-trap=undefined)
    local own=(-std=gnu11 -Wall -Wextra -Werror -I c/clib '-DFVDEP_SHIM_ID="fvdep/c-shim/2"') objs=()
    mkdir -p "$croot/obj" "$out/bin"
    while IFS= read -r -d '' f; do
        "$tc/bin/leanc" -c "${cov[@]}" -w "$f" -o "$croot/obj/c$i.o" >&2 || die "$f: compile failed"
        objs+=("$croot/obj/c$i.o")
        i=$((i + 1))
    done < <(find "$croot/c" -name '*.c' -print0 | sort -z)
    "$tc/bin/leanc" -c "${cov[@]}" "${own[@]}" c/clib/fvdep_shim.c -o "$croot/obj/shim.o" >&2 ||
        die "c/clib/fvdep_shim.c: compile failed"
    objs+=("$croot/obj/shim.o")
    for op in encode decode; do
        opt=0
        [[ $op == decode ]] && opt=1
        read -r sym form init < <(cd "$croot/c" && find . -name '*.c' | sed 's#^\./##' | sort |
            xargs "$root/tool/.lake/build/bin/fvdep-dev" clib qualify --impl "Launch.Base64Abi.$op")
        [[ -n ${init:-} ]] || die "c-shim: no binding for Launch.Base64Abi.$op"
        printf 'fuzz: c-shim base64.%s binds %s (%s)\n' "$op" "$sym" "$form" >&2
        "$tc/bin/leanc" -c "${cov[@]}" "${own[@]}" -DFVDEP_M="base64_$op" -DFVDEP_FN="$sym" \
            -DFVDEP_INIT="$init" -DFVDEP_OPTION="$opt" c/clib/fvdep_stub.c -o "$croot/obj/stub_$op.o" \
            >&2 || die "c/clib/fvdep_stub.c ($op): compile failed"
        objs+=("$croot/obj/stub_$op.o")
    done
    "$tc/bin/leanc" -c "${cov[@]}" -std=gnu11 -isystem /usr/include/x86_64-linux-gnu -isystem /usr/include \
        tests/fuzz/c_shim.c -o "$croot/obj/harness.o" >&2 || die "tests/fuzz/c_shim.c: compile failed"
    gcc -o "$bin" "${objs[@]}" "$croot/obj/harness.o" "$afl/afl-driver.o" "$afl/afl-rt.o" \
        -L"$tc/lib/lean" -lleanshared "-Wl,-rpath,$tc/lib/lean" -lpthread -ldl -lm >&2 ||
        die "c-shim: link failed"
    printf '%s\n' "$bin"
}

# wasm-runtime (contract docs/contracts/U21-wasm.md W7): the runtime of c/wasm behind the lanes' driver +
# Lean's own runtime behind the same one, a shared object beside the binary. Its replay = stage
# wasm-runtime's (the same texts under ASan + UBSan).
build_wasm_runtime() {
    local mode="$1" bin="$out/bin/wasm-runtime-$1"
    [[ $mode == cov ]] || die "build wasm-runtime: mode cov (its corpus replays in stage wasm-runtime)"
    toolchain
    mkdir -p "$out/bin"
    gcc -std=gnu11 -O2 -fPIC -shared -I "$tc/include" tests/wasm-runtime/reference.c \
        -o "$out/bin/wasm-runtime-reference.so" -L"$tc/lib/lean" -lleanshared \
        "-Wl,-rpath,$tc/lib/lean" >&2 || die "tests/wasm-runtime/reference.c: build failed"
    cov_c "$bin" -DNDEBUG -fno-strict-aliasing -I "$tc/include" -I c/wasm -- \
        tests/fuzz/wasm_runtime.c -- -ldl -lm
    printf '%s\n' "$bin"
}

build() {
    if lean_target "$1" >/dev/null; then
        build_lean "$1" "$2"
    elif [[ $1 == sha256 || $1 == sha512 ]]; then
        build_sha "${1#sha}" "$2"
    elif [[ $1 == sys-actions ]]; then
        build_sys_actions "$2"
    elif [[ $1 == c-shim ]]; then
        build_c_shim "$2"
    elif [[ $1 == wasm-runtime ]]; then
        build_wasm_runtime "$2"
    else
        die "unknown target $1 (${TARGETS[*]})"
    fi
}

corpus() { git ls-files -co --exclude-standard -- "tests/fuzz/$1/" | sort; }

# A campaign's seeds = the corpus minus its hang- pins (hostile shapes the replay's CPU bound holds:
# costly by design, so AFL's dry run, calibration + trim would spend the time box on them).
seed_files() { corpus "$1" | grep -v '/hang-[^/]*$' || true; }

# Per-input bound (ms) = the engine's hang timeout + the replay's CPU bound (tests/fuzz/replay.c).
# Default = AFL++'s hang timeout (1,000 ms; the engine calibrates its exec timeout below it).
# manifest-decode: Lake's TOML parser spends ≈ 30 µs per nesting level ⇒ the 64 KiB cap's worst case
# (65,535 unclosed `[`) takes ≈ 2 s of CPU uninstrumented on vflab, a cost the cap bounds (contract
# U3 T1), never a hang ⇒ 10,000 ms, the engine's exec timeout too (`-t`: a seed past its default
# 1,000 ms would stop the dry run).
bound_ms() {
    case "$1" in
    manifest-decode) printf '10000' ;;
    *) printf '1000' ;;
    esac
}

replay() {
    local targets=("$@") t bin rc=0 n log summary
    [[ ${#targets[@]} -gt 0 ]] || targets=("${TARGETS[@]}")
    mkdir -p "$out"
    log="$out/replay.log"
    for t in "${targets[@]}"; do
        if [[ $t == c-shim ]]; then
            printf 'fuzz-replay: c-shim: replayed by stage clib-sanitize (the exact phase-1 C)\n'
            continue
        elif [[ $t == wasm-runtime ]]; then
            printf 'fuzz-replay: wasm-runtime: replayed by stage wasm-runtime\n'
            continue
        fi
        mapfile -t inputs < <(corpus "$t")
        if [[ ${#inputs[@]} -eq 0 ]]; then
            printf 'fuzz-replay: %s: no corpus in tests/fuzz/%s/\n' "$t" "$t"
            rc=1
            continue
        fi
        bin="$(build "$t" replay)" || {
            rc=1
            continue
        }
        # RLIMIT_CORE = 1: a crash (a Lean target's panic aborts) then dumps no core + never
        # reaches a `core_pattern` pipe (vflab: apport, as root): the kernel skips the pipe at that
        # limit alone (0 still pipes). disable_coredump=0: ASan would lower the limit to 0.
        # stdout's last line = the input of the most CPU time (replay.c's bound: its margin).
        if summary="$(FUZZ_REPLAY_CPU_MS="$(bound_ms "$t")" \
            ASAN_OPTIONS="${ASAN_OPTIONS:+$ASAN_OPTIONS:}disable_coredump=0" \
            prlimit --core=1:1 -- "$bin" "${inputs[@]}" 2>"$log")"; then
            printf 'fuzz-replay: %s: %s\n' "$t" "$(tail -n 1 <<<"$summary")"
        else
            n=$?
            # The input it died on (the driver names each before running it) + the first lines
            # of the failure (a panic's message precedes the runtime's backtrace).
            printf 'fuzz-replay: %s: rc %d at %s\n' "$t" "$n" \
                "$(grep '^replay ' "$log" | tail -n 1 | cut -d' ' -f2)"
            grep -v '^replay ' "$log" | head -n 5
            rc=1
        fi
    done
    rm -f -- "$log"
    return "$rc"
}

campaign() { engine_run "$1" "$2" "${3:-cov}" "$(build "$1" "${3:-cov}")"; }

engine_run() {
    local t="$1" secs="$2" mode="$3" bin="$4" dir tmo=() in f
    [[ -x $bin ]] || die "$bin: not built (fuzz.sh build $t $mode)"
    [[ "$(bound_ms "$t")" == 1000 ]] || tmo=(-t "$(bound_ms "$t")")
    engine
    dir="$out/out/$t$([[ $mode == cov ]] || printf -- '-%s' "$mode")"
    in="$out/seeds/$t"
    rm -rf -- "$dir" "$in"
    mkdir -p "$dir" "$in"
    # Prefixed: afl-fuzz reads <in>/queue as a resumed run's directory when a seed has that name.
    while IFS= read -r f; do cp -- "$f" "$in/seed-${f##*/}"; done < <(seed_files "$t")
    AFL_SKIP_CPUFREQ=1 AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1 AFL_NO_UI=1 AFL_NO_AFFINITY=1 \
        LEAN_ABORT_ON_PANIC=1 "$afl/afl-fuzz" -V "$secs" "${tmo[@]}" -i "$in" -o "$dir" -- "$bin" \
        >"$dir/log" 2>&1 || {
        tail -n 20 "$dir/log" >&2
        die "$t: afl-fuzz failed"
    }
    printf 'campaign %s %s %ss:' "$t" "$mode" "$secs"
    local keys='execs_done|execs_per_sec|corpus_count|edges_found|total_edges|saved_crashes'
    awk -F' *: *' -v keys="^($keys|saved_hangs)$" '$1 ~ keys { printf " %s=%s", $1, $2 }
        END { print "" }' "$dir/default/fuzzer_stats"
    # A crash or a hang = red: each input is a finding (pinned in tests/fuzz/<target>/ + fixed).
    local found
    found="$(find "$dir/default/crashes" "$dir/default/hangs" -type f -name 'id*' 2>/dev/null |
        sort)"
    [[ -z $found ]] || {
        printf '%s\n' "$found"
        return 1
    }
}

cmin() {
    local t="$1" bin in="$out/cmin-in/$1" dir="$out/cmin/$1" seeds
    bin="$(build "$t" cov)"
    rm -rf -- "$in" "$dir"
    mkdir -p "$in" "$out/cmin" # afl-cmin creates its -o directory, never a parent
    mapfile -t seeds < <(seed_files "$t")
    cp -- "${seeds[@]}" "$in/"
    find "$out/out/$t/default/queue" -maxdepth 1 -type f -name 'id*' -exec cp -- {} "$in/" \; \
        2>/dev/null || true
    # Input by file (`@@`): over stdin, 5.03c's afl-cmin feeds aflpp_driver's shared-memory loop no
    # test case ⇒ every input reads as a crash.
    AFL_SKIP_CPUFREQ=1 AFL_NO_AFFINITY=1 LEAN_ABORT_ON_PANIC=1 \
        "$afl/afl-cmin" -i "$in" -o "$dir" -- "$bin" @@ >&2 || die "$t: afl-cmin failed"
    printf 'cmin %s: %d → %d inputs in %s\n' "$t" "$(find "$in" -type f | wc -l)" \
        "$(find "$dir" -type f | wc -l)" "$dir"
}

pin() {
    local v="$1" tmp line
    mkdir -p "$out"
    tmp="$out/pin-$v.tar.gz"
    line="https://github.com/AFLplusplus/AFLplusplus/archive/refs/tags/v$v.tar.gz"
    curl -fsSL --max-time 300 -o "$tmp" "$line" || die "fetch $line failed"
    printf 'afl++ %s source %s %s\n' "$v" "$(sha "$tmp")" "$line"
    rm -f -- "$tmp"
}

case "${1:-}" in
engine) engine ;;
build) [[ $# -eq 3 ]] || die "usage: fuzz.sh build TARGET MODE"; build "$2" "$3" ;;
replay) shift; replay "$@" ;;
campaign)
    [[ $# -ge 3 ]] || die "usage: fuzz.sh campaign TARGET SECONDS [MODE]"
    campaign "$2" "$3" "${4:-cov}"
    ;;
run)
    [[ $# -ge 3 ]] || die "usage: fuzz.sh run TARGET SECONDS [MODE]"
    engine_run "$2" "$3" "${4:-cov}" "$out/bin/$2-${4:-cov}"
    ;;
cmin) [[ $# -eq 2 ]] || die "usage: fuzz.sh cmin TARGET"; cmin "$2" ;;
pin) [[ $# -eq 2 ]] || die "usage: fuzz.sh pin VERSION"; pin "$2" ;;
*)
    die "usage: fuzz.sh engine | build TARGET MODE | replay [TARGET…] |" \
        "campaign TARGET SECONDS [MODE] | run TARGET SECONDS [MODE] | cmin TARGET | pin VERSION"
    ;;
esac
