#!/usr/bin/env bash
# The one gate command: a human, an agent and CI run exactly this, so one result is one claim.
# On vflab (`.claude/rules/gate.md`): tools/vflab-run bash tools/gate.sh. Stages run to completion
# after a failure, each in a subshell (a stage that exits cannot end the run), so one run reports
# every problem; each prints `<stage> rc=N <s>s` + appends it to the step ledger, the run closes on
# `gate rc=N <s>s`. A missing tool or one whose pinned identity fails fails its stage: an
# unavailable tool = gate incomplete, never green. Contract: docs/contracts/U1-foundation.md.
# Usage: tools/gate.sh [--shard NAME] — no argument = every stage; a shard = its stages alone
# (CI runs one job per shard, see STAGES).
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1
# shellcheck source=tools/first-fit.sh
source tools/first-fit.sh

failed=()

stamp() { printf '%s' "${EPOCHREALTIME//[!0-9]/}"; }
elapsed() {
    local us=$(($(stamp) - $1))
    printf '%d.%d' $((us / 1000000)) $((us / 100000 % 10))
}

# Step ledger = the record of which stages buy signal (`.agent/law/late.md` `Gate`): one TSV row
# per stage per run in the gitignored .gate/ledger.tsv of the run's root (tools/vflab-run keeps it
# across runs), written as the stage starts (`started`) + finalized in place as it ends: a run killed
# mid-stage leaves the row of each stage it stopped. Columns: date (run start, UTC), tree (the graded
# file set: tracked + untracked-unignored, so HEAD alone would miss uncommitted edits), kind (gate |
# shard:NAME | fast), step, seconds (`-` while started), verdict (started | green | red), class (`-` |
# a red's + a started row's `unclassified` until tools/gate-ledger.sh classifies it). The run's own
# shell alone writes it (one writer). An unwritable ledger fails the run, named `ledger`.
ledger="$root/.gate/ledger.tsv"
ledger_kind=""
ledger_tree=unknown
ledger_ok=1

# Tree object of the graded file set (content + mode), through a scratch index: the real index
# and the worktree stay untouched.
gated_tree() {
    local tmp tree
    tmp="$(mktemp -d)" || return 1
    cp -- "$(git rev-parse --git-path index 2>/dev/null)" "$tmp/index" 2>/dev/null
    tree="$(GIT_INDEX_FILE="$tmp/index" git add -A 2>/dev/null &&
        GIT_INDEX_FILE="$tmp/index" git write-tree 2>/dev/null)"
    rm -rf -- "$tmp"
    printf '%s' "${tree:-unknown}"
}

ledger_begin() { # KIND
    ledger_kind="$1"
    ledger_date="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    ledger_tree="$(gated_tree)"
}

# A stage's row as it starts.
ledger_start() { # STEP
    local header=""
    [[ -n "$ledger_kind" ]] || return 0
    rm -f -- "${ledger%/*}/out/$1"{,.time} # what an earlier run of it said is not this one's
    [[ -s "$ledger" ]] || header=$'date\ttree\tkind\tstep\tseconds\tverdict\tclass\n'
    if mkdir -p -- "${ledger%/*}" 2>/dev/null &&
        printf '%s%s\t%s\t%s\t%s\t-\tstarted\tunclassified\n' "$header" "$ledger_date" \
            "$ledger_tree" "$ledger_kind" "$1" 2>/dev/null >>"$ledger"; then
        return 0
    fi
    printf 'ledger: cannot append to %s\n' "$ledger" >&2
    ledger_ok=0
}

# The row's verdict as the stage ends: this run's started row of STEP rewritten (a new file renamed
# over the ledger: a kill leaves the old one or the new one).
ledger_end() { # STEP RC SECONDS
    local verdict=green class=-
    [[ -n "$ledger_kind" ]] || return 0
    if [[ $2 -ne 0 ]]; then
        verdict=red
        class=unclassified
    fi
    if awk -F'\t' -v OFS='\t' -v d="$ledger_date" -v k="$ledger_kind" -v s="$1" -v t="$3" \
        -v v="$verdict" -v c="$class" '
            $1 == d && $3 == k && $4 == s && $6 == "started" { $5 = t; $6 = v; $7 = c; hit++ }
            { print }
            END { exit hit != 1 }' "$ledger" 2>/dev/null >"$ledger.new" &&
        mv -f -- "$ledger.new" "$ledger" 2>/dev/null; then
        return 0
    fi
    rm -f -- "$ledger.new" 2>/dev/null
    printf 'ledger: cannot finalize the row of %s in %s\n' "$1" "$ledger" >&2
    ledger_ok=0
}

# A finished stage: its rc line, its name among the failures.
report() { # NAME RC SECONDS
    printf '%s rc=%d %ss\n' "$1" "$2" "$3"
    [[ $2 -eq 0 ]] || failed+=("$1")
    return 0
}

stage() {
    local name="$1" start rc took
    shift
    start="$(stamp)"
    ledger_start "$name"
    printf '\n=== %s ===\n' "$name"
    ("$@")
    rc=$?
    took="$(elapsed "$start")"
    ledger_end "$name" "$rc" "$took"
    report "$name" "$rc" "$took"
}

# Stage · CI shards. A full run takes every stage in this order, each running the function of its
# name (`-` → `_`). CI runs one job per shard (gate.yml: the matrix + job `probes`), each on a fresh
# checkout, so a shard whose stages read the build lists lean-build too; `fanout` holds the jobs =
# these shards. Eight run shards split the run phase by measured CI time: `steps` = that stage alone
# (every program judged); each other holds one memory-heavy stage beside light ones (a 16 GB runner's
# budget = 12 GiB: index-suite 9, admit 9, acceptance-library-1 9 + -2 8, coverage 8; two of them in
# one shard run one after the other) + a keyed stage (its marks upload); the library-building
# acceptance cases = two halves, one shard each (`library-1`, `library-2`: one shard held both past
# gate.yml's 60-min job bound);
# `wasm` = the WebAssembly delivery's stages + the npm packages made from it;
# `bindings` = the C library's stages `clib`, `clib-sanitize` + `clib-native` + the launch profiles'
# `profile-check` (their own runner, the pinned trees: no run shard passes 40 min); `probes` runs after
# them on their green marks (CI: an artifact; `marks` refuses a missing or stale one), split into
# PROBE_PARTS jobs.
STAGES='
tools       lean suites accept library-1 library-2 proof oracle steps probes checks bindings wasm
lean-build  lean suites accept library-1 library-2 proof oracle steps probes bindings wasm
lean-style  oracle
lean-test   lean
cli         lean
coverage    proof
ledger-suite proof
codec-suite oracle
manifest-suite oracle
library-suite oracle
index-suite suites
fuzz-replay oracle
sys-suite   lean
sandbox-suite lean
isolation   lean
oracle-suite oracle
profile-suite accept
profile-witness accept
profiles-suite lean
updates-suite lean
scan-suite  library-2
growth-suite accept
acceptance  accept
acceptance-library-1 library-1
acceptance-library-2 library-2
unchanged   library-1
statements-suite library-1
judge-suite suites
workflow-suite oracle
clib-suite  lean
clib        bindings
clib-sanitize bindings
clib-native bindings
wasm-runtime wasm
wasm-suite  wasm
packages    wasm
profile-check bindings
clib-abi    checks
verification-canaries lean
admit       proof
index       proof
index-history lean
statements  library-1
steps       steps
imports     checks
preview     checks
spec        checks
shell       checks
python      checks
mutants     checks
secrets     checks
privacy     checks
vulns       checks
workflows   checks
fanout      checks
vendor      checks
vendor-upstream checks
deps        checks
renovate    checks
meta        checks
page        checks
page-browser checks
probe-harness checks
probes      probes
tree-clean  lean suites accept library-1 library-2 proof oracle steps probes checks bindings wasm
'

# Run phase (`run_stages`): the stages over 90 s alone start first (longest first), then the rest in
# registry order; a stage's weight = its peak memory alone (GiB, anon + tmpfs, rounded up; unlisted
# = 1). Both from `tools/vflab-run bash tools/gate-measure.sh [STAGE…]` (vflab, no other fvdep job).
GATE_FIRST='acceptance-library-2 steps acceptance acceptance-library-1 workflow-suite updates-suite index-suite growth-suite admit wasm-suite packages clib-suite coverage sandbox-suite statements-suite profiles-suite unchanged clib oracle-suite judge-suite sys-suite profile-suite wasm-runtime'
GATE_WEIGHTS='index-suite=9 growth-suite=2 acceptance-library-1=9 acceptance-library-2=8 acceptance=3 coverage=8 lean-style=4 index=4 oracle-suite=4 judge-suite=3 workflow-suite=3 ledger-suite=3 sys-suite=3 admit=9 clib-suite=4 profiles-suite=4 updates-suite=4 lean-test=2 unchanged=2 statements=3 statements-suite=2 steps=3 wasm-suite=5 packages=3'

# The iteration subset tools/fast-gate.sh runs (build-consuming stages after lean-build).
# shellcheck disable=SC2034
FAST_STAGES='imports preview spec shell python mutants secrets privacy fanout vendor deps renovate meta page page-browser probe-harness lean-build lean-style lean-test cli coverage ledger-suite codec-suite manifest-suite library-suite index-suite fuzz-replay sys-suite sandbox-suite isolation oracle-suite profile-suite profile-witness profiles-suite updates-suite scan-suite growth-suite acceptance acceptance-library-1 acceptance-library-2 unchanged statements-suite judge-suite workflow-suite clib-suite clib clib-sanitize clib-native wasm-runtime wasm-suite packages profile-check clib-abi verification-canaries admit index index-history statements steps'

# Every Lake target of the three packages (stage `meta` holds these lists = the lakefiles' declarations).
ROOT_TARGETS=(Fvdep FvdepPreview FvdepProofs)
TOOL_TARGETS=(FvdepCore FvdepShim FvdepWasm FvdepIO FvdepEmbed «fvdep-cli» «fvdep-step» «fvdep-grow» «fvdep-parse» «fvdep-tests» FvdepTests FvdepDev «fvdep-dev» FvdepFuzz
    FvdepAudit FvdepLedger «fvdep-ledger» FvdepLedgerFixtures)
STEPS_TARGETS=(Steps StepsProof Statements statements BenchArms bench)

# Every shard STAGES names, once each, in first-use order.
shard_names() { awk 'NF { for (i = 2; i <= NF; i++) if (!seen[$i]++) print $i }' <<<"$STAGES"; }

# STAGES is nonempty; each row = a unique stage whose function exists + ≥ 1 shard; GATE_FIRST +
# GATE_WEIGHTS name its stages, each weight whole GiB ≥ 1 (a stale name would weigh 1 unseen).
registry_ok() {
    local rc=0 rows row name shards names w
    mapfile -t rows < <(awk 'NF' <<<"$STAGES")
    if [[ ${#rows[@]} -eq 0 ]]; then
        printf 'gate: STAGES is empty\n' >&2
        return 1
    fi
    for row in "${rows[@]}"; do
        read -r name shards <<<"$row"
        if [[ -z "$shards" ]]; then
            printf 'gate: stage %s has no shard\n' "$name" >&2
            rc=1
        fi
        if [[ "$(type -t "${name//-/_}")" != function ]]; then
            printf 'gate: stage %s has no function %s\n' "$name" "${name//-/_}" >&2
            rc=1
        fi
    done
    if [[ -n "$(awk 'NF { print $1 }' <<<"$STAGES" | sort | uniq -d)" ]]; then
        printf 'gate: duplicate stage names\n' >&2
        rc=1
    fi
    names=" $(awk 'NF { printf "%s ", $1 }' <<<"$STAGES")"
    for w in $GATE_FIRST; do
        if [[ "$names" != *" $w "* ]]; then
            printf 'gate: GATE_FIRST names no stage %s\n' "$w" >&2
            rc=1
        fi
    done
    for w in $GATE_WEIGHTS; do
        if [[ "$names" != *" ${w%%=*} "* || ! "${w#*=}" =~ ^[1-9][0-9]*$ ]]; then
            printf 'gate: GATE_WEIGHTS entry %s is not <stage>=<GiB>\n' "$w" >&2
            rc=1
        fi
    done
    return $rc
}

# A pinned tool's installed path after tools/fetch-tools.sh verified it (prints nothing + fails
# otherwise); stages call this path, never a PATH lookup.
pinned() { bash tools/fetch-tools.sh "$1" >&2 && printf '%s' "$root/.tools/bin/$1"; }

tools() { bash tools/fetch-tools.sh; }

# U2 L5's source rule over every module the shipped programs import, + those that ship as their C
# (U27 L3): nothing that changes compiled code without a mark in the environment.
source_rule() {
    (cd tool && lake env .lake/build/bin/fvdep-ledger --source \
        Main StepMain ParseMain GrowMain FvdepCore.Wasm.Number)
}

# A package's targets + each of its modules by name (tools/check-traces.py): Lake refuses a module
# outside every library → none escapes the build, + no trace is older than its source.
build_all() { # DIRECTORY TARGET…
    local dir="$1" modules
    shift
    modules="$(python3 -I tools/check-traces.py --modules "$dir")" && [[ -n $modules ]] || return 1
    # shellcheck disable=SC2086 # one target a line
    (cd -- "$dir" && lake build "$@" $modules)
}

# Type-check + lint in one build: leanOptions carry autoImplicit off, warningAsError + the extra
# core linters (probes plant one violation per option). Then, over a green build: no decimal literal
# parsed per evaluation in the shipped modules' C (tools/check-literals.py), no word of Lean's while
# it compiled a module: a panic (tools/check-traces.py), `source_rule`.
lean_build() {
    local rc=0
    build_all . "${ROOT_TARGETS[@]}" || rc=1
    # No backtraces: the ledger fixture UnsafeRecBeside plants a definition that makes Lean's C emitter panic 2,152
    # times (by design, the build goes on), each with 23 frames looked up by name.
    LEAN_BACKTRACE=0 build_all tool "${TOOL_TARGETS[@]}" || rc=1
    build_all steps "${STEPS_TARGETS[@]}" || rc=1
    [[ $rc -eq 0 ]] || return 1
    python3 -I tools/check-literals.py || rc=1
    python3 -I tools/check-traces.py || rc=1
    source_rule || rc=1
    return $rc
}

# Layout rules + the pinned lean-fmt (format drift + lint findings) over the three packages; verdict
# reused like a suite's in the fast gate (input closure = every Lean source, the formatter's
# configs + pin, the script).
lean_style() {
    suite lean-style "$(stage_key lean-style)" "" bash tools/lean-style.sh
}

lean_test() { (cd tool && lake test); }

# The shipped binary end to end: output streams + exit codes (docs/interface.md §1).
cli() { bash tests/cli/smoke.sh "$root/tool/.lake/build/bin/fvdep"; }

# Coverage ledger (docs/contracts/U2-core.md L1–L8): every claim's theorem type = its statement,
# axioms ⊆ std, root shape + call paths, compiled = checked, kernel replay (leanchecker), and
# docs/verification.md = the rendering. Verdict reused like a suite's in the fast gate (input
# closure = the tool package, the library, the doc + `.agent/spec.md`: `noCaller` names its rows).
# The checker loads `FvdepLedger.Rows` at run time (`lake exe` builds its own imports alone) ⇒ the
# rows' build first: a row edit or plant is checked as written, never a stale `.olean`. + the three
# freezes: docs/profile-freeze.txt (U6 Q2), docs/verification-freeze.txt (U7 V3) +
# docs/clib-freeze.txt (U9 S9: the C shim) + docs/wasm-freeze.txt (U21 W6: the WebAssembly runtime)
# = `<id> <digest>` of each identity's content. + `--trust`
# (U7 B·T T2): `fvdep trust`'s reasons (`FvdepCore.Trust.residues`) = the ledger's residue ids in
# order, one line of printable ASCII each.
coverage() {
    suite coverage "$(stage_key coverage)" "" \
        bash -c 'cd tool && lake build -q FvdepLedger &&
            lake exe fvdep-ledger --check ../docs/verification.md --freeze ../docs/profile-freeze.txt \
                --vfreeze ../docs/verification-freeze.txt --cfreeze ../docs/clib-freeze.txt \
                --wfreeze ../docs/wasm-freeze.txt --trust'
}

# SHA-256 over the tracked + untracked-unignored files under PATH…, both Lake configs + toolchain
# pins: a suite's input closure (over-inclusive: a missed input would reuse a stale green).
closure_key() {
    git ls-files -co --exclude-standard -z -- "$@" tool/lakefile.lean tool/lake-manifest.json \
        tool/lean-toolchain lakefile.lean lake-manifest.json lean-toolchain |
        sort -z | xargs -0 sha256sum | sha256sum | cut -c1-64
}

# A pinned Lake package's checkout is untracked, so no KEY covers it: a verdict stands only over
# unmodified ones (the manifest, in every KEY, pins their commits).
packages_clean() {
    local dir
    for dir in tool/.lake/packages/*/; do
        [[ ! -e "$dir.git" || -z "$(git -C "$dir" status --porcelain 2>&1)" ]] || return 1
    done
}

# A blind suite with its input closure KEY: with FVDEP_REUSE=1 (the fast gate; a close's repeated
# whole gate: contract U1 G8) a green verdict stands while that closure stays byte-identical; a gate
# without it always runs the suite. NARROW = the caller's own narrowing value (one case or target): a
# narrowed run never vouches for the whole.
suite() { # NAME KEY NARROW CMD…
    local name="$1" key="$2" narrow="$3" mark=".gate/$1.green"
    shift 3
    if [[ "${FVDEP_REUSE:-0}" == 1 && -n "$key" && -f "$mark" && "$(cat "$mark")" == "$key" ]] &&
        packages_clean; then
        printf '%s: input closure %s = the last green run: verdict reused\n' "$name" "${key:0:12}"
        return 0
    fi
    "$@" || return 1
    [[ -z "$narrow" && -n "$key" ]] || return 0
    mkdir -p .gate && printf '%s\n' "$key" >"$mark"
}

ledger_suite_key() {
    closure_key tool/FvdepLedger tool/FvdepLedger.lean tool/LedgerMain.lean \
        tool/FvdepLedgerFixtures tool/FvdepLedgerFixtures.lean tests/ledger \
        tool/FvdepIO/CompiledCode.lean
}

# The blind fixture suite (L9): the checker's planted breaches + clean controls; it grades the
# checker alone.
ledger_suite() {
    suite ledger-suite "$(stage_key ledger-suite)" "${FVDEP_LEDGER_ONLY:-}" bash tests/ledger/run.sh
}

# Shipped code the codec + manifest drivers build (the tool requires the root library by path).
# U11 A6: the committed lifecycle feed rides with the library tree (every suite reading the library
# reads it).
shipped_closure() {
    closure_key "$@" tool/FvdepCore tool/FvdepCore.lean tool/FvdepIO tool/FvdepIO.lean c \
        vendor/hacl-star 'Fvdep*' lifecycle-v1.json
}

# The blind codec suite (tester-3; U3 J, H, D + S5): tests/codec/run.sh = the J/H/D cases through
# the codec driver + the S cases through the sanitized SHA-256 core; jq = the pinned one (its output
# bytes are the printer cases' second oracle).
codec_suite() {
    local jq
    jq="$(pinned jq)" || return 1
    suite codec-suite "$(stage_key codec-suite)" "${FVDEP_CODEC_CASE:-}" env PATH="${jq%/*}:$PATH" \
        bash tests/codec/run.sh
}

# The blind manifest suite (tester-4; U3 T6): the reader, validator + printer through its driver.
manifest_suite() {
    suite manifest-suite "$(stage_key manifest-suite)" "${FVDEP_MANIFEST_CASE:-}" \
        bash tests/manifest/run.sh ${FVDEP_MANIFEST_CASE:+--case "$FVDEP_MANIFEST_CASE"}
}

# The blind library suite (tester-5; U4 A + B): the launch specs + the protocol codec through its
# Lean driver, `fvdep-dev spec` through its CLI.
library_suite() {
    suite library-suite "$(stage_key library-suite)" "${FVDEP_LIBRARY_CASE:-}" bash tests/library/run.sh
}

# The blind index suite (tester-5 batch 2; U4 C): `fvdep index [--check]` through the built binary
# (fixture libraries, each built fresh; an LD_PRELOAD fault library) + `fvdep-dev index` (decode,
# history).
index_suite() {
    suite index-suite "$(stage_key index-suite)" "${FVDEP_INDEX_CASE:-}" bash tests/index/run.sh
}

# Fuzz corpora (contract U3 "Fuzz"; tools/fuzz.sh): every seed + pinned crash input through each
# target's engine-free replay build (a Lean target's panic aborts; C targets under gcc ASan + UBSan).
fuzz_replay() {
    suite fuzz-replay "$(stage_key fuzz-replay)" \
        "${FVDEP_FUZZ_TARGET:-}" bash tools/fuzz.sh replay ${FVDEP_FUZZ_TARGET:+"$FVDEP_FUZZ_TARGET"}
}

# The blind persistence suite (tester-4; U3 F6): the shim + writer guard through the dev driver,
# an LD_PRELOAD fault library + sanitizer harnesses (tests/sys/build.sh); its ZFS case needs
# fvdep's dataset (a host without it reports that case SKIP: .claude/rules/checks.md).
sys_suite() {
    suite sys-suite "$(stage_key sys-suite)" "${FVDEP_SYS_CASE:-}" bash tests/sys/run.sh \
        ${FVDEP_SYS_CASE:+--case "$FVDEP_SYS_CASE"}
}

# Shipped code a sandbox suite's driver builds: the dev driver, the step helper, the runner + shim.
sandbox_closure() {
    shipped_closure "$@" tools/pidns-check.sh tool/FvdepDev tool/FvdepDev.lean tool/DevMain.lean \
        tool/StepMain.lean
}

# The blind sandbox suite (tester-6): R + D2 (`fvdep-dev sandbox run`, one step each: outcomes,
# pumps, frames, preflight), K + D3 (`fvdep-dev cache`: fills, pins, eviction), P + S + B + D1/D4
# (`fvdep-dev phase check|rerun`). Its steps run fvdep-step ⇒ tests/sandbox/run.sh refuses outside
# a PID namespace of the job's own.
sandbox_suite() {
    local cases=(--case R. --case K. --case P. --case S. --case B.)
    [[ -z "${FVDEP_SANDBOX_CASE:-}" ]] || cases=(--case "$FVDEP_SANDBOX_CASE")
    suite sandbox-suite "$(stage_key sandbox-suite)" "${FVDEP_SANDBOX_CASE:-}" \
        bash tests/sandbox/run.sh "${cases[@]}"
}

# The isolation cases (MAIN's; U5 G1, G3, G4 + R8's descriptor 4: D2 steps + the helper alone in a
# fresh bwrap namespace), each killed by a mutant of tests/isolation/mutants.py. Its steps run
# fvdep-step ⇒ tests/isolation/run.sh refuses outside a PID namespace of the job's own.
isolation() {
    suite isolation "$(stage_key isolation)" "${FVDEP_ISOLATION_CASE:-}" \
        bash tests/isolation/run.sh ${FVDEP_ISOLATION_CASE:+--case "$FVDEP_ISOLATION_CASE"}
}

# The blind oracle suite (tester-7; U5b P, L, E, W, V, O, Q): `fvdep oracle` + `fvdep-dev oracle`
# over local git sources + the fixture library (tests/oracle/fixtures), each case on its own
# FVDEP_CACHE (a toolchain record seeded once per run). Its steps run fvdep-step ⇒
# tests/oracle/run.sh refuses outside a PID namespace of the job's own.
oracle_suite() {
    suite oracle-suite "$(stage_key oracle-suite)" "${FVDEP_ORACLE_CASE:-}" \
        bash tests/oracle/run.sh ${FVDEP_ORACLE_CASE:+--case "$FVDEP_ORACLE_CASE"}
}

# The judge suite (MAIN's; U7 E + D1): the launch examples PROVEN end to end — U6's profile, U5's
# phases + J (S, G, A, the three kernels) on each of the 10 cases, no override
# (`fvdep-dev phase check … --profile --judge`). Its steps run fvdep-step ⇒ tests/judge/run.sh
# refuses outside a PID namespace of the job's own.
judge_suite() {
    suite judge-suite "$(stage_key judge-suite)" "${FVDEP_JUDGE_CASE:-}" \
        bash tests/judge/run.sh ${FVDEP_JUDGE_CASE:+--case "$FVDEP_JUDGE_CASE"}
}

# The workflow suite (U8 C1–C8, C11, J, W1): `fvdep check` end to end through the shipped CLI —
# MAIN's cases (the launch examples PROVEN, a subset, an absent id, a barrier refusal launching
# nothing after the parse step, R's proof regressions, `--json`'s envelope) + tester-11's merged
# residue groups (`check.`). Its steps run fvdep-step ⇒ tests/workflow/suite.sh refuses outside a
# PID namespace of the job's own.
workflow_suite() {
    suite workflow-suite "$(stage_key workflow-suite)" \
        "${FVDEP_WORKFLOW_MAIN:-}${FVDEP_WORKFLOW_CASE:-}" bash tests/workflow/suite.sh
}

# The blind C library suite (tester-12; U9 B, D, R, Q, S, C, O, H, E, N): `fvdep build-lib` end to
# end through the shipped CLI — lock → build → load through a C host harness, the crossed refusals,
# O2's syscall cuts — + Q's reader + the plan's scripted branches (`fvdep-dev clib qualify|plan`),
# FVDEP_CLIB_JOBS cases at once, each on its own FVDEP_CACHE (a per-run seed linked in at its first
# lock). Its steps run fvdep-step ⇒ tests/clib/run.sh refuses outside a PID namespace of the job's
# own.
clib_suite() {
    suite clib-suite "$(stage_key clib-suite)" "${FVDEP_CLIB_CASE:-}" \
        bash tests/clib/run.sh ${FVDEP_CLIB_CASE:+--case "$FVDEP_CLIB_CASE"}
}

# The C library's example bindings (U9 G1–G3 + G5; tests/bindings/run.sh → run.py): the four launch
# base64 libraries built by the shipped CLI (`fvdep lock` + one `fvdep build-lib` per operation),
# then each binding (examples/bindings/{python,node,rust}; Node, pnpm + Rust = the pinned trees of
# tools/trees.lock): its boundary tests vs tests/library's RFC 4648 reference, its adapter over
# protocol requests, `fvdep check` on a differential fixture (four MATCHED) + the Python fixture's
# swapped-library control. FVDEP_CLIB_BINDINGS = a comma list (a narrowed run writes no mark). Its
# `fvdep` commands run fvdep-step ⇒ tests/bindings/run.sh refuses outside a PID namespace of the
# job's own.
clib() {
    suite clib "$(stage_key clib)" "${FVDEP_CLIB_BINDINGS:-}" \
        bash tests/bindings/run.sh ${FVDEP_CLIB_BINDINGS:+--bindings "$FVDEP_CLIB_BINDINGS"}
}

# The launch profiles against their packages (contract docs/contracts/U10-profiles.md H2;
# tests/profile-check/run.sh → run.py): per nonempty profile entry `fvdep profile <p>@<v> --check` over a
# library repository built from the tree + the pinned trees (tools/trees.lock) → exactly `MODEL MATCHES
# <p>@<v> (<n> inputs)`, n = the census (tests/profile-check/Census.lean); before any run the entry list ↔
# index.json, the launch operations + each measured archive's digest. Its steps run fvdep-step ⇒
# tests/profile-check/run.sh refuses outside a PID namespace of the job's own.
profile_check() {
    suite profile-check "$(stage_key profile-check)" "${FVDEP_PROFILE_CHECK_ENTRY:-}" \
        bash tests/profile-check/run.sh ${FVDEP_PROFILE_CHECK_ENTRY:+--entry "$FVDEP_PROFILE_CHECK_ENTRY"}
}

# G4's sanitizer lane (contract docs/contracts/U9-clib.md G4; residue `c-shim`;
# tests/clib-sanitize/run.sh): the launch abi closure's phase-1 C + the shim's sources rebuilt by the
# host gcc under ASan + UBSan, the C host (tests/workflow/clib/host.c) in every mode, two planted
# helpers firing (an overflow, a leak) + the c-shim fuzz corpus through its harness. Its phase check
# runs fvdep-step ⇒ the script refuses outside a PID namespace of the job's own.
clib_sanitize() {
    suite clib-sanitize "$(stage_key clib-sanitize)" "" bash tests/clib-sanitize/run.sh
}

# P2's qualification (contract docs/contracts/U9-clib.md P2): the shipped recipe's commands over the
# launch abi closure, traced per process (strace), open exactly the committed native manifest's
# files + bytes (tool/FvdepCore/CLib/Native.lean; tools/clib-native.sh --check: rc 1 naming each
# difference). Its phase check runs fvdep-step ⇒ tools/clib-root.sh refuses outside a PID namespace
# of the job's own.
clib_native() {
    suite clib-native "$(stage_key clib-native)" "" bash tools/clib-native.sh --check
}

# The WebAssembly runtime's lanes (contract docs/contracts/U21-wasm.md W7; residue `wasm-runtime`;
# tests/wasm-runtime/run.py): each function that a compiled program calls against Lean's own runtime, on
# this machine under gcc's sanitizers (+ the fuzz corpus) + in WebAssembly in the pinned Node; the memory +
# the entry from outside; c/wasm/functions.tsv = the functions that a lane ran. No Lean build.
wasm_runtime() {
    suite wasm-runtime "$(stage_key wasm-runtime)" "${FVDEP_TEST_SEED:-}" python3 -I tests/wasm-runtime/run.py
}

# `fvdep build-wasm` + the files that it writes (contract U21 N2 to N4, C4; tests/wasm/suite.sh → run.py): tester-20's
# blind cases over the shipped command + MAIN's: the written files in the newest Node, the oldest one that is supported,
# headless Chrome + Firefox against `fvdep oracle` + an independent reference, the loader's planted faults, its names +
# types under a pinned TypeScript, the pinned digests of the modules. A host without a browser (vflab) → SKIP by name; a
# CI runner has both: an absent one = red. FVDEP_WASM_CASE = one case id (a narrowed run writes no mark); FVDEP_WASM_JOBS =
# cases at once. Its commands run fvdep-step → tests/wasm/suite.sh refuses outside a PID namespace of the job's own.
wasm_suite() {
    suite wasm-suite "$(stage_key wasm-suite)" "${FVDEP_WASM_CASE:-}" \
        bash tests/wasm/suite.sh --merged ${FVDEP_WASM_CASE:+--case "$FVDEP_WASM_CASE"}
}

# The npm packages (contract docs/contracts/U28-packages.md; tests/packages/suite.sh): the notice, each package's own project
# through `fvdep check` + `status`, its tarball by packages/pack.py against the committed record, then tester-21's blind cases
# over the tarballs as an installed package. A host without a browser (vflab) → SKIP by name; CI: red. FVDEP_PACKAGES_CASE =
# one case id of run.py (a narrowed run writes no mark). Its commands run fvdep-step → refused outside a PID namespace.
packages() {
    suite packages "$(stage_key packages)" "${FVDEP_PACKAGES_CASE:-}" \
        bash tests/packages/suite.sh ${FVDEP_PACKAGES_CASE:+--case "$FVDEP_PACKAGES_CASE"}
}

# clib-abi (contract docs/contracts/U9-clib.md S8): c/clib/fvdep_glibc.h's hand-written glibc ABI vs
# the system headers under the host gcc (tests/clib-abi/check.c): a storage size or alignment, a
# prototype or a constant that differs fails the compile naming its row; the static initializers the
# shim relies on = all zero bytes. Host gcc alone: no Lean, no build.
clib_abi() {
    local dir="$root/.gate/clib-abi"
    mkdir -p "$dir" &&
        gcc -std=gnu11 -O0 -Wall -Werror -I c/clib tests/clib-abi/check.c -o "$dir/check" &&
        "$dir/check"
}

# The canaries (U7 C1): the raw controls (`tests/canaries/MANIFEST.tsv`: pinned Lean Kernel Arena
# inputs + their expected vectors) through the three pinned kernels alone (`fvdep-dev judge
# kernels`). Its steps run fvdep-step ⇒ tests/canaries/run.sh refuses outside a PID namespace of the
# job's own.
verification_canaries() {
    suite verification-canaries "$(stage_key verification-canaries)" "${FVDEP_CANARY_CASE:-}" \
        bash tests/canaries/run.sh ${FVDEP_CANARY_CASE:+--case "$FVDEP_CANARY_CASE"}
}

# Library admission (MAIN's; U7 Part B G): `fvdep admit .` at the repo root ⇒ exactly the six
# launch entries ADMITTED, nothing else on stdout, exit 0 (`tests/admit/run.sh`; a fresh FVDEP_CACHE
# outside the library). Its steps run fvdep-step + fvdep-parse ⇒ tests/admit/run.sh refuses outside
# a PID namespace of the job's own.
admit() {
    suite admit "$(stage_key admit)" "${FVDEP_ADMIT_CASE:-}" \
        bash tests/admit/run.sh ${FVDEP_ADMIT_CASE:+--case "$FVDEP_ADMIT_CASE"}
}

# The blind profile suite (tester-8; U6 P, C, I, K, R, B, D1–D3): `fvdep-dev profile check` +
# `fvdep-dev phase check … --profile` over planted modules, records + child faults, each case on its
# own FVDEP_CACHE (a toolchain record seeded once per run). Its steps run fvdep-step + fvdep-parse ⇒
# tests/profile/run.sh refuses outside a PID namespace of the job's own.
profile_suite() {
    local cases=()
    [[ -z "${FVDEP_PROFILE_CASE:-}" ]] || cases=(--case "$FVDEP_PROFILE_CASE")
    suite profile-suite "$(stage_key profile-suite)" "${FVDEP_PROFILE_CASE:-}" \
        bash tests/profile/run.sh "${cases[@]}"
}

# The witness corpus (U6 Q1 + Q2; tests/profile/witness.py): one `phase check … --profile` over the
# fixtures (accepted + compiled on the same bytes), then every table target (`fvdep-dev profile
# targets`) covered by them (`profile witness`); an uncovered target is named. + P3/P4's
# differential + P4's pinned scoped namespaces (`profile scoped --check`). FVDEP_WITNESS_PART = one
# part alone (a probe's narrowing).
profile_witness() {
    suite profile-witness "$(stage_key profile-witness)" "${FVDEP_WITNESS_PART:-}" \
        bash tests/profile/witness.sh
}

# U10's blind suite (tester-13, contract U10 T): tests/profiles/suite.sh = run.py over its
# merged groups + its merged case ids (suite.sh: whole groups merged, single cases exact);
# FVDEP_PROFILES_CASE narrows (no mark).
profiles_suite() {
    suite profiles-suite "$(stage_key profiles-suite)" "${FVDEP_PROFILES_CASE:-}" \
        bash tests/profiles/suite.sh
}

# U11's blind suite (tester-14, contract U11 Q1): tests/updates/suite.sh = run.py over its merged
# groups (suite.sh); FVDEP_UPDATES_CASE narrows (no mark).
updates_suite() {
    suite updates-suite "$(stage_key updates-suite)" "${FVDEP_UPDATES_CASE:-}" \
        bash tests/updates/suite.sh
}

# U12's blind suite (tester-15, contract U12 Q1): tests/scan/suite.sh = run.py over every case
# through the built `fvdep` (local git sources, no step); FVDEP_SCAN_CASE narrows (no mark).
scan_suite() {
    suite scan-suite "$(stage_key scan-suite)" "${FVDEP_SCAN_CASE:-}" bash tests/scan/suite.sh
}

# U13's blind suite (tester-16, contract U13 T2): tests/growth/suite.sh = run.py over every case
# through the built `fvdep-grow` + `fvdep-dev grow --now` (canned HTTP: a curl shim, local git;
# admissions of small fixture libraries); FVDEP_GROWTH_CASE narrows (no mark).
growth_suite() {
    suite growth-suite "$(stage_key growth-suite)" "${FVDEP_GROWTH_CASE:-}" bash tests/growth/suite.sh
}

# The blind acceptance suite (tester-1; Intent + Decisions + interface): the cases merged into the
# gate (MANIFEST status `merged`) through the built `fvdep`, by memory class — the cases that build
# or admit a library (run.py LIBRARY_BUILDS: ≈ 3 GB each) = `acceptance-library-1` + `-2` (its two
# halves, `run.py --part library-1|library-2`: one CI shard each), every other case = `acceptance`;
# the unmerged cases wait for their units.
acceptance() {
    suite acceptance "$(stage_key acceptance)" \
        "${FVDEP_ACCEPTANCE_CASE:-}" env FVDEP_BIN="$root/tool/.lake/build/bin/fvdep" \
        python3 -I tests/acceptance/run.py --merged --part rest \
        ${FVDEP_ACCEPTANCE_CASE:+-k "$FVDEP_ACCEPTANCE_CASE"}
}

acceptance_library_half() { # 1|2
    suite "acceptance-library-$1" "$(stage_key "acceptance-library-$1")" \
        "${FVDEP_ACCEPTANCE_LIBRARY_CASE:-}" env FVDEP_BIN="$root/tool/.lake/build/bin/fvdep" \
        python3 -I tests/acceptance/run.py --merged --part "library-$1" \
        ${FVDEP_ACCEPTANCE_LIBRARY_CASE:+-k "$FVDEP_ACCEPTANCE_LIBRARY_CASE"}
}
acceptance_library_1() { acceptance_library_half 1; }
acceptance_library_2() { acceptance_library_half 2; }

# What a project at 1.0.0 sees (contract U14 C1; tester-17's characterization, tests/unchanged): the first seven
# operation entries + every profile entry of the index + the feed, `show`, `brief`, `oracle`, `scan`, `profile
# --check` + one seven-module project through `lock`, `check`, `status`, `build-lib` over the whole library of the
# tree = the bytes recorded before any 1.1.0 (tests/unchanged/expected.sha256). Its steps run fvdep-step → it
# refuses outside a PID namespace of the job's own.
unchanged() {
    suite unchanged "$(stage_key unchanged)" "${FVDEP_UNCHANGED_CASE:-}" python3 -I tests/unchanged/run.py
}

# The blind acceptance suite of the contract form, the steps, the measurement + the page (tester-18;
# tests/statements: Intent + Decisions + contracts U14–U17): its cases merged so far (MANIFEST status `merged`)
# through the built `fvdep` + `steps/`'s programs. Its steps run fvdep-step → a PID namespace of the job's own.
statements_suite() {
    suite statements-suite "$(stage_key statements-suite)" "${FVDEP_STATEMENTS_CASE:-}" \
        python3 -I tests/statements/run.py --merged ${FVDEP_STATEMENTS_CASE:+-k "$FVDEP_STATEMENTS_CASE"}
}

# C7 + U11 A3: the committed index.json + lifecycle-v1.json = the bytes `fvdep index` makes of the
# library sources (a fresh snapshot build, its observations + the kernel replay; `--check` never
# writes); verdict reused like the suites'. Drift after a library change → regenerate:
# bash tools/update-index.sh (desktop).
index_key() { shipped_closure index.json tool/Main.lean; }

# Each keyed stage's input-closure key (its `suite` mark holds it): one place, read by the stage +
# by `marks`.
KEYED_STAGES='lean-style coverage ledger-suite codec-suite manifest-suite library-suite index-suite fuzz-replay sys-suite sandbox-suite isolation oracle-suite profile-suite profile-witness profiles-suite updates-suite scan-suite growth-suite acceptance acceptance-library-1 acceptance-library-2 unchanged statements-suite judge-suite workflow-suite clib-suite clib clib-sanitize clib-native wasm-runtime wasm-suite packages profile-check verification-canaries admit index steps'
stage_key() { # NAME
    case "$1" in
    lean-style)
        closure_key '*.lean' .lean-fmt.toml tool/.lean-fmt.toml steps/.lean-fmt.toml tools/lean-style.sh \
            tools/lean-fmt
        ;;
    coverage)
        shipped_closure tool docs/verification.md docs/profile-freeze.txt docs/verification-freeze.txt \
            docs/clib-freeze.txt docs/wasm-freeze.txt .agent/spec.md
        ;;
    ledger-suite) ledger_suite_key ;;
    codec-suite)
        { shipped_closure tests/codec tests/sha256; awk '$1 == "jq"' tools/tools.lock; } |
            sha256sum | cut -c1-64
        ;;
    manifest-suite) shipped_closure tests/manifest ;;
    library-suite) shipped_closure tests/library tool/FvdepDev tool/FvdepDev.lean tool/DevMain.lean ;;
    index-suite)
        shipped_closure tests/index tool/FvdepDev tool/FvdepDev.lean tool/DevMain.lean tool/Main.lean
        ;;
    fuzz-replay) shipped_closure tests/fuzz tool/FvdepFuzz tool/FvdepFuzz.lean tools/fuzz.sh ;;
    sys-suite) shipped_closure tests/sys tool/FvdepDev tool/FvdepDev.lean tool/DevMain.lean ;;
    sandbox-suite) sandbox_closure tests/sandbox ;;
    isolation)
        sandbox_closure tests/isolation tests/sandbox/fixtures/honest examples/launch tool/Main.lean
        ;;
    oracle-suite) sandbox_closure tests/oracle tool/Main.lean ;;
    profile-suite | profile-witness) sandbox_closure tests/profile tool/Main.lean tool/ParseMain.lean ;;
    profiles-suite) sandbox_closure tests/profiles tool/Main.lean tool/ParseMain.lean ;;
    updates-suite)
        sandbox_closure tests/updates tests/baseline.py tool/Main.lean tool/ParseMain.lean
        ;;
    scan-suite) shipped_closure tests/scan tests/baseline.py tool/Main.lean index.json ;;
    growth-suite)
        sandbox_closure tests/growth tests/profiles/fixtures.py tests/sys/fault.c tool/Main.lean \
            tool/ParseMain.lean tool/GrowMain.lean
        ;;
    acceptance | acceptance-library-1 | acceptance-library-2)
        shipped_closure tests/acceptance tests/baseline.py tool/Main.lean tool/StepMain.lean \
            tool/ParseMain.lean tool/GrowMain.lean index.json docs/verification-profile.json
        ;;
    unchanged) sandbox_closure tests/unchanged index.json tool/Main.lean tool/ParseMain.lean ;;
    statements-suite)
        sandbox_closure tests/statements steps index.json docs/growth.md docs/verification-profile.json \
            examples/launch tool/Main.lean tool/ParseMain.lean
        ;;
    judge-suite) sandbox_closure tests/judge examples/launch tool/Main.lean tool/ParseMain.lean ;;
    workflow-suite)
        sandbox_closure tests/workflow examples/launch tests/judge/r tools/clib-root.sh docs/implementing.md \
            docs/adopting.md steps/Steps steps/StepsProof tool/Main.lean tool/ParseMain.lean
        ;;
    clib-suite)
        sandbox_closure tests/clib tests/acceptance/fixtures/consumers/honest-abi examples/launch \
            index.json tool/Main.lean tool/ParseMain.lean
        ;;
    clib)
        sandbox_closure tests/bindings examples/arrays examples/bindings examples/launch \
            tests/library/reference.py \
            tools/trees.lock tools/fetch-tools.sh index.json tool/Main.lean tool/ParseMain.lean
        ;;
    clib-sanitize)
        sandbox_closure tests/clib-sanitize tests/workflow/clib/host.c tests/fuzz/c_shim.c \
            tests/fuzz/replay.c tests/fuzz/c-shim tools/clib-root.sh examples/launch tool/ParseMain.lean
        ;;
    clib-native)
        sandbox_closure tools/clib-native.sh tools/clib-native.py tools/clib-root.sh examples/launch \
            tool/ParseMain.lean
        ;;
    wasm-runtime)
        closure_key c/wasm tool/FvdepCore/Wasm/Build.lean tests/wasm-runtime tests/fuzz/wasm-runtime \
            tools/wasm_names.py tools/trees.lock tools/fetch-tools.sh
        ;;
    wasm-suite)
        sandbox_closure tests/wasm tests/statements/reference.py steps/series steps/Steps/Regexp steps/StepsProof/Regexp \
            examples/launch docs/webassembly.md README.md index.json tools/trees.lock tools/fetch-tools.sh tool/Main.lean \
            tool/ParseMain.lean
        ;;
    packages)
        sandbox_closure packages tests/packages tests/wasm tests/statements/reference.py steps/Steps steps/StepsProof \
            steps/records/examples.json docs/rulings/U28.md README.md LICENSE tools/trees.lock tools/fetch-tools.sh tool/Main.lean \
            tool/ParseMain.lean
        ;;
    profile-check)
        sandbox_closure tests/profile-check profiles tools/trees.lock tools/fetch-tools.sh index.json \
            tool/Main.lean tool/ParseMain.lean
        ;;
    verification-canaries) sandbox_closure tests/canaries ;;
    admit)
        sandbox_closure tests/admit tests/index/fixtures.py tests/profiles/fixtures.py index.json \
            tool/Main.lean tool/ParseMain.lean
        ;;
    index) index_key ;;
    steps)
        sandbox_closure steps/Steps steps/StepsProof steps/series steps/series.py steps/record.py \
            steps/records/{statements,proven,examples}.json index.json tool/Main.lean tool/ParseMain.lean
        ;;
    *)
        printf 'stage_key: %s is no keyed stage\n' "$1" >&2
        return 1
        ;;
    esac
}

# The probes' input: every keyed stage's green mark = its recomputed key ⇒ each probe copy's control
# + restored runs reuse those verdicts (CI: the run shards' marks, downloaded by job `probes`); a
# missing or stale mark refuses, named (else the copies would rerun whole suites: slow, unnamed).
marks() {
    local s key rc=0
    for s in $KEYED_STAGES; do
        key="$(stage_key "$s")" || return 1
        if [[ ! -f ".gate/$s.green" ]]; then
            printf 'marks: %s has no green mark (.gate/%s.green)\n' "$s" "$s" >&2
            rc=1
        elif [[ "$(cat ".gate/$s.green")" != "$key" ]]; then
            printf 'marks: %s holds a mark of another input closure (%s, its key %s)\n' "$s" \
                "$(head -c 12 ".gate/$s.green")" "${key:0:12}" >&2
            rc=1
        fi
    done
    return "$rc"
}
index() {
    suite index "$(stage_key index)" "" "$root/tool/.lake/build/bin/fvdep" index --check
}

# C7 + C9 `history`: the working tree's index.json against HEAD's + each of HEAD's parents' committed
# ones (no index.json in any of them ⇒ nothing to check); shallow → exit 2.
index_history() { "$root/tool/.lake/build/bin/fvdep-dev" index history "$root"; }

# The contract form (contract U14 G1; seconds): each contract version opens with its statement + proves that a
# program is correct exactly when it equals the simplest one, each part of a statement has a proof that the
# statement needs it (`statements export`: a finding = rc 1; the proofs replayed by `leanchecker`), that export =
# steps/records/statements.json byte for byte + the sentences beside a statement hold its whole definition. A
# changed statement → regenerate the record: bash tools/update-steps.sh statements (desktop).
statements() { (cd steps && lake env leanchecker Statements) && python3 -I steps/sentences.py; }

# The steps (contract U15 G1): the form of every series file, then each step of each contract version judged by the
# shipped `fvdep check` + each example answered by the contract itself, over a library repository made from this tree
# = steps/records/proven.json + examples.json. A change of a program, its proof, a series or the library → make them
# again: bash tools/update-steps.sh (desktop). FVDEP_STEPS_ONLY = one `<operation>@<version>/<slug>` (no mark). Its
# steps run fvdep-step → it refuses outside a PID namespace of the job's own.
steps() {
    suite steps "$(stage_key steps)" "${FVDEP_STEPS_ONLY:-}" \
        python3 -I steps/record.py ${FVDEP_STEPS_ONLY:+--only "$FVDEP_STEPS_ONLY"}
}

# Each purpose-built check passes on a clean copy, fails on its planted input, passes restored.
# The full stage runs every probe: an inherited FVDEP_PROBE (a narrowing rehearsal's) is cleared;
# CI's probes jobs = PROBE_PARTS parts (gate.yml's probes matrix, held by `fanout`): under
# `--shard probes`, FVDEP_PROBE_PART=k/PROBE_PARTS runs part k alone (`part_ok` refuses any other
# value + the variable in every other run, before any stage).
PROBE_PARTS=3
probes() {
    marks && env -u FVDEP_PROBE -u FVDEP_PROBE_LIST -u FVDEP_PROBE_SELFTEST bash tools/gate-probe.sh &&
        python3 tools/test-vflab-identity.py
}

# probe-harness (contract U1 P1): the probe harness's own checks over its real functions — a probe
# copy runs no git auto maintenance + a failed copy or restore rsync fails its probe (tools/gate-probe.sh
# `selftest`; no Lean, no lean-fmt build).
probe_harness() { FVDEP_PROBE_SELFTEST=1 bash tools/gate-probe.sh; }

# The CI jobs a green run holds, one per line (tools/ci-gate.sh): `gate (<line>)` each — every
# shard, the probes shard as its PROBE_PARTS parts.
ci_jobs() {
    local s k
    while read -r s; do
        if [[ $s == probes ]]; then
            for ((k = 1; k <= PROBE_PARTS; k++)); do printf 'probes %d/%d\n' "$k" "$PROBE_PARTS"; done
        else
            printf '%s\n' "$s"
        fi
    done < <(shard_names)
}

# Library modules import Init, Std + the library; tool modules add Lean, Lake + the tool's libs.
imports() { bash tools/check-imports.sh imports; }

# No module under Fvdep imports the preview or proof trees.
preview() { bash tools/check-imports.sh preview; }

spec() { sh .agent/spec-lint .agent/spec.md; }

# Every shell script: `*.sh` + each other file whose shebang names sh or bash.
shell() {
    local files=() shellcheck
    shellcheck="$(pinned shellcheck)" || return 1
    mapfile -t files < <(
        git ls-files -co --exclude-standard -- '*.sh'
        git ls-files -co --exclude-standard -z -- ':!*.sh' | xargs -0 -r awk 'FNR == 1 {
            if (/^#!(\/usr)?\/bin\/(env +)?(ba)?sh([ \t]|$)/) print FILENAME
            nextfile }'
    )
    if [[ ${#files[@]} -eq 0 ]]; then
        printf 'shell: no shell script found\n' >&2
        return 1
    fi
    "$shellcheck" -- "${files[@]}"
}

# Stdlib-only gate helpers + test drivers; explicit configs prevent Pyrefly's silent basic fallback.
python() {
    local rc=0 ruff pyrefly
    ruff="$(pinned ruff)" || return 1
    pyrefly="$(pinned pyrefly)" || return 1
    "$ruff" check --config ruff.toml --output-format concise . || rc=1
    "$pyrefly" check --config pyrefly.toml --output-format=min-text --min-severity=warn \
        --threads 1 --skip-interpreter-query || rc=1
    return $rc
}

# Every edit of each credit script's mutants (tests/**/mutants.py: no stage runs them) still applies.
mutants() { python3 -I tools/check-mutants.py; }

# History + every tracked or untracked-unignored file; live validation stays off (no network). The
# files = one directory scan of a staged copy: betterleaks pays ≈ 20 ms per path argument (2,168
# paths: 47.7 s; the copy: 255 ms, the same 6,955,185 bytes).
secrets() {
    local rc=0 leaks files
    leaks="$(pinned betterleaks)" || return 1
    "$leaks" git --no-banner --no-color --redact --verbose . || rc=1
    files="$(mktemp -d)" || return 1
    { git ls-files -co --exclude-standard -z | tar --null -T - -cf - | tar -C "$files" -xf -; } &&
        (cd -- "$files" && "$leaks" dir --no-banner --no-color --redact --verbose .) || rc=1
    rm -rf -- "$files"
    return $rc
}

# No personal label of the maintainer in the tree or in a reachable commit's message: the labels =
# this host's denylist outside the tree; a host without one (a CI runner) prints `privacy: SKIP: …`.
privacy() { python3 -I tools/check-privacy.py; }

# Known vulnerabilities in the declared lockfile set (tools/lockfiles.txt).
vulns() {
    local scanner
    scanner="$(pinned osv-scanner)" || return 1
    python3 -I tools/check-vulns.py "$scanner"
}

workflows() {
    local rc=0 zizmor actionlint
    zizmor="$(pinned zizmor)" || return 1
    actionlint="$(pinned actionlint)" || return 1
    "$zizmor" --offline --no-progress .github/ || rc=1
    "$actionlint" || rc=1
    return $rc
}

# CI runs the gate as one job per gate.yml matrix shard: the matrix = the gate's shards, every
# stage has a shard, and job `gate` runs exactly one unconditional, unmasked
# `bash tools/gate.sh --shard "$SHARD"` step with SHARD bound to the matrix value and fail-fast
# off. Matched by YAML position (job keys at 2 spaces, job properties at 4, steps at 6, step keys
# at 8): the same text in a comment or a block scalar runs no gate and does not count.
fanout() {
    local rc=0 wf=.github/workflows/gate.yml matrix shards facts
    awk 'NF == 1 { print "fanout: stage " $1 " has no CI shard"; bad = 1 } END { exit bad }' \
        <<<"$STAGES" >&2 || rc=1
    matrix="$(sed -n 's/^ *shard: \[\(.*\)\]$/\1/p' "$wf" | tr -d ' ' | tr ',' '\n' | sort)"
    shards="$(shard_names | grep -v -x -F probes | sort)"
    if [[ -z "$matrix" || "$matrix" != "$shards" ]]; then
        printf 'fanout: %s matrix shards [%s] != tools/gate.sh shards [%s]\n' "$wf" \
            "$(paste -sd, - <<<"$matrix")" "$(paste -sd, - <<<"$shards")" >&2
        rc=1
    fi
    # shellcheck disable=SC2016
    facts="$(awk '
        function flush() { if (run) { runs++; if (cond) masked++ } run = 0; cond = 0 }
        /^[^ #]/ { flush(); top = $0 }
        top == "jobs:" && /^  [^ #]/ { flush(); job = $1 }
        job == "gate:" {
            if ($0 ~ /^    (if|continue-on-error):/) jobmask = 1
            if ($0 ~ /^      fail-fast: false$/) failfast = 1
            if ($0 ~ /^        (include|exclude):/) widened = 1
            if ($0 ~ /^      SHARD: \$\{\{ matrix\.shard \}\}$/) bound = 1
            if ($0 ~ /^      - /) flush()
            if ($0 ~ /^        run: bash tools\/gate\.sh --shard "\$SHARD"$/) run = 1
            if ($0 ~ /^(      - |        )(if|continue-on-error):/) cond = 1
        }
        END { flush(); print runs + 0, masked + 0, jobmask + 0, failfast + 0, bound + 0, widened + 0 }' "$wf")"
    if [[ "$facts" != "1 0 0 1 1 0" ]]; then
        printf 'fanout: %s job gate needs one unconditional, unmasked gate step, SHARD bound to the matrix, fail-fast false + no include/exclude (runs masked job-mask fail-fast bound widened = %s)\n' \
            "$wf" "$facts" >&2
        rc=1
    fi
    # Job `probes` (shard `probes`): after the matrix, on the run shards' green marks (`marks`), one
    # job per part: matrix `part` = 1..PROBE_PARTS (no include/exclude), FVDEP_PROBE_PART bound to
    # it at job level, its name the part's (tools/ci-gate.sh: `ci_jobs`), fail-fast off.
    # shellcheck disable=SC2016
    facts="$(awk -v n="$PROBE_PARTS" -v parts="$(seq -s ', ' 1 "$PROBE_PARTS")" '
        function flush() { if (run) { runs++; if (cond) masked++ } run = 0; cond = 0 }
        /^[^ #]/ { flush(); top = $0 }
        top == "jobs:" && /^  [^ #]/ { flush(); job = $1 }
        job == "probes:" {
            if ($0 ~ /^    (if|continue-on-error):/) jobmask = 1
            if ($0 ~ /^    needs: gate$/) needs = 1
            if ($0 ~ /^      - /) flush()
            if ($0 ~ /^        uses: actions\/download-artifact@/) dl = 1
            if ($0 ~ /^          path: \.gate$/) into = 1
            if ($0 ~ /^        run: bash tools\/gate\.sh --shard probes$/) run = 1
            if ($0 ~ /^(      - |        )(if|continue-on-error):/) cond = 1
            if ($0 == "    name: gate (probes ${{ matrix.part }}/" n ")") named = 1
            if ($0 == "      fail-fast: false") failfast = 1
            if ($0 ~ /^        part: /) { partlines++; if ($0 == "        part: [" parts "]") partsok = 1 }
            if ($0 ~ /^        (include|exclude):/) widened = 1
            if ($0 == "      FVDEP_PROBE_PART: ${{ matrix.part }}/" n) bound = 1
        }
        END {
            flush()
            print runs + 0, masked + 0, jobmask + 0, needs + 0, dl * into, named + 0, failfast + 0,
                (partlines == 1 && partsok && !widened) + 0, bound + 0
        }' "$wf")"
    if [[ "$facts" != "1 0 0 1 1 1 1 1 1" ]]; then
        printf 'fanout: %s job probes needs gate, the green marks downloaded into .gate, one unconditional, unmasked probes step + its %d parts: name, fail-fast false, matrix part = 1..%d, FVDEP_PROBE_PART bound (runs masked job-mask needs marks name fail-fast parts bound = %s)\n' \
            "$wf" "$PROBE_PARTS" "$PROBE_PARTS" "$facts" >&2
        rc=1
    fi
    # The parts hold every probe exactly once (gate-probe.sh's list mode: no probe runs).
    local all parted k
    all="$(env -u FVDEP_PROBE FVDEP_PROBE_LIST=1 bash tools/gate-probe.sh | cut -d' ' -f2- | sort)"
    parted="$(for ((k = 1; k <= PROBE_PARTS; k++)); do
        env -u FVDEP_PROBE FVDEP_PROBE_LIST=1 FVDEP_PROBE_PART="$k/$PROBE_PARTS" \
            bash tools/gate-probe.sh | cut -d' ' -f2-
    done | sort)"
    if [[ -z "$all" || "$all" != "$parted" ]]; then
        printf 'fanout: the %d probe parts do not hold every probe exactly once (in no part or in two: %s)\n' \
            "$PROBE_PARTS" "$(comm -3 <(printf '%s\n' "$all") <(printf '%s\n' "$parted") | tr -d '\t' | paste -sd' ' -)" >&2
        rc=1
    fi
    return $rc
}

# Vendored upstream trees (vendor/*/lock.json) hold exactly their locked bytes; relock with
# tools/vendor-hacl.sh.
vendor() { bash tools/check-vendor.sh; }

# The locked upstream commit's allowlisted blobs = the lock + the tree (network: a fresh fetch by
# commit id; a Renovate bump of `commit` alone stays red here until relocked). git exits 128 on a
# network failure (GitHub refuses an anonymous fetch now and then: HTTP 403, 5xx) → five tries over
# 75 s; a difference (1) is final at once.
vendor_upstream() {
    local rc wait
    for wait in 5 10 20 40 0; do
        bash tools/vendor-hacl.sh --check
        rc=$?
        [[ $rc -eq 128 && $wait -gt 0 ]] || return "$rc"
        sleep "$wait"
    done
}

# Every pin (lean-toolchain, tools/tools.lock, workflow actions, Lake packages, vendored
# upstreams) has a row in docs/dependencies.md naming its update path + scanner.
deps() { python3 -I tools/check-deps.py; }

# Renovate's custom managers extract every pin they own (lean-toolchain, tools/tools.lock, every
# Lake manifest, every vendor lock), and the lock file keeps one coherent version per tool.
renovate() { python3 -I tools/check-renovate.py; }

# One version in Fvdep/Version.lean + both versioned lakefiles; the target lists above = every lean_lib +
# lean_exe the three lakefiles declare; every rule file's frontmatter keeps the quoted `paths:` list.
meta() {
    local rc=0 lean root_v tool_v f glob declared listed lake_opts core_opts
    lean="$(sed -n 's/^def version : String := "\(.*\)"$/\1/p' Fvdep/Version.lean)"
    root_v="$(sed -n 's/^  version := v!"\(.*\)"$/\1/p' lakefile.lean)"
    tool_v="$(sed -n 's/^  version := v!"\(.*\)"$/\1/p' tool/lakefile.lean)"
    if [[ -z "$lean" || "$lean" == *$'\n'* || "$lean" != "$root_v" || "$lean" != "$tool_v" ]]; then
        printf 'meta: Fvdep/Version.lean version "%s" != lakefile.lean "%s" / tool/lakefile.lean "%s"\n' \
            "$lean" "$root_v" "$tool_v" >&2
        rc=1
    fi
    declared="$(sed -n 's/^\(@\[default_target\] \)\{0,1\}lean_\(lib\|exe\) \([^ ]*\).*/\3/p' \
        lakefile.lean tool/lakefile.lean steps/lakefile.lean | sort)"
    listed="$(printf '%s\n' "${ROOT_TARGETS[@]}" "${TOOL_TARGETS[@]}" "${STEPS_TARGETS[@]}" | sort)"
    if [[ "$declared" != "$listed" ]]; then
        printf 'meta: lakefile targets [%s] != tools/gate.sh target lists [%s]\n' \
            "$(paste -sd' ' - <<<"$declared")" "$(paste -sd' ' - <<<"$listed")" >&2
        rc=1
    fi
    # The library's sources compile under one option list: the root lakefile's copy = the shipped
    # one (`library/1` + `fvdep index`'s lakefile read `libraryOptions`).
    lake_opts="$(grep -o '⟨`[A-Za-z.]*, [a-z0-9]*⟩' lakefile.lean | sed 's/^⟨`\(.*\), \(.*\)⟩$/\1=\2/')"
    core_opts="$(sed -n '/^def libraryOptions/,/^$/p' tool/FvdepCore/Build.lean |
        grep -o '("[^"]*", "[^"]*")' | sed 's/^("\(.*\)", "\(.*\)")$/\1=\2/')"
    if [[ -z "$lake_opts" || "$lake_opts" != "$core_opts" ]]; then
        printf 'meta: lakefile.lean leanOptions [%s] != FvdepCore.Build.libraryOptions [%s]\n' \
            "$(paste -sd' ' - <<<"$lake_opts")" "$(paste -sd' ' - <<<"$core_opts")" >&2
        rc=1
    fi
    for f in .claude/rules/*.md; do
        [[ -e "$f" ]] || continue
        awk -v f="$f" '
            NR == 1 { if ($0 != "---") exit 0; fm = 1; next }
            fm && $0 == "---" { closed = 1; exit }
            fm && /^paths:/ { paths = 1; next }
            fm && /^[^ ]/ { paths = 0 }
            fm && paths && !/^  - "[^"]+"$/ { printf "meta: %s:%d: paths entry is not a quoted glob\n", f, NR; bad = 1 }
            END { if (fm && !closed) { printf "meta: %s: frontmatter not closed\n", f; bad = 1 } exit bad }
        ' "$f" >&2 || rc=1
        # A glob matching no file loads its rule nowhere (a renamed path leaves it behind).
        while read -r glob; do
            [[ -n "$(git ls-files -co --exclude-standard -- ":(glob)$glob" | head -1)" ]] && continue
            printf 'meta: %s: paths entry "%s" matches no file\n' "$f" "$glob" >&2
            rc=1
        done < <(sed -n '1{/^---$/!q}; 2,/^---$/s/^  - "\([^"]*\)"$/\1/p' "$f")
    done
    return $rc
}

# Node, pinned (tools/trees.lock `node`); FVDEP_NODE = one already installed (a probe copy takes the tree's).
with_node() {
    [[ -n "${FVDEP_NODE:-}" ]] || bash tools/fetch-tools.sh node >&2 || return 1
    "${FVDEP_NODE:-$root/.tools/node/bin/node}" "$@"
}

# What the page of the steps says (contracts U16 G1 + U17 G1; no Lean, seconds): the committed record of one complete
# run (steps/records/measured.json) against its own roster, the table of the measuring program = the programs of the
# series files, the statistics over small records worked out by hand; then steps/page/data.js = what steps/page.py makes
# of this tree's files: every sentence + need in its place, every step with a proven row for these files. A number whose
# program, harness or Lean version changed since the run is hidden on the page: listed here (`hidden: …`), never red.
# Last the page's scripts in Node: the lines of every program, every link, the rules the files keep (S1–S3).
page() {
    python3 -I steps/speed.py --check && python3 -I tests/page/measured.py && python3 -I steps/page.py --check &&
        python3 -I tests/page/data.py && python3 -I tests/page/judged.py && with_node tests/page/model.mjs
}

# The page in a browser (contract U17 G2): headless Chrome, driven by the pinned Node, over the page served with the
# policy it must work under + opened as a file: keys, links, the motion, 320 pixels, paper. FVDEP_PAGE_CASE = a part of
# a case's name. A host without Chrome (vflab) → SKIP by name; a CI runner has one: its absence there = red.
page_browser() { with_node tests/page/browser.mjs ${FVDEP_PAGE_CASE:+"$FVDEP_PAGE_CASE"}; }

# The run leaves the graded file set as it found it (a stage writing outside ignored paths fails).
tree_clean() {
    local now
    if [[ "$ledger_tree" == unknown ]]; then
        printf 'tree-clean: no graded tree (outside git)\n' >&2
        return 1
    fi
    now="$(gated_tree)"
    if [[ "$now" != "$ledger_tree" ]]; then
        printf 'tree-clean: the run changed the graded file set:\n' >&2
        git diff-tree -r --name-status "$ledger_tree" "$now" >&2
        return 1
    fi
}

# Concurrent stages: FVDEP_GATE_JOBS, else the CPU count (`pool`: the CPUs that the run gets, where they are fewer).
gate_jobs() { printf '%s' "${FVDEP_GATE_JOBS:-$(nproc)}"; }

# Memory budget (GiB) of concurrent stages: FVDEP_GATE_MEMORY, else 4/5 of the run's cap (its
# cgroup's memory.max, else MemTotal: vflab's unit cap 24G → 19, a 16 GB CI runner → 12).
gate_budget() {
    local cap max
    if [[ -n "${FVDEP_GATE_MEMORY:-}" ]]; then
        printf '%s' "$FVDEP_GATE_MEMORY"
        return
    fi
    cap="$(awk '$1 == "MemTotal:" { print $2 * 1024 }' /proc/meminfo)"
    max="$(cat "/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup 2>/dev/null)/memory.max" 2>/dev/null)"
    [[ "$max" =~ ^[0-9]+$ && $max -lt $cap ]] && cap=$max
    cap=$((cap * 4 / 5 / 1024 ** 3))
    printf '%d' $((cap > 0 ? cap : 1))
}

# Both run-phase knobs = positive integers (G1: else rc 2 before any stage; `pool` does arithmetic
# on them).
knobs_ok() {
    [[ "$(gate_jobs)" =~ ^[1-9][0-9]*$ && "$(gate_budget)" =~ ^[1-9][0-9]*$ ]] && return 0
    printf 'gate: FVDEP_GATE_JOBS + FVDEP_GATE_MEMORY (GiB) must be positive integers\n' >&2
    return 1
}

# One fvdep gate at a time on vflab (contract U1 G7): two in one slice turn a fixed deadline inside a
# stage into a red. A gate waits for the lock, says so + holds it until its process tree ends (each
# child inherits the descriptor). The lock lies beside the workspaces of tools/vflab-run (its wait counts
# in FVDEP_VFLAB_TIMEOUT); a host without that directory (a CI runner, a clone) takes none. A gate inside a
# gate (a probe's) runs under its caller's lock: FVDEP_GATE_HELD.
host_lock() {
    local dir="$HOME/gate/ws" fd
    [[ -z ${FVDEP_GATE_HELD:-} && -d $dir ]] || return 0
    if ! { exec {fd}>>"$dir/fvdep-gate.host-lock"; } 2>/dev/null; then
        printf 'gate: cannot open the host lock in %s\n' "$dir" >&2
        return 1
    fi
    if ! flock -n "$fd"; then
        printf 'gate: another fvdep gate runs on this host; waiting for it\n'
        flock "$fd" || return 1
    fi
    export FVDEP_GATE_HELD=1
}

# FVDEP_PROBE_PART (SHARD): unset, or k/PROBE_PARTS (1 ≤ k ≤ PROBE_PARTS) under `--shard probes`;
# else rc 2 before any stage — a stray part would let a `probes` stage pass on a fraction of them.
part_ok() {
    [[ -z ${FVDEP_PROBE_PART+set} ]] && return 0
    if [[ $1 == probes && $FVDEP_PROBE_PART =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] &&
        ((BASH_REMATCH[2] == PROBE_PARTS && BASH_REMATCH[1] <= PROBE_PARTS)); then
        return 0
    fi
    printf 'gate: FVDEP_PROBE_PART=%s: want k/%d (1 ≤ k ≤ %d) under --shard probes alone\n' \
        "$FVDEP_PROBE_PART" "$PROBE_PARTS" "$PROBE_PARTS" >&2
    return 1
}

# STAGE… at once (G1; tools/first-fit.sh): at most `gate_jobs` running, without FVDEP_GATE_JOBS no more than
# the run gets CPUs (a kernel's time limit is wall-clock: eight stages on two CPUs' worth of a shared host read
# as proofs refused), their weights (GATE_WEIGHTS) within `gate_budget`, started GATE_FIRST first, then in the
# given order; each stage's ledger row is final as it ends, its block + rc line print in the given order once it
# + every earlier one has ended. Each stage writes into .gate/out/<stage>, which outlives the run: a killed one
# prints no block of a stage whose turn had not come, a red one's included. No directory → no stage can write =
# every one red.
pool() {
    local names=("$@") order=() name w shown=0 out="${ledger%/*}/out" fit_cpus=""
    local -A fit_weight=() began=() result=()
    for w in $GATE_WEIGHTS; do fit_weight[${w%=*}]="${w#*=}"; done
    for name in $GATE_FIRST; do [[ " $* " == *" $name "* ]] && order+=("$name"); done
    for name in "$@"; do [[ " $GATE_FIRST " == *" $name "* ]] || order+=("$name"); done
    mkdir -p -- "$out"
    [[ -n ${FVDEP_GATE_JOBS:-} ]] || fit_cpus=1
    first_fit "$(gate_jobs)" "$(gate_budget)" pool_start pool_end "${order[@]}"
}
# pool's two callbacks (its locals: names, shown, out, began, result).
pool_start() { # NAME
    began[$1]="$(stamp)"
    ledger_start "$1"
    "${1//-/_}" >"$out/$1" 2>&1 &
}
pool_end() { # NAME RC
    local name took
    took="$(elapsed "${began[$1]}")"
    result[$1]="$2 $took"
    ledger_end "$1" "$2" "$took"
    while [[ $shown -lt ${#names[@]} && -n "${result[${names[shown]}]:-}" ]]; do
        name="${names[shown]}"
        printf '\n=== %s ===\n' "$name"
        cat -- "$out/$name"
        # shellcheck disable=SC2086  # "RC SECONDS" splits into report's two arguments
        report "$name" ${result[$name]}
        shown=$((shown + 1))
    done
}

# The selected stages in their phases (G1): the build phase (`tools`, `lean-build`) in order; then
# the rest at once (`pool`) — after a red build phase one at a time (a stage's own build of a
# shared package would race another's writes); `probes` after them (its copies reuse their fresh
# green marks), `tree-clean` last.
run_stages() {
    local name build=() rest=() last=()
    for name in "$@"; do
        case "$name" in
        tools | lean-build) build+=("$name") ;;
        probes | tree-clean) last+=("$name") ;;
        *) rest+=("$name") ;;
        esac
    done
    for name in "${build[@]}"; do stage "$name" "${name//-/_}"; done
    if [[ " ${failed[*]} " != *" tools "* && " ${failed[*]} " != *" lean-build "* ]]; then
        pool "${rest[@]}"
    else
        for name in "${rest[@]}"; do stage "$name" "${name//-/_}"; done
    fi
    for name in "${last[@]}"; do stage "$name" "${name//-/_}"; done
}

main() {
    local start shard="" rows row name shards selected=()
    registry_ok || exit 2
    if [[ $# -gt 0 ]]; then
        if [[ $# -ne 2 || "$1" != --shard ]] || ! shard_names | grep -x -F -- "$2" >/dev/null; then
            printf 'usage: tools/gate.sh [--shard %s]\n' "$(shard_names | paste -sd'|' -)" >&2
            exit 2
        fi
        shard="$2"
    fi
    knobs_ok || exit 2
    part_ok "$shard" || exit 2
    host_lock || exit 2
    start="$(stamp)"
    if [[ -n "$shard" ]]; then ledger_begin "shard:$shard"; else ledger_begin gate; fi
    mapfile -t rows <<<"$STAGES"
    for row in "${rows[@]}"; do
        read -r name shards <<<"$row"
        if [[ -n "$name" && ( -z "$shard" || " $shards " == *" $shard "* ) ]]; then
            selected+=("$name")
        fi
    done
    run_stages "${selected[@]}"
    printf '\n=== gate%s ===\n' "${shard:+ (shard $shard)}"
    [[ $ledger_ok -eq 1 ]] || failed+=(ledger)
    if [[ ${#failed[@]} -ne 0 ]]; then
        printf 'FAILED: %s\n' "${failed[*]}"
        printf 'gate rc=1 %ss\n' "$(elapsed "$start")"
        exit 1
    fi
    printf 'gate rc=0 %ss\n' "$(elapsed "$start")"
}

# Sourcing exposes the stage functions without running the gate (tools/fast-gate.sh, probes).
if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
    main "$@"
fi
