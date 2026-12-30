#!/usr/bin/env bash
# The built binary end to end: output streams + exit codes (docs/interface.md §1; contract U1 K2).
# Usage: tests/cli/smoke.sh <fvdep binary>. Prints PASS|FAIL per case; rc = failures.
set -uo pipefail

bin="${1:?usage: tests/cli/smoke.sh <fvdep binary>}"
[[ "$bin" == /* ]] || bin="$PWD/$bin" # case_ may run it from another directory ($here)
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
version="$(sed -n 's/^def version : String := "\(.*\)"$/\1/p' "$root/Fvdep/Version.lean")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fails=0
usage_line='Usage: fvdep <command> [<arguments>]'

# case NAME WANT_RC WANT_STREAM(stdout|stderr) WANT_FIRST_LINE ARGS…
# The binary runs in $here (default: the current directory).
case_() {
    local name="$1" want_rc="$2" stream="$3" first="$4" rc out err
    shift 4
    (cd -- "${here:-.}" && exec "$bin" "$@") >"$tmp/out" 2>"$tmp/err"
    rc=$?
    out="$tmp/out" err="$tmp/err"
    [[ "$stream" == stderr ]] && { out="$tmp/err" err="$tmp/out"; }
    if [[ $rc -eq $want_rc && "$(head -n 1 "$out")" == "$first" && ! -s "$err" ]]; then
        printf 'PASS %s\n' "$name"
    else
        printf 'FAIL %s (rc %d, want %d; %s first line "%s", want "%s"; other stream %s bytes)\n' \
            "$name" "$rc" "$want_rc" "$stream" "$(head -n 1 "$out")" "$first" "$(wc -c <"$err")"
        fails=$((fails + 1))
    fi
}

if [[ -z "$version" ]]; then
    printf 'FAIL no version in Fvdep/Version.lean\n'
    exit 1
fi
case_ "--version" 0 stdout "fvdep $version" --version
# Whole-output check: --version prints exactly one line.
"$bin" --version >"$tmp/out" 2>/dev/null
if cmp -s "$tmp/out" <(printf 'fvdep %s\n' "$version"); then
    printf 'PASS --version output is exactly "fvdep %s" + LF\n' "$version"
else
    printf 'FAIL --version output is not exactly "fvdep %s" + LF\n' "$version"
    fails=$((fails + 1))
fi
case_ "help" 0 stdout "$usage_line" help
case_ "--help" 0 stdout "$usage_line" --help
case_ "help help" 0 stdout "$usage_line" help help
case_ "help --help" 0 stdout "$usage_line" help --help
"$bin" help >"$tmp/out" 2>/dev/null
if grep -q -- '--version' "$tmp/out" && grep -q -- '  help ' "$tmp/out"; then
    printf 'PASS help names --version + help\n'
else
    printf 'FAIL help does not name --version + help\n'
    fails=$((fails + 1))
fi
case_ "no argument" 2 stderr "$usage_line"
case_ "unknown command" 2 stderr "$usage_line" frobnicate
case_ "unknown option" 2 stderr "$usage_line" --frobnicate
case_ "extra argument" 2 stderr "$usage_line" --version extra

# `fvdep index` (contract U4 C9): its help, a usage refusal before any library check, the presence
# refusal outside a library working copy with nothing written.
index_line='Usage: fvdep index [--check]'
case_ "index --help" 0 stdout "$index_line" index --help
case_ "help index" 0 stdout "$index_line" help index
case_ "index unknown option" 2 stderr "$usage_line" index --frobnicate
mkdir "$tmp/empty"
no_library='No fvdep library found here. Run "fvdep index" in a library working copy.'
here="$tmp/empty" case_ "index outside a library" 2 stderr "$no_library" index
here="$tmp/empty" case_ "index --check outside a library" 2 stderr "$no_library" index --check
if [[ -z "$(find "$tmp/empty" -mindepth 1 -print -quit)" ]]; then
    printf 'PASS index outside a library writes nothing\n'
else
    printf 'FAIL index outside a library wrote %s\n' \
        "$(find "$tmp/empty" -mindepth 1 -printf '%P ')"
    fails=$((fails + 1))
fi

# `fvdep admit` (contract U7 Part B B1): its help + the usage refusals of a line outside the grammar
# (before any effect: no directory read, nothing written).
admit_line='Usage: fvdep admit <dir> [--base <rev>] [--json]'
case_ "admit --help" 0 stdout "$admit_line" admit --help
case_ "help admit" 0 stdout "$admit_line" help admit
case_ "admit without a directory" 2 stderr "$admit_line" admit
case_ "admit unknown option" 2 stderr "$admit_line" admit --frobnicate
case_ "admit --base without a revision" 2 stderr "$admit_line" admit . --base
case_ "admit two directories" 2 stderr "$admit_line" admit a b

# `fvdep trust` (contract U7 Part B B·T): the compiled-in profile + the trusted residue (no project,
# no library), its help + a line outside the grammar.
trust_line='Usage: fvdep trust [--json]'
case_ "trust" 0 stdout "Verification profile fvdep/verification/6" trust
case_ "trust --help" 0 stdout "$trust_line" trust --help
case_ "help trust" 0 stdout "$trust_line" help trust
case_ "trust with an argument" 2 stderr "$trust_line" trust extra
# `fvdep check` (contract U8 C1 + A3 + J1): its help, the usage refusals of a line outside the
# grammar, the §1 line outside a project; with `--json` that line, then the envelope (the last write)
check_line='Usage: fvdep check [<id>...] [--json] [--project <dir>]'
case_ "check --help" 0 stdout "$check_line" check --help
case_ "help check" 0 stdout "$check_line" help check
case_ "--project <dir> check --help" 0 stdout "$check_line" --project x check --help
case_ "check unknown option" 2 stderr "$check_line" check --frobnicate
case_ "check malformed id" 2 stderr "$check_line" check Not-An-Id
case_ "check --project without a directory" 2 stderr "$check_line" check --project
case_ "check two --project options" 2 stderr "$check_line" --project a check --project b
case_ "check --json --json" 2 stderr "$check_line" check --json --json
no_project='No fvdep.toml found. Run "fvdep init" in your project directory.'
here="$tmp/empty" case_ "check outside a project" 2 stderr "$no_project" check
envelope='{"command":"check","error":{"code":"no_project","detail":"No fvdep.toml found. Run'
envelope+=' \"fvdep init\" in your project directory."},"exit":2,"result":{"library":null,'
envelope+='"modules":[],"wrote":[]},"schema":1,"status":{"commit":null,"fetch_error":null,'
envelope+='"fetched":null},"trusted":[]}'
(cd -- "$tmp/empty" && exec "$bin" check --json) >"$tmp/out" 2>"$tmp/err"
rc=$?
if [[ $rc -eq 2 ]] && cmp -s "$tmp/out" <(printf '%s\n' "$envelope") &&
    cmp -s "$tmp/err" <(printf '%s\n' "$no_project"); then
    printf 'PASS check --json outside a project\n'
else
    printf 'FAIL check --json outside a project (rc %d, want 2; stdout %s bytes, stderr %s bytes)\n' \
        "$rc" "$(wc -c <"$tmp/out")" "$(wc -c <"$tmp/err")"
    fails=$((fails + 1))
fi
# The manifest cap at its deepest nesting (contract U3 T1: 65,536 bytes = `adapter = ` + 65,526
# unclosed `[`): Lake's parser recurses per level ⇒ a schema refusal (exit 2) on fvdep's main-thread
# stack (1 GiB by default; `LEAN_STACK_SIZE_KB=8192` aborts here, exit 134), not the size cap's
# refusal (the file = exactly the cap: admitted)
mkdir -p "$tmp/deep"
{
    printf 'adapter = '
    head -c 65526 /dev/zero | tr '\0' '['
} >"$tmp/deep/fvdep.toml"
deep_line="infra schema: $tmp/deep/fvdep.toml: syntax at 1:65537: unexpected end of input; expected ']'"
case_ "check: the manifest cap's deepest nesting" 2 stderr "$deep_line" check --project "$tmp/deep"
# `fvdep lock` (contract U8 K1 + A3): its help, the usage refusals of a line outside the grammar,
# the §1 line outside a project (before any writer lock: there is no project directory to guard)
lock_line='Usage: fvdep lock [--json] [--project <dir>]'
case_ "lock --help" 0 stdout "$lock_line" lock --help
case_ "help lock" 0 stdout "$lock_line" help lock
case_ "--project <dir> lock --help" 0 stdout "$lock_line" --project x lock --help
case_ "lock unknown option" 2 stderr "$lock_line" lock --frobnicate
case_ "lock with an argument" 2 stderr "$lock_line" lock base64.encode
case_ "lock two --project options" 2 stderr "$lock_line" --project a lock --project b
here="$tmp/empty" case_ "lock outside a project" 2 stderr "$no_project" lock

# `fvdep status` (contract U8 S1 + A3): its help, the usage refusals of a line outside the grammar,
# the §1 line outside a project
status_line='Usage: fvdep status [--json] [--project <dir>]'
case_ "status --help" 0 stdout "$status_line" status --help
case_ "help status" 0 stdout "$status_line" help status
case_ "--project <dir> status --help" 0 stdout "$status_line" --project x status --help
case_ "status unknown option" 2 stderr "$status_line" status --frobnicate
case_ "status with an argument" 2 stderr "$status_line" status base64.encode
case_ "status two --project options" 2 stderr "$status_line" --project a status --project b
here="$tmp/empty" case_ "status outside a project" 2 stderr "$no_project" status

# `fvdep upgrade` (contract U11 U1 + P1 + U8 A3): its help, the usage refusals of a line outside
# the grammar, the §1 line outside a project (before any writer lock: no project directory to guard)
upgrade_line='Usage: fvdep upgrade <id>... [--to <version>] [--json] [--project <dir>]'
case_ "upgrade --help" 0 stdout "$upgrade_line" upgrade --help
case_ "help upgrade" 0 stdout "$upgrade_line" help upgrade
case_ "--project <dir> upgrade --help" 0 stdout "$upgrade_line" --project x upgrade --help
case_ "upgrade without an id" 2 stderr "$upgrade_line" upgrade
case_ "upgrade unknown option" 2 stderr "$upgrade_line" upgrade base64.encode --frobnicate
case_ "upgrade two ids with --to" 2 stderr "$upgrade_line" upgrade base64.encode base64.decode --to 1.0.0
case_ "upgrade --to without a version" 2 stderr "$upgrade_line" upgrade base64.encode --to
case_ "upgrade --to not a version" 2 stderr "$upgrade_line" upgrade base64.encode --to 1.1
case_ "upgrade two --project options" 2 stderr "$upgrade_line" \
    --project a upgrade base64.encode --project b
here="$tmp/empty" case_ "upgrade outside a project" 2 stderr "$no_project" upgrade base64.encode

# `fvdep build-lib` (contract U9 B1 + U11 P1 + U8 A3): its help, the usage refusals of a line
# outside the grammar, the §1 line outside a project (before any output or cache effect)
build_lib_line='Usage: fvdep build-lib <id> [--out <dir>] [--project <dir>]'
case_ "build-lib --help" 0 stdout "$build_lib_line" build-lib --help
case_ "help build-lib" 0 stdout "$build_lib_line" help build-lib
case_ "--project <dir> build-lib --help" 0 stdout "$build_lib_line" --project x build-lib --help
case_ "build-lib without an id" 2 stderr "$build_lib_line" build-lib
case_ "build-lib unknown option" 2 stderr "$build_lib_line" build-lib base64.encode --frobnicate
case_ "build-lib two ids" 2 stderr "$build_lib_line" build-lib base64.encode base64.decode
case_ "build-lib --out without a directory" 2 stderr "$build_lib_line" build-lib base64.encode --out
case_ "build-lib --out starting with -" 2 stderr "$build_lib_line" \
    build-lib base64.encode --out -o
case_ "build-lib two --out options" 2 stderr "$build_lib_line" \
    build-lib base64.encode --out a --out b
case_ "build-lib two --project options" 2 stderr "$build_lib_line" \
    --project a build-lib base64.encode --project b
here="$tmp/empty" case_ "build-lib outside a project" 2 stderr "$no_project" build-lib base64.encode

# `fvdep build-wasm` (contract U21 B1): its help, a line outside its grammar, no project (tests/wasm: the rest).
build_wasm_line='Usage: fvdep build-wasm <id>... [--name <name>] [--out <dir>] [--project <dir>]'
case_ "build-wasm --help" 0 stdout "$build_wasm_line" build-wasm --help
case_ "help build-wasm" 0 stdout "$build_wasm_line" help build-wasm
case_ "build-wasm two ids without a name" 2 stderr "$build_wasm_line" \
    build-wasm base64.encode base64.decode
here="$tmp/empty" case_ "build-wasm outside a project" 2 stderr "$no_project" build-wasm base64.encode

# `fvdep init` (contract U8 I1 + A3): its help + the usage refusals of a line outside the grammar
# (a well-formed `init` fetches the library source's head: no such case here)
init_line='Usage: fvdep init [--development] [--project <dir>]'
case_ "init --help" 0 stdout "$init_line" init --help
case_ "help init" 0 stdout "$init_line" help init
case_ "--project <dir> init --help" 0 stdout "$init_line" --project x init --help
case_ "init unknown option" 2 stderr "$init_line" init --frobnicate
case_ "init with an argument" 2 stderr "$init_line" init base64.encode
case_ "init two --project options" 2 stderr "$init_line" --project a init --project b
case_ "init --development twice" 2 stderr "$init_line" init --development --development

# `fvdep list` (contract U8 R2 + A3): its help + the usage refusals of a line outside the grammar
# (a well-formed `list` fetches the library source's head outside a project: no such case here)
list_line='Usage: fvdep list [--previews] [--json] [--project <dir>]'
case_ "list --help" 0 stdout "$list_line" list --help
case_ "help list" 0 stdout "$list_line" help list
case_ "--project <dir> list --help" 0 stdout "$list_line" --project x list --help
case_ "list unknown option" 2 stderr "$list_line" list --frobnicate
case_ "list with an argument" 2 stderr "$list_line" list base64.encode
case_ "list two --project options" 2 stderr "$list_line" --project a list --project b
case_ "list --json twice" 2 stderr "$list_line" list --json --json
# `fvdep show` (contract U8 R3 + A3): its help + the usage refusals of a line outside the grammar
# (a well-formed `show` fetches the library source's head outside a project: no such case here)
show_line='Usage: fvdep show <id>[@<version>] [--json] [--project <dir>]'
case_ "show --help" 0 stdout "$show_line" show --help
case_ "help show" 0 stdout "$show_line" help show
case_ "--project <dir> show --help" 0 stdout "$show_line" --project x show --help
case_ "show unknown option" 2 stderr "$show_line" show --frobnicate
case_ "show without a target" 2 stderr "$show_line" show
case_ "show with two targets" 2 stderr "$show_line" show base64.encode base64.decode
case_ "show two --project options" 2 stderr "$show_line" --project a show x --project b
# `fvdep brief` (contract U8 R4 + A3): its help + the usage refusals of a line outside the grammar
brief_line='Usage: fvdep brief <id>[@<version>] [--project <dir>]'
case_ "brief --help" 0 stdout "$brief_line" brief --help
case_ "help brief" 0 stdout "$brief_line" help brief
case_ "--project <dir> brief --help" 0 stdout "$brief_line" --project x brief --help
case_ "brief unknown option" 2 stderr "$brief_line" brief --frobnicate
case_ "brief without a target" 2 stderr "$brief_line" brief
case_ "brief with two targets" 2 stderr "$brief_line" brief base64.encode base64.decode
case_ "brief two --project options" 2 stderr "$brief_line" --project a brief x --project b
# `fvdep diff` (contract U11 D1): its help, the usage refusals of a line outside the grammar + the
# operands' usage stops before any read (well-formed operands fetch the library source's head
# outside a project: no such case here)
diff_line='Usage: fvdep diff <id> <from> <to>'
case_ "diff --help" 0 stdout "$diff_line" diff --help
case_ "help diff" 0 stdout "$diff_line" help diff
case_ "diff with two operands" 2 stderr "$diff_line" diff base64.encode 1.0.0
case_ "diff with an option" 2 stderr "$diff_line" diff base64.encode 1.0.0 --json
case_ "diff --project after the operands" 2 stderr "$diff_line" \
    diff base64.encode 1.0.0 1.1.0 --project x
case_ "--project <dir> before diff" 2 stderr "$usage_line" --project x diff base64.encode 1.0.0 1.1.0
case_ "diff malformed id" 2 stderr "bad is no operation id" diff bad 1.0.0 1.1.0
case_ "diff malformed version" 2 stderr "1.1 is no version of the form x.y.z" \
    diff base64.encode 1.0.0 1.1
case_ "diff equal versions" 2 stderr "fvdep diff compares two different versions." \
    diff base64.encode 1.0.0 1.0.0
# `fvdep profile` (contract U10 C5 + A3): its help + the usage refusals of a line outside the grammar
profile_line='Usage: fvdep profile <profile>[@<version>] --check [--json] [--project <dir>]'
case_ "profile --help" 0 stdout "$profile_line" profile --help
case_ "help profile" 0 stdout "$profile_line" help profile
case_ "--project <dir> profile --help" 0 stdout "$profile_line" --project x profile --help
case_ "profile without --check" 2 stderr "$profile_line" profile npm:a@1
case_ "profile with -- and no adapter" 2 stderr "$profile_line" profile npm:a@1 --check --
case_ "profile --project before --" 2 stderr "$profile_line" profile npm:a@1 --check --project -- -- x
case_ "profile malformed target" 2 stderr "$profile_line" profile 'npm:p@1#A' --check
case_ "profile two --project options" 2 stderr "$profile_line" \
    --project a profile npm:a@1 --check --project b
# `fvdep scan` (contract U12 A1 + E1): its help, the usage refusals of a line outside the grammar +
# E1's directory stops before any read (a scannable directory fetches the library source's head
# outside a project: no such case here)
scan_line='Usage: fvdep scan [<dir>] [--json] [--project <dir>]'
case_ "scan --help" 0 stdout "$scan_line" scan --help
case_ "help scan" 0 stdout "$scan_line" help scan
case_ "--project <dir> scan --help" 0 stdout "$scan_line" --project x scan --help
case_ "scan unknown option" 2 stderr "$scan_line" scan --frobnicate
case_ "scan with two directories" 2 stderr "$scan_line" scan a b
case_ "scan with a -led operand" 2 stderr "$scan_line" scan -x
case_ "scan two --project options" 2 stderr "$scan_line" --project a scan --project b
case_ "scan --json twice" 2 stderr "$scan_line" scan --json --json
case_ "scan a missing directory" 2 stderr \
    "Could not read the directory $tmp/none: it does not exist." scan "$tmp/none"
: >"$tmp/file"
case_ "scan a file" 2 stderr \
    "Could not read the directory $tmp/file: it is not a directory." scan "$tmp/file"
# realpath(3)'s failure names no cause in Lean 4.35: the operand's own stat names it (E1)
case_ "scan below a file" 2 stderr \
    "Could not read the directory $tmp/file/sub: it is not a directory." scan "$tmp/file/sub"
mkdir -p "$tmp/locked/sub" && chmod 000 "$tmp/locked"
case_ "scan below an unsearchable directory" 2 stderr \
    "Could not read the directory $tmp/locked/sub: permission denied." scan "$tmp/locked/sub"
chmod 700 "$tmp/locked"

# A leading `--project <dir>` before a command that takes none = fvdep's usage refusal (interface §1)
case_ "--project <dir> before trust" 2 stderr "$usage_line" --project x trust
case_ "--project <dir> before admit --help" 2 stderr "$usage_line" --project x admit --help

# A failed write of the command's own output = I/O failure (docs/interface.md §2): exit 2, the
# reason on stderr while stderr accepts it, nothing written to stdout by the handler. /dev/full
# fails every write; `>&-` closes the stream. Each case truncates out + err first.
# msg_ok: stderr = exactly one line `Could not write the output: <reason>.` + LF.
msg_ok() {
    [[ $(wc -l <"$tmp/err") -eq 1 && "$(tail -c 1 "$tmp/err" | od -An -tx1 | tr -d ' ')" == 0a ]] &&
        grep -qx 'Could not write the output: .*[^ .]\.' "$tmp/err"
}
io_check() { # NAME RC STDERR(message: msg_ok | empty | any: stderr itself unwritable)
    local ok=0
    if [[ $2 -eq 2 && ! -s "$tmp/out" ]]; then
        case "$3" in
        message) msg_ok && ok=1 ;;
        empty) [[ -s "$tmp/err" ]] || ok=1 ;;
        *) ok=1 ;;
        esac
    fi
    if [[ $ok -eq 1 ]]; then
        printf 'PASS %s\n' "$1"
    else
        printf 'FAIL %s (rc %d, want 2; stderr "%s"; stdout %s bytes)\n' "$1" "$2" \
            "$(head -n 1 "$tmp/err")" "$(wc -c <"$tmp/out")"
        fails=$((fails + 1))
    fi
}
: >"$tmp/out" && : >"$tmp/err"
"$bin" --version >/dev/full 2>"$tmp/err"
io_check "stdout write fails (--version >/dev/full)" $? message
: >"$tmp/out" && : >"$tmp/err"
"$bin" frobnicate >"$tmp/out" 2>/dev/full
io_check "stderr write fails (usage error 2>/dev/full)" $? any
: >"$tmp/out" && : >"$tmp/err"
"$bin" --version >/dev/full 2>/dev/full
io_check "both streams fail" $? any
# A reader that stopped reading (`fvdep help | head -0`) = broken pipe: exit 2, quiet, as standard
# tools. A FIFO whose last reader closed fails the write every time (a real `| head` races it).
# `>&-` cannot stand in for a closed stream: the runtime reuses fd 1 (observed EINVAL, not EBADF).
mkfifo "$tmp/pipe"
# shellcheck disable=SC2094 # one FIFO opened read-write + write-only on purpose (no reader left)
exec 3<>"$tmp/pipe" 4>"$tmp/pipe"
exec 3<&-
: >"$tmp/out" && : >"$tmp/err"
"$bin" help >&4 2>"$tmp/err"
io_check "reader closed the pipe (help into a FIFO without reader)" $? empty
exec 4>&-
exit "$fails"
