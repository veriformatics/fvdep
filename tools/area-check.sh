#!/usr/bin/env bash
# One area's checks after an edit (iteration: the gate stays the claim): every proof module of the
# area, the programs its cases run, its `lake test` cases, its fuzz corpora. Lake rebuilds what the
# edit changed alone.
# usage: tools/vflab-run bash tools/area-check.sh growth|scan
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

case "${1-}" in
growth) dirs=(Grow) programs=('«fvdep-grow»' '«fvdep-dev»') cases='grow ' corpora='growth-' ;;
scan) dirs=(Scan Workflow/Scan) programs=('«fvdep-cli»' '«fvdep-dev»') cases='scan' corpora='scan-' ;;
*)
    printf 'usage: tools/area-check.sh growth|scan\n' >&2
    exit 2
    ;;
esac
mapfile -t modules < <(cd tool && /usr/bin/find "${dirs[@]/#/FvdepAudit/}" -name '*.lean' | sort |
    sed 's/\.lean$//; s#/#.#g')
mapfile -t targets < <(sed -n '/^TARGETS=(/,/)$/p' tools/fuzz.sh | tr -d '()' | tr ' ' '\n' |
    grep -E "^(TARGETS=)?$corpora" | sed 's/^TARGETS=//')
((${#modules[@]} && ${#targets[@]}))
(cd tool && lake build -q "${modules[@]}" '«fvdep-tests»' "${programs[@]}" FvdepFuzz &&
    FVDEP_TEST_ONLY="$cases" lake test)
bash tools/fuzz.sh replay "${targets[@]}"
