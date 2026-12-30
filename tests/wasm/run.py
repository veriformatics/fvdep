"""U21 N2. Public CLI only; --self checks the file and grammar cases against independent controls."""

import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1]))
from tests.wasm import artifacts  # noqa: F401, E402 — register the artifact cases under -I.
from tests.wasm.fixtures import Lab, ROOT, audit  # noqa: E402 — import siblings from this tree only.
from tests.wasm.suite import CASES  # noqa: E402 — same.

# These cases have exactly the same failure line in U9 and U21. Run on build-lib alone before U21 exists.
U9 = {'B3.cache', 'D2.scope', 'E.manifest', 'B4.lock', 'B4.changed', 'B4.missing', 'D2.none', 'D2.disagree', 'D2.profile',
      'D2.stale', 'D2.proof', 'D2.retracted', 'R2.digest', 'E.fetch', 'E.toolchain', 'E.sandbox', 'E.missing'}


def roster() -> dict[str, str]:
    with (HERE / 'MANIFEST.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    assert len(rows) == len(CASES) and {row['id'] for row in rows} == CASES.keys(), 'manifest vs registered cases'
    assert all(r['unit'] == 'U25' and r['status'] in ('merged', 'unmerged') for r in rows), 'unit or status'
    with (HERE / 'COVERAGE.tsv').open() as f:
        coverage = list(csv.DictReader(f, delimiter='\t'))
    assert len({r['clause'] for r in coverage}) == len(coverage), 'duplicate clause'
    assert {s for r in coverage for s in r['case_ids'].split()} == CASES.keys(), 'coverage vs registered cases'
    assert all(r['status'] == 'case' or r['status'].startswith(('partial: ', 'unreachable: '))
               for r in coverage), 'coverage status'
    return {r['id']: r['status'] for r in rows}


def run(lab: Lab, label: str) -> str:
    try:
        CASES[label][0](lab, lab.directory(label))
        return ''
    except Exception as exc:
        reason = str(exc) or type(exc).__name__
        reason = reason.replace(str(lab.root), '<tmp>').replace(str(ROOT), '<tree>')
        return ' '.join(reason.split())[:500]


def control(label: str, node: str, seed: int) -> str:
    # Fresh state for the fault: it cannot reuse another test's known-good compilation.
    with tempfile.TemporaryDirectory(prefix='wasm-fault.') as tmp:
        lab = Lab(Path(tmp), None, node, seed, CASES[label][1])
        return run(lab, label)


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fvdep', type=Path)
    cli.add_argument('--node', default=os.environ.get('FVDEP_NODE', str(ROOT / '.tools/node/bin/node')))
    cli.add_argument('--case', action='append', choices=CASES)
    cli.add_argument('--list', action='store_true')
    cli.add_argument('--merged', action='store_true')
    cli.add_argument('--controls', type=Path, help='save observed fault lines during --self')
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument('--self', action='store_true', help='run positive + planted controls, without fvdep')
    modes.add_argument('--fixtures', action='store_true', help='check five projects with lock, status and build-lib')
    modes.add_argument('--u9', action='store_true', help='check shared refusal lines with build-lib alone')
    args = cli.parse_args()
    if args.controls and not args.self:
        cli.error('--controls needs --self')
    cases = [label for label, status in roster().items()
             if (not args.case or label in args.case) and (not args.merged or status == 'merged')
             and (not args.self or CASES[label][1]) and (not args.u9 or label in U9)]
    if args.list:
        for label in cases:
            print(label)
        return 0
    if not __debug__:
        cli.error('assertions are required')
    if not cases:
        cli.error('no matching cases')
    binary = None
    if not args.self:
        if not args.fvdep:
            cli.error('--fvdep required')
        binary = args.fvdep.resolve(strict=True)
        subprocess.run(['bash', ROOT / 'tools/pidns-check.sh'], cwd=ROOT, check=True)
    seed = int(os.environ.get('FVDEP_TEST_SEED', '0x21F00D'), 0)
    node = str(Path(shutil.which(args.node) or args.node).resolve())
    print(f'FVDEP_TEST_SEED={seed}', file=sys.stderr, flush=True)
    failed = False
    controls = ['case\tfault\tred_line']
    with tempfile.TemporaryDirectory(prefix='fvdep-wasm.') as tmp:
        lab = Lab(Path(tmp), binary, node, seed)
        if args.fixtures:
            return audit(lab)
        lab.u9 = args.u9
        for label in cases:
            issue = run(lab, label)
            if not issue and args.self:
                fault = CASES[label][1]
                reason = control(label, node, seed)
                if not reason:
                    issue = f'accepted the planted fault {fault}'
                else:
                    controls.append(f'{label}\t{fault}\tFAIL {label}: {reason}')
            if issue:
                failed = True
                print(f'FAIL {label}: {issue}', flush=True)
            else:
                print(f'PASS {label}', flush=True)
    if not failed and args.controls:
        args.controls.write_text('\n'.join(controls) + '\n')
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
