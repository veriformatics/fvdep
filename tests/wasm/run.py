"""U21 N2 + N3. Public CLI only; --self checks the file and grammar cases against independent controls."""

import argparse
import csv
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1]))
from tests.wasm import artifacts, engines  # noqa: F401, E402 — register their cases under -I.
from tests.wasm.fixtures import KINDS, Lab, Project, ROOT, Result, Skip, audit  # noqa: E402 — import siblings from this tree only.
from tests.wasm.suite import CASES, Build, sample  # noqa: E402 — same.

# These cases have exactly the same failure line in U9 and U21. Run on build-lib alone before U21 exists.
U9 = {'B3.cache', 'D2.scope', 'E.manifest', 'B4.lock', 'B4.changed', 'B4.missing', 'D2.none', 'D2.disagree', 'D2.profile',
      'D2.stale', 'D2.proof', 'D2.retracted', 'R2.digest', 'E.fetch', 'E.toolchain', 'E.sandbox', 'E.missing'}
# What many cases share, made at once before them.
SHARED = {**{'project ' + kind: (lambda lab, kind=kind: lab.project(kind)) for kind in ('launch', 'runs', 'reverse', 'other', 'collision')},
          **{f'build {i}': (lambda lab, pack=pack: sample(lab, *pack)) for i, pack in enumerate(engines.PACKS)},
          'answers': engines.answers}
assert {k.split()[1] for k in SHARED if k.startswith('project ')} == KINDS.keys(), 'a project that nobody makes ahead'


# What needs the written files alone: --packs runs these where no fvdep is (a desktop with browsers).
FILES = {label for label in CASES if label.startswith(('N3.', 'N4.', 'L5.tsc', 'C4.pinned'))}


def keep(lab: Lab, place: Path) -> None:
    for build in engines.packs(lab):
        shutil.copytree(build.out, place / build.out.name, dirs_exist_ok=True)
    shutil.copyfile(engines.answers(lab), place / 'answers.json')


def kept(lab: Lab, place: Path) -> None:
    """The shared state of a run that made keep's files."""
    project, result = Project(place, place, '', '', ''), Result('', 0, '', '', 0, 0)
    for kind, some in engines.PACKS:
        ids = some or KINDS[kind]
        key = ('build', kind, 'pack', *ids)
        build = Build(project, tuple(sorted(ids)), place / '-'.join(key), 'pack', result, '')
        lab.once(key, lambda build=build: build)
    lab.once(('answers',), lambda: place / 'answers.json')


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
    except Skip:
        raise
    except Exception as exc:
        reason = str(exc) or type(exc).__name__
        reason = reason.replace(str(lab.root), '<tmp>').replace(str(ROOT), '<tree>')
        return ' '.join(reason.split())[:500]


def control(label: str, node: str, seed: int) -> str:
    # Fresh state for the fault: it cannot reuse another test's known-good compilation.
    with tempfile.TemporaryDirectory(prefix='wasm-fault.') as tmp:
        lab = Lab(Path(tmp), None, node, seed, CASES[label][1])
        return run(lab, label)


def verdict(lab: Lab, label: str) -> str:
    """The line of one case."""
    start = time.monotonic()
    try:
        issue = run(lab, label)
    except Skip as why:
        return f'SKIP {label}: {why}'
    return f'FAIL {label}: {issue}' if issue else f'PASS {label} {time.monotonic() - start:.0f} s'


def at_once(root: Path, labels: list[str], options: list[str], jobs: int) -> bool:
    """Every case in a process of its own, over one state directory; the lines in the cases' order."""
    def child(what: str, label: str) -> str:
        res = subprocess.run([sys.executable, '-I', __file__, *options, '--at', root, what, label], stdin=subprocess.DEVNULL,
                             capture_output=True, text=True)
        said = res.stdout.strip() or f'FAIL {label}: exit {res.returncode} {res.stderr.strip()[-400:]}'
        assert res.returncode in (0, 1), said
        return said

    failed = False
    with ThreadPoolExecutor(jobs) as pool:
        ahead = [pool.submit(child, '--shared', name) for name in SHARED]
        for lines in [pool.submit(child, '--case', label) for label in labels]:
            print(lines.result(), flush=True)
            failed |= lines.result().startswith('FAIL ')
        for done in ahead:
            print(done.result(), file=sys.stderr, flush=True)
    return failed


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fvdep', type=Path)
    cli.add_argument('--node', default=os.environ.get('FVDEP_NODE', str(ROOT / '.tools/node/bin/node')))
    cli.add_argument('--node-oldest', default=str(ROOT / '.tools/node-oldest/bin/node'), help='the oldest Node that a build must run in')
    cli.add_argument('--tsc', default=str(ROOT / '.tools/typescript/lib/tsc'), help='the TypeScript compiler')
    cli.add_argument('--case', action='append', choices=CASES)
    cli.add_argument('--list', action='store_true')
    cli.add_argument('--merged', action='store_true')
    cli.add_argument('--controls', type=Path, help='save observed fault lines during --self')
    cli.add_argument('--keep', type=Path, help='copy the three builds + the known answers there')
    cli.add_argument('--at', type=Path, help=argparse.SUPPRESS)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument('--self', action='store_true', help='run positive + planted controls, without fvdep')
    modes.add_argument('--fixtures', action='store_true', help='check five projects with lock, status and build-lib')
    modes.add_argument('--u9', action='store_true', help='check shared refusal lines with build-lib alone')
    modes.add_argument('--packs', type=Path, help='the cases of the written files alone, over what --keep copied, without fvdep')
    modes.add_argument('--shared', choices=SHARED, help=argparse.SUPPRESS)
    args = cli.parse_args()
    if args.controls and not args.self:
        cli.error('--controls needs --self')
    cases = [label for label, status in roster().items()
             if (not args.case or label in args.case) and (not args.merged or status == 'merged')
             and (not args.self or CASES[label][1]) and (not args.u9 or label in U9) and (not args.packs or label in FILES)]
    if args.list:
        for label in cases:
            print(label)
        return 0
    if not __debug__:
        cli.error('assertions are required')
    if not cases:
        cli.error('no matching cases')
    binary = Path('/bin/false') if args.packs else None
    if not args.self and not args.packs:
        if not args.fvdep:
            cli.error('--fvdep required')
        binary = args.fvdep.resolve(strict=True)
    seed = int(os.environ.get('FVDEP_TEST_SEED', '0x21F00D'), 0)
    node = str(Path(shutil.which(args.node) or args.node).resolve())
    if args.at:
        lab = Lab(args.at, binary, node, seed, oldest=args.node_oldest, tsc=args.tsc)
        if args.shared:
            start = time.monotonic()
            SHARED[args.shared](lab)
            print(f'{args.shared} {time.monotonic() - start:.0f} s')
            return 0
        line = verdict(lab, cases[0])
        print(line)
        return int(line.startswith('FAIL '))
    if binary and not args.packs:
        subprocess.run(['bash', ROOT / 'tools/pidns-check.sh'], cwd=ROOT, check=True)
    print(f'FVDEP_TEST_SEED={seed}', file=sys.stderr, flush=True)
    failed = False
    controls = ['case\tfault\tred_line']
    with tempfile.TemporaryDirectory(prefix='fvdep-wasm.') as tmp:
        lab = Lab(Path(tmp), binary, node, seed, oldest=args.node_oldest, tsc=args.tsc)
        if args.fixtures:
            return audit(lab)
        lab.u9 = args.u9
        if args.packs:
            kept(lab, args.packs.resolve())
        elif binary and not args.u9 and len(cases) > 3:
            jobs = int(os.environ.get('FVDEP_WASM_JOBS', '3'))
            assert 1 <= jobs <= 8, 'FVDEP_WASM_JOBS: 1 to 8'
            failed = at_once(Path(tmp), cases, ['--fvdep', str(binary), '--node', node, '--node-oldest', args.node_oldest,
                                                '--tsc', args.tsc], jobs)
            if args.keep:
                keep(lab, args.keep)
            return int(failed)
        for label in cases:
            line = verdict(lab, label)
            if args.self and line.startswith('PASS '):
                fault = CASES[label][1]
                reason = control(label, node, seed)
                if not reason:
                    line = f'FAIL {label}: accepted the planted fault {fault}'
                else:
                    controls.append(f'{label}\t{fault}\tFAIL {label}: {reason}')
            failed |= line.startswith('FAIL ')
            print(line, flush=True)
        if args.keep:
            keep(lab, args.keep)
    if not failed and args.controls:
        args.controls.write_text('\n'.join(controls) + '\n')
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
